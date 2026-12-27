import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640278) (lf 155653) (lf 155653)) (lf 6778298403) (lf 396360752573235268) (lf 141304224522429)) (node (lf 385041) (lf 4228243495) (lf 1810581) (lf 3227943)) (node (lf 47830836387863) (lf 104465954168998) (lf 140202833862815) (lf 1106006)) (node (lf 6375596055) (lf 140200686117039) (lf 16040960235) (lf 125356405981236))) (node (node (lf 4630814725) (lf 1368103) (lf 876635) (lf 140754602934462)) (node (lf 2214731789) (lf 401455) (lf 6510288969) (lf 3342663)) (node (lf 396334361072533512) (lf 549473243359494170) (lf 9445746397716005191888) (lf 105563317338136)) (node (lf 53328528793629) (lf 4362469408) (lf 8389501029) (lf 105565599039546))) (node (node (lf 1237127) (lf 26940786663433) (lf 14027432133) (lf 3260675)) (node (lf 14027202705) (lf 3959857203) (lf 68725987057755) (lf 3342687)) (node (lf 32437673631771) (lf 139101174472861) (lf 59380406452260) (lf 109961632350236)) (node (lf 87046201075363972919820304) (lf 9445602264933595545776) (lf 110621361574202983892762670) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 128654538793122) (lf 53331750395977) (lf 3293455)) (node (lf 10182836931262867980292) (lf 846777897163456660) (lf 14832738461) (lf 1105960)) (node (lf 121506572230797) (lf 34638576148511) (lf 130857454854342) (lf 1695784)) (node (lf 123708011454609) (lf 15369576645) (lf 8188084274) (lf 125357748158536)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 6778331173) (lf 128106595147973) (lf 1153060608667254972)) (node (lf 9961593105864873607174) (lf 11879702695) (lf 52232641372183) (lf 3244331)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 53332690051153) (lf 15301927012)) (node (lf 10805829783) (lf 140200551866551) (lf 1941613) (lf 102266795671606))) (node (node (lf 13221568645) (lf 56628003282983) (lf 1925327) (lf 141304359002305)) (node (lf 3288604689) (lf 4362477609) (lf 15101272265) (lf 3260747)) (node (lf 119307817394327) (lf 104466222637226) (lf 9445746397715736690848) (lf 10201251864)) (node (lf 18143888220177) (lf 106115691389105) (lf 139104127590605) (lf 13893058618))) (node (node (lf 22541129293829) (lf 22542538801160) (lf 15906611405) (lf 3178761)) (node (lf 1812127763) (lf 3691405347) (lf 53332555702301) (lf 3244399)) (node (lf 10604478619) (lf 1135012671898681500) (lf 129757943210148) (lf 123155772080156)) (node (lf 106113677910169) (lf 9445602263833815416992) (lf 1144045712696787118) (lf 139650862661696))) (node (node (lf 900803498022609030) (lf 7315267621) (lf 53331750363153) (lf 3277077)) (node (lf 10268876933) (lf 103366241058964) (lf 53332690034775) (lf 12214919222)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 130857387475110) (lf 15435874344)) (node (lf 2617548835) (lf 15369543813) (lf 8389615675) (lf 704591)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 6778429477) (lf 128107668906121) (lf 69827243663423)) (node (lf 1695889) (lf 12819226795) (lf 423386749323493398) (lf 3350935)) (node (lf 86871620378758) (lf 106115288703129) (lf 436900847076180048) (lf 16912539772)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 7315742821) (lf 12214460470))) (node (node (lf 13221798021) (lf 88859811084653856798556166) (lf 6241787981) (lf 141304291885248)) (node (lf 9731940489) (lf 532529) (lf 123159866572952) (lf 3244369)) (node (lf 119309428072601) (lf 106115557187765) (lf 6778806307) (lf 138548666662936)) (node (lf 53328528777233) (lf 106115557171377) (lf 7449960551) (lf 126456320278586))) (node (node (lf 22541666230281) (lf 3959808043) (lf 647239) (lf 3178765)) (node (lf 15944596496403) (lf 1482805) (lf 12839492372788972978204) (lf 3252619)) (node (lf 51129237069837) (lf 35738356244511) (lf 61029808365639) (lf 139648446742556)) (node (lf 106113677893785) (lf 1613893) (lf 7449747505) (lf 15033172035))) (node (node (lf 5167620109) (lf 59376849469452) (lf 123709085556937) (lf 3277079)) (node (lf 12147990677) (lf 30239992635415) (lf 53332690001951) (lf 12886007872)) (node (lf 2214846491) (lf 96114251522628260181950494) (lf 15638233288) (lf 102266661453876)) (node (lf 11476967587) (lf 98530627489893313900199942) (lf 8255266875) (lf 15302516836)))) (node (node (node (node (lf 2483134469) (lf 139653412798566) (lf 2483134469) (lf 2483134469)) (lf 125906229436549) (lf 8560262138234951729288) (lf 69827176415294)) (node (lf 1695903) (lf 16040583343) (lf 53332287348761) (lf 3293509)) (node (lf 18143619751945) (lf 105565532881048) (lf 141302345490653) (lf 10200875032)) (node (lf 14966841503) (lf 4362584112) (lf 893029) (lf 125356540198966))) (node (node (lf 188423) (lf 819750800901554310) (lf 7315497029) (lf 3187075)) (node (lf 11879456905) (lf 3288670225) (lf 8255168603) (lf 3277149)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 1876069) (lf 100066027552796)) (node (lf 53330676293657) (lf 106115288670369) (lf 7449927727) (lf 109964048269376))) (node (node (lf 79791760533807327459983364) (lf 102816082649251) (lf 1695943) (lf 3162383)) (node (lf 29139004497941) (lf 3557064724) (lf 139103322218701) (lf 10201653272)) (node (lf 51129237020685) (lf 69823350956087) (lf 56631426072614) (lf 12885426216)) (node (lf 123708011454621) (lf 11953832472922519257092) (lf 7248412720) (lf 17046683715))) (node (node (lf 112710479093893) (lf 3288719399) (lf 1810649) (lf 3178785)) (node (lf 17044108140563) (lf 30239925518358) (lf 69825364451359) (lf 1695751)) (node (lf 2080595991) (lf 140200686117051) (lf 7315742763) (lf 12080242740)) (node (lf 2751766563) (lf 1646665) (lf 8389607516) (lf 16913129596))))) (node (node (node (node (node (lf 286725) (lf 15435874390) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 396356904081195016) (lf 140754468831452)) (node (lf 253959) (lf 7449468967) (lf 1613973) (lf 3309863)) (node (lf 47832447000599) (lf 104465954168982) (lf 123160269275294) (lf 15033171975)) (node (lf 6375858207) (lf 140200686117023) (lf 15906726059) (lf 126455917625396))) (node (node (lf 9463472261) (lf 30239321546787) (lf 12175328519692063703106) (lf 1153061708313116862)) (node (lf 2214731785) (lf 35737416622121) (lf 53332287234073) (lf 3162443)) (node (lf 101715094462613) (lf 549473243359428634) (lf 8302034753247350751392) (lf 10201096216)) (node (lf 35736342749209) (lf 106115691421881) (lf 7315693645) (lf 12482797626))) (node (node (lf 1368199) (lf 26940786647049) (lf 15906513101) (lf 3285391)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 53332555816989) (lf 3195235)) (node (lf 32437539397651) (lf 139100905971869) (lf 130307766132933) (lf 10469629980)) (node (lf 88521357631641) (lf 9445602264933595545760) (lf 140203773485287) (lf 125357211287616))) (node (node (lf 684626317392527492) (lf 128655344124075) (lf 5436448841) (lf 3326223)) (node (lf 99516339658901) (lf 103366442524836) (lf 16980353181) (lf 12080021511)) (node (lf 121508719763613) (lf 69823216705591) (lf 130857454854310) (lf 704552)) (node (lf 8264866511433774596240) (lf 13490495621) (lf 8523849851) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 128107668906183) (lf 139104060407996)) (node (lf 1187975) (lf 12819243183) (lf 51682952798278) (lf 3244351)) (node (lf 84023517438318590189256710) (lf 106115288719541) (lf 53332690051105) (lf 15435874311)) (node (lf 12819112095) (lf 140200551833775) (lf 7315742821) (lf 105565330604086))) (node (node (lf 11074117765) (lf 56628540153895) (lf 15705161932) (lf 141304358772929)) (node (lf 5436088337) (lf 3288670225) (lf 15101272217) (lf 3342667)) (node (lf 119309428007063) (lf 104466222637210) (lf 9445746396616225063072) (lf 123155503644696)) (node (lf 35736342732825) (lf 106115691389089) (lf 130307833233612) (lf 12482953274))) (node (node (lf 22541666164741) (lf 26391030841352) (lf 15906480269) (lf 3211529)) (node (lf 3422740499) (lf 3691405331) (lf 68725987057693) (lf 3285391)) (node (lf 12483543195) (lf 1564735) (lf 127558718357668) (lf 125354795368476)) (node (lf 123705863954585) (lf 565315) (lf 1144045712428351662) (lf 13422362691))) (node (node (lf 1155085) (lf 26391097933836) (lf 5436416017) (lf 3326229)) (node (lf 12147957909) (lf 1499191) (lf 69825498701915) (lf 12482723847)) (node (lf 8117414155484147122316) (lf 69823216672799) (lf 128108608659657) (lf 16912449576)) (node (lf 2885984291) (lf 1026932878649892996) (lf 8523833451) (lf 1695830)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 6778298373) (lf 8560262142083443769540) (lf 69826438225983)) (node (lf 1302663) (lf 16040452267) (lf 1777753) (lf 3178821)) (node (lf 100066162565254) (lf 105565532897460) (lf 436900847076180000) (lf 17046683655)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 8389501035) (lf 13893025846))) (node (node (lf 7231862348606289805445) (lf 88859811120685952352403462) (lf 7315529805) (lf 141304291655872)) (node (lf 10805715085) (lf 401425) (lf 6376104027) (lf 3342673)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 7181492323) (lf 139648178307096)) (node (lf 53330676293661) (lf 106115557171361) (lf 8523735147) (lf 138550948364346))) (node (node (lf 40134926016521) (lf 3959775267) (lf 778319) (lf 3195149)) (node (lf 29138736029715) (lf 3557179428) (lf 15101305037) (lf 3187075)) (node (lf 18143888187405) (lf 69823350956091) (lf 61029808136231) (lf 12080021544)) (node (lf 123705863938201) (lf 55530505183301) (lf 7382859856) (lf 15301640259))) (node (node (lf 9887797112474236461060) (lf 59376849420300) (lf 123709085556881) (lf 3326231)) (node (lf 12147925125) (lf 34638307581975) (lf 69825498701855) (lf 1105987)) (node (lf 2214846487) (lf 106115691405495) (lf 1925227) (lf 105565196386356)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 2072701) (lf 15435874383)))) (node (node (node (node (lf 4630618117) (lf 139654889193596) (lf 4630618117) (lf 4630618117)) (lf 125356406513826) (lf 8560262142083443769480) (lf 69826371108926)) (node (lf 1695919) (lf 1450033) (lf 5973401673) (lf 3342661)) (node (lf 396334361072549908) (lf 1531963) (lf 123710025212065) (lf 98966247473176)) (node (lf 1318945) (lf 4362584096) (lf 8389501005) (lf 126456051843126))) (node (node (lf 319495) (lf 1035923583015338118) (lf 5167947789) (lf 3195139)) (node (lf 14026940553) (lf 4362477585) (lf 6376087579) (lf 3211615)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 59380406698052) (lf 102265050841116)) (node (lf 53330676293649) (lf 141300197695665) (lf 8523735087) (lf 12885549120))) (node (node (lf 79791760605864921497911300) (lf 129205167055019) (lf 1827023) (lf 3211535)) (node (lf 29138736029701) (lf 103916265447589) (lf 123709890863261) (lf 10469212167)) (node (lf 414348759850500116) (lf 69823350956079) (lf 60480052314150) (lf 548904)) (node (lf 106113677861009) (lf 11953940561512599404548) (lf 1007715) (lf 13893173320))) (node (node (lf 112159850864772) (lf 4228259887) (lf 1777861) (lf 3244321)) (node (lf 30238247673875) (lf 34088551759894) (lf 69825364418591) (lf 1105999)) (node (lf 4228112411) (lf 106115691372719) (lf 7449960547) (lf 13893009460)) (node (lf 29139809902627) (lf 44535120453701) (lf 68727664902236) (lf 17046683727))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449622) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557105701) (lf 396360752573235208) (lf 140754468831420)) (node (lf 385031) (lf 7449600047) (lf 120960776175764) (lf 3326247)) (node (lf 47832446984211) (lf 101167352037526) (lf 139652943691934) (lf 15033491552)) (node (lf 3468267126628559306774) (lf 105015911309487) (lf 16040943787) (lf 138550545711156))) (node (node (lf 10000343173) (lf 56627600613411) (lf 1695949) (lf 140203706269886)) (node (lf 3288473609) (lf 3288719401) (lf 6510288921) (lf 3195211)) (node (lf 119307280507029) (lf 549471593488007194) (lf 9445746397716005191840) (lf 109961363914776)) (node (lf 53328528793625) (lf 106115691421857) (lf 8389501005) (lf 109963645616186))) (node (node (lf 1630343) (lf 216195324652584968) (lf 15906480325) (lf 3326211)) (node (lf 1543675923) (lf 3557187603) (lf 68725718605853) (lf 3162479)) (node (lf 10404368998033204142098) (lf 1135012671898730652) (lf 128108474179749) (lf 13892812828)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 140203773452463) (lf 126456722931776))) (node (node (lf 900799099506311300) (lf 3288686629) (lf 6510223437) (lf 3178773)) (node (lf 10537345173) (lf 103366442524820) (lf 139103053652125) (lf 12080701492)) (node (lf 6936696433977169445004) (lf 69823216705583) (lf 1071984270166769830) (lf 15033172008)) (node (lf 8265006124671624741008) (lf 125907571875973) (lf 8389615723) (lf 138551887888456)))) (node (node (node (node (lf 10872733828) (lf 138553498501216) (lf 10872733828) (lf 10872733828)) (lf 55528894308389) (lf 128106595147913) (lf 2089087)) (node (lf 1302673) (lf 16040468655) (lf 51682952798230) (lf 3277119)) (node (lf 84023517546408279781031942) (lf 101717107974297) (lf 53332689952801) (lf 15436144742)) (node (lf 14966595743) (lf 140200551833759) (lf 8389501035) (lf 12214362166))) (node (node (lf 13221601413) (lf 56628540137507) (lf 1679437) (lf 141304224555201)) (node (lf 5436219409) (lf 401449) (lf 14564270233) (lf 3178833)) (node (lf 101715631349909) (lf 103366643761306) (lf 6913040483) (lf 125354526933016)) (node (lf 53328528777241) (lf 141300197744825) (lf 138554371817676) (lf 123157785346106))) (node (node (lf 40133852209157) (lf 26391030824968) (lf 1695823) (lf 3227913)) (node (lf 225194276496244755) (lf 3959840803) (lf 68725718491165) (lf 3309935)) (node (lf 1286173) (lf 35738356244535) (lf 129757741613220) (lf 126454307012636)) (node (lf 123708011454623) (lf 581699) (lf 7449976913) (lf 1695811))) (node (node (lf 1946296333) (lf 59376849469476) (lf 6510223377) (lf 3211543)) (node (lf 99516339626117) (lf 34638307680295) (lf 53332690034719) (lf 12483354682)) (node (lf 8117414157133615890572) (lf 96111964126363120197550110) (lf 15638249700) (lf 17046683688)) (node (lf 3615787041520735256611) (lf 1630279) (lf 8523833435) (lf 15033172047)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 7969930299079227113608) (lf 69827176546398)) (node (lf 1433735) (lf 12819226791) (lf 53332287348809) (lf 3195205)) (node (lf 1253401) (lf 101717040857240) (lf 436900846807679008) (lf 17046757502)) (node (lf 12819095703) (lf 1581121) (lf 8389501029) (lf 12214517814))) (node (node (lf 1105927) (lf 127005875298467) (lf 5436448781) (lf 141304157438144)) (node (lf 11879456909) (lf 35737416572945) (lf 8255152219) (lf 3178845)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 6913024035) (lf 10469310492)) (node (lf 35736342700049) (lf 141300197728441) (lf 7449960495) (lf 139650460008506))) (node (node (lf 40134926082057) (lf 7181131819) (lf 909391) (lf 3244301)) (node (lf 29139004465171) (lf 3557179412) (lf 16980386013) (lf 3219847)) (node (lf 51129505521685) (lf 35738356211759) (lf 60480052543558) (lf 12214255656)) (node (lf 106113677893777) (lf 42336097181701) (lf 7382859824) (lf 15435874371))) (node (node (lf 86321394720901) (lf 1433647) (lf 123709085524113) (lf 3244315)) (node (lf 810733705035423876) (lf 34088551858214) (lf 69825364451415) (lf 13422362631)) (node (lf 4228128799) (lf 106115691405487) (lf 7449976939) (lf 12080144436)) (node (lf 93469629776035) (lf 113263121064070) (lf 68727664902236) (lf 15436734566)))) (node (node (node (lf 2483200005) (lf 125355399856260) (lf 876621) (lf 140754603065566)) (node (lf 927837191354318982) (lf 3288719401) (lf 48934106505241) (lf 3211591)) (node (lf 396330512580509704) (lf 279255615845777434) (lf 141302345490649) (lf 100065759117336)) (node (lf 18144022470681) (lf 35738289045536) (lf 1024109) (lf 138550679928886))) (node (node (lf 581639) (lf 1035927981531652230) (lf 7315628109) (lf 3227907)) (node (lf 11879587985) (lf 11879694480) (lf 549490837760466970) (lf 3277151)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 59380406698020) (lf 105563585773596)) (node (lf 87045020344130017658339344) (lf 141300197695649) (lf 69826438324327) (lf 13893107776))) (node (node (lf 84122371432581) (lf 129205167022243) (lf 1958095) (lf 3244303)) (node (lf 29139004465157) (lf 103916265447573) (lf 139103322218653) (lf 10470088732)) (node (lf 121506572230805) (lf 69823350956063) (lf 131407277777063) (lf 13422362664)) (node (lf 123705863905425) (lf 13758963909) (lf 1007667) (lf 13422477384))) (node (node (lf 139271) (lf 7449485359) (lf 1777813) (lf 3277089)) (node (lf 47830433718291) (lf 105015777091751) (lf 105785658228184424664121374) (lf 1695879)) (node (lf 6375596059) (lf 106115691372703) (lf 7449960491) (lf 12080300084)) (node (lf 55528088969251) (lf 44535120453641) (lf 8389492828) (lf 17047347326))))) (node (node (node (node (node (lf 1106053) (lf 17046683734) (lf 1106053) (lf 1106053)) (lf 2751766533) (lf 396360752573218824) (lf 140754468700348)) (node (lf 385055) (lf 11879702699) (lf 48934106488855) (lf 3195179)) (node (lf 47832447049751) (lf 855785096552431766) (lf 1843297) (lf 15301640199)) (node (lf 10805829787) (lf 105015911309471) (lf 130857723322538) (lf 139650057355316))) (node (node (lf 11074084997) (lf 30239724216359) (lf 1925325) (lf 141304359002337)) (node (lf 5435957257) (lf 4362477615) (lf 5973286937) (lf 3244363)) (node (lf 101715631349911) (lf 105016045559963) (lf 9445746397716005126304) (lf 13892780056)) (node (lf 53330676293663) (lf 141300197744829) (lf 139104127639781) (lf 12482895930))) (node (node (lf 1122313) (lf 26391030841380) (lf 13758931085) (lf 3350935)) (node (lf 1812111379) (lf 3959873587) (lf 68725987057741) (lf 3211631)) (node (lf 102815008792731) (lf 1135011022429913244) (lf 129757943210180) (lf 10469687324)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 1076488969238724782) (lf 138551351017536))) (node (node (lf 900803497552822404) (lf 7315218469) (lf 6510223433) (lf 3195157)) (node (lf 99516071190661) (lf 101167217803412) (lf 1826911) (lf 12214255623)) (node (lf 8117288054694580748428) (lf 69823216705567) (lf 127558852591782) (lf 15301640232)) (node (lf 1335331) (lf 15369609413) (lf 8389615707) (lf 139651399532616)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 3557072901) (lf 114912455598217) (lf 69827243663455)) (node (lf 1433745) (lf 11745452199) (lf 48384350666774) (lf 3326271)) (node (lf 100615985504407) (lf 106115288719513) (lf 53332555735073) (lf 16912449543)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 893035) (lf 109963377180726))) (node (node (lf 11074183301) (lf 56628540203047) (lf 5436448837) (lf 141304291885280)) (node (lf 2951695242168969035784) (lf 4362477585) (lf 123709622395033) (lf 3211601)) (node (lf 119309428007061) (lf 104466155389082) (lf 7181475939) (lf 126454038577176)) (node (lf 35736342732817) (lf 141300197744801) (lf 1957999) (lf 125356808634426))) (node (node (lf 40134925950981) (lf 1400875) (lf 663631) (lf 3326217)) (node (lf 1220629) (lf 3959840787) (lf 12839366271999406604316) (lf 3342703)) (node (lf 51129505521691) (lf 35738356244527) (lf 1892455) (lf 138548935098396)) (node (lf 88521223381137) (lf 811075) (lf 7449976881) (lf 704579))) (node (node (lf 1946263557) (lf 486415150853947404) (lf 101553310987325458780586000) (lf 3227927)) (node (lf 10537312389) (lf 34638307680279) (lf 69825498701911) (lf 12885426183)) (node (lf 1302559) (lf 96114251527134608856825886) (lf 15638249672) (lf 100067638165556)) (node (lf 11208532131) (lf 56630687899719) (lf 8523833403) (lf 15034081376)))) (node (node (node (node (lf 1409392645) (lf 138553901154406) (lf 1409392645) (lf 1409392645)) (lf 125906229436579) (lf 8560226109437932765320) (lf 69827176546366)) (node (lf 1433759) (lf 16040452263) (lf 6510288983) (lf 3227973)) (node (lf 18143619768329) (lf 105565532897432) (lf 436899747296051232) (lf 85772107743256)) (node (lf 14966579351) (lf 35738356162593) (lf 7315693645) (lf 123157516910646))) (node (node (lf 73735) (lf 127005875364007) (lf 6241755205) (lf 3162371)) (node (lf 10805715081) (lf 4362477609) (lf 6241869851) (lf 3195229)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 106993846205060452603936802) (lf 98966515908636)) (node (lf 53328528744465) (lf 106115557105825) (lf 8523735143) (lf 12885450816))) (node (node (lf 79790579942186610048679940) (lf 10994736881380318601250) (lf 1712335) (lf 3326221)) (node (lf 15944596496389) (lf 29140413874196) (lf 15101304989) (lf 10200743943)) (node (lf 51129505521677) (lf 35738356211743) (lf 60480052543526) (lf 12482723880)) (node (lf 123705863938193) (lf 55530236715013) (lf 7382630448) (lf 16912449603))) (node (node (lf 112710479126669) (lf 3288719403) (lf 941365585509941392) (lf 3326235)) (node (lf 1237015) (lf 34088551858198) (lf 52232909938719) (lf 13422878792)) (node (lf 6375612447) (lf 106115691405471) (lf 7315742819) (lf 109963242962996)) (node (lf 1351717) (lf 126457663250566) (lf 8389607532) (lf 16912449615)))) (node (node (node (lf 4630683653) (lf 125356406513796) (lf 876611) (lf 140754603065534)) (node (lf 1187857) (lf 4362477615) (lf 5973401625) (lf 3227975)) (node (lf 396334361072549896) (lf 549473243359494186) (lf 141302345441441) (lf 102264782405656)) (node (lf 35736342749213) (lf 35738289045536) (lf 893005) (lf 139650191573046))) (node (node (lf 1122439) (lf 26940786663461) (lf 6241755149) (lf 3252619)) (node (lf 14027071633) (lf 3691421747) (lf 1810525) (lf 3318163)) (node (lf 1269787) (lf 139101174472885) (lf 55531914428452) (lf 10469531676)) (node (lf 87046200935750735069642768) (lf 7121298999747529801888) (lf 69826438291503) (lf 12885606464))) (node (node (lf 110510650499205) (lf 102266259726498) (lf 1712209) (lf 3260687)) (node (lf 10182728842672787832836) (lf 103915996881045) (lf 16980353229) (lf 327687)) (node (lf 103914386186381) (lf 34638576148527) (lf 131407143297191) (lf 647208)) (node (lf 123708011454617) (lf 125907840344261) (lf 811059) (lf 123158724870216))) (node (node (lf 253969) (lf 4228243499) (lf 1810629) (lf 3211559)) (node (lf 30238650343447) (lf 855785096552431766) (lf 105785658223678075989245982) (lf 704519)) (node (lf 4228112407) (lf 140200686117047) (lf 4501501009324950700074) (lf 123157382692916)) (node (lf 3557072931) (lf 44535120437257) (lf 141304224653501) (lf 15033172054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3440ec2b10731 0x1e5424b8796903f 0x125c25287289043 0x130c27485129047) (w 0x11942648516904b 0x41c278848c904f 0x8bc2dc85569053 0x40c24c848e9057)) (q (w 0x20be2ef82f4905b 0x32418c22b0aae 0x71c04e483383e2 0x191c322483583ae) (w 0x17a42fb4645800a 0x20e619f8604906f 0x1a9a41dc4d50c05 0x14211863d0da2))) (q (q (w 0x20fe15f82d4907b 0x18f2420c2c105a5 0x18fe002863d8c7e 0x22431d86d50cb5) (w 0xb0416a4843800a 0x211e0dc839a908b 0xb4a424c20d05a5 0x814169484b8422)) (q (w 0x213e2658512909b 0x191e04486470cc5 0x12fc2fe46638d42 0x155c2ef82f890a3) (w 0x215619b82e890a7 0x27242bc0f105d1 0x3ac17341dd83ba 0x216e2c485f690b3)))) (q (q (q (w 0x3242ec49f0fb9 0x155a42fc2170432 0x16a421548618456 0x2196271860a90c7) (w 0xe82431c5a710c5 0x13bc28948678356 0x21ae277848c90d3 0xe7a436c47f0a99)) (q (w 0x4fc190486f856e 0x21ce19f82e490e3 0x120c2a6487581d6 0x21de27186068907) (w 0x108c32d86d50d49 0x16e42d888798112 0x21f61b1861890f7 0xba243fc1930291))) (q (q (w 0xc443ac488190be 0x3ac25681389107 0x221e0758484910b 0xcfc30348898956) (w 0x223631387c09117 0x32447c6ed0019 0xf842a348918de2 0x22561f0854a9127)) (q (w 0x32343c6d50d0d 0x7c410e48978dca 0x226e1bc832a9133 0x27244ec18b0139) (w 0xdfc30f437786ee 0x14b429f489f8c52 0x228e15f82d69143 0x1892452c1ef0019))))) (q (q (q (q (w 0x17a42fc455f8abe 0x22a62d085f6914f 0xe3418148ab8bc6 0xa46148809c915b) (w 0x1efa457c3730605 0xd0430348b1892e 0xe7245ac4e31167 0x93c0fa48b78696)) (q (w 0x22e617a831f0442 0x121245dc3430c0d 0x15e412b48bd87c2 0x4d245fc26b04e6) (w 0x17f2460c4ad01ca 0xcec30348c38b42 0xa42463c4e3118b 0x61c195832d0316))) (q (q (w 0x232627786188523 0x1f221bbc37506ed 0x1a9421148cb86c6 0x233631486048d4b) (w 0x233e1f085890a8d 0x174a468c5890c15 0xe1c19548d38b6e 0x17742fc4387828e)) (q (w 0x235e15f875491ab 0xbda46cc5bd0c29 0x177430c48db86c6 0x237e296855691bb) (w 0x172414c82930651 0x178c2fb45c98b02 0x238e23685d891c3 0x1b5431d48e58576)))) (q (q (q (w 0x23a6296853c91cf 0x18e631c86a30845 0x1a8e05e828d0139 0xe62475c4970e8d) (w 0x43c04e48ed86b2 0x23c62b5889491df 0x218a479c33f1199 0x1b4c33248638e8a)) (q (w 0x199600280df0c6e 0x1a3247ac0bd0139 0xdc447bc65f0d96 0xcc417148f98112) (w 0x86c004821e91f7 0x87e1b9832a8437 0x91a47ec22b0491 0x176c2fb48ff8456))) (q (q (w 0xec17c49018a7a 0x40c40349038072 0x241e2ce8836920b 0x1012484c22b05e9) (w 0x72c0ee490b88ce 0x776160884c8397 0x17ec486c5db0a79 0xf961f2854a921f)) (q (w 0x244602a84a70239 0x1aa2489c18f0295 0x1ae4321c4230c86 0x2456103824c8d53) (w 0x48248bc44b02d9 0x246e0d6891980aa 0xe8248ec34b0601 0xadc1d0491f8562)))))) (q (q (q (q (q (w 0x248e023824c9243 0x108a492c1ab0735 0x119c28b46a78d4e 0x24a6223854c924f) (w 0xb92495c1b30741 0x3ac172492d81e2 0x24c6158892a925f 0x246a32dc65b0111)) (q (w 0x128c493491b8946 0x24d60d685169267 0xbda49bc3ef0ab1 0x3ec42149398206) (w 0xafc169493b81fe 0x24fe19e82e0927b 0x22a24a0c0cf0241 0xa5444e49438bd2))) (q (q (w 0x101214ac3050606 0x12a4242489d88d2 0x125c403494589ae 0xd3449c4947901e) (w 0x252e15f82f89293 0xc224a6c261065d 0x834126494f8442 0x108e355842292a3)) (q (w 0x17a4355c4cb0bf1 0x2556258848492a7 0x19324abc2b71255 0x3dc247464d8da2) (w 0x256e081811c92b3 0x1234bc6d10d2d 0x186231bc6d30c6e 0x13a4245495d8bc6)))) (q (q (q (w 0x258646a82d492bf 0x2724b1c58504c1 0x178c2fc46ed8dda 0x259e46a884c92cb) (w 0x2724b4c4670bb1 0x235a4b5c38b071a 0x235e16c82d5040a 0x1d9a4b6c2bf1099)) (q (w 0x2724b7c211040a 0x12321bdc37d06f6 0x3dc17c497181ee 0x25d615f884892e7) (w 0x1eaa4bbc19b0789 0x25e63d687b509de 0x15624bdc2bf1211 0xbcc247497d8912))) (q (q (w 0x197e365865e92ff 0xdbc47bc8f70111 0x260e02381349303 0x14a622d84570a51) (w 0x19e24c2c5c30c3d 0x6f433cc6590da6 0x16bc2b449878112 0x14441fd848a9313)) (q (w 0x19e633c808887f7 0x17ea4c5c1490655 0x1ea4376498d8bc6 0x10402182fe8ddb) (w 0x248e491813c931f 0x264602080430611 0x514002863d0ce9 0x14f42ef82d68c7b))))) (q (q (q (q (w 0x157e2af830885af 0x21e233ac5df0a79 0x174c2ec85b30572 0x18ee31d80049327) (w 0xdb24cac10305f1 0x60c15c88f791ee 0x175415286150baa 0x82c31f49978c2e)) (q (w 0x18924ccc2c50586 0x239c336499b8b5e 0x197c04448e7800a 0x2676081848c8cbf) (w 0x5224cfc5b711bd 0xa4c4b1415d82ba 0x19e01f806692c7 0x1412281c45b0a05))) (q (q (w 0x11742e5450588b6 0x8e602182388b97 0x8ea2e3c45d0b8d 0x10c11e423b8086) (w 0x44e0208112847b 0x11da088c0410221 0xfc034447788ae 0x18e01f806280d3)) (q (w 0x1a8a032c03f00c9 0xe2431246a388ba 0x42e01c810a9343 0x11ba086c0390219) (w 0xf41f8446f889e 0xfce01e83f287e3 0x16202bc03700ad 0xdc02d4059806e)))) (q (q (q (w 0xf661e583d880b7 0x13f21edc3cb07b5 0x114c27f44fd88a6 0x170622a85c089ff) (w 0x8c229bc3cf0a6d 0xe408442318076 0x8ce01d82328213 0xa4246dc2c711b5)) (q (w 0x11742e442918132 0x24ee01c893a8b93 0x121fdc49507f5 0x197404440058c82) (w 0x196632c80888c83 0x14da044c6610111 0x1b4c36245378d86 0x196636986588cbb))) (q (q (w 0x199a329c6d50ca5 0x1b5434a46618daa 0x1a5636a86b68ccf 0x1a9231dc6d50c75) (w 0x1b5429b46a58daa 0x1a7e368869e8a6f 0x1a02337c6d10cdd 0x1b2c00246818da2)) (q (w 0x1a6635f8698800b 0x193a044c6bf0111 0x1a4432b464f8d22 0x19ae348866a8caf) (w 0x19da339c6910ce5 0x1a4434246778d22 0x1a3e348868e8d0b 0xfca1f8c3cd07e1))))))) (q (q (q (q (q (q (w 0x11441f843f3879a 0xfce22883f287e3 0xfd2348c6fd0019 0x11641fb43f588b2) (w 0x1ade379800c87ef 0x3235fc6fd0855 0x1b8400646c38dee 0x1b2e38a800c8d8b)) (q (w 0x32368c7090019 0x1c3400646d38dba 0x1b76380800c8dab 0x3237ec6e90019) (w 0x1c4400649a38db2 0x1c16382800c934b 0x249a148c0930521 0xafc17a49278942))) (q (q (w 0x26a615f82f6934f 0x1a9a4d5c1130265 0x17dc26284cd0bca 0xe2419449ad8bfa) (w 0xb0c162863e935f 0x129425087249363 0x126c25387289367 0x26d442e8724936b)) (q (w 0x1e3c253871c90bb 0x26de24b87ea936b 0x208c3ff849f0e55 0x268c24f86dc9373) (w 0x26f64db87ee9377 0x21e24dfc5c30b0d 0x210a4e0c2a70b1a 0x270e3e887ed0e06)))) (q (q (q (w 0xbd24e2c18f0225 0x9324e3c2c7044e 0x23415e49c98412 0x273615885d89397) (w 0x273e11181f90491 0x2746113829d0495 0xab42ec49d39276 0x275e111893a93ab)) (q (w 0x271a4ecc1030f7d 0x89c4eb49c786be 0x154251890a93af 0x236c4eb82f48947) (w 0xe62485c363058e 0x21c40b449db8552 0x27762c485d890e3 0x9ca4efc46510f1))) (q (q (w 0x7b24f0c2ab00da 0x24ea0f6c2530a6a 0x94e090811b00a2 0x2ba4f1c0550499) (w 0x6dc09049e5836e 0x13cc43c49e780a2 0x88412449e989d6 0x190434f83f293d7)) (q (w 0x27be2db861693db 0xe624f8c5b30d49 0x16bc2ea49f386a6 0x27de1a0816c93eb) (w 0x23224fcc5ef13dd 0x1e4c21549fb8bde 0x6e40d5874893fb 0xc140ca811093ff))))) (q (q (q (q (w 0x16042e34a018602 0x33c07b811c9407 0x7dc11082e7060a 0x14f2502c24d0496) (w 0x1dec2154a078412 0x17bc1a988c89413 0x16a42d38a089417 0xd6c1ae8640941b)) (q (w 0x284610282d8941f 0x472509c20513c5 0x1fd250ac039006e 0x1ef42154a178ad2) (w 0x286e12782709433 0x158a50ec5a70c15 0x87250fc2470442 0x15ac2a34a218056))) (q (q (w 0xd9c30c43df87be 0x16cc2c585d49447 0x162c297853c944b 0x28a62db8614944f) (w 0xd2c30b4a2b89ce 0x28be1a989f8945b 0x10aa4c4c2211311 0x16ec30b4a318ec2)) (q (w 0xd962f783651467 0x17642ea846513e1 0x17bc2798a2293e3 0xae423680ae9447) (w 0xf3c2f04a3580a2 0x11542298614946f 0x70633c81c09473 0x28ee0ba81770c31)))) (q (q (q (w 0x28d2086c8e70219 0x18a43b948e7836e 0xd3c1cc4a358f0e 0xd441cd4a3d8546) (w 0xa6c1234a3f8346 0x290e156824a9483 0x291622784530a29 0x175a523c6cd0b81)) (q (w 0x1f22524c44f08aa 0x18b4407488d911a 0xc2c1724a4b8c52 0x293e36785c0949b) (w 0x294619f83430e79 0x294e01c8037023d 0x1e3252ac5350ab1 0x92252bca37058e))) (q (q (w 0x4641264a5980aa 0x29761a989da94b7 0x18fc32d85b50d4d 0x4c12545b58c76) (w 0x6cc1cd4a5f848e 0x27c4236865a94c3 0x6c428b49f18bb2 0x253e1a5894e94c7)) (q (w 0x694532c17f0235 0x29a618582e294cf 0x196a0fec1fd0a79 0x932535c36b06d2) (w 0x6a40904a6d80a2 0xaac1264a6f80a2 0x29ce3fc842a94e3 0x29d6185837f0601)))))) (q (q (q (q (q (w 0xbda53bc6c70b81 0x10e42ec4a7986c2 0x9c4103807294f7 0x8cc1254a7d84da) (w 0x9340f4824a94ff 0x2a0e0d1839a9503 0xbda542c1b50c81 0x91a543c2f513ae)) (q (w 0x2452544c1f90446 0x2a2431f89158096 0x2a360d5891e9517 0x174a0fec53103f9) (w 0x1b9a547c44f08aa 0x2ac2ec4a919206 0x166c2fa4a938572 0x2a5e0bc8320952b))) (q (q (w 0x100a354c6a9099d 0x3fc08f4a9980aa 0x6d41d04a9b834a 0x1f4443c4a9d856a) (w 0xb1c4844a9f8e06 0x2a8e0fd863a9543 0x2a96151835b0731 0x1a945358a3310f1)) (q (w 0x1b6c39f88789467 0xb1c07f8a78954f 0x2aa6297853a94f3 0xc82555c5c10bad) (w 0x9f4123417182e2 0x5c41cd4aad8506 0x604289417186a2 0x14bc5034aaf82e6)))) (q (q (q (w 0x2a7e3f68a9e8a5f 0xd7e1b0835f0c81 0x2ac616383631211 0x1754236846510f5) (w 0xadc433487b8bb2 0x1d3407686d490cf 0x51433b84229567 0x51618f83210af2)) (q (w 0x8e22bcc3210192 0x16845034297852e 0x2ad627786148cef 0xbea55bc33d0e75) (w 0x199c3254ab98206 0xb2c31d4abb87b2 0xab447f4abd8592 0x210a560c209157f))) (q (q (w 0x1902561c10101fa 0xc1227bc6a709ee 0x16442974ac5861a 0xc0c11b88ee8a5f) (w 0x1646187837b0602 0xb52477c5dd0c2d 0x35c0904ac781b2 0x198c1f84ac98096)) (q (w 0x198e2ab85550452 0x2b2e1f8869f0d4d 0xbda48ec2211239 0x982566c2bf06b2) (w 0xfc2567c28f03e6 0x2b4e31d8ad18d3a 0xd5c56ac1a70735 0xca4199814895af))))) (q (q (q (q (w 0x13543034ad9865e 0x6b408d4adb8c5a 0x2b7e10b889495bb 0x123a570c2b711d9) (w 0x40c24e8ae387de 0x2b9e15689e295cb 0x1442574c1b90741 0x7dc1734aeb89de)) (q (w 0x2bbe0c6850295db 0x175a578c5990ba9 0x6642814af388ce 0x246a0ccc61d0c3e) (w 0x12642464af581b2 0x11b44ef4af78206 0x2be62f6861493bf 0x27a257dc5ed10f1))) (q (q (w 0x16dc4f7861b0bd6 0x2bfe0dd83a095fb 0x1ca57dc5eb15f5 0x932328c6590ca2) (w 0x10f42884b01840a 0x17b443c89f113be 0x69c0dd85bb0b66 0x2c0e1cf861b1192)) (q (w 0x27be4f785db0aa9 0xba2582c4670a29 0x8d41844b0783ee 0x13bc27888f89613) (w 0x2c362ed85f49617 0x422587c3ef0809 0x16e42eb4b11818a 0x2c56110855a9627)))) (q (q (q (w 0x234a58bc1ad109d 0x266416a4b1988ce 0x16cc43c499985b2 0x17942fb4b1b8b76) (w 0xa9c4e08879163b 0x2c762c68b1c9383 0x2c7e1ad835d10f1 0x91a590c0cf05b1)) (q (w 0x8342a04b23841a 0x2c9e33a82d2964b 0x18ec4d880d305a9 0xc22594c65b0c82) (w 0x36c4d84b2b8222 0xb4a596c2d905a6 0x13a443c4b2f8586 0xad457f4b3189e2))) (q (q (w 0x25ce55e89729667 0xd5459ac1bb10f1 0x2cde1cc83a115ae 0x91a59cc5950a81) (w 0x2cf61158b3b856e 0x17e259fc50b12b9 0x8fc1694b418a16 0x1304353423f85ea)) (q (w 0x2d0e2fc85f7087a 0x2d16263859b0bf9 0x13045a3c5e70bf1 0x2d2e26085fc9693) (w 0xe625a6c0e50909 0x17da11fc2bf047e 0x2af417c4b4f8bba 0x2d4e55e865a96a3)))))))) (q (q (q (q (q (q (q (w 0x2d5611382231085 0x1a925abc1b7023d 0x13f25acc4c1098e 0xfbc24846bb8d76) (w 0x5de0bb848c96b7 0x1eba5aec1a5023d 0x66c1e34b5f8b42 0x2d8e2ee893896c3)) (q (w 0x122a5b2c0eb0279 0x28c28a4b6787de 0x541ed4b69814e 0x29405385d896d7) (w 0x7540e2809c96db 0xb5406a863a96df 0xb4c2ef853e96e3 0x2dd606a82d496e7))) (q (q (w 0x80c10a89b116e1 0x2dc624d87aa8407 0x21225bbc5df1095 0x26c45ba48498bbe) (w 0x2dee340864096f3 0x12fc26a88d50f65 0x1c7c5bec4ab090a 0x14fc06780d907a2)) (q (w 0x24ac3d682d305b2 0x19025bfc21116ee 0x145c28980ad0306 0x289c3534b8184f6) (w 0x6cc1cd8b810986 0x1e8c3d38b7d0f5a 0xf4c31f871f0dd6 0x33c06c80dd07a2)))) (q (q (q (w 0xb6429f82c3058a 0x2ddc37587a305a6 0x2dfe5bf82110f4a 0x2dfa5bec3d116f9) (w 0xf625b8c7a516e2 0x1a4c29f853d0872 0xb0c16280dd0c6e 0x1e8c5bfc2d305b2)) (q (w 0x2dc41fc8b770dd6 0x4f40c4813896e3 0x2e0615d83a096ef 0x8445b84b83835e) (w 0x132c46a82d296e3 0x2e1e34983d8970b 0x21245bf4b898c6e 0x8341fc86eb0f46))) (q (q (w 0x20ec2c4853c96ff 0xfea5c5c849041a 0x1a9c26187ab09d2 0x3741e9863f0a5e) (w 0xb6429f82c3058a 0x1e9c5c587ad05a6 0x1e9410686eb0f46 0x14421e9c84916fe)) (q (w 0x1a9c1fdc4c309d6 0x289c06e85971362 0x119c16982d90a7a 0x18a43d687b50942) (w 0x1e9c42483d30c5a 0x2dc43d086eb0f46 0xf4e5bf87a5041a 0xb6429f80cf16f9))))) (q (q (q (q (w 0x2e1442487ad05a6 0x1d5c10683d30f66 0x1d5c10682d887a7 0xf4e1e9871f01b2) (w 0xb4a5b8c21105b1 0x8442d08b4f969e 0x2d1e2628b4696fb 0x2dfe26580d912c1)) (q (w 0x212a461c4cb1185 0x43c183484b857e 0x2e162db8556860f 0x144a5c5c4670a21) (w 0x2c9a5c6c4c309d6 0x2b943bb4b8f8422 0x2e463b7877d0e36 0xb8a5c9c2050ea9))) (q (q (w 0x112c4944b95842e 0x23d60c388f49253 0x18525cbc3590c31 0xfbc27785550bb6) (w 0x2e6e018800c9733 0x1aaa3a2c7450855 0x8d41824b9d8bc6 0x3942568484973f)) (q (w 0x158c20585689743 0x2e8e0c781108817 0xc7c0f582771085 0x187213bc1bb072e) (w 0x18621cbc45d08b6 0x29ac32d8ba589e6 0x27e61b189f8974f 0x29325d4c2b10f89)))) (q (q (q (w 0xce41954bab867a 0x2ebe19b82e4975b 0x185a5d8c9630c49 0x23825d9c35b0b7e) (w 0x2e8c1814bb58b3a 0x2ee62c48548976f 0xc125ddc0f30019 0x268a5dec0410086)) (q (w 0xfbc3944bbf81e6 0x166410888e89783 0x16c412a857e9787 0x1d2c07686d08aff) (w 0x2f1e2f18614978b 0x14525e4c4ef0915 0x16dc5cc4bcb88d2 0x2f362cc88e89733))) (q (q (w 0x87a5e7cb990ef9 0x182a5dbc335176e 0xdcc1804bd18676 0xfd602283f497a7) (w 0x18125dbc373176d 0x2e643b14bd58b4e 0x166415085d497af 0x13bc2758aca97b3)) (q (w 0x2f6e19a898a9597 0xcb45eec1f104c1 0x63c56c4bdf86ea 0x110423b418f865e) (w 0x2f3e5e7877697c3 0x14fa5f1c7fd0855 0x4ea10ac3d7042a 0x16242fe43d78226)))))) (q (q (q (q (q (w 0x2a861a68aa097cb 0xb5416980dd1545 0x2f9e23384009547 0x2fa6081849915b9) (w 0x1925f5c0110cc9 0x2ddc0894bed816e 0x1440258b5296ef 0x2fbe0f9823a96a7)) (q (w 0x10aa1fbc04507ed 0x292c4464bf18f52 0xa460468290911b 0x2b1a0f6c2cd03d9) (w 0xa9458942cd8582 0xa565de82949497 0x2e22553c743154d 0x114c5654b138796))) (q (q (w 0x27a622989e89597 0x13da533c4a514cd 0xe456144f788a6 0x2d5601d8b549587) (w 0x277a598c4531661 0x115458d49df889e 0x2c2e2298b0a9637 0x16d25a9c03716a5)) (q (w 0x292443d45b588aa 0x264e547899290f7 0x2702519ca391465 0x28e44cb49c18576) (w 0x29262778b02932f 0x2d5a547c3cd1595 0x160c1974acb80a2 0x2d5e46e89089607)))) (q (q (q (w 0xc0a33cc679037d 0x14b45034b89861e 0x82c0fd863e97e7 0x2ebe0718bae97eb) (w 0x17f25fbc055023d 0xd643cc4bf9898e 0x12fc4c64bfb902a 0x75403a816c97fb)) (q (w 0x30062c1832897ff 0xba212dc25b0651 0xdd412d4c038432 0xdd6028811e84b7) (w 0x301630c82850c29 0x1212603c21705d1 0xde41944c098882 0x303633f82329817))) (q (q (w 0x303e10c82170df9 0x17342884c1185d2 0x304e2f684eb0c2a 0x145c28881b713d1) (w 0x27a260ac5cd0b76 0x26c260bc2b9054a 0x306e5078c1981ba 0xe6c16c82d3056a)) (q (w 0x137c4fe4c1d8742 0x30861b182f4983f 0x181a44ec0531139 0x2fda611c6050892) (w 0xafc49c4c258206 0x30a62f188c8984f 0x1d4a615c2b70ec9 0xadc2ec4c2d856e))))) (q (q (q (q (w 0x30c62ca898c985f 0xc02619c2270b81 0x48e11a8b090246 0x2f4a61ac1170495) (w 0x18a41cb4c378442 0x30ee067883e9873 0xde461ec6290c45 0x76426e8526987f)) (q (w 0xb1c6104c418c5a 0x310e08187ea9843 0xbe2622c49f0fd5 0x1892623c2cb01f6) (w 0x1892624c45b08ba 0xd2c6144c4b8696 0xafc1ac82f4989b 0x31461578878989f))) (q (q (w 0x1ff2629c0c505f1 0x17a42f18bf11342 0x10a422d842508ba 0x14a60ef852898ab) (w 0x14a262bc4d50a41 0x309439345298956 0x12ac249819b0fd6 0x115c22d85210a4e)) (q (w 0x31661108568984b 0x2932612c4d51849 0xf0a62dc33f01d6 0x3c45d54c5d86e6) (w 0x317e19a86049757 0x318637c844d11ed 0x2af4124801d0239 0xda41b58ba716a6)))) (q (q (q (w 0x113417c82fb1596 0x2eba631c7cd0df2 0x8ac17d4c65861a 0xbd462c87f498cf) (w 0x191a635c90918d3 0x3c442a4c6d8376 0x116c22e8c4a98df 0x2ba2639c7fd18e3)) (q (w 0x15dc2f04c758552 0x31de027824c8aef 0x31e602789b10c81 0xb9257fc2af15fd) (w 0xc344974c7b8672 0x31fe49c87ea98fb 0x92a304c33b0c11 0xc341724c818452))) (q (q (w 0x321618682e69907 0x3032643c8770e89 0x8e2606c63b0b76 0x38c49f4c8983e6) (w 0x32360f78a009917 0x162647c0e705c1 0x12fc4b24c918c9a 0x11744bd8c689927)) (q (w 0x31a663882bf08b2 0xd643f589bd1491 0x11342838c690ffa 0x31a615b87cd0df2) (w 0x2b843fe8627072d 0xe5e3fc8c690fde 0xba417180eb062d 0x2fc419c82eb072a))))))) (q (q (q (q (q (q (w 0x1fe42148425058e 0x285a1cbc3970ef6 0x7dc12382210456 0xadc22c845d072e) (w 0x116422e8c6a872f 0x1ff21cbcc71072e 0x321a1cbc39715c2 0x18cc3f782b71256)) (q (w 0x10941a58c49072a 0x24ac3a24a178852 0xadc21484250676 0x1ff41a98bf1142e) (w 0x10a4212834b1892 0x38c6414a178fde 0xadc50b839898d3 0x31ae5bd8232942f))) (q (q (w 0xb6442681af1835 0x1dec3a282050742 0x1be422683390676 0xd4c5f882b70f9a) (w 0xb6260dc429084a 0x5340a44c199832 0x197c33e81bf18e3 0xd6c37c844d0132)) (q (w 0x137446841bf86ba 0x6bc05587450bb2 0x141c15b83a1037e 0x2fc460d832b142e) (w 0xd2c62487fd06a6 0x1dea0dfc429084a 0x7cc2b4467d98fa 0x98222cc45908ba)))) (q (q (q (w 0x17542db87f51612 0x13543058ba30b12 0x31243fe809b0852 0x6fc08a83290656) (w 0x1ff41a98bf11836 0xd2c21484251892 0x1e4c4ed82b7142e 0x29a20dfc7f9072e)) (q (w 0xca404d842917ba 0x14f21cbc373066a 0x9ba50bc20d1092 0x1954039860b0b12) (w 0x34c28a863f08ca 0x318453384f3034a 0x1f3437c891500a2 0xa0412681bf0ff2))) (q (q (w 0x195610282ad048e 0xc3c1dfc1d1077d 0x17542cf8afc94cf 0x11643fa85b70452) (w 0x299c39380510caa 0x310427187ef137a 0x91c1268149029a 0x984156820503ce)) (q (w 0x93c1cb877b057a 0xcd43fe832b0652 0x117418d8c3f06e6 0x244214845708b6) (w 0x1be4226809b0132 0x6fc3de87f90f9a 0x7743d4409185d6 0x1ef222cc091072f))))) (q (q (q (q (w 0xc0a32ac1bf1756 0x209c07b8b1b145a 0x288c0d68b8d0236 0x1fd62f787cd0df2) (w 0x29bc3fa8adb0fdd 0x293406786550e8a 0x311422c877b0616 0x2443d48429084a)) (q (w 0x6fc3de8c390ffa 0x18b429444598ff2 0x14a60df87bd0ff2 0x13bc23681b10a29) (w 0x1fac1b28a230cb6 0x37416981fb0c76 0x320c3bd82c101aa 0x1f3437c844d019e))) (q (q (w 0x1954422867c8cab 0x1ea429487ef137a 0x1ef461c87fd0122 0x116439387f9037e) (w 0x19560ee877a8a53 0x1c9c294874518d2 0x1ea4214842508b2 0xcfc32a44598122)) (q (w 0x1fe404887a908b2 0x1ff2048c1bf0f7a 0xe5c3bd44599872 0x1ef43fc833f066a) (w 0x25b43c94397837e 0x24ba32ac0910a53 0x18b462b467d8622 0x116c24989b70fde)))) (q (q (q (w 0x30943ed46f988ae 0x116c26a85210952 0x18b4048879308ae 0x14863fc81bf0f7a) (w 0xd2c1b18c3d0ff9 0x11623edc45b08ba 0x1fbc3ed87eb13f6 0x1ef404887930a42)) (q (w 0x318a22cc7f9037e 0x1fbc2ee82ed05de 0x1be404887930a42 0x11645f88c3f0ffa) (w 0x117422d8429084a 0xbb60df87bd0ff2 0x1fbc179886b0fd5 0x30fc3fe86f90a42))) (q (q (w 0x6fc3de845d08b6 0x11645f887f90f26 0x1be60488429084a 0xbb437c8c4305f1) (w 0x522176c0910f26 0xbb43938311175e 0x1ef404c834b0656 0x11645f88397037e)) (q (w 0x19543bd8429084a 0x5245ef832a85db 0x10a41888baf11f6 0x23243f546f98132) (w 0x1be43938c7f0bba 0x2fc461f87fd05da 0x1dec29087ef08b2 0x2443c983970caa)))))) (q (q (q (q (q (w 0x11743fc81bf0f7a 0x246214845b084a 0xba40fb85cf0499 0x149c25f815d131a) (w 0x30a427d87ef16a6 0x116c1d683ab0fd6 0x1f34226809908ae 0x16ec4ae879318fe)) (q (w 0xd2c04885e30c2e 0x85c33b87f082bb 0x23ec172802f0d22 0x1ff463f85df02ba) (w 0xdcc1bc87930122 0x1ef20aec7270696 0xd2c0ae81bf93b6 0x26c2148bdc82bb))) (q (q (w 0x52419488570137 0x17da0aec15d0132 0x24f43c942ed8b3a 0x81447087fd1342) (w 0xe5e048845b08ba 0x1e4c15f8c4b18fd 0x113622d845d1342 0x1dec22688e10ff9)) (q (w 0x576048872702ba 0x242226cb5505f1 0x2640a5815d0b3a 0x178c31287fc82bb) (w 0xbb4048845b08ba 0x52c0ae8091064e 0xc6c0a5415d8132 0x26c19443278132)))) (q (q (q (w 0x10941938bf105d2 0x26e0ae80e30852 0xc9c5f886f9037d 0x5760ae8429084a) (w 0x26e0ae834b0135 0x1dec048859d072d 0xc9c5f8809b02bb 0x2640a48429084a)) (q (w 0x2fc419b815c8137 0x26c2148425064e 0x17f204cc0990292 0x5762cd809b899a) (w 0x6fe0488c5505d9 0x241c3d443278a52 0xc9c3bd80910662 0x1ea44838090864f))) (q (q (w 0x226c5da87fc872f 0x24419383970132 0x276c4768c728123 0x1e4c04887bd056e) (w 0x7a44214091837e 0x24604887608133 0x5c42fc84b71381 0x19120dfc3210732)) (q (w 0x1a82193c0d301b6 0xcd419543978c8a 0x10a62368a62884b 0x2f9a22bc0a70bad) (w 0x6cc493445987de 0x11762cc8b8e88b7 0x22da290c1b9123d 0xd341cc45298562))))) (q (q (q (q (w 0x1a461a18c688cab 0x2b8a37cc103091d 0xd4c1cd47278206 0x138c26f87448ec3) (w 0x1d3c2708a728ef7 0x10c428a47938ef6 0x138c39c47a98a26 0xf4420c47bd8f3a)) (q (w 0x1f360eb816c8833 0xfaa031c0b700c5 0x24421540298052 0x1f6e26086a48857) (w 0x2723f5c0911069 0x2441bb409d8122 0x72e04881ca86ef 0x25aa14ac0910529))) (q (q (w 0x2441bd47ef8122 0x1646048859086f7 0x23d23f8c09116dd 0xf9c21540918122) (w 0x145c25984fe8feb 0x1ff641684fe8ff3 0x140a41ac4df0855 0xb52421c61d071a)) (q (w 0x137c50c48b7819e 0x25ae2d48a1891eb 0xbfa4dbcba30655 0x5fc08f49bd8696) (w 0x203c26e8750945b 0x2b6e0fb854c94c7 0x28025b7c3e30909 0xa046354bdd846a)))) (q (q (q (w 0x18a445a4bdf8076 0x306e2d4860297e3 0x169c2154c2589be 0x306e26c8c1a9873) (w 0x2f8a604cc090a55 0x2e8c1844c3d89be 0x169c2d4842a987f 0x1002621c8931883)) (q (w 0x169c2a64c45886e 0x312e2e185689893 0x9161cc894f0489 0x18924a7c2b715e5) (w 0x73c09e4c558a06 0x3186030809c98af 0x315a13bc1a704ed 0x17409e4c5780c2))) (q (q (w 0x318e11a856680bb 0x4f25a6c4e31699 0x31c3324c698956 0x31f60e7809c98e7) (w 0xd5463fc2a70731 0x76c0e4809c990f 0x167c0388272992b 0x31ae01d8c6a80e3)) (q (w 0x5b264bcaff10f1 0x31c13b4c9980ee 0x9de54b8578818f 0x73e09881cf0529) (w 0xe1611b83850611 0x15e61c283870139 0x21da54bc04f1361 0x26c41694c9b8c66))))))))) (q (q (q (q (q (q (q (q (w 0xe841ae81bb0c82 0x8141548aa50732 0x1c1411a8ac4993b 0x19264fc0e7024a) (w 0x2340c58133004e 0x328e11082469943 0x1e8c37587a71939 0x32960ee87b4993b)) (q (w 0x9140d381bb18f1 0xaa41028921109a 0x31e63fb870f0fae 0x329e3ab8a0b0ec5) (w 0x8143d28c771939 0x327665281dd0552 0x327664e8ca70ed9 0x1e1c3a98a5d0ee1))) (q (q (w 0x32a664d833b193a 0x325a655cbb50ed5 0x325e26084c70aea 0x32b64028a0b0f65) (w 0x2cfe1a98b3f0ec1 0x201463c84ef12e1 0x32ac5da8aa50fca 0x2a5c3534c798926)) (q (w 0x213412684c1098e 0x259c58e82a9040a 0x1fec3b687e71036 0x2a5e63c87130fb2) (w 0x69c0dd8c0510f1 0x1304263850b0b26 0x178c4b285f71242 0x1e1c3a9878518f3)))) (q (q (q (w 0x2a5c37187750ef2 0x18cc3034a979952 0x1cea655c4bf1953 0x1992657c7471416) (w 0x1d0439f86db18ee 0xb6416182c50366 0xaa4102884d0742 0x306660c82d298ef)) (q (w 0x45463b89310e69 0xe8415b875698ef 0x32c665781b30ec2 0x1cda63bca9718ed) (w 0x31dc3a98cb392ae 0x2e7439a4a97952e 0x2f243e74c778ed6 0x11444f64cb5879a))) (q (q (w 0x42406582d493db 0xd7456a40cb9622 0x2a5e2568a968213 0x202256ac33b1935) (w 0x7dc10683d10a9a 0x14c055824d080e 0x28ec2c48679056a 0x2b5440685e311c2)) (q (w 0x2a943ef87030fda 0xe8265bc14d101e 0x1d9408a8cb71856 0xe640548678996f) (w 0x17bc1a9876102e2 0x53465b87ad0582 0x2a9438187ed022a 0x2dd265bc80f0eca))))) (q (q (q (q (w 0x2fd460c4b75858a 0x67c0d786409973 0x32f615a8a0e9977 0x32fe65d83a10736) (w 0x32dc3a48b751972 0x1c0c3b284ad154a 0x1dfc40787ed0fa2 0x92a54bc493152e)) (q (w 0x3166054805318b2 0x2fd2094c129039d 0xb54169848d018a 0x30140de85dd0cf6) (w 0x16bc57941bd8102 0x261a0e7c0a918b2 0x5cc24641bd837a 0x1edc3dd81cf037a))) (q (q (w 0x1f1a0dec4ef0dde 0x73e3e485e315aa 0x30142f185ed09a1 0x19b433886950cbe) (w 0x73c464467b8196 0x19ec511817f0f42 0x1ea428a8469091a 0x1ee427781bd0a26)) (q (w 0x53425683f50f7e 0x1bbc3dd82eb022a 0x1f243ac87730926 0x2c420deca970f82) (w 0xb54551848d0cda 0x2f2a0e7cb750bba 0x301432044698362 0x19b65ba8cb9039e)))) (q (q (q (w 0x2324551c17f0919 0x2e343d486a70bd6 0x13bc234866d0342 0x32e425687bf0f72) (w 0x1f040de873d16ea 0x1edc37787c90eb2 0x45454b87730f76 0x31ca0dec49305d6)) (q (w 0xd2c40e466d803a 0x2f2e10888409623 0x1a445d78bb51959 0x269262cc1bd061a) (w 0x32de10b8c738432 0xd2c62c89db0ed9 0x33060de830d0602 0x2ebc661ca5d0f59))) (q (q (w 0x331e4078765198b 0x33060de830d1982 0x22ac4008a0b0f5d 0x7dc59d4cc9995a) (w 0xc3462c876d05ce 0x330411081bd01c6 0x31660de830d198e 0x31361868c4d0601)) (q (w 0x224410c88ab0f85 0x1efc626823505ce 0x31643e487c10f8e 0x6f418680e30d22) (w 0x320c073800c989b 0x31661868bbd0672 0x3164660ca61195d 0xc341818b9f0696)))))) (q (q (q (q (q (w 0x320c19c8cb0998f 0x276a663ccc7024a 0xc341818ccb8696 0x30a43b14ccd837a) (w 0xc0c1a58ccd0ed6 0x6f46268cc7061a 0x333e4ab874e999b 0x131c2608b1d154d)) (q (w 0x27c66789650996 0xd2c1808237013a 0x2ef44ed8109154a 0x33340878c77061a) (w 0x331e62681bd198e 0x1db4666c9570ea1 0x330a663cc4d198e 0x191a661cc830672))) (q (q (w 0x2484211819f035e 0x10f4667cb47163a 0x17dc2fc8aa519a3 0x1fb4661880d0bc6) (w 0x6f464f87030fa2 0x331c3b28749101e 0x27ec3d04c9f989a 0xc0c5cf834b18b2)) (q (w 0x31662778971061a 0x1f240de84930f7e 0x23da0decc9f0f82 0x213c60281a10362) (w 0x254c3df84ef1852 0xbac0de87c70bc6 0x1cf437787bb0926 0x327c3e087c9189a)))) (q (q (q (w 0x85c10c8890837b 0xca4147823a989b 0x7cc194423b8612 0xadc52441f38612) (w 0x318601f8c609493 0x1d1a64fc33b1951 0xf42484cc792ae 0x32e465e4cd38072)) (q (w 0x6cc5ba892b0736 0x1bfc3f487cf0e8e 0xfbc3a04cbd8efa 0x2f242288a4899ab) (w 0x7cc11d4bc9996a 0xd4c05483988477 0x1d8451e81710cf2 0x19e266bc5ef0582))) (q (q (w 0xd741268cd98146 0x276c1028921154a 0x2a9465f4cdb8552 0x1ee265fcb751972) (w 0x1efc27784ad16ce 0x248266fc7c519bb 0x93259acb1d166a 0xad433c4ce196d2)) (q (w 0x261a671c3990736 0x144c2888a3b0156 0x337c3e04ce5980a 0x6f42498a970f92) (w 0x2fbe1478bee952f 0x320a66fc3290602 0x1a4465780eb0672 0x142c1cd4ce792ae))))) (q (q (q (q (w 0x131c2608b3499d3 0x178c5d989650212 0x1bfc3f487cf1006 0x6f454b8ce7100a) (w 0x130444e887899d7 0xfbc58e85a519db 0x1e942f189650bee 0xcdc3d987a70f62)) (q (w 0x131c6764cef9416 0x2f1c4b283ef0b7a 0x1d3c3a687430e82 0x320c677895709de) (w 0x2a9408484ad01d6 0x13bc2498cb519a6 0x2a5c0de8ce719d6 0xce419b8c7699cf))) (q (q (w 0x1d8c6418a0b0eae 0x339c54b80eb18ef 0xbfc0f782e299cf 0xe643d6834b0672) (w 0x49438282a914ba 0x4961868cc301ce 0x1d244b284cd199d 0x178c5d98cc519d7)) (q (w 0x2a5c1868125101a 0x1f443f681bd1016 0x49667387650e06 0x864673c2170e09) (w 0x1f042498cdc99db 0x4960de81250f8a 0x248266ec6911999 0x1ed42f4848b1682)))) (q (q (q (w 0xfbc4078493175e 0x2d0640384ad0fce 0x213c1cd82a31615 0x1d440d989531256) (w 0x227466e881b1682 0x12b440387e707de 0x2a5c186849305d6 0x1db43e4880f0e26)) (q (w 0x4960de81251032 0x6f62ed860f0aad 0x100a0e1c1c318f9 0x282c3be460f87de) (w 0x32c2464a978ee2 0x1d8406383988197 0xb041a985ef0642 0xb0416a82d3003a))) (q (q (w 0x2bec46c8878818f 0x325a46cc35b015a 0x2f1c4708109180a 0x18fa585c5e312ca) (w 0x7ac3364b41841e 0x21041908845063e 0x7ae2f783530582 0xe64054829f0cf1)) (q (w 0x7a42ac466d8736 0x325e062848e98fb 0x19024acc3ef12b1 0x66c4c14cdd856a) (w 0x81449082451307 0x260c12642458552 0x49415482051242 0x2f261a58bc89307))))))) (q (q (q (q (q (q (w 0x283c1058b791971 0x1fdc3eb870f183a 0xe6c1d082b5173a 0xdc5f54b798366) (w 0x93416c82c3058a 0x2fae1548205109a 0x30760a68115196a 0x307424b87cf17d5)) (q (w 0x1a9a60ec115029a 0x21ac65e4cef8f52 0x125c6634cf181ee 0x125c2464cf199e2) (w 0x30746784cf389de 0x284260ec30d1306 0x307660e8cf1819e 0xe8467ac0ad0a29))) (q (q (w 0x4242de88790376 0x131c2608bb3178e 0x178c277849712ca 0x33e63b5876319ef) (w 0x1b7c3ad875f15aa 0x209446c4cfb983a 0x4241cd85150f52 0x6cc27784970742)) (q (w 0x33f639a876311b3 0x1b7c3ad875f19f6 0x2b546594c1d983a 0x32ce1868c1d0ea6) (w 0x32cc3c28cf70ef9 0x30743bc87750dc6 0x33cc3be4c1d861a 0x1e8c46c87aa9967)))) (q (q (q (w 0x6cc3b087a70dd6 0x1e8c5f54761995e 0x1d8408a814d03ba 0x1e9e60e8761994e) (w 0x1bac3d18cf70f55 0x178c4b28a39167e 0x1b7c67c4a39995a 0x2a5a59fc75f0eb6)) (q (w 0x1e9e60e830d0f4e 0x2aba60ec4391625 0x73c24686a70992 0x125c27785eb0bda) (w 0x6845c68cee839f 0x232455a836d0b7a 0x32e434581cf180a 0x1cf424b84ef16ea))) (q (q (w 0x1efc677cad5155f 0x1edc3dd82eb022a 0x1d6418687730dde 0x28a267cc31b0f4e) (w 0x33fe3df8cfb89de 0x33e4680c7c70bc6 0x17bc67f4cf98f4e 0x1e9c67c8cff8f42)) (q (w 0x33e642287a08f4f 0x1dc2681c33905c5 0x2f241814d059416 0x13bc669848d01ee) (w 0x1e9c56a8c7b197a 0x125c56a8cc69793 0x236439a4bc99792 0x1b7c56a8cfc91b3))))) (q (q (q (q (w 0x2f265e4875f0eb6 0x454663cbeb0ef9 0x260a67eccb5029a 0x260e67e84ef12e2) (w 0x341e3c2877919ed 0x33f42778cd31306 0x1f3c6634983996a 0x4540a68983092e)) (q (w 0x1d3c3a18cf69307 0x334c6838b79198f 0x32f665a8cbd09de 0x125c3be8b790e8d) (w 0x1d1a4c1c983197a 0x331a5bcc805173a 0x2de42778cd312ae 0x125c5bc4cbd996a))) (q (q (w 0x2cfc4c18baf197a 0x19da4c1c7a71792 0x16742fe46778a5a 0x1d8c508877c967f) (w 0x255c678873696f3 0x2f264c180eb01ca 0x1d7c3ad86df11b1 0x3940678b791792)) (q (w 0x2a5a46cc98301d6 0x1a4465847618ec2 0x236451c88d90ec2 0xbac08a8cee8ec3) (w 0xc6c37787b70f76 0x1d843ac87bf0ee6 0x1cf246cc7611a02 0x31ec5d787c7173a)))) (q (q (q (w 0x1e9e3b087a711b2 0x33fa46cc2ab19c1 0x2aba3d3c7610f4e 0xbac08a877301ca) (w 0xc6c37787b70f76 0x1efc075877319f2 0x1d843ac87a7019e 0x1e9e5ba8cb88ec3)) (q (w 0x1fb408a8cbf19b5 0x25924c1c7030fa2 0x31943a485f719a2 0x31ec40685e31766) (w 0x1fb44c1877f061a 0x28e63b287030fa2 0x338a557ccbf19ad 0x17bc5d9861909f6))) (q (q (w 0x4543f6870306a6 0x25942668a9e96f3 0x13ec2de880d056a 0x185c661839909ea) (w 0x1dfc5bc8bb30c32 0x1eb42f78353155e 0x1fb408a87ff1472 0x16f63b287030fa2)) (q (w 0x260c51cc0eb0efd 0x1d843e085bd0eca 0x130421e8b348b7b 0x1f3c63c88048ec3) (w 0x1d1c56a87e90dfe 0x9164b88244955f 0x25924b8c49709de 0x1e143bc88e10ec2)))))) (q (q (q (q (q (w 0x178c6148c0506ba 0x49456a89710f0a 0x125c65a84ef19a6 0x91439b4761955e) (w 0x2abc27784970ec2 0x1f3c65f4761824a 0x1d824b8c7e90dfe 0x6ec553476192ae)) (q (w 0x248458e84c1098e 0x2a945d7874f12ca 0x255c1868c7b0212 0x125c12247618ec2) (w 0x4940ee89790f56 0x32ba122c761152e 0x324bcc69112ae 0x33245de8a97842e))) (q (q (w 0x12fc24282e70062 0xc344bc8cad12ca 0x4963b08125048a 0x32a122c56b1885) (w 0x2b41ad865f0ce2 0x1454084839b0742 0x45456a87350366 0x13bc36f875f05d6)) (q (w 0x1d4c3b18497194e 0x2c2c3b540cb824a 0x1d7c3b184ef0196 0x32e09286df0eb6) (w 0x32a338c3e9152d 0x1d32065c12518ee 0x1f543f98783197e 0x25c43a341258e16)))) (q (q (q (w 0x1b4c66581228ec3 0x32fa4b8c0e901ca 0x32d44b881b3148a 0x1d84277849719a6) (w 0x48a3b0c0e5024a 0x225c091c1b30a52 0x3a409287610e6e 0x3ac06585bd01ca)) (q (w 0x48c36241258196 0x32c07280e90e6a 0x32e09285bd0ed2 0x1f1a091cb690495) (w 0x14a656a8125976a 0x23746028aa306d9 0x1e9c42681cf0d16 0x4543df849709de))) (q (q (w 0x1bbc3db87bb05d6 0x2e743e341cf8636 0x14a40e7873c86db 0x14a60ee87a0839f) (w 0x32c3ac8773039e 0x49424b8c58839f 0x32c3e281cf0f7e 0x260c3b240cb8b7a)) (q (w 0x496065877f0f82 0x73e0758cc30ec9 0x1fb46628aa519d5 0x73c40687030fa2) (w 0x1d943e08125061a 0x150c30540cb8196 0x49619d84e3169a 0x73e1f784950915))))) (q (q (q (q (w 0x4e22dec3d10a81 0x176c514468b807e 0x4545f547618aae 0x25c60a687c90fb2) (w 0x25e616182c50cc9 0x30724b8c0cb12e1 0x14f416182c5003e 0x212416982d90a7e)) (q (w 0x255c407453f841a 0x260c4b887509307 0x1e1c065876d0f92 0x2d6432d49718196) (w 0x69c51e8b1d0bf2 0x17a41548b330742 0x1a445d7881b0f6a 0xc343fd87d90e26))) (q (q (w 0x260e4a987b48d23 0x25c440786911999 0x32e06587c90eda 0xba2348c21116e5) (w 0xd4c3c44971989a 0x85c3624aaf86b2 0x18442ab4b0b8432 0x2a467a4b358bc2)) (q (w 0x319c417897c96b3 0x19e24bec22b16ae 0x7bc14b4b578156 0xfca14bc5670ac2) (w 0x178c5cb4397872e 0x2f264b7893c96f3 0x326a016c02d07d5 0x2fae18983eb8686)))) (q (q (q (w 0x310e2568c9d0ef9 0xcec6218c9d1a09 0x310e25684e31952 0x310c626c3431259) (w 0x19ea621c0cb17d6 0x2594263848d0212 0x1e742778b330cf7 0x1b9c3c887950ede)) (q (w 0x1df262cc493022a 0x2922632c359047e 0x178c65a87f78fee 0xafc48184ef172e) (w 0x31de632849306b2 0x13bc63b8b790f09 0x1e6262ccc5918ca 0x215c6078c659156))) (q (q (w 0x1e745058789066e 0xadc32a4c778f2a 0x31645708c7698f3 0x13bc5bc4c59829a) (w 0x2de63aa87630ed6 0x310e0658c4318b2 0x2fac626896d0ee5 0x32c62187590f16)) (q (w 0xb5400f83da97d7 0x18e42038693189b 0x119c58d85b300a6 0x1bbc3db87bb0a72) (w 0x316626084c70f72 0x316463bc9750f85 0x33941b58bc7057e 0x13bc0a686ef0bc6)))))))) (q (q (q (q (q (q (q (w 0x1f1c61481150f76 0x2364297887898b3 0x215c0fb89710f86 0x1e8462c8773066e) (w 0xd8c1b584c70982 0x178c6148c0519ca 0x1efc2778beb0f8e 0x1edc377878b0eb2)) (q (w 0x32c08a8c430f76 0x394256814d0926 0x1d9457087c091b3 0x32c46c8beb8f2e) (w 0xe401d82fa91b3 0x32761ac886e9887 0x2922636c1a718d9 0x1d0c39f874706b2))) (q (q (w 0x124c39c87350db6 0x1e7419c8ca8995b 0x144c427876f097e 0x13bc5058789197e) (w 0x1b9c3c687910f2a 0x6cc64e484f8366 0x124c46c8cad109e 0x9e457d484f8196)) (q (w 0x20a41cf84690f52 0x6cc5cb85dd05ea 0x32763ae84ef06b2 0x1d6c36f87550ec6) (w 0x32c656884f0ebe 0x213e25688d90926 0xbd414184c915f5 0x237430d8b8b020e)))) (q (q (q (w 0x13bc234848d1192 0x1bbc3db87a6995b 0x13bc25f8b8a995f 0x124c3df83391952) (w 0x1904657877306da 0xd8c1b583690f42 0x1ee42778469195a 0x1e2c3ac873d0f7e)) (q (w 0x213c3dd87b70dde 0x12b446c84930196 0xbd2427c0cb17d6 0xa0c17a48d99312) (w 0x85c10c86d49313 0x32b652f80589953 0xbd2657c08d00f5 0x8ac46f4cb191de))) (q (q (w 0x8fe1ac823e91bf 0x185a0c8c1910291 0x1d8265ccb1b15f6 0x33a45cb47618b6e) (w 0x32f62f1835912ca 0x1e2439c87bd193d 0x1e343c880c7197e 0x32c11f85f30dce)) (q (w 0x15ac64e8734818f 0x1b7c3ad875f024a 0x1da42b28bc9092e 0x8841f685530b5e) (w 0x329c627848b0c36 0x1d8c1ac84ef092e 0x32c42780c70eaa 0x2e74277867a818f))))) (q (q (q (q (w 0x1e743ca88211666 0x49608a86e70f22 0x4922b2c4971491 0x32c0638b79047e) (w 0x1e343738a48818f 0x4963ca88210f22 0x1ba439c8b9b1699 0x144a11fc32903e2)) (q (w 0xd2c11f81b31956 0x1e2419c82e9024a 0x1e5427788211416 0x1d543b780eb0196) (w 0x496063884f0196 0x1dd43bc85650ef9 0x21ba11fc3590dc6 0xfac660467b8366))) (q (q (w 0x1d0c39f85648ef3 0xce464d867b0e8e 0x31c11f8c430ef2 0x277a11fc12506b2) (w 0x20a430d85150506 0x17742f585ed05ea 0x125c2778359172e 0x1d4c1f587350366)) (q (w 0x8fc3ad86df0ec6 0x3042092c0c7024a 0x30a46328aaf066e 0x178c07586ab0e72) (w 0x8fe3ce87950ede 0x1fda2b2ccbd1009 0x17742f18cb51206 0xd642778497172e)))) (q (q (q (w 0x4945bc823f0aca 0xcb2063c0cb018e 0x28da092c3290322 0xb9a0c8c7d70bc6) (w 0x14a43b9423f9616 0x53464d8a510676 0x31641f08c76865b 0xc444c4529892e)) (q (w 0xcdc174832912e2 0x1e8424285290ee6 0x33941a58363097e 0x1efc27784971852) (w 0x39419687c70bc6 0x1eec4278115029a 0x31c3ac878b0dde 0x25b43c5432d8196))) (q (q (w 0x14a606380cb0eb2 0x186c3e283ed11b1 0x13bc4be848b11ba 0x61c09a4565892e) (w 0x7c40068149004e 0x2eb41748329138a 0xd2c1b187a10672 0x14a43b980eb0aca)) (q (w 0x1bc43c5884f0f7e 0xcb406580c70eb2 0x31c196873d06da 0xf442c48540818f) (w 0x14a62d3896a865b 0x159627784951715 0x31e06580c717d5 0x19ee4d881ff05a5)))))) (q (q (q (q (q (w 0x1d0e22a84530c35 0x1de62cc84671399 0x196c32082031831 0x1e461ac839a8407) (w 0xfda3fbc2b113e5 0x16dc4f748218a9e 0xe843d38cdc909f 0x2a413c80989133)) (q (w 0x2661cc839b134e 0x7fc31d8aff0cb5 0x41400e809891b3 0xb544d48829127a) (w 0x1f643898807128e 0x251e40782bf0ff6 0x251c1a68ad50f69 0x31c065879f0f92))) (q (q (w 0x25ae530880e928f 0x2dd406e88d91279 0x25ac1ab835505aa 0x1f6438989470ea2) (w 0x1f2415f880f0ff6 0x236606580c70f3e 0x23c24a3c05316a9 0xfac666496b90be)) (q (w 0x203c46c87870eda 0x1b2a1f5c0c70f92 0x86417048d9991e 0x2e54365897d81ce) (w 0x26a40628098938b 0x314459b4099803a 0xa7c4f7cad7163a 0x17942f385a5166e)))) (q (q (q (w 0x1f6438985f90bfa 0x32c3cf880f0ff6 0x31c3e483eb1036 0x2c741548b36853f) (w 0x1fec3ec87130eda 0x1e7c14f84c70982 0x1f241f5881b0196 0x1502065c0c7101e)) (q (w 0x186214fc437087a 0x2ca21f5c5ed09d6 0xf623fdc0a50026 0x2da408f49f38d2e) (w 0x2d3632786b29493 0x155a5bcc5a90c15 0x166c58d4b978502 0x272615489c89793))) (q (q (w 0x2e9a5f5cabd150d 0x1d0c5438beb0bba 0x30461138b5297d7 0x15225bcc4e516f1) (w 0x6d432d4c4f842e 0x31660fb8d0298a3 0x31963ab83370e69 0x155263bc2091799)) (q (w 0xe72647c3cd079e 0xac4578439d855e 0x327602a824a9937 0x327e01b803b0495) (w 0x329e1e583cf0a75 0x19e2655c5cf0731 0x177c5434cbd82e6 0x29fe5408a7e9983))))) (q (q (q (q (w 0x44a542c1a31509 0x160c0924cc3811a 0x68c6284cc58b56 0x331e01b8cd898a3) (w 0x178c30b8cab0bed 0xe760da839c9957 0xbda664c0f70269 0x6bc1d04ccd957a)) (q (w 0x340c073883299a3 0xc346418329131e 0x10cc23748338672 0x92a4c7c5d50bae) (w 0xdc01d86df056e 0x336616282d499af 0xb2147c28f1911 0xc44645402d888e))) (q (q (w 0x306e3138c1a888f 0x27b2644c33d1259 0x134c60449ed807a 0x15fe2f8857e9813) (w 0x2d5a645c1951941 0x4045ae4b57889e 0x30562d98c1496bb 0x15fa3a1c7431971)) (q (w 0x12645ae457f8b1e 0x328619c812496bb 0xbda65cc5891435 0x5e60be817911ba) (w 0x5f62dd82271961 0x295a477c8ef1271 0x1b3a52bc7a30bde 0xec2ac46858d0a)))) (q (q (q (w 0x24741234cb1807a 0x39c10c82e6923b 0x51621e814499b7 0x44266ec4b310f1) (w 0x2de42154ce38312 0x33a619d8ce5943a 0x251a02ec0e900b9 0x16dc2aa4947809e)) (q (w 0x3a6074848499d7 0x3a2677c2b519a1 0xa9c54240e987d2 0x33de259848a99eb) (w 0x1b4a67cc3371259 0xdc2024cfd81e6 0x40c4024cff807a 0x2fd406989989a03))) (q (q (w 0xac44764999965a 0x341e29985549a0b 0x1f92684c0f30e09 0x215a685c8051732) (w 0x75c14a4d0d83ee 0x16942c98422852b 0x24e2687c4c10b27 0x8344204d11858e)) (q (w 0x345650e842a9a27 0xc82674c4e319d1 0x17bc0a084f311ba 0x346649c88009a2f) (w 0x25aa68dc8d51271 0xe1c0884d1d808a 0x13bc57b4d1f8476 0x348e19c860a9a43))))))) (q (q (q (q (q (q (w 0x24ea24cc49910d1 0xbd417b822f045a 0x349600389a290d3 0xb6233dc67b0c7d) (w 0x16544804d27841e 0x34a62c28ace9203 0x9c4136801900e5 0x1f3c37f88788033)) (q (w 0x34ae0768c0280e7 0x32624d0c87f1341 0x10ac3f5809d09b6 0x1d9a26dc25904ba) (w 0x1fa403948a99152 0x1fa60ba8a6480e7 0x278a00cc27f0031 0x8940f64a6583ee))) (q (q (w 0x82412341ed83f2 0x2e060da8b809933 0x171e2c282930b8d 0x1814696c5810855) (w 0x245c3054d2f9846 0x34ce23685169a63 0x34d63d6834d0f2d 0xc0269bc4b70649)) (q (w 0x13b43204d398712 0x84c100863f107a 0x166429688e91056 0x33066608a069a77) (w 0x34f615f82c10f11 0x105a60dcc1b1871 0xc24312855f0aba 0x5ac05981689a7f)))) (q (q (q (w 0x3b607686ca9a83 0x19ea62ac96318a9 0x1aa26a1c2d501a6 0x26c46a14d458862) (w 0x1a9c2f38b429a87 0xf2c5f387ca9a8f 0x11242d64d49879a 0x353606c883e9a97)) (q (w 0x12326a7c1830919 0x12326a8c5e709fa 0x17e42fb85930966 0x197c32386bd1aa2) (w 0x252616389489aa3 0x12426a9c3cd091d 0x114e6a8845108a6 0x2cb66a1820f1659))) (q (q (w 0x2a0a6a1c82d0f9d 0x10fc1384a8386ae 0x1341ea8406887f 0xf560ba8a2c809b) (w 0x26a2516c30b0601 0x7bc18041818302 0x31a60758c689aa3 0x8720dfc5e9037d)) (q (w 0xb6c1828d5583de 0x355e0b3816d1226 0x1f1c3d089430f85 0x5aa6adc39b1ab3) (w 0x356c27183430296 0x62c1c487ef0166 0x3c45d5819b0696 0x2ce1fb8d1d008a))))) (q (q (q (q (w 0xfdc0598aef0abd 0x4a467180f1128a 0x2fc05b8d3e8167 0x2fc20b85030ada) (w 0x25145d581e5016e 0x2cc0948ce301e2 0x2fe27186348167 0x215c0b581ef1441)) (q (w 0x188405f86350686 0x6240c3818d0612 0x61e07889451756 0x140c0c5c0bf0c41) (w 0x2eac0c380b3090a 0x1212059c0f1128a 0x3c44a28bab017e 0x35041a18634817f))) (q (q (w 0x4a40f284790296 0xe341c48bab017e 0x62a05fc0f1128a 0x276c38c418789ae) (w 0xe6461581b90317 0x320c2718d591ab6 0x140c0c383890696 0x105e5d580f109ae)) (q (w 0x105c4b889db1615 0x215c5d581870696 0x105e26b850301e2 0x594184802b1149) (w 0x61c0c68193032e 0x2eac20b8093071a 0x1daa0b2c85701e2 0x31d439841878412)))) (q (q (q (w 0x105e18681978ed6 0x17e42fe85e916bd 0x22964ed876a8abf 0x35441a5855f0f8e) (w 0x157c0cb880c9443 0x4f42afcd59032f 0x2ef4510800d004e 0x3c41738bbd10be)) (q (w 0x135c27184bf1756 0x11e40b28163066e 0x18d4421861e82c7 0x157c421c54d0b02) (w 0x10ac0b1830d05b6 0x13840b2833708fe 0x2eac25f84e309ae 0x1ffc63a872882c7))) (q (q (w 0x12342288cdc82cb 0xc2407b848f1aa6 0xd2c0ba82210502 0x28c14f8247006e) (w 0x2484104824d0732 0x31d440444518552 0x594228855f8e5a 0x1dac2f488a882cb)) (q (w 0x105c40644518eae 0x11440cb8165163a 0x2eac63784179ab2 0x105a454c30d1372) (w 0x315220bc30d1372 0xe24194838703e2 0x2eac45482db082e 0x91c104855e882f)))))) (q (q (q (q (q (w 0x8244f1455f88a2 0x1d6439087b91153 0x157e2af8a218f86 0x276c38c88470ec9) (w 0x2bbe4898166908f 0xe84110819b0612 0x211c1a582a90abe 0x24022afc4511ab2)) (q (w 0x1ebc3ab88478412 0x16642a04b5f920e 0x278c3f2894507a2 0x1dac39881870552) (w 0x3c46ac8b5f1026 0x61e5d58417061a 0x342bc802b0f99 0x264468f84db1746))) (q (q (w 0x31bc194832b070e 0x105c0c383370712 0x61e186816301e2 0x31bc6958991152d) (w 0xca20bc3370712 0x52c0af808d00d2 0x261428e862482bf 0x75c03444db8b86)) (q (w 0x15ba0ebc1670066 0x75c494842b09b6 0x105c186894502be 0x58c07884851a56) (w 0x136e1f482190a96 0x104421589290065 0xfa42a584b11086 0x1fbc03a81d68823)))) (q (q (q (w 0x10444a284db02be 0x34ac1f48219090a 0x58c5d580f1001a 0x1bc20afc417061a) (w 0x57c37089911996 0x183a0afcbab030e 0x1cc440287e500aa 0x312c2b741d78ed6)) (q (w 0x313c2a683e107ea 0xbf40fa82630b06 0x57c10b84170716 0xa4c1314411830e) (w 0xfd40fa8c4b0ad2 0x140a149c8f1046a 0x187c3108a03012e 0x152c2b789450c6a))) (q (q (w 0x3c45d587f50a9a 0xf844a2884289b7 0x152e2b7854a8a3b 0x1eac3d289370f61) (w 0x15e62fb85db0bd2 0x8842bc81d7102d 0x15242c4858303ea 0x21742a583d10ade)) (q (w 0x104414984db0a3a 0x61c20b815f042e 0x57e1868bab01e2 0x2ca0c3c34319c9) (w 0x25540b680b3817e 0xc3407884450896 0x22ec31383430c16 0x32ba05fc163030e))))) (q (q (q (q (w 0x5a40b6814b0056 0x189c059895483af 0x26bc0eb81871176 0x182c186842b0b06) (w 0x58c1a18857017e 0x52c6a040b381e2 0x7bc184838d0fde 0x2cc018821d0016)) (q (w 0x160c4d781d719c6 0x182c0c380bf0856 0x58c078834310ae 0x2fe0af80b3861a) (w 0xe2c3f581c30abd 0xb46ab821d1aa2 0xcdc5de81631756 0xb9c01882e50686))) (q (q (w 0x442018c0f1017e 0x1fbc182847b18ae 0xb9c6a881ef071a 0x2e6c05f8bbd01e2) (w 0x2fc1738bbd0062 0x3c4173867101e2 0x59a018c0bf177a 0x70e0e388ad1746)) (q (w 0x52c088829502cd 0x4ca0e1c4b10386 0x70c094c12915de 0x217c10e80270056) (w 0xc424282e7177a 0x58c05f82e5066e 0x14bc40941c381e2 0x11440cb8165163a)))) (q (q (q (w 0x4a40e189451ab2 0x2eac10e80270056 0x124c1728343066e 0x58c018885f090a) (w 0x3c405f82e7177a 0x35644ed84508063 0x217c0188d510696 0xb9c5de83370686)) (q (w 0x3c45d580bf05ca 0x1e6463c87ae8063 0x31e43d940bf9202 0x356422880bf0f3a) (w 0x31e444740bf83ee 0x85c11f8c0f1122 0xd0c19e80bf0432 0xc45d780f105ca))) (q (q (w 0x4a62b88566817f 0x58e3e182090eb1 0x2fe07880bf05cd 0x4e20b2c0410d15) (w 0x344090419796ee 0xf3435e87fc8387 0x2b443c865f11f2 0x291421985e50306)) (q (w 0x17f42fc8b170a2e 0x9ec5298953168e 0x1294265896515d2 0x40c6a941c78372) (w 0x17a443c837103af 0x17f42fc84330bca 0x145c27f865f0d1a 0x2914529865f0d7a)))))))))) (q (q (q (q (q (w 0x6e425285130306 0x186c13d8afa8527 0x8ac42942958c2a 0xab464c43718b6e) (w 0x122c08389ec8717 0x3e40c2438d891a 0x170427c8367033a 0x1a4c32e86390cb2)) (q (w 0x10bc58983d90286 0x1bc2ea857d0a82 0x2784136827304a2 0x50e47489e30bb2) (w 0x1c8437787bb0f6e 0x50a208c5990eb2 0x10443e141438b32 0x79c10b8759055a))) (q (q (w 0x3c439e802f1122 0x1e82208c1f701d6 0x7c40788411024a 0xb7e017889105be) (w 0x2672208c4810c0d 0x2dec118441789de 0x136e0fb82d888a3 0xb7e06782df0ee6)) (q (w 0x284a27cc25d0651 0xf7421544ff855a 0x152e1bb8c008a3b 0xe641cd819f1381) (w 0x16c4683455f968e 0x17f426386a68af3 0x31bc38b457d963a 0x19762718bd08c1f)))) (q (q (q (w 0xcfc338c1dd0e35 0xb1c45c468b8e32 0xcf4078816c8f9b 0x1fbe5ca8bbe8fd7) (w 0x32aa3fec4ef0921 0x171c30f484386a6 0x1a5c35848ad8652 0xae415288789173)) (q (w 0x19666180649177 0x11324aac3370e79 0x180a226c2c714f2 0x3645f4447f88fe) (w 0xab41028246930b 0x280e15c824a9323 0x8a42ad4a1380a6 0xcec39e4a458b72))) (q (q (w 0xb6416080d90f42 0x745944a9785a6 0xf6434c868295df 0x10ec2a04b5f8466) (w 0x273221dc5a304e6 0x15322d1c52b08be 0x310426dc3e109b6 0x2dee108854096ef)) (q (w 0x1f125d7c2090ea5 0x1f0c3c587591582 0x303e69e82d297a3 0x57443c89c119a1) (w 0x157a627cb1d168e 0x321c0ae8c4f06ae 0x26b401089f28abf 0x5fc08549f382ba))))) (q (w 0x2312085c2f905ea 0x8642a648c58c52 0x13c2024c5587d2 0x21e432d84610c76) (w 0x132c59f4461913a 0x7e4103883c913b 0x2d3e2ce8b4e9933 0xcaf8f8e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(12,663568504858282274705457250320),(20,1026932878649893001),(22,125357748953229),(24,140200014946461),(38,3246987287279167545349),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(46,7969822190145161535621),(49,88520887705732),(50,900819991166787716),(51,109961364447364),(52,109961364504713),(56,42334419189789),(57,32039855021072293331976208),(68,14942214005766452543494),(72,797232802361991302),(76,12961311758887716257744121076692197382),(77,68726725124125),(78,95668115996806),(89,9408978990014704033949),(95,1148519072197222553),(99,1144037463540572287),(101,139653010686105),(116,1031445275443667077),(118,9371761230047985442942),(132,69825498456095),(133,84023517550922875531362322),(134,1744450650320982405170890815881220),(136,10604445847),(137,12215107735),(145,29319919509883773121773585),(146,103366643761308),(148,1040456871671546022),(161,137487037547803167443232706912103281401862),(162,1360493835676446601806320211010271904629227538),(174,8389238813),(175,9408974486415076663453),(177,125357210992677),(178,972878684850651271),(184,549474892626935839),(187,396364598179258390),(188,571991241227755547),(190,571991241227886633),(192,427876053152079903),(195,1139536614571548829),(197,83567246295064),(199,869299194237894807),(200,138546988474418),(203,7969822202239789465736),(204,140754603065568),(222,572024779554152486),(223,2535494342074613157980039253737478),(224,1947304459941199242945950717706246),(225,3246771088105553420296),(227,4612122903329598840857),(229,1013405584475758726),(231,463924094242054217),(235,396364600461156377),(238,3959857193),(245,314456719652852702304954155014),(246,56628808589347),(249,7010609527556194721942),(254,59380406231075),(257,2048716508564178817836828718137350),(266,454917443333562373),(269,15302295717),(271,869298094726373530),(280,10847144907794660253730),(281,10847144912193109418018),(284,100067236438178),(285,8486358061202238005398),(286,126456052433063),(287,1031425481885515816),(290,139103724937417),(297,119792354467904463218360025467838519214084),(301,1058452027922145455),(315,166075907614470545595699802427335911899159),(327,12215214247),(328,103366643687583),(329,20937876475001057692959566288476381200),(330,21103725730898245409430911948840632326),(331,1044962120432009381),(335,55531578957860),(358,32439150026777),(363,486444288650280980),(367,105564190449728),(374,1024122),(387,7010591510957521100953),(403,123615100264523036400721926),(406,130305349165092),(431,119686534117683002794442758),(434,8523309103),(438,9298023774103567597597),(440,572013781216206870),(442,3246811622151467221009),(443,869299743993495686),(445,869299743725060230),(450,1040434330542137494),(451,846779546565075101),(453,6778331174),(454,252568181017997329591599218704),(459,252561531298705554139634515972),(462,35738288857105),(479,58337681405931764137042073),(489,837725059920863261),(490,396351403905458184),(491,65288783480752204265234568),(492,1459208065542299652),(493,1459221259950268420),(495,1062976521022054601),(498,1044961021121560709),(501,69825498669118),(504,179226167279687),(505,179227241021511),(506,1638599),(507,1884359),(509,4685909893919766347805),(517,1071983719471456422),(520,140754468438165),(523,4685909892270431592473),(524,8560262138234951237701),(529,15053020595190753755202),(530,1139516821349032090),(532,436899747295633425),(533,1917132),(541,55530504978468),(543,486439892214480938),(547,869294244891959449),(550,12961311744030319649500289076270596100),(552,2068998912122721743318715346321414),(553,171523084062916350590101265776237648936966),(555,60476360892425),(556,3800466176732373262404),(557,436899746289295389),(558,827445),(560,79327478218552408064179952924273690654633599292293126),(564,3579091737048036646929),(567,12396644407632368042000),(571,114912656949392),(575,140754468831429),(577,129757741351061),(588,4685909894469454659609),(593,436889300727308313),(621,1062975419630133268),(635,8032096675049588280127517135863814),(636,1058450378654703779),(638,12913288357932669026334),(639,40135731519513),(641,15034212510),(642,17047478430),(654,15705120965),(656,6510092313),(660,1139541013222129728),(663,7181475881),(667,14499618279578013556770),(671,454903148340125702),(677,71637525651179516816654470),(687,37781809852305973625200646),(690,572010485164728393),(699,67077525037106),(700,7181492294),(702,119688268314308807794212930),(703,58830785101883),(712,8523265057397478129798),(713,15053106174029839581250),(721,77379554481080112495034433),(730,18444864046566870888793636277804122116),(734,108309143920676),(736,13503584176538450182190),(739,16040902827),(740,1144045712897966267),(741,139654017630382),(772,9445872506202152722589),(775,6899897525270080618520),(795,14351864145614343290884),(796,14352044320389790793794),(797,14499438098204019703812),(798,1825580282690812405835944039596036),(799,14647012050793696116740),(800,14610172612439680614406),(801,14794766178158820032578),(802,15089733908562725355524),(803,15089787958356128956422),(806,3252489),(807,3350793),(808,1582216129874555527191914881269764),(809,3219725),(810,35738087776304),(811,3350797),(812,14351918195407746891782),(813,14462598659850004201478),(814,139104060137629),(815,14794640053176776130566),(816,3219733),(817,18278974272894011857553619267084222470),(818,163418362088262686699541282820),(819,3219781),(821,3350805),(822,237708063994631467303230963718),(823,3252503),(824,810731499770159128),(825,3350807),(826,59380406312996),(827,68726389776425),(828,1947304454500553425822304321011718),(829,14647012061239056580612),(830,106115490029721),(832,3252519),(834,3006759),(835,3219755),(837,9334921799939165478936),(839,3350847),(840,6778552373),(842,3219805),(843,3252549),(844,3318085),(847,3252551),(849,1076457628526428294),(850,14499618272979467206722),(851,14610298737421724516418),(852,262472305979671133941301526556),(853,68727664812061),(859,10872717379),(861,14462814860124271362078),(863,15705145479),(865,109962035494984),(866,10872717352),(869,139648849444990),(872,125355198283876),(873,89070911914012),(874,126454709911654),(878,10872717398),(886,837765198806908986),(892,396364600662482969),(894,100066430844982),(898,123156175028320),(915,3800425643785031442457),(929,2576088871842859334434934413721606),(930,128656551936028),(944,69825901346854),(956,55531847360577),(957,139103926198300),(968,69823350890528),(969,128657692524572),(979,14647012061240600272902),(980,436900846807654432),(990,995395581528948764),(998,6051266209990364848183),(1005,973058653721318497155226894402),(1012,396351403905458196),(1013,8117436686676826235020),(1015,69217939977471082483589144),(1016,869290396399935622),(1018,15705350341),(1019,8523358267),(1020,7099155351487940967603626408411166),(1021,106179065685387067177924971431675125899270),(1022,4685909892270431715350),(1038,532542),(1039,4362559543),(1040,1630311),(1041,10201342041),(1042,3579078226250094084125),(1043,436897547534204957),(1044,436897548205482015),(1045,56631425949743),(1046,436896997308817433),(1047,54429986775078),(1048,495452588020785193),(1049,9334908288042853114009),(1050,16980459741),(1051,8389492795),(1052,1153060608667033781),(1053,140754468831457),(1054,2150158270771006118228631549427716),(1055,3691421716),(1056,3959857188),(1057,69827377504315),(1058,3959857172),(1059,8389435433),(1060,55531981414441),(1061,6778445877),(1062,3557179433),(1063,69825901150270),(1064,14832083052),(1065,495452587550883862),(1066,842272647127736468),(1067,103366241058973),(1068,101167217803417),(1069,15905824890),(1070,13423018073),(1071,125906229436550),(1072,495452590436704297),(1073,1139541013221834780),(1074,139104060145821),(1075,35736879603737),(1076,2089281327771814240621441486815236),(1077,572010484896292886),(1078,129757741818020),(1079,35738288988192),(1080,4462595626620964525075888362446898),(1081,1139516820946329748),(1082,1139516820946329753),(1083,140754468438173),(1084,2150158270771006118235229424582662),(1085,267426181904570926632681062406),(1086,572024229194063927),(1087,14966554779),(1088,1031427680908771462),(1089,833265447134036008),(1090,7416419879478747119752),(1091,990910678432129177),(1092,1013430875592237209),(1093,1153060607593291957),(1094,1157564200911634496),(1095,102265454100538),(1096,105563988983872),(1097,129757943210185),(1098,127558718398628),(1099,98966919217204),(1100,12961311758884995842554548889969729542),(1101,1148524020469555354),(1102,8389402653),(1103,1148557009173881015),(1104,56631627382820),(1105,30240126828564),(1106,138546787131454),(1107,8389361723),(1108,454903697760395289),(1109,8523849829),(1110,9445881510100859322555),(1111,869297544769233046),(1112,105559626555456),(1113,1153060607593291933),(1114,140754468479133),(1115,9999654962),(1116,2761029),(1117,2150158270771006118236879430336518),(1118,1031445275444060308),(1119,90067113599800497121017868),(1120,7416311779893550694536),(1121,68726255525917),(1122,9408979009256828657821),(1123,140754468429981),(1124,572024229395619902),(1125,9371810715761507786807),(1126,1148557009039663292),(1127,127558718398573),(1128,139102986403949),(1129,69826236964944),(1130,8389361715),(1131,12214247444),(1132,628930366259712128048461717630),(1133,69822948237334),(1134,69825297104947),(1135,495452590638030889),(1136,8523849836),(1137,59380137852945),(1138,59380137992209),(1139,436871705521168396),(1140,59380540940324),(1141,85768417255452),(1142,69823350890544),(1143,4685968438514153873433),(1144,127008962584740),(1145,1148557009039663285),(1146,1139539363417817152),(1147,1582186424452580546205703156662278),(1148,2555776747748960717202868393869318),(1149,869297544769216676),(1150,463901000940683272),(1151,463901001410486308),(1152,8389435428),(1153,3691397127),(1154,1143983578275848215),(1155,1024059),(1156,463904850171019305),(1157,2576059158259343650326785458044932),(1158,67627213692964),(1159,563009333827960868),(1160,328785314464317460),(1161,12483518615),(1162,26391030734853),(1163,71636972302900499246719124),(1164,3246955742287815188500),(1165,3578997135614385790996),(1166,6789226012494761631780),(1167,532512),(1168,4362412064),(1169,534845713462633787395584368676),(1170,35738288889881),(1171,53332488560672),(1172,125907840041101),(1173,53330676416541),(1174,103366442524829),(1175,103366442524825),(1176,6510092317),(1177,436899746289025049),(1178,3579082729849251667993),(1179,463924643527991334),(1180,391847256133091353),(1181,1582191373794443236556237485244420),(1182,3691421732),(1183,7121271974300132548756),(1184,671084725137514504),(1185,8389435451),(1186,1013420430231576724),(1187,1582208708279871308746537518120969),(1188,391848905669009433),(1189,30240126844950),(1190,8633932013241286017178),(1191,495449290224181289),(1192,454892702644117512),(1193,68725986779165),(1194,7084401007450525270044),(1195,53330676359197),(1196,680100174488068169),(1197,3247018800378709966856),(1198,69827377741886),(1199,436899197540294726),(1200,68725651185684),(1201,16040419490),(1202,8523849820),(1203,68725651185705),(1204,59380138057776),(1205,1040457421494329478),(1206,3691421737),(1207,15301255205),(1208,8449473580253670703168),(1209,118782532991115391225872388),(1210,55529028624425),(1211,9445602264933595480097),(1212,163424105334474099626738761732),(1213,463904850171043881),(1214,8449455563656138006661),(1215,3247018808627597598759),(1216,2555776748051376657561661292544006),(1217,9371783728252765085725),(1218,3579060193707361017881),(1219,1582186419313723367543556622385158),(1220,499933647189983279),(1221,855787295844057244),(1222,69827377856604),(1223,12396707466273219805200),(1224,3557105702),(1225,21103685156176122254716827521203290118),(1226,391843407506751513),(1227,2576168110282792601012865480335366),(1228,14647012061240600240134),(1229,140202632265839),(1230,423386749323370521),(1231,69825901404198),(1232,9408911437119804899483),(1233,89070643478552),(1234,138549337817212),(1235,34088551882790),(1236,34088551882774),(1237,55617303037778584380014728),(1238,14610384315710249123869),(1239,1148521271623344298),(1240,14647012061241271173124),(1241,109961364119641),(1242,900819991233503286),(1243,855787295844008087),(1244,15033630809),(1245,89070643478617),(1246,828762947891413055),(1247,1148547663124029610),(1248,2535524053240387856300673834663942),(1249,554626153516774707917492453380),(1250,76775239001092608731848830),(1251,32439284391977),(1252,55529699614728),(1253,11879694495),(1254,7248412737),(1255,30239321513992),(1256,30239724216328),(1257,12961311734122567836594179192653938692),(1258,7248412713),(1259,1582191373794258791633498526580740),(1260,864726316518416407),(1261,4362584105),(1262,15905456176),(1263,262472608100405034160608231430),(1264,486411302160539665),(1265,328789163828871193),(1266,29319402820893078164963336),(1267,3579064689608527872017),(1268,2576128492272046993798200480104454),(1269,91811972677640),(1270,3763460089245669244944),(1271,20771155050723648655206415468081823750),(1272,21103685173510305193048165337413173254),(1273,309517653696491036321939496989),(1274,16039903280),(1275,76472675527300427052908684),(1276,69825901060151),(1277,572010484828979259),(1278,128656552149046),(1279,1008892082800304153),(1280,101167352037528),(1281,22542538645512),(1282,455617249491385008288717545480),(1283,59380406698025),(1284,128656552132660),(1285,572010484829003835),(1286,1139541013222031412),(1287,119688341966159519812812806),(1288,3557105684),(1289,40134926188561),(1290,48380189507591),(1291,59380406329385),(1292,128656552230976),(1293,94015492325388),(1294,1139539913710731452),(1295,8781695141196111093796),(1296,8412616123100346974256),(1297,69825498406943),(1298,69826169839664),(1299,7181475876),(1300,69827176489054),(1301,122604070322279),(1302,869299193969549478),(1303,69825901109307),(1304,15705145384),(1305,21103969149527676949783973099494047750),(1306,9482765963556937007156),(1307,8187830322),(1308,1008890439170523188),(1309,69827175915551),(1310,35738087710761),(1311,35738087579673),(1312,97309530832932),(1313,2751774728),(1314,56629546836009),(1315,14905536726140376105006),(1316,29319919509874975954878481),(1317,56630217924649),(1318,869298094457921684),(1319,15053110678730052517934),(1320,1139514621720789020),(1321,48380659310599),(1322,56629546762275),(1323,102266796236867),(1324,328785315336847385),(1325,1771072098454263242773),(1326,69823350923305),(1327,26391030841349),(1328,53330676531229),(1329,9372085521654668328988),(1330,743134073912107033),(1331,58337681405931214381228185),(1332,869298094457921700),(1333,118479416146543790589607942),(1334,216195324518277137),(1335,3246811620502199762961),(1336,22542404427784),(1337,138554170245244),(1338,1148524020133961894),(1339,14462814868371346866222),(1340,32439284260889),(1341,43985633058864),(1342,663568504858214717412109156368),(1343,88859811120687052333850632),(1344,26391030816776),(1345,35737819144217),(1346,119686534126683053747281926),(1347,1582191375910395534341555578077188),(1348,30239791325219),(1349,982944340497973623083117985798),(1350,4362313753),(1351,38387305919409498479984711),(1352,12214222855),(1353,59376379633681),(1354,68727664771149),(1355,76471642491565117270163481),(1356,3246955758233149841433),(1357,3579064697305511960584),(1358,35736879570961),(1359,554629177676250378731163729936),(1360,463906499706937385),(1361,423386749323436063),(1362,69823350825001),(1363,386269332112014665571836854288),(1364,59380809375812),(1365,110621361551682785256013870),(1366,61026049794084),(1367,837769594772398143),(1368,572013781484757033),(1369,8486317514509389709340),(1370,572024230268117079),(1371,7121294495048188510236),(1372,391847256132993049),(1373,1193495687527440388),(1374,14499438109751106387972),(1375,56628540153892),(1376,56631627276329),(1377,1764762774112797123438590556241924),(1378,824258248752439446),(1379,29140413816857),(1380,3246811622151735681029),(1381,3579064689608527888401),(1382,571992890495377430),(1383,15704875175),(1384,215510050996295),(1385,212947450041573385342862540804),(1386,9372085523308365701277),(1387,53330676473887),(1388,869299194237894814),(1389,129757741613093),(1390,3579064683011458121748),(1391,1044961021121700003),(1392,69823350890537),(1393,463919145969852438),(1394,463918595274367001),(1395,40134926172185),(1396,53330676416537),(1397,4685909894469522219088),(1398,101167217672229),(1399,106179065685379636817495466535520273825798),(1400,7382802480),(1401,60479649685552),(1402,3578997142212260896793),(1403,436900846740365337),(1404,69826371108955),(1405,2576170576490284032236265043787782),(1406,21103583761458660083450233115375697926),(1407,6510092305),(1408,29140279697416),(1409,1067482317055287450),(1410,436900846807621664),(1411,103366240927781),(1412,1040435979809480854),(1413,125906229436456),(1414,68726725304412),(1415,3800425643785501351944),(1416,1564737),(1417,22972247214591635689095172),(1418,91816603738182),(1419,4612122919274195165209),(1420,572016533216960585),(1421,314470320990737138909272211462),(1422,1024107),(1423,21103644591356310488466182758950109190),(1424,9999654948),(1425,454892702644117542),(1426,486444289657053225),(1427,59380406329380),(1428,12961311729172318836749695477174288388),(1429,855784545655701656),(1430,1787965339506778118),(1431,3557064739),(1432,2150175607069896720337866078683142),(1433,53330676359185),(1434,4685936919364143300646),(1435,17614238560734473457059873699916021766),(1436,68726255288356),(1437,35736879677476),(1438,463906499438387236),(1439,1024092),(1440,119988322805680798748000262),(1441,119688268377364150849486914),(1442,8389402701),(1443,8389353501),(1444,8389402715),(1445,68726725288027),(1446,2760969),(1447,8389042212),(1448,118779396995073917778444292),(1449,1582191373794627758048966672064521),(1450,1582191373794258791636246970105860),(1451,237708969987889299084955287558),(1452,436900846807425041),(1453,3800452665933491150870),(1454,436896994691325960),(1455,2068993968221652408009572623859716),(1456,9445602264933327044641),(1457,553990587083579417),(1458,7969822201690503454856),(1459,463922444571959369),(1460,436900846807162889),(1461,1459221259950268425),(1462,7247896585),(1463,990910678767403141),(1464,6778429460),(1465,55529901039652),(1466,3557007379),(1467,1139536613295431700),(1468,1139536613564973213),(1469,59380406452277),(1470,8389435445),(1471,563003283292266521),(1472,4362280977),(1473,4362313745),(1474,69825901379622),(1475,1747438441694011396),(1476,869299193969320086),(1477,436900847076180041),(1478,4685909893919765954589),(1479,7248584757),(1480,7379517383582249967668),(1481,100059182440485),(1482,1031427681110368419),(1483,495452590436769839),(1484,572013784035156041),(1485,108312969625734),(1486,69827377766429),(1487,1040432681274597526),(1488,990902432094724249),(1489,10403119255),(1490,572024229395415071),(1491,7951019038277249810684646955024390),(1492,126456722931761),(1493,106115154485405),(1494,1139515171880214682),(1495,98962824921125),(1496,1148539963522244770),(1497,572024229798092847),(1498,1040509),(1499,9334921798841802350744),(1500,127558718095469),(1501,99516675170438),(1502,12349530247),(1503,815240603197677592),(1504,684603773108674584),(1505,6913040437),(1506,8412530538214551486492),(1507,69827377872990),(1508,2576175538225296778784306335186950),(1509,6778478645),(1510,6913040420),(1511,7379508347242648707124),(1512,1035953271507173440),(1513,869297544769233062),(1514,1153060608600219836),(1515,572013784035041320),(1516,7382802479),(1517,9334921800491270914204),(1518,1040432681274597528),(1519,252563344392233030458368311312),(1520,114912388489360),(1521,139653681873022),(1522,15905824860),(1523,436897547266080836),(1524,3579060193705750372372),(1525,172879560624078186574662199187812349165572),(1526,109961968427140),(1527,15436439719),(1528,140204712665245),(1529,59380540940329),(1530,119988322805682997972582406),(1531,3246955742287815188502),(1532,68726725288013),(1533,9371972910221762240575),(1534,121504558719084),(1535,66498041368780108037496965),(1536,1067482317055295675),(1537,1031427680908771461),(1538,69827176415279),(1539,1031427680908894356),(1540,9445746394416463216788),(1541,1148524020469555370),(1542,21103746033111262100430231726651916292),(1543,102266795630628),(1544,1582191373794627735529869023584265),(1545,4685963940414098202712),(1546,21103746050451793227700818027976269830),(1547,2576128492272046993798200681635846),(1548,14647012061240264728582),(1549,1148557009107067105),(1550,32945885226412326380421124),(1551,1139539363417735222),(1552,69822948237350),(1553,140754468577468),(1554,140754468774093),(1555,391847256133115929),(1556,572025878663061566),(1557,123151745294385),(1558,98960409002033),(1559,59378997141545),(1560,69827377799260),(1561,906210194015870844047968247847),(1562,1771072099553774870551),(1563,869297544769232935),(1564,139104127590604),(1565,9999671349),(1566,1144053409278304382),(1567,855784545655677080),(1568,16980484325),(1569,4161200135),(1570,3431490758462818295878),(1571,30239120105491),(1572,1139539913710534820),(1573,1148547113099509926),(1574,11953940561512599298098),(1575,309508586310090530989908664326),(1576,118477608307068424572575750),(1577,247725469846380563),(1578,129757741490309),(1579,65289410679056260041703569),(1580,1139513522411446309),(1581,1139516820879220889),(1582,77378373745328265700499616),(1583,1153060608667033787),(1584,905319193217540233),(1585,1044962120432017571),(1586,851279839267979292),(1587,463904850170945558),(1588,8301863595017275383944),(1589,252563344060155608334577418256),(1590,123616244075262640916799494),(1591,102816485245085),(1592,10604470301),(1593,9298190436981158461564),(1594,53330676359193),(1595,6913040425),(1596,35738087776297),(1597,1139513522411446420),(1598,463924642386845731),(1599,4362584111),(1600,463897153052680200),(1601,846777347407552660),(1602,824258248618221716),(1603,4362526767),(1604,106115221594269),(1605,60453338465720667601051796),(1606,828762947824410776),(1607,7382818883),(1608,14647039066893768007684),(1609,14832099453),(1610,869290396399902854),(1611,396364600662204435),(1612,2150158270771006118232481115291654),(1613,7382802497),(1614,328789163828887577),(1615,3221561351),(1616,1139513522210029724),(1617,91812442480676),(1618,1144016568389640233),(1619,7248584771),(1620,1035953820524650598),(1621,69827377504318),(1622,653654103178505948025053118473),(1623,1135012663509032996),(1624,6913015815),(1625,810717758425038870),(1626,69825498644547),(1627,1135033012326801532),(1628,130303603900428),(1629,119686534126683053747314694),(1630,1947304454500553416812905975906310),(1631,314460346467232055938534055942),(1632,17946626659604928795101163912966569988),(1633,12215050385),(1634,8744783623816171970716),(1635,237708063293524588113074257929),(1636,7969714099905478328343),(1637,12818325545),(1638,118779397026608461018873860),(1639,2535494342074613157971241952583686),(1641,51682952798215),(1642,7379400247656378327068),(1643,532487),(1644,3556933651),(1645,1031425481885556869),(1647,8486358061202238013623),(1648,29319919509883773121757201),(1649,10805772439),(1650,1139536614571606173),(1651,8449617691592381988960),(1652,139103590375581),(1653,69825901379654),(1654,1031447472118210656),(1655,35736879603729),(1656,9999654953),(1657,69825498636310),(1658,119686534126684703014723590),(1659,418884799030812742),(1660,102816686710941),(1661,572024229798355031),(1662,815240603466113052),(1663,48383880929287),(1664,1134975279509479447),(1665,1139513522411446436),(1666,8523358263),(1668,1008905833206161504),(1669,9298059802902398820449),(1670,103366241001509),(1671,123315045777656295147028546),(1672,391847256401567769),(1673,55529297059881),(1674,1139536614571737276),(1675,4685909877974901186589),(1676,8412165691662844444697),(1677,4612100397426022998041),(1678,1040457421494476981),(1680,572010484828921881),(1681,1139540462862295221),(1682,89070643503128),(1683,3556933637),(1684,16040419495),(1685,1031427680908845189),(1686,16040960204),(1687,140754468855996),(1688,76472675581359015945543828),(1689,436899747295658001),(1690,8264979114614571147327),(1691,4501424438782214946858),(1692,1148520721666203814),(1693,1182079708640765528896641408137416584510701574),(1694,102266795630643),(1697,436887651258654745),(1698,262472305979671135590703185948),(1699,119688268305301607734149186),(1700,109957673058371),(1701,138554371817693),(1702,30240126771225),(1703,396364600192524310),(1704,855785096552423587),(1706,125355534098564),(1708,1135032463309357120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471845,get4 s2471845 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471845 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba467c8cf11c1 0x34c66c4caf840a 0x33661028b4e99a3 0x1182597c1fb165d) (w 0x20bc17c8285020a 0x13c42ef85350a66 0x73c49b895f0ab6 0x6620e7c22b07de)) (q (w 0x118650c85c30c6a 0x5b409480791aa9 0x1384078885712e2 0x216e2f4885a8253) (w 0xcdc6ac87a10a9a 0x11ec098812905b6 0xfd423080bf0f8e 0x2ce205fc5070196))) (q (q (w 0xf9c094c7c302c6 0x138405f848507a2 0x1ee40e787c508c2 0x1e2c37787bb0f6e) (w 0x3c428380cb0062 0x1efc4588caf0ee6 0xf745d040bf8f8e 0x118406542db89c2)) (q (w 0x118605f82db0a0e 0x1f0c42f8be50a99 0x12fc23087c50cee 0x2fc3e386f11742) (w 0x4a2230ccaf0ee6 0x2fc23083d107c2 0x58c48040bf8f8e 0x1f22094c7c70f86)))) (q (q (q (w 0x1624470831702be 0xf8442f854d05ce 0x1dcc07886f10252 0x4a63e380bf195e) (w 0xcdc230c9070f41 0x11ee3e380f112e2 0x243c32d829f0fb5 0x168429782ab053a)) (q (w 0x11ec3e18a2102c6 0x4a43dc805516ba 0x1bbc3dd87b70f7e 0x1c843e38caf0ee6) (w 0x2b412640bf817e 0x4a60db80510a2e 0xe5a23dcc910d91 0xe5e246848b01fa))) (q (q (w 0x283c1cd8cf50731 0x1eee24f88028cef 0xe8426684c51381 0x6ac492835d12ca) (w 0x1fec09044c58e9a 0xd741ad82c305b2 0x36449282d50742 0x211c40847db8356)) (q (w 0x5d41408cc68ff7 0x22c61cc8247049a 0x24062fc8d0f0bed 0x274a507c9ed0921) (w 0x143c6a249d3939e 0x17dc2fe85d90bce 0x205a510c59d163a 0x1f543a68a2119d2))))) (q (q (q (q (w 0x3944fb4b5d8fe6 0x2f9606c8a1093ef 0xcc43c183330e9a 0x512648c3290e5e) (w 0x17e406484b7029e 0xc840b8839b0bee 0x17a41a682c705ee 0x5161b38d168193)) (q (w 0x20420a7cc8d0da9 0x2982190c8471952 0xd2c43741c7838e 0x12de490876886cf) (w 0x24c43a64c8d8372 0x1f1440c8031198f 0x32c646872e99bb 0x33743e285070c1a))) (q (q (w 0x31bc1908768991b 0x210c3d884c50643 0x20643f987d50e16 0x6ac25b44c58f8a) (w 0x348c1968944896f 0x20444f187b10fc6 0x32a43b482a914ba 0x1d341a182e903ee)) (q (w 0x131440b84d5096e 0x1f1440c8c8d1016 0x205c63d87b0865b 0x1da4408884714ba) (w 0x1cbc18682e71952 0xcb63e28819065a 0x3c4262c4b70e99 0x1f1419680eb0e5e)))) (q (q (q (w 0x210e433872e865b 0xcb4018874d01d6 0x210a4a2c7c50ed2 0x251442f82e7061a) (w 0xc43a6870d0ed2 0x180a421c7c5065a 0x222439749459872 0x222626a8445151a)) (q (w 0x187c1a589db0ed1 0x180c444842b0b02 0x202c3e284d50c4e 0xcb4018874d191a) (w 0x205c3fd8768865b 0xcb6421832d0ff7 0x241c1968c5b102d 0x18b426a888a9087))) (q (q (w 0xbc421814e9113 0x205c19f82e3149a 0x53e483832d0616 0xdcc198830b19bd) (w 0x53e0a787b1065a 0x1fcc3ea870b0285 0xcb62dd8bd88287 0xb8a137c25704dd)) (q (w 0x50a421c8111952 0x1ec40fb81e7055a 0xb8c40881f10652 0x1b543a6872f172a) (w 0x1da407980f101d6 0x2e41eb414385ca 0x24bc39743d7811a 0x1ec41bc881898b7)))))) (q (q (q (q (q (w 0x17dc646c5e90bc6 0x202a654c1430b42 0x337665488171112 0x11b43b48ac91981) (w 0x1fcc3ea81ad0a2e 0x53c3cd84bf094a 0x341e271874c99eb 0xd2c302858919ea)) (q (w 0x337465488170286 0x2c6c5ec4cf598b6 0x2e34279846d0e86 0x6b428988270a2e) (w 0x33d431488191a0e 0xd2c3ea870b097e 0x129465488170286 0x11423a1cc5b19ba))) (q (q (w 0x13ac4f882ad0566 0x176c29880ff0c32 0x14f417b82f5065a 0x18a440c85990cea) (w 0xd2c3f987d50e16 0x205c0a7879b0286 0xb8c0fb8c5b19ba 0x32a440b888b1952)) (q (w 0x245466041438e86 0x50c421432d855a 0xcc441b87b08287 0x50c19f88170b3a) (w 0xc443dd872e8287 0x67408d44518286 0x89c5a8474381fe 0x210e1f989ed0d3a)))) (q (q (q (w 0x244408e804b091e 0x1d0e0818a6f0e86 0xba442182a514c9 0x2af4198848f0cb6) (w 0x2d5422682f90f62 0x1da43f987d50e16 0x50c188872f0206 0xdd2488c14f0f36)) (q (w 0x106459c43758352 0x12a444088110ada 0x11c02a81f70fc6 0x674198811f05d2) (w 0xdd422689110f62 0x1d0c06780d101ae 0x11441fb88030206 0x1fcc3ea870d0e16))) (q (q (w 0x1e6c3b483110e5e 0x9ba1fbc143029e 0x278c237841d086a 0x7dc2ec86890d62) (w 0x16741568a8b1512 0x141c3ea870b05d2 0x21c1fb874d067a 0xc443978a7900fe)) (q (w 0x50c0a7879b0ed2 0x3fc0bb811a810f 0xb2c6a7893882ef 0x3fc0bb80cf010e) (w 0x1e6c0a183110e5e 0x91a043c803029e 0x9be0fb8177855a 0x1d3419e876910ae))))) (q (q (q (q (w 0x144686824c8833 0x106414081c10572 0x1cbc1ca87f30e16 0x50c3b485070622) (w 0x21c1fb874d067a 0x210c64b89108833 0x33c02a80510022 0x1f54385811b023e)) (q (w 0x50c3b483110e5e 0x93221ac14f0f36 0x47415c80cf160e 0xbec1138b530382) (w 0x200c21a84191272 0xe543f987d50e16 0x1da428383110e5e 0xcf40a1814f0f36))) (q (q (w 0x21e04383f70e9a 0x1cbc04381031005 0x50c0a7879b0622 0x50c188872f0f76) (w 0xfde2c4898c810f 0x21e0438889102d 0x8241b189e10659 0x344226432d8b32)) (q (w 0x7f44f082531276 0x204456489c70412 0x12943f987d51872 0x204220cc1ad0b12) (w 0x33143d8444d9872 0x1d3422685390832 0xcfc3028c230ed2 0xc4439780871016)))) (q (q (q (w 0x21dc0a7879b0286 0xde43104419867e 0x2e7440c444d89ce 0x2c5c3d8844d08a3) (w 0x106440b874d12a6 0x1cbc043880b094a 0x3242226c1430622 0x1fac03b82bd050e)) (q (w 0xea41dc87690622 0x239c58d47bb8286 0x257430b806b09d6 0x1ec453c83630fd6) (w 0x1f5438583b90f76 0x13842f1842d0ed2 0xc4439780871016 0x1eee0a7879b0286))) (q (q (w 0x279c0288017015d 0x20f44ef88bb036e 0x88c27585b31636 0x30844ae861701f6) (w 0x29e44e3836311b6 0x22ec53640178bc6 0x13cc27585b31636 0x2be2f1895d0c2e)) (q (w 0x144c28a84c113bd 0x200a3f5c6130b66 0xf140cd87eb156a 0x2bc1a5836906d6) (w 0x178c19e8c6f03ee 0x5c3d8844d0f76 0x106440b842d1032 0x1da4043880b094a))))))) (q (q (q (q (q (q (w 0x1e6c0a183110e5e 0x1c2c3ea87f3029e 0xcf41bc88ac815f 0x1fae48387b08f77) (w 0x113420c88170f76 0x166c4c640af815e 0x5e2528017098e 0xb1c1a589391005)) (q (w 0x50c188872f0f62 0x10d2226c14f0f36 0x29e40cd88030206 0x21c40587b1094a) (w 0x1e6c0a183110e5e 0x257c4ef4435829e 0x170457985d713da 0x40c56586470d9e))) (q (q (w 0xa6c21585731006 0x5c2268435078a 0x1c2c3d88a79138e 0x205c3b487f30faa) (w 0x21c40584a50832 0x1e6c0a183110e5e 0x5e19e80af029e 0x2d40b68bfd1031)) (q (w 0xaf455987bb0b3a 0xca4215828704ba 0x205c0a183b90752 0x5c19e814d0832) (w 0x131c4c643a9815e 0x13ac2798bc91466 0x206404f895d0c2e 0xd2c646837906ee)))) (q (q (q (w 0x15cc12d87f1078a 0x205c3ea870d0e16 0x1e6c043880b0832 0xea400b833d029e) (w 0x188a00bc0af0856 0x114460583790b0a 0x1ec427383310856 0x5c3a68953162e)) (q (w 0x129420c8817015e 0xc4439780871016 0x17cc31740178286 0x2be3068017010e) (w 0x30a1d4c5ef10f9 0xba436a809d004e 0x1d34559814702c2 0x144c28881ad08be))) (q (q (w 0x96c12e860b097e 0x1ec45d683291802 0x53c3cd870d0752 0xef41dd83ad076a) (w 0x202c25280af102e 0x50c188872f010e 0xda40be4027802e 0x175c2cf8c1482c3)) (q (w 0x182c25f82ad13e2 0xeb41da87f31802 0x1cbc252816113be 0x1e6c0a187690622) (w 0x205c275870b029e 0x15cc3ea8017015e 0x21c405802709e6 0xee6156891482fb))))) (q (q (q (q (w 0xa7a20cc1b71216 0x162440889930412 0x145c25f860b143a 0x277c0be87b10832) (w 0x9c27584f302c2 0x1f5438580af102e 0x53c3cd87690fe6 0x1cbc043880b094a)) (q (w 0x50c00b83b50622 0x16744ea40278ae6 0x18a440b8769015f 0x5f600b80271032) (w 0x97444e8ab305d1 0x1ec4123832903ee 0xed44e38227054a 0x18a440b8769075a))) (q (q (w 0x202c00b80271032 0x53c3cd8143010e 0x130427684bc853f 0x1a94323817b0bce) (w 0x24ec36386cf199a 0x2a242ea89150b82 0xa7c21ac59d055a 0x205c0be846d08ca)) (q (w 0x15cc01388190c52 0x1da43f987d50e16 0x21c405814f0f36 0x50c00b83110e5e) (w 0x2a1c1428434804f 0x16742ea85dd0bca 0x119423682ad122a 0x18bc30682ed015e)))) (q (q (q (w 0x1fcc3ea870b0be6 0x202c3b4814f0f36 0x50c188872f010e 0x2e3453e417d802e) (w 0x194c34386a504ae 0x143c2d9890b174e 0x17642ea846d08ca 0x1c2c1568a89122a)) (q (w 0x20640b087f30faa 0x12940be88170c52 0xc4439780871016 0x1e6c0a18769002e) (w 0x16a4408429f829e 0x176c305842b140e 0x9c1da84bf053e 0x5f440b81430ed2))) (q (q (w 0x194450d429f802e 0x144c1b58329035a 0x242c4f48beb0f62 0x175423684650b66) (w 0x1c2c15689150bb2 0xeb41da87f30faa 0x205c314881902c2 0x21c40584a502fa)) (q (w 0x1da400b83110e5e 0xa7c0a7879b0286 0x2b2435a84d0853f 0x145c21e883d0c72) (w 0x13ac2ba85cd0832 0xea430b80fb0446 0x17bc1b188db1842 0x1fcc3ea870b0f62)))))) (q (q (q (q (q (w 0x129440b86291032 0x20d469143a98e5e 0x205c14f85890752 0x53c3cd876902fa) (w 0x5c18880871016 0x1e6a00bc0270286 0x5c3e2814f103e 0x164c13640278f62)) (q (w 0xca4480824f0bce 0x321c599834b0c8e 0x21e15489db15ae 0x333a0a1ca211241) (w 0x1c2c2d2817d990e 0x53c3cd87f30faa 0xa7e00b87c50ed2 0xa7c2fe84cd02f9))) (q (q (w 0x1e6c3f987d50e16 0x5c3e28769029e 0xea618b892c853f 0xa7c3a68321004d) (w 0x12140988316853f 0xc86225844502da 0x5c3e284e3198d 0xa7c40b84d51016)) (q (w 0x1f145d483a08833 0x332c6004435802e 0xc843b4842b089b 0x6cc3a680f1125a) (w 0x53c00b87c5086a 0x205c19c84191a46 0x2062190c027053e 0xc8440586271a0a)))) (q (q (q (w 0x53c3cd84190c0e 0x205c19c80170f8a 0x190200bc027053e 0x36c69340279332) (w 0xa7e1608324829f 0xc86199837314cd 0x1e0a20cc3730651 0x33c3b480171422)) (q (w 0x114619a8606886b 0x24f412382c317bd 0x8144268aff034e 0x1e0c3f98921103a) (w 0x12f63e282b7002e 0x13b625e834119c9 0x17644f0846700b1 0xcd431b88d10c92))) (q (q (w 0x36406e80d50586 0xb6442687b1049a 0x1c2c0ee82ad040a 0x1f1400b87830faa) (w 0x1da4276874d12ae 0x131c3528a7689db 0x2d2c58e88e10bfa 0x17642e982a10ca7)) (q (w 0x1f543f184670b3a 0x1b3e27688170fe6 0x16745968b4b0af9 0x1b3c1f08ba10e5e) (w 0x1e0c3f987d50e16 0x1b3e2768817002e 0x205c367889d0e99 0x11743c144ed89da))))) (q (q (q (q (w 0x13b62768811002e 0x68458d82950bad 0x13bc264851508d2 0xa5623383fb0aca) (w 0x2cfa16bc21105ad 0x11a627683fb897e 0x11a440b84e309d9 0x317c1b98c008d9f)) (q (w 0xb043cd87b1066a 0x1d3406c82d5057e 0x10ac00b87830d9e 0x13b4234881709be) (w 0x1eec25b87c48f77 0x131225bc6cf0e9a 0x36468344c589c6 0x56a367c0170f06))) (q (q (w 0x87c3a6813f035a 0x1e6c3d8860109c6 0x11a415f82c1102e 0x12fc00b878305aa) (w 0x205a0adc4b709da 0x13b40ad86cf08d2 0x1f14262863482b7 0x56c25b84ed0a0e)) (q (w 0x11a622e881082b7 0x200c07b8cf31031 0x8841b982ff1a72 0x77410282470f62) (w 0x56c397830f055a 0x56e00b87830ed2 0x1da40ad896d0f35 0x1da425e80170f06)))) (q (q (q (w 0x5c66c878282b7 0x77422887b0896f 0x1e0c0ad880b0c5a 0x296c16c44bd802e) (w 0x131615b82051242 0x205c26a84bd0f8a 0x1cbc0ad880b096e 0x12de3b480170f06)) (q (w 0x1ec425ec7f71031 0x1e0c5e5881089db 0x13b460d86cf802e 0x13b63d8815b1016) (w 0x13b40ad883b1015 0x202c31384bc89db 0x12f627687b102b6 0x202c48f819b0b45))) (q (q (w 0x135425b84ab02b6 0x56c405883b0b12 0x32ec5a08c1889db 0xd6c5ae85a396ea) (w 0x1f5438583a1103a 0x5c3c184bd0fe6 0x13b415886271032 0x12ac07486d503ce)) (q (w 0x56c40584d5096e 0x11a600b878308d2 0x202c25580e90da9 0x205a25ec4b702b6) (w 0x1fea276c46907f6 0x268431846d588d2 0x21fc0e585250b8e 0x12f4194832b04b2)))))))) (q (q (q (q (q (q (q (w 0xe54234870d0daa 0x12dc0ad880b0956 0x157a0e5c4ed1622 0x205c3f987d50e16) (w 0x1d340e5879b08d2 0x12f643f832a8397 0xd240e544ed8c42 0x72e2348395002e)) (q (w 0x17640ba828516ad 0x167440e83a10baa 0x72c0a681150e16 0xe545d4815b096e) (w 0x205c3f58469102e 0x1a142e041cb88d2 0x14961878c5c88d3 0x12dc0ad84ab1015))) (q (q (w 0x1e0c66c87688c63 0x1ec200bc817002e 0x181c2d383350d9e 0x10d4604842b0c06) (w 0x18c425b81df09aa 0x72c3e280170c5a 0x98200bc15b1016 0xcec43283291802)) (q (w 0x22420adc0950016 0x10c18483731622 0x72e00580070082 0x1bb221ac9250da5) (w 0x254049808b0396 0x226436941cb8dd2 0x66c0e98171147a 0x10416a80cf026a)))) (q (q (q (w 0x1bec01a800b000e 0x74e160803f0de6 0x74a25bc4bf1179 0x1b9437084ab0bd2) (w 0x10c3748041158a 0xc220e9c7110396 0x15dc43c4631871e 0x1bec01a8b33147a)) (q (w 0x1b8416081710de6 0x17dc2fc843d0982 0x2c00381d30e0a 0x2b1437281cb0bd2) (w 0x1c4402186e90082 0x2a7451e802682e3 0x1bcc37d8035147e 0x72c0058d250dc2))) (q (q (w 0xe3c0af8434804f 0x1b941848bbd0696 0xe540b88d25004e 0x10c00580070082) (w 0xc6c37480950126 0xc2c5de40278396 0x21c4369415f8dd2 0x259406780d9097e)) (q (w 0xc3c38a8d2505aa 0xd2c1d583a306fe 0x1c0208309177a 0x17a437480430016) (w 0x1bc40af86e50582 0x9e0e58711004e 0x1b920b8c5a70d7d 0x24920e9cac503ba))))) (q (q (q (q (w 0x2cc18486d30696 0x10c0208d250632 0x1b2c01388910dd2 0x1b840e9800b000e) (w 0x72c37480430082 0x1ba40218041060a 0x9c3068630804f 0x25404980430082)) (q (w 0x9e0e5831b0dd2 0x57c37281dd0dc1 0x5c2013c1cb004e 0xcfc31488cd1846) (w 0x2ce00580070d96 0x57e38284970e01 0x4d20b8c83f0dc9 0xfc02081df116e))) (q (q (w 0x72e01382bf0926 0xbac18988b702c9 0x72c01382bf0926 0x248437041cb8dca) (w 0x59418888910336 0x72c0b2c0eb026a 0x2c01f80410926 0x2c00389bb000e)) (q (w 0x57e005800702be 0x18820e5c0c50919 0x213437041d38c6a 0x9c1c7c6e5057e) (w 0x61c10e88568757 0x10d600580070686 0x1c02081650755 0x12320b2c03f0016)))) (q (q (q (w 0x9c081811b0a16 0x1c242ca85d28aef 0x18942d785850fea 0x123428484ef0d96) (w 0x2c003848515b2 0x1c52284c4bf0126 0x1c44462863190d6 0x2c00387050a12)) (q (w 0x140c1a58701097e 0x241c38846858126 0x1b3e36586210c52 0x78c342888f11b6) (w 0x33c081808b03ca 0x1c38287010aee 0x57c04985030696 0x9c00581651a4a))) (q (q (w 0x236c36786f083c7 0x2c003888f069a 0x1b2a0f2c34b004e 0x1424448835903a6) (w 0x140c0f2834b0e22 0x40c2bb80cf0126 0x594692815f0e02 0x2c0038705004e)) (q (w 0x3645d686e483a7 0x2c00386d30292 0x112c03d45098126 0x142419d816d0c16) (w 0x140c0f181e503a6 0x40c25f80930116 0x57c3808577019e 0x1c140b28d25004e)))))) (q (q (q (q (q (w 0x74e1a5800b000e 0xe6c5d683790de1 0x53426581490e22 0x44002866901c2) (w 0x1b2c37286ed023e 0xb2416582c70a16 0x24e457b8d21184e 0x24c04586f3006a)) (q (w 0x1c040138103012a 0x74c00580070e0a 0x1c38287010aee 0x57c00581651a4a) (w 0x386314888a800b 0x145c413846d1a75 0x2fa406880170a26 0x1c242b98c4b035a))) (q (q (w 0x2fc405986bf0da6 0x2c00380e109be 0x10c37986fb006a 0x2ce3068027008a) (w 0x254c37683791315 0x254049808b029a 0x159c1f780168293 0x87445e85450dee)) (q (w 0x1c24282e9105a 0x9c02280430016 0x17742e785f483a7 0x8ac17c824710a6) (w 0x9c17481f70dc2 0x1140218c4b002e 0x1b4c0e984e10d7e 0x1c1405987110292)))) (q (q (q (w 0x40c002815f000e 0x2c0b28d25004e 0x1c444a986d28167 0xcc419f833d111e) (w 0x18c20a4c00b000e 0x1c38281490166 0x3494013810302be 0x105a059c00b02ca)) (q (w 0x12120e9c02702be 0x1654270870907ce 0x1c445bf85f50da6 0x140c35f86210c52) (w 0xd2c02280431896 0x1b2c0498027184e 0x1405986e503a6 0x1c38281651a4a))) (q (q (w 0x6dc28b41e38016 0x229c2f2898113be 0x13a431086290e22 0x78c24684e709e2) (w 0xd2c37986fb006a 0x40c15f82f90502 0x1b2c013815f184e 0x1bc405986e503a6)) (q (w 0x1c140b28d25000a 0x1b820e9c00b000e 0xafc17c81e38456 0x74c00b80270206) (w 0x349437880b30dca 0x1422059c00b02ca 0x1bb4149871102b6 0x22c1a5834d06aa))))) (q (q (q (q (w 0x74e01380950126 0x33341cf82790cb5 0x13a405381d305f6 0x47c28985170022) (w 0x6e441484990236 0x1bec01a81030166 0x349400387050de6 0x9c0af800b02ca)) (q (w 0x9a002c701000a 0x1b4a059c0cf02e2 0x2c0038be901e2 0x2cc38080cf004e) (w 0x59469280070e0a 0x9a002c0050016 0x6dc52440b3882e 0x2fc4453871082cb))) (q (q (w 0x142c378836f0da6 0x1c36581b9035a 0xd432f868d0016 0x214a0b8c6fb0502) (w 0x1c36580271336 0x139c0f1834b0016 0x1c38280b3091a 0x3494013815f0206)) (q (w 0x12c42141d38016 0xd40e986e11596 0x13c441683f90de6 0x40c00284b1091a) (w 0x1c14013815f1a4a 0x30420e9c00b000e 0x1b8401386f30df6 0x13c40e9893905f6)))) (q (q (q (w 0x57c6928103091a 0x2c0038705004e 0x78e68d802683a7 0x78c46a817105f1) (w 0x6dc27880270206 0x1bc45f887110a16 0x6b436986cb0372 0x27b20b8c0070016)) (q (w 0x24e417c82810456 0x5c408f41e38206 0x2cc081848d03a6 0x9c0af87051a4a) (w 0x23f2059c00b000e 0x2fc443f417180aa 0x2cc38041d39136 0x1c140a4867d0167))) (q (q (w 0x1afa0a4c00b000e 0x32438841e589c2 0x1b4c19b8343111e 0x1bec37089210366) (w 0x1c38288910de6 0x9e601381490016 0x182c2c48467185d 0x32453087110f26)) (q (w 0x224437986fb069a 0x312c013800b000e 0x32602280430e1a 0x79421a80870e21) (w 0x9c37986fb006a 0x21e17481f70dc2 0x1bb404389570da5 0x73c3868c4b0192))))))) (q (q (q (q (q (q (w 0x1bcc37d80350dc2 0x24c04580450086 0x1c0425686f7012a 0x2cc06580eb000a) (w 0x1c382815f1122 0x9e401381490016 0x10e0cd8920800b 0x160138005071d)) (q (w 0x1160ef831118d1 0x3494081815f0919 0x2c01f8005008a 0x47a043c701004e) (w 0x1a3c36040b382aa 0x60c14084fd06de 0x178c25c893905f2 0x141c48382ed0bba))) (q (q (w 0x140228d250206 0x1c04013800b007e 0x1c42022c6f1010e 0x1437880451112) (w 0xe440ad898a808b 0x135419c86070c4e 0x9c17580950126 0xbac1d44087872a)) (q (w 0x32608a8395004e 0x9ec052835908a5 0xe8408f839b1506 0x3240a4c6d30356) (w 0x141c37980350016 0x1bb400380870e22 0x9c38081031292 0x22c04a8093008a)))) (q (q (q (w 0x522064c15f000a 0x21c38880c9066e 0x1c08189490dda 0x141c37980350016) (w 0x22c04a8093000a 0x9c0af80450e02 0x1b840218044800f 0x3ac01f8041026a)) (q (w 0x1400386d90956 0x1e0b9839a800b 0xeaa005c46b0bad 0x153c2b74005800a) (w 0xd62a7856c804f 0x5a01fc54f0b95 0x158c00b40418ac2 0x1162b480168087))) (q (q (w 0x5a043c54f0479 0x170c00b408b8ad6 0x2562e280168127 0x5a064c55d002d) (w 0x8dc00b4149846a 0x56e478801682ab 0x5a0afc9bf002d 0xf7c00b41e5943e)) (q (w 0x8de2c88016846b 0x5a11ecb09002d 0x153c5f742798816 0x91612280168527) (w 0x5a164cc63002d 0x2f7400b438f9896 0xeae5cf80168723 0x5a1c2c385002d))))) (q (q (q (q (w 0x153c11d4297852e 0xf7e2a78cde8477 0x5a205c96b002d 0x153c5e840179a3a) (w 0x114e2a785c6886b 0x132006c0050019 0x26f4427404d88c6 0x12e61f78ae301ee)) (q (w 0x181a27ec2ad0ba9 0x36456e45098672 0x13cc51d85128a8b 0x43601c810c8a9f) (w 0x28fc577834f18fd 0xb0416981ff05aa 0x274c08e434f9702 0x29522aeca6f00aa))) (q (q (w 0x35433d456187e2 0x24f441f89ad041e 0x276002809c8ac7 0x1a8a1bbc00506ed) (w 0x141bd4567800a 0x8de002823686f7 0x2422b4c0050fe1 0x145dd4091800a)) (q (w 0x15b60028c948ad7 0x102a2b7c0051101 0x145cd440b800a 0x1646002885e8aef) (w 0x2ffc002c0050a95 0x170e18888748a97 0xa240c480bd0139 0x40c46d41898786)))) (q (q (q (w 0x1e00380988b8b 0x22c204cc5b9172d 0x12e22e3c3a1040a 0x12e62db83ef162a) (w 0x2422e5c58918bd 0xddc1954091850e 0x28c00889c28beb 0xa040ba82c3058a)) (q (w 0x21344c882d9049a 0x30ac102881d1242 0x6a449d46318eca 0x1e5a0d4c121023a) (w 0x1eb2334c76512da 0xc3c0ee8991186e 0x300441a46858f82 0xdcc62f86070d1b))) (q (q (w 0x1a8e0ee87ad066a 0x18c433486850ec9 0xdcc0ee87ac8d0b 0x1b0611089908d7f) (w 0x30fc10f46cf8602 0x7744c887ad0442 0x1f0435f86cf076a 0x1a8e3b287c10d46)) (q (w 0x224a35fc5311625 0x1a8c33446cf8116 0x18c6318880d0d0a 0xea2334c9ff123d) (w 0x5423d4685872a 0x29c1ff82830b82 0x934123852f0a82 0x82415485d91936)))))) (q (q (q (q (q (w 0x183408a876508f7 0xbac34280cb0b32 0x207c3d68339072a 0x23fc40686310efe) (w 0x1a8e3b282090552 0x166447f8a8d08f5 0x1d9410482a90c1a 0x1e4223dc6a30e92)) (q (w 0x203c065872b13fe 0x32e1ca86a308f6 0x1eb456a89ff1241 0x203c063872b14ba) (w 0x1d941ca80c7901a 0x18c4018877e88f7 0x1d2443387648d47 0x32c3cb847b0d46))) (q (q (w 0xaa448e89da88f7 0xc343b282090dab 0x18c43bf847b0e56 0x336a065c0cb0f2e) (w 0x39c601447b861a 0x1b8669a89da8db3 0x1d942c882e7061a 0x2024318877f01d6)) (q (w 0x1b843b246e58196 0x1b94334872a8dc3 0x1a12351c6e10d46 0xce408a86690062) (w 0x2034318877f0d46 0x1b6467382e88d0b 0xce4342872b01d6 0x2034318877f0d46)))) (q (q (q (w 0xe5406380cb1012 0x1d0c3ff40c78eca 0x1fb40b0893b06e2 0x29bc0f387030fa2) (w 0x20245e683908197 0xc2c5348b9503ee 0x1dfc68480eb067e 0x31c3e0880d0c62)) (q (w 0x24544dc80ca86e3 0x34240788749019e 0x18c43bf80eb0e56 0x31c40682ad111a) (w 0x10441b887970eca 0x1dfc06387c1067e 0x203a065c80d0c62 0x1fb4395832d0332))) (q (q (w 0x20242c087490fa2 0x1d940658a4d0f2e 0x169c6118cc50f5a 0x21dc3028607106a) (w 0x1dfc06387c1067e 0x1f042e1880d0c62 0x18c43bf880d018e 0x18c42e1877e8333)) (q (w 0xcb606387c1101a 0x123c1f689630089 0x1eb4194828f03e2 0x1ffc4dc810311b6) (w 0x1cac4468a4d0f2e 0xb941d682e9065a 0x1dfc065880d067e 0x31c3e081990c62))))) (q (q (q (q (w 0x8ac13782e88333 0x32c52687970332 0x31c3e0833f0eca 0x31e40686310efe) (w 0x1d92065c5e30c2d 0x42a0ccc0c719b2 0x28e2000c0590002 0x76c11b426f8332)) (q (w 0x33b44238808865b 0xb9c208c76506e3 0x6643bf830d04de 0x2ed4407426f818e) (w 0x93c6054631818e 0x17dc2f487ad04da 0x111c0fb859d055a 0x1dfc31880c7067a))) (q (q (w 0x19543d646318332 0x1a16154826f0f2e 0x2841278b0704d5 0xd2c1ab86790652) (w 0xcdc4ed8921190e 0x18c43e082a90d0a 0x4543f68703029a 0x1dfc13787970eca)) (q (w 0x5740be40a18332 0x31c3f687d10e06 0x5f613787970eca 0x17a43d6833105c9) (w 0x31c2ce80c70bee 0x1d240be87c10622 0x2860cc877f0142 0x12f460584530c49)))) (q (q (q (w 0x2820bec33106f2 0x2860cc877f01d6 0x1eb4546817d0f81 0x23842fb880f0bd2) (w 0x28439588950116 0x5340cc877f0b3a 0x27cc29e417d818e 0x20242fb85db0a76)) (q (w 0x16743f687d102fa 0x1eb20bec3f9018e 0x9be2fb85e918de 0x31c0cc877f0b3a) (w 0x5f60be84bd8e92 0x215a0a1c2ad0285 0x10440be4631867a 0x5f60cc877f018e))) (q (q (w 0x278c0fb826f018d 0x28439582ad0b3a 0x9be06381990efe 0x5440ac80f90199) (w 0x9c441e85dd153e 0x2cfc5a385f7163a 0x7d4127826f0e92 0x884141846b08c6)) (q (w 0x81c12580af0baa 0x15415689e303ee 0x1cac3f687d10e06 0x79c063859d0142) (w 0x3360be87df0eca 0xba207cc907018d 0x157c3e083311a12 0x1f4438180f90f5a))))))))) (q (q (q (q (q (q (q (q (w 0x3340cc877f0fda 0x1f0207cc0c7097a 0x3424173830b0cd2 0x6643bf80a10e56) (w 0x1e5c25e814d019a 0x22e423740a181f2 0x282066c42f07b2 0x31c0cc877f06e2)) (q (w 0xc2c17340a18eca 0x92c0288640818f 0x1c17b40f99516 0x1e15f893d05aa) (w 0xe641cd82a31979 0x2e15c800a82a3 0x1f320bec00901e9 0x4244e0419986c6))) (q (q (w 0x9be4b284c1098e 0x23da138c7e91749 0x13bc4648b69180a 0xb0c0098271021a) (w 0x48416c883f0bba 0xb3406c81ad05aa 0x4e66884a50a8a 0x1d7a086c49b16cd)) (q (w 0x115422785d7055a 0xdc619a860a8243 0x28211ac5a90469 0x18b405044118952) (w 0x7660ec80a0889f 0x28222ac62b0141 0x135405044a98c4e 0x12ae25580a0897b)))) (q (q (q (w 0x28226ac4dd0141 0x11c405044d789ae 0x136626c80a088e3 0x282269c4d30141) (w 0x140405044dd8a32 0x146628d80a08a03 0x28223ac4750141 0x12bc050447388e6)) (q (w 0x146e28f80a0895f 0x2820efc1df0141 0x78405041cd839a 0x147e29580a083c3) (w 0x282293c5270141 0x141c28140a18a46 0x148e28386348a07 0x12c2295c5070c65))) (q (q (w 0x141c31744b18a0e 0x189e0e889f68a0f 0x147a0c3c4e3030d 0x181a315c4af03be) (w 0x18be19f862d897a 0x18ba319c2b713c5 0xa842eb4635889e 0x11d420a46698b72)) (q (w 0x177c178855888eb 0x3d60a680f485e3 0x29a2342c0971395 0x48447c46a3867e) (w 0x1b86090893a8db3 0x94a372c1211359 0x48432042538242 0x1a9e09086a68c83))))) (q (q (q (q (w 0x1962374c12113ad 0x48404446598242 0x196e090865a8113 0x191a32fc1210cbd) (w 0x48421146478242 0x1a9609086a48847 0x18e2321c1210c85 0x48435446398242)) (q (w 0x1bb609088788d53 0x702378c12114d5 0x4841af41c18242 0x1bce09089f086bf) (w 0x2b0a331c1210cc5 0x4844c046f78242 0x9de09082768df7 0x1942380c121166d))) (q (q (w 0x48459446518242 0x1c160908b548e07 0x2bf2384c1211685 0x4845d3470b8242) (w 0x1c460908b528e1b 0x32ea33cc1210cf1 0x4844c347158242 0x1cbe09088f68e57)) (q (w 0x32fa3a1c12118d9 0x48457d47498242 0x1d7e0908cce8e9b 0x27ba336c1210cd9) (w 0x4844e047658242 0x80e09082028ed3 0x31423bfc1211509 0x4844a347838242)))) (q (q (q (w 0x1e4e0908b1e8f23 0x20f23cbc12110d1 0x4842c9479b8242 0x6fe09081be8b27) (w 0x313a3d6c1211931 0x4842be47b18242 0x1eee0908c6a8afb 0x158a0e7c121039d)) (q (w 0x48451045638242 0xd3e090834e8f83 0x194a2aec1210ab9 0x4842d146538242) (w 0x1f1609088b08b47 0xa522afc1210abd 0x48433b42958242 0x1f3609087da8cef))) (q (q (w 0x171a3e8c1211201 0x4840d445c78242 0x50e09081428353 0x1a07cc12101f1) (w 0x4840a840078242 0x9be090826e82a3 0x351a009c1210025 0x28c0e041218242)) (q (w 0x1f6e2d780408fab 0x1f7e61284bd1289 0x1ec23f1c5990f31 0x16742ea87c1050a) (w 0x16a3d8c3a102ea 0x11b44f2405b9576 0x27b400a801b0566 0x9c4298848b072e)))))) (q (q (q (q (q (w 0x243429e8541180a 0x8243aa401b89de 0x3843cf801b04e3 0x1f8c3cc86e70f1a) (w 0x1fac290878a8fd7 0x18a4049861c8fd7 0x144c24c84e70f3e 0x1ef449881ad0f16)) (q (w 0x1fb62f984bf183e 0x1faa3f8c2d70edd 0x1e543f883f90fda 0x124c256871d0822) (w 0x9e23f5c7990fc6 0x302c0f8828f12c6 0x6c290879f0f16 0x1ce419b8c6f03ee))) (q (q (w 0x1e74483889d0f12 0x1b9c3c687f10fd6 0x12b438e83f90fc6 0x1e6424984110f2a) (w 0x1fce34b86a68fd7 0x243c00f84c707b2 0x31bc0fb8a270a82 0x2d2c3c4876f0e72)) (q (w 0x1e344838b7d113a 0x277a3fdc7990fc6 0x6e41cf85d9050a 0x3843c582b11936) (w 0x13c427784e90f3e 0x1504298801f072e 0x1b9c3c6853d144e 0x1fb413887990fc6)))) (q (q (q (w 0x1e641fc87fb0f3a 0x1e7c277839689d3 0x14f439c8bf10a62 0x84406c80db0f16) (w 0x1e74274876f0a42 0x1e3425883f90ff6 0x124c3cc87e30dce 0x28744fe44e9822a)) (q (w 0x9c43cc47fb96f2 0x12c427487ea8fff 0x13a608a84850f2a 0x18e448c8ac9170d) (w 0x3843cf8b8d0eaa 0x1e3451387f1104e 0x6b43cc87e3094a 0x150406789310f16))) (q (q (w 0x9c424087e30f32 0x1fb43ca42718f32 0x23a42a083d109d2 0x1ffc3cc87e3094a) (w 0x1fc2138c27109d3 0x1ce427480cf01e2 0x9c63cc87e304e2 0x1fea274cd3d05a9)) (q (w 0x17cc39c87bd0682 0x1ef6290878b04e2 0xde44b181d30c45 0x4c3cf86291816) (w 0x1ef419a814d02fa 0x1dbc290878b09d2 0x33c08a86e70f1a 0x74e10b800c82fb))))) (q (q (q (q (w 0x13a60758311026d 0x1ef6075859105cd 0x81c14e82ab0dc1 0x1540b88c9d139e) (w 0x12a4316429d8456 0x134431c86b48fc7 0x7340f0809c89a3 0x541ff80cc839b)) (q (w 0x9342a085d916da 0x3362cc8209055a 0x176c1ec86670e19 0x119c232846d002a) (w 0x17641268a070a82 0x8242cc80cd02c2 0x1a6436643ff855a 0x119400a85c107b2))) (q (q (w 0x2ab4297854108ce 0x3342ec85d5049a 0x2b0415682090b32 0x64e0c985028c73) (w 0x1a6611083ed0089 0xca235ac4d90c05 0x164c5fc470d86ee 0x1fb63d883988fd7)) (q (w 0x1552003c34d000d 0x12412647f187de 0x165c37940498572 0x1fee27984eb13d2) (w 0xb623ffc4bd0c05 0x492401c021003e 0x1c4c2af412584ba 0x280a12ec7c90fb2)))) (q (q (q (w 0x30c04e480980a2 0x20362b6813c9017 0x34408f819d0e09 0x6a611181a90dd2) (w 0x3b43658219127d 0x1a7c2b040ed972a 0x40c07f86410dc2 0x46c3ea811c8ac3)) (q (w 0x182c65c83288dc3 0x6d42e387348e0b 0x1cdc15d83a10376 0x7dc0758c84836b) (w 0x14c15a824d0e2e 0xaee39e8735153a 0xd6447680a90735 0x6d439e82bb0e72))) (q (q (w 0x13bc5ac41b58e7a 0x48e27781230577 0x48c3eac72b1609 0x1b6c277810305e6) (w 0xd641b4836b092e 0x203e24b84ef091a 0x1d343cd80210091 0x277c2888407086e)) (q (w 0xbd414182230f22 0x17b42f58107020a 0x2324246861b11ba 0x125c36d873f101e) (w 0x10f42ec402189de 0xfcc288869d0d4a 0x17b42f5848b13be 0x125c65a88c90576))))))) (q (q (q (q (q (q (w 0x1442024c07f09de 0x10dc268407f8156 0x1245b481b1080e 0x277c28885151852) (w 0xbd4141848b0aa6 0x17ac246810711ba 0x17b46218cb50c36 0x12627784971192)) (q (w 0x1e4402b80030461 0x19243418437080e 0x1964044838d0e9a 0x154c4ef85110092) (w 0x17ac17a848b0506 0x237408381050bda 0x32d424688c90c36 0x348427784971886))) (q (q (w 0xce419f87a08007 0x123417987608093 0x8c600184ef092e 0x10de2ed85511569) (w 0x12322a8c4ef0916 0x154459a82ef85de 0x125c15d8ce08bdb 0x10f42b2468389de)) (q (w 0xda41b5874d071a 0x13bc6698cb50006 0xa543ea469d892e 0xe342778cd3196a) (w 0x1fc289438d89de 0x1e46441871880ff 0x162439d83410c15 0x1cf21b8c58906e2)))) (q (q (q (w 0xdc43d0852b0c12 0x14542ec81b10b12 0xaec03f846d097e 0xd64277860d071a) (w 0xc1b4836b06c6 0x6c624b8d210462 0x27b2118c4490855 0x13bc245807f1716)) (q (w 0x2e8420b871a86e3 0x16244c684cb0e6e 0x1e1424b808b1126 0x17b2224c3e10362) (w 0xc27784970456 0xfda304c7530bdb 0x22c2248893097e 0x11260d887850c12))) (q (q (w 0x2c6c15d85950de5 0x2ad461884c1098e 0xc1b4836b092e 0x1e1422487810bc6) (w 0x11263ba86e30362 0x2c6c15d859d0de5 0x159426084c7156a 0x1e142f184490eee)) (q (w 0xdac24b87750dc6 0x11260d8800306d2 0x1a0c58585950ecd 0x31bc15d81f70de6) (w 0x125c26084c71466 0x1656001836906d6 0xc44304c99d0e61 0xd2c2ca87c70786))))) (q (q (q (q (w 0x32d40d8800306b2 0x13bc582819b19a6 0x8439a4595892e 0x6dc51940218b2a) (w 0xc4426084c70e3e 0x843d087b30786 0xdac1b183590696 0x334c65a81b10006)) (q (w 0x125c2778b050336 0x6de55b87a08043 0x6de0db833112a9 0x6dc2b285b30041) (w 0xc308836306b2 0x8630681b10a0e 0x175c2e982bb0d39 0x845cc8467156a))) (q (q (w 0xc441df4021892e 0x1d5c67c8734877f 0x16565ce80208a0f 0x33c075891b0e61) (w 0x6c42ca876b05ca 0xcc41b645958042 0x840d8800306b2 0x1ecc265856486db)) (q (w 0x6c4001836306da 0x6b45fb436d8042 0xc44398876b0206 0xd6424b8b9d0f8e) (w 0x8601081b10006 0x86010836d0b29 0x27b42a885531669 0x13bc177836906d6)))) (q (q (q (w 0x1fc010848b06db 0xc24b84ef0892 0x1846198867c8b2b 0x2f1c3e387b30e62) (w 0x13bc28981ad0b2a 0x6c4001836306b2 0x1cc22cac449092e 0x1a0e06780eb17d2)) (q (w 0x40c2f68165141d 0xb9418887310ed6 0x1f1c3d983310d06 0x13bc24b85950996) (w 0xda41b5836306b2 0x112401081b10006 0x124417781e28b2b 0x1dac398810302ca))) (q (q (w 0x1ecc3a78cf90622 0x12420f1c4970f8e 0x13bc081816506da 0x124634f86a682cb) (w 0x178421b857b07e6 0xdb403f84c70982 0x32d42f184490042 0x125c5e3800305de)) (q (w 0x2fc39e436d89de 0x34ac10b89a2817f 0x131c0918b1a886f 0x183c21b872d1862) (w 0x2fc188871f0e2e 0x1ff44af82f30f22 0x334c5e3816506da 0x78c0db8497196a)))))) (q (q (q (q (q (w 0x6c422480210b2a 0xc1ac836306d6 0x33e438b416589de 0x6dc49744378e3e) (w 0x40c1b687fc8af7 0x78c0b2857b086e 0xd8c1ac84ef092e 0x840d8800306d6)) (q (w 0x1822010c5950892 0x59624b81b109de 0xd6438c81230719 0x348424b836906d6) (w 0x48e0018cf305e6 0xafc09185510bc1 0x8424b81650bc6 0x1fc39585128247))) (q (q (w 0xb4c102876a80ff 0x59601082bf0362 0x108c33581cb01bd 0xb54470801d0aea) (w 0x1fc26384c105a6 0x4540b28bc7173a 0xafc0c88a910246 0xdac1b481b10042)) (q (w 0x125c277800306b2 0x26343a7400385d6 0x33c45e84bf097a 0x224c0fb85891146) (w 0x1d3a03fc08b02b6 0x544566416599b2 0x113c39e81b506b2 0x1d120a8c6db0c06)))) (q (q (q (w 0x218c0a841b18b52 0x1fc3a08165097a 0x54608a80030956 0x59622881dd0e75) (w 0x6d625e844f0c0d 0x5440e5c9750e95 0x122430a41518b6e 0x156c2ab88530bb6)) (q (w 0x113c0b241e38456 0x13c06f4165897a 0x19845fa88a30492 0x41450986f10c82) (w 0xbd44a5836b06d2 0xafc08a86db0e7e 0x5440f1807f0e82 0x13e00184ab0396))) (q (q (w 0x10742c684cf1319 0x1bc206fc6950a6e 0x185427a80df0016 0x1d0429c86db0c2e) (w 0x72c0a881e300fe 0x88c2ed80030956 0x2b8439e400b809e 0x178203fc165009f)) (q (w 0x1fc3a785e30016 0x2e39a82bf0006 0x4da03fcbb50e9d 0xe4c0ca8c8b095e) (w 0xa2c0758c7b05c2 0x77c22783c30792 0x1834175833f0622 0x2c39b807f0006))))) (q (q (q (q (w 0x3332005c735009e 0x196c58d89ed009a 0xa0c27d84f5073a 0x23bc17d848d0aa6) (w 0x1b6c39f83590df2 0x2c38b8103093e 0x1340da873c809b 0x236c39d80030672)) (q (w 0x1fc00587170206 0x17dc21c83da809b 0x1d043a784070bc6 0x47c0ad81650156) (w 0x25d4028822b0e96 0xc9c34d87030e6a 0x252c39f81f703d2 0xda437080db0e7a))) (q (q (w 0x127c56689a906d6 0x1c5c00186db0206 0xb4c02687370016 0x2e0268737057e) (w 0x32015c02b0c61 0x1394698404d87c6 0x12f4305404f8856 0x2ae3f486d880ff)) (q (w 0x4f409a830f0225 0x12145f0808d0176 0x54648387ae81bf 0x2b8a0b2c4b91009) (w 0x12ac09e41958936 0x141405041cb83be 0x7a62f78ab483c7 0x12aa111c37d060d)))) (q (q (q (w 0x21143d5428b9256 0xc1e44e880485f7 0xc7618e85dd0645 0x16f2191c49b0971) (w 0x7dc36a436983ee 0xdb618680eb05ce 0x12ac25e85770909 0xe36154892b06fb)) (q (w 0x1121b6c36d0ed9 0x12a4303439387ea 0xf8e6718302873b 0x2d9c35281010d75) (w 0x12741f78cf7091e 0x1396115894a8873 0x2ec227ac2190019 0xca40a381f10a06))) (q (q (w 0x6f430d44fb8656 0x16fc114835b1766 0x10440268484837b 0x7dc4f5404d897a) (w 0x12de06784b68a0b 0xb0c16288031839 0x14de1698b73164e 0x2e8c2a8c0971299)) (q (w 0x2b6c42045538222 0x1e9c58e86a68af7 0x16242bd4595968e 0x16522bdc5e90bee) (w 0x24420c459582ba 0x6241e04091843e 0x16f619f8a4c8313 0x922165c2cb18a5)))))))) (q (q (q (q (q (q (w 0x1a9a2dfc011003a 0x4322f0c5e50bce 0x14b42e045ed89ce 0x174a304c53b1552) (w 0x183e2c485430fb6 0x57a06fc0df0a3d 0xfbc1c7860f051e 0x15320afc3d10802)) (q (w 0x3c42b7438f8b5a 0x183e2548c248b5b 0xbe40e080d70351 0x4741638a79138e) (w 0x1614022411d823e 0xe7626a839c8353 0xb1c2fb859b037d 0x6120dfc5e9069a))) (q (q (w 0x5e607f817909e6 0x34ca2cdccad0495 0xd5441746618376 0xe7a117c82b045e) (w 0x2622335c1a706ae 0x30ec242468386aa 0xe0428186228d2b 0x184406469b812e)) (q (w 0xbe2030c31101d6 0x24d2177cab905de 0x6b4493469d8996 0x12bc0ef813c8d4f) (w 0x6941b581788d77 0x187c1c1850282f3 0x146c0b6436b8c3a 0x1c0e222844b090a)))) (q (q (q (w 0x219427180f11432 0x11ac2ec479190ee 0x1f0c06782d68fab 0x1dcc50c8b790e06) (w 0x21942c484e30f22 0x3343ac470390ee 0x1c0c50e87c30fb7 0x1d62381c4e3036a)) (q (w 0x119c3f4c5d9055a 0x1ff638188650b12 0xe4a0bec17d0e39 0x5f43b68b190292) (w 0x174c15685af107e 0x33c16883f90bb2 0x1c0c432858908ce 0x3407287fd17e2))) (q (q (w 0x96c0a5480381de 0x5b40b581c50ad2 0xb61fc84e3005a 0x1d5c3aa89f90ed9) (w 0x8e4022846713aa 0x244c0998097061e 0x242a580230296 0x7440b485810b12)) (q (w 0x13e41d689aa8013 0x2d4058814b0642 0x24006807b011a 0x12c431381d102d2) (w 0x16ac016848507ea 0xfe445a8bf109c6 0x121431384b08013 0x8e27184450896))))) (q (q (q (q (w 0x24016c4e31a29 0x200c43283f90046 0x1df2004c7fd0e06 0x82457340238892) (w 0x1ee38d87810ea6 0x119c2ec82ad0ec5 0x2d60fb8ae68163 0x2c42cc82e90ece)) (q (w 0x1c62058c2710042 0x1b5c396871d07fe 0x1ec5d580f10162 0x2eac31c827080f7) (w 0x1db43c388150e66 0xb203dcbf100f6 0x1c0c03d80b196f2 0x10203dc7fd0012))) (q (q (w 0x1e1c5e785810ae2 0x2fc42e1804f10ca 0xfe41fa80e503a2 0x1ff4004807b0162) (w 0x21343ac40098e06 0xcec3d082c100f7 0x4ce1a083430ee6 0xa7c18f817b0c79)) (q (w 0xb0421082550be2 0x26099800882d3 0x149a011c0230edd 0x545af417b89ce) (w 0x2d7a11cc5bb08ca 0x8e42ec425588ca 0x25440fe8b250baa 0x16641ff80cd0716)))) (q (q (q (w 0x2f0c3d74239855a 0x33ec3be429f908a 0x2dc43d7429f853e 0xdcc5d181f2863f) (w 0x200420b8271043e 0x162416b872d102a 0x2fc4422831f0cba 0x2ebc00d431f9046)) (q (w 0x1dd43718a350b32 0xc7c3be871b0f02 0x33c07880ef001a 0x2b3c13c401b9046) (w 0x5ac0a585c90652 0x21940e283af0896 0x8d400d8485009e 0xf7416d842709c6))) (q (q (w 0x6e45a81b517e2 0x1df451a84490edd 0x2004091879882d7 0xf8c0b58bc3102a) (w 0x2de41de83af125a 0x13e5f88427009e 0x2de422180350825 0x13c410847d10ca)) (q (w 0xb6c1ee81b5116a 0x7a62db81e8809f 0x14f200dc04f0035 0x2dec06980db0d7e) (w 0x16243e182d70422 0x1bbc216886516f2 0x8d6018852a809f 0xc7e11a804f0ee5)))))) (q (q (q (q (w 0x33c2c482d70f85 0x12144328b790ee6 0x109c27184110f22 0xea451a432187ba) (w 0xc7c3c58003009e 0x1c843df88770642 0x6e00482db0036 0xc027c6390eb1)) (q (w 0x8d43c542db8f7e 0xb6e05887c305b6 0x322413883110e39 0x48c394431f9756) (w 0x1db2190c7330247 0xffa1d4c8150c72 0xc40087630dfe 0x2fc418f83a98752))) (q (q (w 0xea216dc0b105b6 0xea600d802d17e2 0x33c42282d70f5d 0x52410d81f485af) (w 0x28d43b885ef053e 0x160c006841905ae 0x33c43285890b56 0xb4072817d01de)) (q (w 0x5f615988e281df 0x288c1b28a2913da 0x17bc24b84ef0916 0x86e51a87710efa) (w 0x8841c58bcb0ead 0x2f0c1e8848504f2 0x1d9a13cc4e316f6 0xa7e3d782c1109a)))) (q (w 0x315a10dc21b04f2 0x9c438e83ad095a 0x86c20c8329000a 0x21942c185810b12) (w 0xb407788650b56 0xb6c00d80090752 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46196027622608640075604737008626434057),(1,69825498636343),(2,636377652167236502317402169408),(3,2435262984144724336646),(4,139098757603392),(5,702631366697082908),(6,1327236),(9,314466088864870721826681200646),(11,1031434828942581862),(12,663568504858282274705457250320),(13,9334975849734180413504),(16,572010484828921908),(17,819754096751550516),(19,15638003815),(20,1026932878649893001),(21,869294244422066309),(22,1139536613497864349),(24,140200014946461),(26,15638233191),(31,139654017171559),(32,130857454583910),(33,130857454321766),(34,130855172620390),(36,1139514621720789050),(38,1139521217516175456),(39,864760404466204727),(43,9740061028098951421956),(44,9740205143287027277828),(45,22972247214594934089785348),(46,7969822190145161535621),(48,65289410719601852236898449),(49,88520887705732),(50,900819991166787716),(51,109961364447364),(52,109961364504713),(56,42334419189789),(57,32039855021072293331976208),(61,105557411668018),(63,139104060145760),(67,100067236438119),(68,1823983139865886726),(69,128108474212454),(72,7121289991998452146337),(73,140203773485158),(74,140203772993638),(76,56631426015279),(77,68726725124125),(78,11678236816),(80,8191345279406278180960),(85,20937125941655522712030134606579761158),(87,8389263401),(88,139103590383773),(89,28110772063615235758661640),(90,90714608574489),(95,9298023757608678400028),(99,869295345544495252),(100,131407277252710),(101,69827377872958),(102,6778781737),(111,5192841617441487021953610480255072),(112,1148557007965921461),(116,1031445275443667077),(118,628942758081436107518057357438),(122,810731505810702365),(124,10967246616609904724455967296334217222),(132,69825498456095),(133,84023517550922875531362322),(134,56631157776457),(136,10604445847),(137,12215107735),(142,1070555559890055266666592121752667925910716422),(144,14610384314612012646466),(145,684616968858689560),(146,1058449279075770524),(148,29319845722903629657219089),(153,139100905775168),(161,562986241667440668),(162,572010482949677085),(164,100616522457190),(167,3556974597),(168,125356808839268),(170,100617059360870),(173,125907571605606),(174,8389238813),(175,42373909298937438680970436256530563145),(176,69822679736361),(177,125357210992677),(178,623977397139614287798200893513),(180,2170381253509525752884017812783108),(181,77682818782495316246003764),(184,3800358072196287201305),(187,2751774756),(188,572010482681241625),(189,9445723872017259429983),(190,7248551953),(192,427876053152079903),(195,139103590326429),(196,77378373754336014710923415),(197,83567246295064),(199,869299194237894807),(200,138546988474418),(201,14966546529),(202,56630687899670),(203,7969822202239789465736),(204,6051266212743170449463),(212,1058454775560192102),(216,9335119983066949582876),(218,139101174464608),(219,851279839670779932),(222,572013781887344681),(223,4611983291740882132998),(224,237703832053155936910962720774),(225,3246771088105553420296),(227,563003284097572889),(229,7121271958905895845984),(230,106114550341728),(231,2089328376143321511229624991162374),(233,125906229436548),(235,396364600461156377),(236,106113677893728),(238,3959857193),(239,106113677860960),(240,106113677795424),(241,76774907085813264256581728),(242,8781695070277611102244),(244,572013784035156027),(245,314456719652852702304954155014),(246,56628808589347),(249,7010609527556194721942),(254,59380406231075),(257,250083837167232510801697964038),(266,454917443333562373),(271,869298094726373530),(273,7121271975399778410649),(279,56629211357231),(280,15906717917),(281,10847144912193109418018),(282,9482491245632626597985),(283,869295343665283174),(284,38387158363458661385576454),(285,7010609527556194615399),(286,855784545454309478),(287,1031425481885515816),(290,139103590490214),(297,14622846728855224093293410681459212292),(298,16949624540557281166433232603933065220),(301,1058452027922145455),(302,9371810749850528964637),(311,38388006895668355785957382),(315,20272937941218944191049868701333684247),(316,5132038949937957789846555146887221),(325,977365236141391901),(327,12215214247),(328,103366643687583),(329,11476983911),(330,314466089676631054858930331654),(331,1044943977416269926),(334,31132533376979277571104791),(335,125356808634421),(349,4685909892270431543313),(356,1044943977483362406),(357,30239120072723),(358,32439150026777),(363,1026922979621961781),(365,77682818809517467792842816),(367,105564190449728),(374,1024122),(375,28413003779744165188018198),(376,463909248217538583),(381,102260353179668),(387,138544975364125),(398,34088820228122),(399,76472970675217151277408310),(400,1143997874745827352),(401,6789226047682825085001),(403,123615100264523036400721926),(406,869295344202227814),(423,2435262984144589889542),(431,14610105065593773359110),(435,105007722864672),(436,108312969183333),(437,1153061708312879201),(438,9371770247692332023873),(440,314467601165969492718054129694),(442,3246811620502199779345),(443,106115691405456),(445,106115691372688),(446,9334795684306259968096),(450,842273747377504358),(451,846779546565075101),(453,6778331174),(454,626447534045895734545518764061),(455,9298212981370191904932),(456,828762947690102886),(457,130855306838118),(459,16949563710664164343975340509948329988),(462,1148557005818142816),(469,828762947690086502),(476,2751668229),(479,58337681405930114869600409),(489,837725059920863261),(490,396351403905458184),(491,65288783480761550248288401),(492,1459208065542299652),(493,1459221259950268420),(495,7010609527556261994599),(498,1044961021121560709),(501,69825498669118),(504,179226167279687),(505,179227241021511),(506,1638599),(507,130300651741276),(509,1810557),(511,572012681704579078),(517,125907571744870),(520,14564270176),(524,869298094726373546),(529,1837526928123854914),(530,1139516821349032090),(532,436899747295633425),(533,1917132),(538,1026926280371396672),(539,6789217054224445308952),(540,20937491124075077819245240001363460121),(541,55530504978468),(543,486439892214480938),(547,869294244891959449),(550,8744815140217402433577),(551,141304224292960),(552,1153060607593291963),(553,16040419431),(554,141304358510688),(555,60476360892425),(556,3800466176732373262404),(557,436899746289295389),(558,827445),(560,105565599539264),(564,10884146518071693852718),(567,12396644407632368042000),(568,114912724066400),(569,114912723607648),(570,65289410742128094764662880),(571,114912656949392),(573,1031424932129742981),(575,140754468831429),(577,129757741351061),(584,1472735358306844738),(588,4685909894469454659609),(593,436889300727308313),(596,141304359002208),(597,14563876960),(599,119310501748832),(603,1031443075413286933),(604,55617339782617703163551817),(606,16980353120),(610,35737685008409),(616,37480611536681379310354460),(617,14832738400),(618,139103053258848),(619,14832345184),(620,139103053652064),(621,1062975419630133268),(622,141302211256416),(626,463901001746030614),(628,7969862734087149789334),(630,9445881488110492541084),(634,125906229436578),(635,8032096675049588280127517135863814),(636,1058450378654703779),(637,77076031609960164874231905),(638,7382859817),(639,40135731519513),(640,140202699120736),(641,14966571105),(642,91820294217736),(643,828761841131126812),(644,1153060607593242805),(652,122610378874976),(653,141301808111712),(654,15705120965),(655,9445723876418527690848),(656,6510092313),(657,141304157175905),(658,77378373745328265633202329),(659,9445732885816805687392),(660,1139541013222129728),(661,141304291393633),(663,7181475881),(667,454903148340084742),(671,454903148340125702),(674,3579064696205866115094),(679,4686022487209253994527),(680,8633932013240480686234),(681,8633932013240480628887),(686,1785032804316388012980512137314308),(687,4611983291740613484550),(688,140208299562163932339147103056662091579396),(689,37782916656944898505940998),(690,572010485164728393),(691,131403519107230),(693,12148031637),(694,106114550341785),(695,125906699329684),(699,13221798050),(700,7181492294),(701,1031432075196457013),(702,14610384315711524388930),(703,58830785101883),(712,15369412773),(713,1837537374759501890),(714,4611983285142604193798),(717,79791760641907464358526992),(721,163427732185800990100757389318),(726,125906699329693),(730,18444864046566870888793636277804122116),(734,1139516820879220884),(735,22542538678277),(736,13503584176538450182190),(737,139101174407321),(738,572004985391734809),(739,29016617986197853716054040),(740,1144045712897966267),(741,1153060605781303405),(752,1783494180170465346),(758,122602459422793),(762,869298094726135952),(772,110621361574204083337199662),(775,1148557008569999456),(776,106115422920857),(789,77379369959587935748825184),(790,140754468438112),(791,1153060605781254240),(792,106115020128413),(793,328798509677707289),(794,139101174407264),(795,14351864145614343290884),(796,69276010995753),(797,14499438098204019703812),(799,14647012050793696116740),(800,1783450743219552262),(801,1806001730732261442),(802,15089733908562725355524),(803,1841997538375368710),(806,3252489),(807,3350793),(808,188180789725234124029280960516),(809,37783027526586366589157422),(810,35738087776304),(811,3350797),(812,1751925545827958790),(813,1765436344710070278),(814,139104060137629),(815,1805968741356404742),(816,436899747295928337),(817,2231320101671632279791634856673286),(818,163418362088262686699541282820),(819,3219781),(820,6912868399),(821,436884901674221599),(822,29016618026720353885290502),(823,3252503),(824,810731499770159128),(825,3350807),(826,59380406312996),(827,14610393299266446688262),(828,237698391407338813264566026246),(829,14647012061239056580612),(830,106115490029721),(832,3252519),(833,499935296457424943),(834,1450143),(835,3219755),(837,9334921799939165478936),(838,9335119975917507018939),(839,3350847),(840,6778552373),(842,990910678431096885),(843,3252549),(844,130848729391143),(845,9445881514499107053665),(846,4612122915975123410969),(847,3252551),(849,1139516820879220900),(850,1769972933713297474),(851,436899746289000473),(852,32040076413534073833144348),(853,68727664812061),(858,1153060608667132000),(859,10872717379),(861,60755643707594021924831328),(864,11207614505),(865,109962035494984),(866,10872717352),(869,139648849444990),(871,129757741654118),(872,125355198283876),(873,89070911914012),(874,828762941112524836),(876,311979932621640291905047756806),(878,10872717398),(880,15952520959934340604227994461585702918),(882,1783494179163750429),(884,163424709428498565612926271492),(886,262470491963644309505084358662),(888,14462819345579271913478),(889,2576133444032019622832671102844934),(891,215421515808933400127878594564),(892,396364600662482969),(893,311980235037580650697946431494),(894,100066430844982),(896,2150175605558333572413412574887942),(897,1139514070354624576),(898,76472675513805023346032652),(900,14610384323408709820482),(901,2576121064631110260203554825437190),(902,869298094726267024),(904,163424709797464981081071755273),(906,14610114065644726231046),(915,3800425643785031442457),(917,158470228893074475671022075910),(919,158475367750253137817556353030),(929,15089873537195483340806),(930,128656551936028),(932,38385830035745321546653702),(934,314473947251642101741538902022),(943,309507981847180723676059508742),(944,69825901346854),(946,2535541388027715310468410349305862),(948,309512213456488770397886726150),(956,55531847360577),(957,139103926198300),(959,14610114065644726198278),(961,14462540113055049785350),(969,2576128490155725788161253572739078),(971,255035597656455968619560566788),(973,262470491963644302907209203716),(979,14647012061240600272902),(980,436900846807654432),(982,262470491963644306756775067654),(984,4611983291741150511110),(989,30829600855720030204313616),(990,125906430894233),(992,562986240526524444),(994,237704134358433848958984093720),(998,314463368781781092510665482246),(1000,1837537375631974466),(1002,59378527240209),(1005,105559895048256),(1007,140754468773984),(1009,140204712624224),(1012,105560364679232),(1013,15053106167432769806402),(1014,562986241667497990),(1015,69217939977471082483589144),(1016,495452590436966473),(1017,1463728159052103746),(1018,15705350341),(1019,8523358267),(1020,7099155351487940967603626408411166),(1021,21103644618596734451363983749283971078),(1023,140754468831328),(1028,22542538711057),(1029,62870636657588969543925896),(1038,532542),(1039,4362559543),(1040,1630311),(1041,10201342041),(1042,3579078226250094084125),(1043,436897547534204957),(1048,495452588020785193),(1049,9334908288042853114009),(1050,16980459741),(1051,8389492795),(1052,1153060608667033781),(1055,3691421716),(1056,3959857188),(1058,3959857172),(1059,8389435433),(1060,55531981414441),(1061,6778445877),(1062,3557179433),(1063,69825901150270),(1064,14832083052),(1065,495452587550883862),(1066,842272647127736468),(1068,101167217803417),(1069,15905824827),(1070,13423018073),(1072,495452590436704297),(1074,139104060145821),(1075,35736879603737),(1078,129757741818020),(1079,35738288988192),(1081,1139516820946329748),(1083,140754468438173),(1085,267426181904570926632681062406),(1089,833265447134036008),(1090,7416419879478747119752),(1091,990910678432129177),(1093,1153060607593291957),(1094,1157564200911634496),(1096,105563988983872),(1099,98966919217204),(1102,8389402653),(1103,1148557009173881015),(1104,56631627382820),(1105,30240126828564),(1106,138546787131454),(1107,8389361723),(1108,454903697760395289),(1109,8523849829),(1111,869297544769233046),(1113,1153060607593291933),(1118,1031445275444060308),(1119,90067113599800497121017868),(1120,7416311779893550694536),(1121,68726255525917),(1123,140754468429981),(1124,572024229395619902),(1125,9371810715761507786807),(1126,1148557009039663292),(1127,1044961021121257597),(1128,139102986403949),(1129,69826236964944),(1131,12214247444),(1132,628930366259712128048461717630),(1135,495452590638030889),(1136,8523849836),(1138,59380137992209),(1140,59380540940324),(1141,85768417255452),(1142,69823350890544),(1145,1148557009039663285),(1146,1139539363417817152),(1149,869297544769216676),(1153,3691397127),(1154,1143983578275848215),(1155,1024059),(1156,463904850171019305),(1158,67627213692964),(1162,26391030734853),(1163,71636972302900499246719124),(1164,3246955742287815188500),(1165,3578997135614385790996),(1167,532512),(1168,4362412064),(1169,534845713462633787395584368676),(1170,35738288889881),(1171,53332488560672),(1172,125907840041101),(1173,53330676416541),(1175,103366442524825),(1176,6510092317),(1177,436899746289025049),(1179,463924643527991334),(1182,3691421732),(1184,671084725137514504),(1185,8389435451),(1186,1153060608197492940),(1189,30240126844950),(1191,495449290224181289),(1192,454892702644117512),(1193,68725986779165),(1195,53330676359197),(1196,680100174488068169),(1197,3247018800378709966856),(1198,69827377741886),(1199,436899197540294726),(1200,68725651185684),(1202,8523849820),(1203,68725651185705),(1204,59380138057776),(1206,3691421737),(1207,15301255205),(1208,8449473580253670703168),(1209,118782532991115391225872388),(1210,55529028624425),(1211,9445602264933595480097),(1212,163424105334474099626738761732),(1213,463904850171043881),(1214,8449455563656138006661),(1215,3247018808627597598759),(1217,9371783728252765085725),(1218,3579060193707361017881),(1221,855787295844057244),(1223,12396707466273219805200),(1224,3557105702),(1226,391843407506751513),(1227,2576168110282792601012865480335366),(1230,423386749323370521),(1231,69825901404198),(1233,89070643478552),(1234,138549337817212),(1235,34088551882790),(1236,34088551882774),(1239,1148521271623344298),(1240,14647012061241271173124),(1241,109961364119641),(1242,900819991233503286),(1243,855787295844008087),(1250,76775239001092608731848830),(1251,32439284391977),(1252,55529699614728),(1254,7248412737),(1256,30239724216328),(1258,7248412713),(1260,864726316518416407),(1261,4362584105),(1262,15905456176),(1263,262472608100405034160608231430),(1264,486411302160539665),(1265,328789163828871193),(1268,2576128492272046993798200480104454),(1270,3763460089245669244944),(1274,16039903280),(1277,572010484828979259),(1278,128656552149046),(1280,101167352037528),(1282,455617249491385008288717545480),(1283,59380406698025),(1284,128656552132660),(1285,572010484829003835),(1286,1139541013222031412),(1288,3557105684),(1289,40134926188561),(1290,48380189507591),(1291,59380406329385),(1294,1139539913710731452),(1298,69826169839664),(1299,7181475876),(1300,69827176489054),(1301,122604070322279),(1302,869299193969549478),(1303,69825901109307),(1304,15705145384),(1307,8187830322),(1309,69827175915551),(1310,35738087710761),(1312,97309530832932),(1313,2751774728),(1314,56629546836009),(1315,14905536726140376105006),(1317,56630217924649),(1318,869298094457921684),(1319,15053110678730052517934),(1320,1139514621720789020),(1321,48380659310599),(1323,102266796236867),(1324,328785315336847385),(1326,69823350923305),(1327,26391030841349),(1328,53330676531229),(1329,9372085521654668328988),(1330,743134073912107033),(1332,869298094457921700),(1335,3246811620502199762961),(1336,22542404427784),(1337,138554170245244),(1338,1148524020133961894),(1341,43985633058864),(1343,88859811120687052333850632),(1344,26391030816776),(1348,30239791325219),(1349,982944340497973623083117985798),(1350,4362313753),(1351,38387305919409498479984711),(1352,12214222855),(1353,59376379633681),(1354,68727664771149),(1355,76471642491565117270163481),(1356,3246955758233149841433),(1357,3579064697305511960584),(1358,35736879570961),(1360,463906499706937385),(1361,423386749323436063),(1362,69823350825001),(1363,386269332112014665571836854288),(1365,110621361551682785256013870),(1366,61026049794084),(1367,837769594772398143),(1368,572013781484757033),(1370,572024230268117079),(1372,391847256132993049),(1375,56628540153892),(1376,56631627276329),(1379,29140413816857),(1380,3246811622151735681029),(1381,3579064689608527888401),(1383,15704875175),(1384,215510050996295),(1385,212947450041573385342862540804),(1391,1044961021121700003),(1392,69823350890537),(1393,463919145969852438),(1394,463918595274367001),(1395,40134926172185),(1396,53330676416537),(1397,4685909894469522219088),(1398,101167217672229),(1400,7382802480),(1401,60479649685552),(1402,3578997142212260896793),(1404,69826371108955),(1407,6510092305),(1408,29140279697416),(1409,1067482317055287450),(1410,436900846807621664),(1413,125906229436456),(1414,68726725304412),(1415,3800425643785501351944),(1417,22972247214591635689095172),(1420,572016533216960585),(1421,314470320990737138909272211462),(1422,1024107),(1424,9999654948),(1425,454892702644117542),(1429,855784545655701656),(1430,1787965339506778118),(1431,3557105699),(1432,2150175607069896720337866078683142),(1433,53330676359185),(1437,35736879677476),(1438,463906499438387236),(1439,1024092),(1442,8389402701),(1443,8389353501),(1444,8389402715),(1445,68726725288027),(1446,2760969),(1447,8389042212),(1453,3800452665933491150870),(1455,2068993968221652408009572623859716),(1456,9445602264933327044641),(1457,553990587083579417),(1458,7969822201690503454856),(1460,436900846807162889),(1461,1459221259950268425),(1462,7247896585),(1463,990910678767403141),(1465,55529901039652),(1466,3557007379),(1467,1139536613295431700),(1470,8389435445),(1471,563003283292266521),(1472,4362280977),(1473,4362313745),(1474,69825901379622),(1476,869299193969320086),(1479,7248584757),(1480,7379517383582249967668),(1481,100059182440485),(1482,1031427681110368419),(1484,572013784035156041),(1486,69827377766429),(1488,990902432094724249),(1489,10403119255),(1493,106115154485405),(1494,1139515171880214682),(1498,1040509),(1499,9334921798841802350744),(1500,127558718095469),(1503,815240603197677592),(1504,684603773108674584),(1505,6913040437),(1506,8412530538214551486492),(1507,69827377872990),(1509,6778478645),(1511,7379508347242648707124),(1513,869297544769233062),(1514,1153060608600219836),(1515,572013784035041320),(1517,9334921800491270914204),(1521,139653681873022),(1522,29139809837081),(1523,436897547266080836),(1524,3579060193705750372372),(1526,109961968427140),(1528,140204712665245),(1529,59380540940329),(1531,3246955742287815188502),(1533,9371972910221762240575),(1536,1067482317055295675),(1539,1031427680908894356),(1542,21103746033111262100430231726651916292),(1543,102266795630628),(1545,4685963940414098202712),(1547,2576128492272046993798200681635846),(1548,14647012061240264728582),(1551,1139539363417735222),(1552,69822948237350),(1553,140754468577468),(1555,391847256133115929),(1558,98960409002033),(1561,906210194015870844047968247847),(1562,1771072099553774870551),(1563,869297544769232935),(1566,1144053409278304382),(1568,16980484325),(1569,4161200135),(1570,3431490758462818295878),(1571,30239120105491),(1572,1139539913710534820),(1574,11953940561512599298098),(1578,129757741490309),(1580,1139513522411446309),(1583,1153060608667033787),(1584,905319193217540233),(1586,851279839267979292),(1587,463904850170945558),(1591,102816485245085),(1592,10604470301),(1593,9298190436981158461564),(1594,53330676359193),(1595,6913040425),(1596,35738087776297),(1597,1139513522411446420),(1598,463924642386845731),(1600,463897153052680200),(1601,846777347407552660),(1602,824258248618221716),(1603,4362526767),(1607,7382818883),(1609,14832099453),(1613,7382802497),(1614,328789163828887577),(1615,3221561351),(1616,1139513522210029724),(1617,91812442480676),(1618,1144016568389640233),(1619,7248584771),(1621,69827377504318),(1623,1135012663509033001),(1624,6913015815),(1625,810717758425038870),(1626,69825498644547),(1627,1135033012326801532),(1633,12215050385),(1634,8744783623816171970716),(1636,7969714099905478328343),(1638,118779397026608461018873860),(1640,3556974611),(1641,51682952798215),(1642,7379400247656378327068),(1643,532487),(1644,8389042217),(1652,139103590375581),(1653,69825901379654),(1655,35736879603729),(1656,9999654953),(1657,69825498636310),(1659,418884799030812742),(1660,102816686710941),(1662,815240603466113052),(1663,48383880929287),(1664,1134975279509479447),(1665,1139513522411446436),(1666,8523358263),(1669,9298059802902398820449),(1672,391847256401567769),(1673,55529297059881),(1676,8412165691662844444697),(1681,1139540462862295221),(1684,16040419495),(1686,16040960204),(1687,140754468855996),(1691,4501424438782214946858),(1694,102266795630643),(1697,436887651258654745),(1700,109957673058371),(1701,138554371817693),(1702,30240126771225),(1704,855785096552423587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471845 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c4d782d704f1 0x13c3e188650b12 0x1f0c2d585810b06 0xb4306801b10ca) (w 0xb6c00287730a56 0x1643b87030036 0x1bd447482390eb9 0x2fc43f382110b32)) (q (w 0xc7c1ff875c8037 0x1f9c37a801b0eee 0x6d405887e117e2 0x4cc00480050f72) (w 0xeac63b8758800b 0x6c4ec878a8037 0x6b4252811b01ee 0x14ac3ed401b911a))) (q (q (w 0x1439e801b0c1a 0x3ac07988910e42 0x11743b980cf05ba 0x1bc59883968037) (w 0x9cc21d872104a2 0xab44f084ad04da 0x14c41e88759090a 0x23a429e8541144e)) (q (w 0x1bbc1fc87bf092e 0x14e40b185990f6e 0x119c2cc87e8805b 0x1cf43ed802d0f72) (w 0xffc31c402d800a 0x12400d802c809f 0x6e300845d0ee6 0x57a016c5ef0331)))) (q (q (q (w 0xb43e4888d08ce 0x343dc83f50936 0x1efc3fa83e107d2 0xb617585910a9a) (w 0x9c0a481a903e9 0xf841f4800d07ea 0x16442a4854d0fea 0x124016878b00df)) (q (w 0x2f943ac402d8bfe 0x177c03d40ef8e42 0x13da03dc3ef19d6 0x118c2c786150502) (w 0x17542ee861700a6 0x26442d7824d0bae 0x1e9c10282ad109a 0x1ec0a48759008a))) (q (q (w 0x3bc25580e91122 0x126c3db86ef052a 0x163c2e040538ee6 0x1b242eb85d90506) (w 0x1d643d382ad1322 0x1ee3b987b70dde 0x2f9c1e880270a8d 0x119c24d807b07de)) (q (w 0xfd4029888d0f72 0x1ee42ff86010f7e 0x14e3c5873d005a 0xf8445e82df0a99) (w 0x1ec25680ee80f7 0x14c4b6875880f7 0x1f0c016877300f6 0x1cf430085ff0036))))) (q (q (q (q (w 0x2fb409c401b800a 0x16443b9402d826e 0x11fc2a681f7127a 0x180a029c5290c02) (w 0x14a4029807b8036 0x177410782d280a7 0x3be2be85f70cf6 0x1452099c4370e35)) (q (w 0x13ac57c41378966 0x4de09b85168273 0x41e31f81070c81 0x57e29685990a75) (w 0x6661e587f307b5 0x12420d4c00b0e8d 0xdc41f984c90986 0x16cc2dd85b70916))) (q (q (w 0x113c1e142118c26 0x86e19f831103be 0x8e6314837909d9 0x1cda128c69f0c81) (w 0x9c625f84cb1742 0x1ffa13cc3ef0ef9 0x8945c242d7941a 0xcd40da42258a6a)) (q (w 0xc7e24f877c85b7 0x2d2a1b2c4c71529 0x1d921b8c4c11826 0xea65a48c87168a) (w 0x1ae41d4855f099d 0x1b8c3ba8b1d0c86 0x12d417643ad8ee6 0x10c42d289cc875f)))) (q (q (q (w 0x2cfc3b983af075a 0xebe15887ec875b 0x126c2ed897f126d 0x26c21143dd87de) (w 0x19b43238b470b26 0x26e1cc82af163a 0x621f1c4f11545 0xf8c1b7808104f6)) (q (w 0x131c21186570d1e 0x665a58b1d0bfa 0x17521b7c5330afd 0x1fac38043f38b3a) (w 0x104e58e87d10bce 0x1b2a118c2311179 0x2dac20044178432 0x2a3c5224401880a))) (q (q (w 0x13cc331853313d2 0x119c236846509de 0xf8c56844218b6e 0x17ac3a685550d4a) (w 0x186c30a82290bb6 0x119409c84210ec2 0x108e2db846708da 0x9f62ec827d0ba5)) (q (w 0x109e17182df05c9 0x1df43ca89750ec5 0x24ac38b44379002 0x8e221dc2b10a42) (w 0xabc1014239866a 0xd4c38f83390e36 0xe84084839b06b6 0xabe0d986d70e46)))))) (q (q (q (q (q (w 0x1cca224c9fb0e51 0x53421d42af855e 0x1c6c0f5871e88c7 0x118c38b8343118e) (w 0xe5429586d70e46 0x2f5441a41eb8c1a 0x14ac0f584638c0e 0x1cc20f5c60d072a)) (q (w 0x7ae0f5847d976a 0x121223fc4b30d51 0x1c62248c4e301e2 0x117438d44b1819a) (w 0x12c4620872c8967 0x1c7c1a9818a8963 0x62e25e84b11a46 0x168c38a81ff1831))) (q (q (w 0xd4c38f865d0e2e 0x1c8c40e891f06b6 0x62c38d84b10dae 0xd6c655418b88fa) (w 0x1f443a183a088fb 0x9be23e85e304de 0x11f60c586d70e46 0x12c6303868d0c09)) (q (w 0x12c415781eb0e59 0x231c38b8a610696 0x62c30683950a56 0x11220f5c47d0e62) (w 0x62c0f5871f06a6 0x86404583e483d7 0xf963078944855f 0x1f52224c45d0e59)))) (q (q (q (w 0x11cc28f447d8566 0x1ccc0c5872088e7 0x1cb20c5c4a9089e 0x62c3ef8719019a) (w 0x1ccc01887168317 0x255c0c544b583d6 0x133e14086d88983 0x12d4260c4c10e31)) (q (w 0x1c6c0ee8718896b 0x33a438b44eb896a 0x1124275871f0982 0x1c7a224c4b50e36) (w 0x8ea25ac3350d16 0x1b0438d44c19746 0x2edc5d1830b0612 0x12d438c8373043e))) (q (q (w 0x19c2275c4490e42 0x1fbc2de44f38616 0x13ac38f84f30ce2 0x112439084b50e32) (w 0x13ae2cc89d4896b 0x1c640c584f388ce 0x13de39284b50e5a 0x1854464854f0421)) (q (w 0x1ca441184ef121a 0x1c8c46687330b32 0x12fc10483f90316 0x1c6c420871e8a63) (w 0x8422a5c33f066a 0x13bc30a88c9028a 0x1c7c2f787291046 0x160c44f84190e66))))) (q (q (q (q (w 0x20d42a585310b02 0xfe4390818b0e46 0x1124002871709ee 0x8420a2c7190412) (w 0x1ca4411861907c6 0x1b5c39185bb0ff6 0x227c399421187f2 0x176c23685af0422)) (q (w 0x289c50384eb0baa 0x1438b84f70e42 0xab40c582090892 0x12ca108c5890e32) (w 0x514108860b067e 0x1c7a0a2c4490e42 0x1cb2108c71b03ba 0x2bc20a2c145096a))) (q (q (w 0x7ac3904449855a 0x514190871c8967 0x1ccc190c18b0c1a 0xdac39944b58c52) (w 0x18142c0818b0642 0x12d419f8c230856 0x156c24387288643 0x1c5a1b5c22b10a6)) (q (w 0x1c5a243c4cb0b5a 0x2c3225ac33d0d56 0x85c243854d0b12 0x12d41f0856f177e) (w 0x1c8c39481cf0e4a 0x176c46f872d0dae 0xc84398836b10c2 0x11bc32386b286d7)))) (q (q (q (w 0x175421880ad04f6 0xfe42ce8b0d0ba6 0x2f0439240ad8dae 0x156c0bf836b015a) (w 0x21842ef890905f2 0x2b611583210e62 0x17dc21e875f0265 0x20c42ed83550bf2)) (q (w 0x1b5c39181bf10c2 0x2b418b872105a2 0x316438f413385d6 0x1cc41158aa11676) (w 0x2b439083170266 0x25b438d40ad85d6 0xb2c33240ad815a 0x16fc29a86648267))) (q (q (w 0x139416a80c510c2 0x2b4a0dfc2bf0456 0x1f7a165cc9d14be 0xa94128436b8952) (w 0xf416583f101fe 0x21842ad88530a6a 0x8ac4048c47191e 0x3fc14e885281ff)) (q (w 0xf9207fc0ad0456 0x40c42942518952 0x323c07f429d8456 0x1a6a056c0ad053a) (w 0xf042b681c90ace 0x18a419f83110786 0xa7619c84b081ff 0x340c174812f0835))))))) (q (q (q (q (q (q (w 0x1f840fb804708be 0x253c59d824b0bae 0x1ebc19c8035056e 0x2b407f87c3069a) (w 0x8ac2ad83ed11be 0x1b4201ac8310696 0x31ec19481f1005e 0x1ebc02483111a06)) (q (w 0x20545fd8ab10f86 0x237c05682eb006a 0x264201ac8310696 0xd43c0812f8456) (w 0x10f4376403591be 0x17dc5a485f91666 0x5fc01c8c8f06aa 0x14cc2ed822b10a6))) (q (q (w 0xd4409883110c2 0x7dc52042cb91be 0xefe19e8447077e 0x1aac0df874b0f02) (w 0xd440982cb0f86 0x237c64780ad022a 0x176c11588530072 0xd6418834b10c2)) (q (w 0xc445ca8c550019 0x1ddc1f08270837f 0x16240df877d039e 0x1aac2fc85f7017e) (w 0x162427e41bf8be6 0x9c40b5860484e3 0x23620b5c2eb0f0a 0x91c2eb81f70846)))) (q (q (q (w 0xc445ca8c8f055a 0x25f44d242cb81fe 0x5ac1888b950596 0x8ac4298039015a) (w 0x5ae01a88310696 0x5ac3b980eb12e1 0xe464780ad037e 0x21842ed822b10a6)) (q (w 0x73c3be416b806a 0x7dc2a683e10eee 0x14c19f8271157e 0x8ac4298039191e) (w 0x11c5214035806a 0x20140e787e5110a 0xd43c287c70622 0x3dc01c8c8f015a))) (q (q (w 0x5ac176822b10a6 0x177c42688610bb6 0x193c2cd403590c2 0x175c1f8846d0d42) (w 0x2ee42e9416b95e6 0xfc41fc8467004e 0x9ec15c86470d42 0x1fe428a41bf82d6)) (q (w 0x454154816a84f7 0xd4115855b015a 0x18fc5b486408597 0xadc176ca5f0496) (w 0xd5416581050912 0xe40bf8535006a 0x323c430855b1062 0x5aa01ac22b10a6))))) (q (q (q (q (w 0x125c11580ad022a 0xd5432382b5006a 0xfc43508357007a 0x156c01a84a1092e) (w 0x1ef20b5c8310456 0x7dc0df42b58622 0x1efc15a877d1146 0xf446f816b1002)) (q (w 0x42c062883102fe 0x156c1f886a10ce6 0x177c05681150942 0x214c01a849710c2) (w 0xb6c3b840358456 0xb6c3d240c58ee6 0x5ae15c84568217 0xff42cd8b4d131d))) (q (q (w 0xab42ad816b0bae 0xd405681150456 0x18b201ac22b1486 0xd3446540ad80a6) (w 0x1c5c081874682d7 0x82c0fd8132837f 0xbac54888451082 0x18e43c04133858e)) (q (w 0x12ac274878505ae 0x10d2105c1df08aa 0x82c3e384a9015a 0x11543e340ad85d6) (w 0x3dc056420b911a 0x8ac610890705f2 0x1e1a056c2c71542 0x2b40b5881b0436)))) (q (q (q (w 0x24241a5822b1842 0x2b60ee8907058e 0x1d442278a631165 0x3404398421b9036) (w 0x86c0df8bf10597 0xb5e4ec87208437 0x14641e2829b01f1 0x1f3c3be833f1116)) (q (w 0x62c6238103059a 0xbac54882f9138e 0x82c31182cb058e 0x3e616382f91842) (w 0xb34227862f0f0d 0x86c07c87331036 0x16bc48380ad05ae 0xbe46108aa1006a))) (q (q (w 0x24241b0834b0456 0x119c09b40ad858e 0x202441385610dda 0x2b240d6822b0b62) (w 0x1ccc3ec84a5035a 0xbe461089c7006a 0xd841758a910456 0x3e605682c71212)) (q (w 0xd42d786290c3d 0xb1c484834b026f 0x8ac17c82cb01f2 0xb5c0568953058e) (w 0xb1c11582f91542 0x174452f856081f3 0x8ac4048515160a 0xf341e785588417)))))) (q (q (q (q (q (w 0x173c61a827a8437 0x1a9435e8b4b0b9a 0x17a432d865f06ca 0x18a440285b11012) (w 0x2a8401a84a50f7e 0xbac5488c21138e 0x40c10d890906c2 0x2b411582c705f2)) (q (w 0x8ac10d820a8597 0x82c08b8a428417 0x1294165862309ce 0xbe44e380350b5e) (w 0x24241a582eb1522 0x45e11580ad058e 0x1cac05180a90495 0x4cc318871a8147))) (q (q (w 0x1c5c0fb821b0153 0x8ac1248aa10e42 0x1452105c0f9022e 0x17441b2827b1662) (w 0x9ee32f86bd0b62 0x1c845f887310bd2 0x128424b80008597 0xd7c326866f0596)) (q (w 0x2b46108035014a 0x45c05187170436 0x2a44484836101f2 0x2a844e382c705d6) (w 0x1c5a000c20b0456 0x412381f70152 0x86c55081170e42 0xbe2000c0f90456)))) (q (q (q (w 0x439982c7120a 0x1e1a000c22b1842 0x254c0998751077e 0x86c056834b1842) (w 0x5ac00081150456 0x1e1a054c2c71212 0xb1c484816b0b86 0x206c0ee822b1842)) (q (w 0x41158c210152 0x3ac5768abe8153 0x2a843c287c70622 0xaac1af40f992a6) (w 0x81c0fc863f05da 0x125c082817706c2 0x18a431184e70efa 0x271c01a85af01fe))) (q (q (w 0xd2c1758a9105f2 0x86c05682c71212 0x3fe05480010456 0x7dc0b1805305d1) (w 0x8ac07582ad048e 0x3e455080ff0ee6 0x3e6056800103ba 0x3e405f80050e79)) (q (w 0x1df2002caa1015a 0x24241a583bf0266 0x454115821b058e 0x45e24b874701ff) (w 0x22140238aed0491 0x3ac3a381cf0e82 0x2a4409987370622 0xb1c17c80f705d6))))) (q (q (q (q (w 0x45c08a822b0436 0x17a415c827a82c7 0x45409941778f0a 0x2304023824b02ee) (w 0x28c10d80f71842 0xbac5488361022a 0xefc0e88aa1138e 0xb1c17c89090696)) (q (w 0x4cc3bb40a38456 0x4cc0e780fe8267 0xd40b183bf0146 0x24241a582eb1522) (w 0x454115821b058e 0x407c8005022e 0x2a40028137015a 0x616389090696))) (q (q (w 0xd2002c3210e61 0x125c3ca40a38b6e 0x2b60c181808153 0x3e61418285134d) (w 0x34c193859301dd 0xb4c5a482d503fe 0x19ec2f040d3857e 0x9a42fb40ff8b4a)) (q (w 0x45e02a8a590496 0x29c2099c37307bd 0x20dc12b405180a2 0xcc40c4413784ce) (w 0x58e1b98bd3115e 0x5de4028ae50fc9 0x606006856b16dd 0x1cc20e7c0eb177d)))) (q (q (q (w 0x147a0bbc79d02ee 0x8ac3c6412d825a 0x104a0fcc21b0eb6 0xaa44908c870e86) (w 0x9ee25e84508417 0x2c7433d80ff0e11 0x2fa440340ef81de 0xa0e068811a81ff)) (q (w 0x85c36540fd81fa 0xf5437642ab8432 0x9042c585970e16 0x8a42eb88d30572) (w 0x16dc4cf84230272 0xdcc4bd87388483 0xa8c64042cb8696 0xb5e2c886a28547))) (q (q (w 0x1d42176c089148d 0x6ec3dd41a98352 0x30dc4c84327834e 0x5ec4ae434d861e) (w 0xde422a84ec82f7 0x1cfc36d83ae86ab 0x276c15487b0877f 0x1b6c19c874f079f)) (q (w 0x6a439c43d58e7e 0xf3c650874e8353 0xb8c079800d03e2 0x1cfc36d83d505ca) (w 0x91c2b58aec87ab 0xd2c18082210292 0xaa440f89db0e72 0x1cf439a83d50e76)))))))) (q (q (q (q (q (q (q (w 0x15d41ec860887ab 0x102c2e0874b083a 0x1540258741131e 0x1a0436686ad14fe) (w 0x1dfc04486590cce 0x1c5c5748a9d0f06 0x1ce41a98351061a 0x248432a8399147a)) (q (w 0x12e39a82b70db6 0xfd406680170e95 0x1ce40a480450e6a 0x1f8c2e487510016) (w 0x1ce200bc74705ba 0xd2c07b81bf03e6 0x5c0dc839f0236 0xb7406782b11a46))) (q (q (w 0x3ac38b8747093e 0x1cf41ea804b0e76 0x5c092877a802f 0x1cf4025873b0e9e) (w 0x328200bc3d505ba 0xce400b82e903e2 0x12c39d83bf0e9e 0x150200bc73d07aa)) (q (w 0x1de455681fd04aa 0x166427580cd009e 0x3c10c874b1936 0xac40fb82470db6) (w 0x15ac1748735001a 0xefc3a78339002e 0xf5439e804b0e76 0x12e22e874a802f)))) (q (q (q (w 0x4416281190cc9 0x934508884d1242 0x1cd415b8089840a 0x1cdc39f86db03ce) (w 0x1d4208cc73d002e 0x10ec5c0867706d6 0x3c4d88665022a 0xb6439f86db001a)) (q (w 0x1d3c16982c50586 0x1cdc0258737169e 0x4941028734824b 0x1cf400b87370232) (w 0x46625487fe802f 0x1b6c39a8b2f0111 0x22639e82b10e7e 0x49633c8b2d0c81))) (q (q (w 0x46430785a70e89 0x1cec19c88d08233 0x1d442db8a2f0baa 0x5c25e82b10232) (w 0x46604487370e7a 0x33dc35484311889 0x4641df874e837f 0x86436941198e7a)) (q (w 0x79e0448737042e 0x79c6428c750e2d 0x1cdc39e81190e6a 0x31d439e41e78112) (w 0x22439b80eb0e2e 0x79c08cc7350232 0xce41d7874e83cf 0x1cec12381f705d2))))) (q (q (q (q (w 0x1b6c1548aa10456 0x22439b80170e7e 0x4640f387390e7a 0x128420340898e6a) (w 0x804589411988ce 0x79e29e853b0426 0x7ce04485990e95 0x5c0f98bf30e69)) (q (w 0x18200bc0890e96 0x12dc16c4061811e 0x2162044c967040a 0x22439b847b03a6) (w 0x5c18784ad0e6a 0x74e2c880c68113 0x2e542a6885b036d 0x13d406341f3842e))) (q (q (w 0xe5418581f319fa 0x53c07741f3802e 0x7cc39b80ef99a2 0x1cfc36d80890e2e) (w 0x1cd2044c3e11692 0x645b1414f92da 0xad438b859d0bee 0x1ce4005814f0e6e)) (q (w 0x1cfc00b83950112 0x3354329400b920e 0x119c13e85d30802 0x17f42be84c70d2e) (w 0x1cfc00587410b3a 0x2e3a38b490a72 0x884115808b0085 0x2e475800a8033)))) (q (q (q (w 0xe5439b8907036d 0x336439a4089802e 0x241c39d40898112 0x2c00b808906aa) (w 0x2c5da87508017 0x16f45ca8cfc8017 0x22600b830b067e 0x1cda0a7c44f0ffd)) (q (w 0x317c528873b1082 0x7ce00b83950c0a 0x2a9c58281750c35 0x18a43a8813913d2) (w 0xacc13482a103e6 0x119c2e985d70b3e 0x53c39f86db0942 0xcd420c41f3802e))) (q (q (w 0x22439b81dd0e76 0x1b3c39a80350e72 0x169c2c385af002e 0x1d02100c00b0e9e) (w 0x161c2d7820103e6 0x2c3a785a70ae6 0x8060ee873483e7 0x1d4425f85650e8d)) (q (w 0x53c19a8239143a 0x2c3a785a7002e 0x23cc04481a88427 0x84c39d82010e6e) (w 0x5c005874f0b4e 0x277c0b7898a8353 0x175c09c83350596 0x1d440ee85b70e76)))))) (q (q (q (q (q (w 0x1ce4044889f0e6e 0xab412382290032 0x1b3c624873503ee 0x16140d4874107c2) (w 0x15cc2d3814f03e6 0x1d3c00b873f0db6 0x6c430540198016 0x1dec00b83350113)) (q (w 0x5be00c800b0e9e 0x1d3c00c877b0111 0x80439b40198016 0x5bc39d801914a2) (w 0x5c1ca800b0e9e 0x2802025c04b0033 0x88439c830b125e 0x1b6c39a838b07fe))) (q (q (w 0x1d2c0258737002e 0x23843a740898032 0x5c2cc8089067e 0x12c39b80190e96) (w 0x29d4110838a8113 0x1cdc00c874b002e 0x5e04487510096 0x1cd400b804f0e71)) (q (w 0x5e36d80190e96 0x664028d110f65 0x14bc0fe84690465 0x1664104838b155a) (w 0xab447485d50097 0x13c044c2090b32 0x5be40a876d0e26 0x1f220d4c1d9002d)))) (q (q (q (w 0x2f5461e41b18cfa 0x7ce0b7833f1116 0x61c00b89310fbd 0x7ce0b781f30f92) (w 0x1f240c38a8d002d 0x2f8a0c3c73302de 0xcfc50e860b0b52 0x3122100c16f030e)) (q (w 0xf841008c3d0556 0x15d40cc420182de 0x2bcc08c84c30bb2 0x1f9c02a892708ce) (w 0x24540d688270402 0x14e405882ad002e 0x113c252833f02de 0x7cc3b68733030e))) (q (q (w 0xcfc18889c48163 0x276a0c3c0b102de 0x15bc19c87b502d6 0x3ac1b6879f0eda) (w 0x61c3e4816f0162 0xdb4105879e8163 0x2c440d87d90e26 0x31d4399416b8eda)) (q (w 0x21520b5c76d02d6 0x241c00b87b50556 0x2c440d816f113a 0xcc44c1800a830f) (w 0x2c440d816f067a 0x6c2005c16b0f92 0x5a0d8c00b02d6 0x206c0b780ed113a))))) (q (q (q (q (w 0x2c0b587c90162 0x61c06780fe8017 0xc2c3cf81b10e66 0x2e0b587c90016) (w 0x2c076c0f1002d 0xac006400b830e 0x3b460384d702da 0x2c0b7833d03b2)) (q (w 0x50c3e4400b802e 0x2c440d876d0fb2 0xaac0b7400b8016 0xae075831105ce) (w 0xcc447d8b95082d 0x5bc18589070f6a 0x30ca07fc0b11036 0x2a2c3638c470456))) (q (q (w 0x2d1c37285d50d4a 0x1674156815d163a 0xac39980ff0f3e 0x1db4058881b0016) (w 0x974015c7130fb2 0x2c600580b11036 0x1e7c1b688670e65 0x2c01587c90162)) (q (w 0x1c4c2ca400b8eda 0xae00587870fb2 0x1c6156820500e1 0x248438a82811321) (w 0x1f6438987a713b6 0x2f6a058c00b0f0e 0xdcc399830f0446 0x26443da80d90442)))) (q (q (q (w 0x1e1c0a681dd1422 0xae015881b0016 0x1e7c01580b10f91 0x2c624a84588057) (w 0xab407fc59d12d1 0x5be1f781be82d7 0x2c3c38ce91949 0x61c5a7881a830f)) (q (w 0x5c1028089102a 0xae00587870056 0x1db2044c4d7002d 0x2d24077402b8056) (w 0x61e463801681df 0xd7c32d81410639 0x50615082b304ca 0x2c3c3896d0055))) (q (q (w 0x5cc4d4400b8eda 0x5ce6a680168057 0x1214072c0e5002d 0x1d720d8c4bf0996) (w 0xa1c04e41d997ae 0x806001876283e7 0x26a105cc231461 0x321c1cd8925033e)) (q (w 0x84e20680448137 0xd0c3b5890718c9 0x8e64988223802e 0x88c12ac14d0689) (w 0x1c6212ec31b072a 0x8e411184ab151a 0xdf40af82c884cb 0xfd41e887670ae2))))))) (q (q (q (q (q (q (w 0xc34242823f190a 0xfe4546871901d6 0xd2c6a8415f897a 0x3214026823f8732) (w 0x2a3438c80eb061a 0x9940af875d0562 0x8e412e881f0eaa 0x1d6c1d7415f8446)) (q (w 0x1dac11cc6df0447 0x57e0af87570672 0xe845a3815d0ed1 0x1d5a04dc09b06ae) (w 0x1dac198825d920e 0x57e0af8759067e 0x16aa030c061046d 0xc400b42658886))) (q (q (w 0x1c641ca81c7062e 0xde427d88548063 0x57c07889070eae 0x1dac44e80170ed6) (w 0xc63b580310eb2 0xc2c3aa80210ec5 0x1b7c3ad826f0eb2 0x1dac018800b05a2)) (q (w 0xc605f87588043 0x9a63b783ad0f09 0x9be3c28b010ed5 0x2d820b9c34102e5) (w 0x1fdc3ab427d8536 0xc4419883c2850f 0xaae29a8c7c8543 0x2172162c4710855)))) (q (q (q (w 0x17411b42c9822a 0xc7619682cb861e 0x2002196c5e31569 0x1821a2c7990006) (w 0xc3ce4061895a 0xa3c2c34351900a 0xd5e5d5801686ab 0xca20b6c16d002d)) (q (w 0x15dc0f8876706ce 0xc5a1afc19b18de 0x1244098851b046a 0xe543038cf906be) (w 0x12a40f1413189c6 0x38463c87c283c7 0x38600587af09c6 0x8d631483790539))) (q (q (w 0x8d43e1844d10c9 0x386005834301c2 0x219409889170b55 0x38419d84e301e2) (w 0x386306896d0f02 0x1c1c3e9855f0285 0x38400b40f19026 0xbac1cc892b17f6)) (q (w 0x3c415486550f5e 0x308c662860481c3 0x4c619c839d0952 0xbac0988bfb13b5) (w 0x3c4070896d0f02 0x38432a87ae81c3 0x2400b40e18552 0x167c2ec400981b2))))) (q (q (q (q (w 0x4c619f82e081e3 0xd3a11ac8370f5d 0x19021a7c7070fa6 0x123c03942818502) (w 0xdc01d824880e7 0x17a41608a36806f 0xd7e66c875a8493 0x7dc121894105d1)) (q (w 0xdae285847e86cf 0xdb616c897905a5 0x2e0c0cf87a70501 0x18cc2e389db048e) (w 0xa0615b82050742 0x5a1b5c36b0919 0xaa42e34337866e 0xe6e29a85568717))) (q (q (w 0xe401d894b0dcd 0x9ac2cf8650873b 0x107412b426b84da 0x1a1c45f826b0ca2) (w 0x64c2a842578cb6 0x624181426b8a06 0x1e6a0c4c30b145a 0x2a1cfc0dd01aa)) (q (w 0xb0405543ad8952 0x1f3449282d5054e 0x6ac06c83a11702 0x127c40240ab9a9a) (w 0x9fc21f85e0854f 0x49459685f70bfa 0x78a092c1a30b3a 0x2fec1c38c0104ca)))) (q (q (q (w 0xcec463860b0fc6 0x20741a581251026 0xac448f8b810336 0xd3c3d787d30e0e) (w 0x496546801709ae 0x9963e98707075d 0x1f8413fc2810ecd 0x1f4c38381250822)) (q (w 0x2dda092c45d0a42 0xd3e25e88bd019e 0xa9c1af86ff075d 0x129424f82c9069e) (w 0x2aa153c1250926 0xa9c1af80d9142a 0xac43e0891e8157 0x2ae3b580ab06be))) (q (q (w 0x492153cce9002d 0x94629084d704a2 0xa9c12882870015 0x247c0d580170156) (w 0x1daa055c4c5024a 0x16743f2412592da 0x9462eb85d508ce 0xbba143c4ab110d)) (q (w 0xe4a153c49f0206 0xedc04842ef8816 0x58e18581628123 0x16a1a7c4a71231) (w 0x125c15d405b802a 0xe1e6218ccc8577 0x4a1dbc0ab152d 0x78c28f40138156)))))) (q (q (q (q (q (w 0xe2e055838a83c7 0x5a21dfca150dc1 0x334c1cb4169883e 0xf56314800a872f) (w 0x2a1c4c3890015 0xde4005437f86fe 0x25604a800a86f3 0x2a1c0c3810015)) (q (w 0x24c00543838706 0xf6622a800a8127 0x2a1f2c5010015 0x187c00543f18c46) (w 0x104e310800a881b 0x2a20bc61d0015 0x183401f400b8c4a 0x106e306852a807f))) (q (q (w 0x5a0a3c147002d 0x1e400b441d89c2 0x1de03b801680f3 0x5a071c0e3002d) (w 0xd0400b433d867a 0xd0e1a180168683 0x5a199c333002d 0x138c00b433b8676)) (q (w 0x7460e88016883f 0x5a0eac1d5002d 0x71400b407580ea 0x10c626a8016838b) (w 0xd1a00bc167002d 0x5341a44167829a 0xfbc2bc8438829b 0xd262738412868f)))) (q (q (q (w 0xf7a21ac0930725 0x16bc206443b8712 0x10fe20f8606887b 0x2a223c1930015) (w 0x64c195444d8712 0x115624e895a88a3 0xca222bc7bf019e 0x114e1c4844d08a6)) (q (w 0x116607280890909 0x100a234c3890819 0x2872201c3ef093a 0x12143ef87f50036) (w 0x1f0a23fc4bd0956 0x2844067847f019a 0x165405f447f995e 0x121e3db86ef0f8e))) (q (q (w 0x1fd42d3807b1439 0x814556407b890a 0x68432082a515e6 0x1ee425089270852) (w 0x12fc47a85a70d9e 0x121c50880cf00f6 0x11fc3db86ef0f4e 0x1ec22e87c280f7)) (q (w 0x46445e87b880f7 0xdb45b980110f86 0x107c242820507a2 0x4543db86ef00f6) (w 0x11fc2438a11019e 0x7c008811880f7 0x1bbc102836c803f 0x2ab411941a18f6e))))) (q (q (q (q (w 0x24f4156899115e6 0x35431d867f040a 0x2cbc3dc801f0342 0x1bbc23f807b095a) (w 0x1ee50881150f6e 0x14dc06c8009017d 0x686377820d05b2 0x107c10283b70c15)) (q (w 0x1b3c3dc8af5017e 0x1ec39081a10f86 0x1ec5f287208343 0x8cc29480be8467) (w 0x285c3e142338342 0x6860d085890466 0xb7c5f280891179 0x684390841102b6))) (q (q (w 0x1ec2c48a170f86 0x1ec27f87208343 0x684119c7b900f7 0x68436782328343) (w 0x1ec37785368343 0x1ee0d087c3041a 0x175420f833b11a1 0xebc1588a8d0f0a)) (q (w 0x10fa0d0c7750dc6 0x27ec3be42338682 0x84438c42a58ee2 0xb7e1bf840c8423) (w 0x27223fc37f0825 0x1e72244c3830702 0x28c2246c76b006a 0x3843e14491806a)))) (q (q (q (w 0x1ec3ac40e18f32 0x129e110839280f7 0x248a254c0470d75 0x7dc15483a10336) (w 0x12ac07582e70ed6 0x12d619b82e88963 0x1ecc25bc957066d 0x3ac64188051416)) (q (w 0x13563b584c586a2 0x12c41868ae10f39 0xd3a258c76b09aa 0xd3e06780ed0356) (w 0x204c26ac0551391 0x12c63b584b10e62 0x1e4a26bc1b910dd 0x11b451289ed12be))) (q (q (w 0xd6c2528241056e 0x13bc28a87a906ba 0x12940dc84d7100a 0x1cc406687d70e1e) (w 0x906258876b1026 0x1dac12084c50199 0x102402142419026 0xba42c081ef008a)) (q (w 0x1eba026c04d00fe 0x57c52e835d819a 0x7dc45044098672 0x320c174804d0f32) (w 0xa1c1e8851d0812 0x102668280eb097a 0x107c258c41b0c0d 0x320c3aa82a91256))))))))) (q (q (q (q (q (q (q (q (w 0x102468280eb072a 0xd0c4ab815e898b 0x57a204c409098a 0x10240f5834310ce) (w 0x1214026851c898b 0x3b2026c4bd0822 0x17542db804d151a 0x7ac03f8589056e)) (q (w 0x1363b384c50812 0xd2c1a9829d0f5d 0x6e41ca886f0836 0x1d9c20481eb009a) (w 0x6e44908762809b 0x12c214ec40903d6 0x6e414e8499097e 0x131420481eb072a))) (q (q (w 0xda4242429d8482 0x7ac54680ed05d2 0x12f4208804d0812 0xa74262807f0b12) (w 0x1fdc3d7404d8482 0xda607682e4853b 0xc5c0f8841b06f9 0xca42848c7b05d2)) (q (w 0x107c1a58395155e 0xc221bec0ed0686 0x7c46008acf0aa6 0x320c20f83291a46) (w 0x10261a180ed05d2 0x1e943ab84d50f5d 0xdf464181eb0812 0xd4c1a5834301da)))) (q (q (q (w 0x3ac1a781ea86fb 0x24840d9835c869f 0xd761be83530eae 0xd744198a8d03d5) (w 0xe320f5c37d0696 0x31ec174831703e2 0x2abc19c8329069e 0xdf40f5878f0eaa)) (q (w 0x9041ca834b06b2 0x33ca026c81d009a 0x14fc3ab41eb81ee 0x1d8a120c7710dd6) (w 0xa941a989fb1a26 0xa741fc824106a6 0x1d243b34241809a 0x12c214ec7d30e0e))) (q (q (w 0x1e02152c41f0676 0x904152804d053a 0xd6c101429d872a 0x334c0848a610576) (w 0x125c27783a1196a 0x1d243b141098366 0xa9408487cf0dfe 0x24843a94109872a)) (q (w 0xa940d9829d0212 0x42602683950482 0x1e04101c0cd0ea5 0xa763a487c48483) (w 0x1f4c1d0876712de 0x2ac158845d0e0e 0x42602681090482 0x1f843e9870704fd))))) (q (q (q (q (w 0x24c40c3424188ba 0x11743fb87af0836 0x80a120c3950482 0x9043bb87810ef2) (w 0x14da084c04d0212 0x21243a4836d042a 0x1e143b580ab041a 0x42438787d71026)) (q (w 0x10a4320404d809a 0xe7c31f84c30213 0x35406e893d03fe 0x234638420d907e) (w 0xf641e34215865e 0x25415e424186fe 0xa5213fc40d078e 0x201425087d70e1e))) (q (q (w 0x18452687e5067a 0x1dac0ee878501d6 0xbac025844880c3 0x4743d942958ed6) (w 0x2014198846b0206 0xf6c2b784070232 0x18dc349838f085a 0x1c3c2ae8a8901a2)) (q (w 0x204c02a83950fae 0x2994079800f1152 0x124c1568be50f0a 0x24c1aa8044854b) (w 0xaf602a81188577 0xd3e3df80ab0ef9 0x2a843d984b705d1 0xb9c186879d0ed6)))) (q (q (q (w 0xd6e0d6851286ab 0x10321aec49715d5 0x34a4180437d8696 0x38418686d4871b) (w 0xc345768767072a 0x1d9c1ca80ed01c2 0x181c29083ac880f 0x204c0268343083e)) (q (w 0x101e13284070e5a 0xe24181440992ae 0x10262048766885b 0x102425e82651025) (w 0x121411f857684cb 0x3841868c850516 0xe5407587670552 0x1cb211fc265080e))) (q (q (w 0x8fe203823f151a 0x105c20683830a05 0x16740b1823484cb 0x346211ac23f0f86) (w 0x5ea145c7af058e 0x25941e484bf0182 0x1f0c145837703c2 0x8d43cc834b047e)) (q (w 0x5ec1bc815082f7 0x10320bdc23f0f86 0x159c0f0c59d11c2 0x5ec1e083c30d0a) (w 0x2720bdc23f0f86 0xdfc0c441d583aa 0xbdc2d282768313 0xb1c4a988371692)))))) (q (q (q (q (q (w 0xd2c1bc87af0bd2 0x8d611f87c30fa6 0x1ebc14881f30e19 0xf041e180bd120e) (w 0x1f0c0c48799046a 0x1bca0f9c17b047e 0x2742ce827506e2 0x1e645ce81c502f2)) (q (w 0x12943e9870702c6 0x2f414d81f302f6 0x8fc3e183c10786 0xd9458d40bd82a2) (w 0x27c0bc83eb0196 0x1ebc1b983770f32 0x178c05e834b120e 0x1f4c383817b03e6))) (q (q (w 0x54204fc23f0f86 0x1f0c04f80bd8662 0x2ed41ec409f847e 0x8fc3e1809f0197) (w 0x17d40a3809c813f 0x27c44e8368828f 0x1f0c48387af0662 0x16dc1f9409f847e)) (q (w 0xefc51d811a82a3 0x8fc06587c282c7 0x1e420e816c8197 0x17c03a80c280f3) (w 0x1e4215825b028e 0x8fc3e18bc50da2 0x21ec109804280bf 0x1dc06180471536)))) (q (q (q (w 0x13e412c842b028e 0x1f84194828f00be 0x2d2c3d7845f0b5e 0x20dc05784fd02d6) (w 0x12942ce889d055a 0xed41dd83bd0196 0xc2c3cc87d30e0e 0x8fc3e1809f0ece)) (q (w 0x16742ea85af03c2 0x1032021c767055a 0x33c0b1405f812a 0x1e641bc828a80ef) (w 0x1f0c021834b0616 0x10e5da809f047e 0x1f0c021867d0e59 0xc440e54079847e))) (q (q (w 0x30e156824c813f 0x1cb411f809f0f85 0x7dc061409f8086 0x1f0c3b3831105c2) (w 0x11c021872d047e 0x8fc3e180bd013e 0x10e021872d01d6 0x10c03c889d0679)) (q (w 0x21ca021c23f0f86 0x1c2a03cc21d005e 0xeac1a5837f0452 0x1ba43cc809f85fe) (w 0x21cc067811b01ee 0x91c028822100f2 0x1cb425281ad1592 0x7dc3b382ad0b86))))) (q (q (q (q (w 0xcfc3e9870705c6 0x8fc3e180431026 0xc1ea40518992 0x204c44580799002) (w 0x1f0c18587990086 0x12fc02880bd847e 0x16d4278880080a3 0x1c1c3cd858f09fa)) (q (w 0x209440040c38fa6 0x144c41384290186 0xa0a061c4a5035a 0x2b2454480c301f6) (w 0x1d9c25281ad055a 0xc44185872d0f32 0x32e028823f0f86 0x89c06180d104a5))) (q (q (w 0x2b2415687d31512 0x27a061c1ad094a 0xbc08d86d101ee 0x30c3cc85bd019e) (w 0x4a441382470442 0x1f4c38384a5035a 0xb8c3b382ad03ee 0x1f0c0218813067e)) (q (w 0x170c396409f847e 0x10c40980cb013e 0x146028823f0f86 0x1f0c02188731025) (w 0x107c05e409f847e 0x27c02880431026 0xcfc0da805101da 0x8fc3e180431026)))) (q (q (q (w 0x1461bc84128087 0x27e021896d0f01 0x149405ec1dd0f5d 0x1eba061c0430f02) (w 0xdec1e081dd0122 0x1e6418780c303b6 0x1d9c0218781013e 0x24419a80bc8123)) (q (w 0x24602187810ece 0xb043d78be5030d 0x25bc048872d05a6 0x24602187810ece) (w 0x113a04fc3790819 0x1eba03cc09100f2 0x1d9c0ee8991186e 0x2f60218781061e))) (q (q (w 0x93c20f88d104d9 0xab40ee87af0832 0x1e641a0876712de 0x1e6021878100f2) (w 0x4c39680bd0689 0x2441ea844f00f2 0x10c3c087d30e0e 0x24602b811880f3)) (q (w 0x121205ec19308a5 0x30e2228443025a 0x6bc4c787a70d61 0x11a41d085af0716) (w 0x1f4c38380e10502 0x17cc02683ad0f02 0x1e43e180430562 0x10c3c0829f0ece))))))) (q (q (q (q (q (q (w 0x32e03c87c31262 0xcec0b6806b0e09 0x66c072841f0562 0x1cb440e834b123e) (w 0x1e0403c87c30156 0x10c3c0829f0086 0xccc1e1406b8196 0x1e60d483d906f2)) (q (w 0x10c3c08cd90ecd 0x10b2021c06b1026 0xe24180406b92b2 0x3861f2847e8197) (w 0x181a00bc14b002d 0x10a07dc4310686 0x11743a94129819a 0x23a40fe8396825b))) (q (q (w 0x52e0c58730828f 0x11a41c4838d065d 0x16bc234416398e2 0x5e65a3839e82db) (w 0x1d620bdc9430ead 0x4b20c3c1290472 0x1dac1d6862d02be 0x4b60218129030e)) (q (w 0x61e071888305c1 0x10a0f0c3370f65 0x103c01441f388ba 0x116428f81cb0882) (w 0x6a425580e5061e 0xde415040298112 0x115424e80b28397 0x122413f40b38206)))) (q (q (q (w 0x12ac66184e88427 0x1a140b1422783be 0xdfc1e383c302ce 0x58e1ec81df061e) (w 0x31c20b3c3310651 0x104c195823587ca 0x103211fc3d90662 0x2df43a9424f8126)) (q (w 0x94c0e5817a84a7 0x10c094871903be 0x1eca0bdc12d07b2 0x89c10941cb83ba) (w 0x2b0442587850622 0x10c3b582eb07b2 0x5ec0a5812d03be 0x89e41b877082f7))) (q (q (w 0xa212cc8470085 0xc3c1e1815f02c6 0x77c12c875506fe 0xa60bd812d07b2) (w 0x10c01488470e31 0x9665e182948053 0x27405c84ab16c9 0x9643c28a2d0512)) (q (w 0xc3c0ef83c70d0a 0x52c3ce83d906fe 0x4b4021817b0052 0x2e624f899c8053) (w 0x1e220bdc8370ead 0xde41bf86eb009e 0x16bc20685a1106e 0x10c09683d90892))))) (q (q (q (q (w 0x139c05c876284b3 0x20dc02887568173 0x4b41ec80b90b42 0x57c0c440518086) (w 0x1443aa82530173 0x4b41ec804304b2 0xde400c40518052 0x51a00cc4130696)) (q (w 0xab42cc83b91152 0x20140a3c49f0412 0xa43b587d709ce 0x1e72129c0510086) (w 0x94c23f83d90032 0x4b41ec802900a2 0xa6483871e8033 0xfca028c3d30ee1))) (q (q (w 0x26743be42538b5e 0xe8c316425989ce 0x96e00c812d07b2 0x30c136c5810b55) (w 0x1034255814f097a 0x4b412d801907b2 0xc5413688388187 0xc5213ac60709b2)) (q (w 0x30c2068275067e 0x6409683d904b6 0x1814611826c8187 0x4b41ec862c84b7) (w 0x51c3be426d8032 0x2f2c13acca70ea6 0xcd4028814f0b12 0x62c273826d0682)))) (q (q (q (w 0x30c187847f0616 0x6409683d90086 0x44c05d813a8187 0xf6425584bd0a3e) (w 0x2e3c3b740bb8316 0x53c2c484371a22 0x12241d280bb0086 0x30c1a5837f0706)) (q (w 0xcd419f834100a2 0x10c00c812d04da 0x274146840c8177 0xf1c34284ab07ae) (w 0x2ec061818b03be 0x44e09683d90032 0x1dd43be8349028d 0xf6405d80430ea6))) (q (q (w 0x4b4089826d067e 0x2ee021845d0032 0x30425584bd0a3d 0x77c120828d013a) (w 0x11fc1f282df0186 0x4b41ec80190176 0x162416682748183 0x139c060818b029e)) (q (w 0xcd402880bb08fe 0x10c136833f0682 0x6600c812d07b2 0xbb2028c4870eb1) (w 0x240c3358683144e 0x326c15486750096 0x1664472820911d2 0x2f605e8bac8177)))))) (q (q (q (q (q (w 0x1bbc2ea804f0095 0xab405d8c770b32 0x1d7205dc0190086 0x1a0c17640c1924e) (w 0x7dc51388e90cea 0x320c3aa866b05d2 0x11b44958c9b01c6 0x1b7c2cc82b1139a)) (q (w 0x1c6422e875302be 0x2ec3ac80190086 0x30c29087588187 0x2d6a05dc0190176) (w 0x198459840c38206 0xcdc17240e38a22 0x1c74055876e8227 0x79c02d81c2825b))) (q (q (w 0x6b429d882702fa 0x16e2968599094a 0x1d4a09dc3d50465 0x51e0218bc318ee) (w 0x2ea0e1c33d0cf9 0x61a0f3c1470b86 0x168446188e903ee 0x64021876b02be)) (q (w 0x79c0a380bb072a 0x1e3a0c3c04318ee 0x159a0f3c7251a9a 0x104c1e183c1031a) (w 0x8ce1bc8333013e 0x9061bc833307bd 0x9b637d83870cb5 0x9d61ea841f1115)))) (q (q (q (w 0x6b4658893300b5 0x12fc29682750e32 0x10c00c81871116 0x2fcc05d814707aa) (w 0x10c1ea88390b12 0x141a02dc1470176 0x1dac4a182758042 0x10c0c3814700b6)) (q (w 0x230c3b541478032 0x10c02d8019028e 0x113202dc04318ee 0x7520a3c5031a52) (w 0xfcc14d83c5038a 0xde404f805f0b5e 0x7cc3a941878666 0x13f431c804a838b))) (q (q (w 0x40c3be404b8b42 0xb7c31c876e83ab 0xf542cc84fd0b5e 0x9dc025878484ef) (w 0x10c02d80bb038a 0x96c132427783e6 0x2ec00c83d5067e 0x220c497425b84ee)) (q (w 0x9dc132c15f072a 0x20dc283427f8176 0x9fc01085a11186 0x64021825b0ed6) (w 0xf5421f401984ee 0xdfc6518a2c84ff 0x2ec31c825b0f3a 0xab4021820904ee))))) (q (q (q (q (w 0x16c00c804b0032 0x318466440198086 0xd2c1c183811352 0x16e39388048097) (w 0x2ee04f85af09f9 0x6d212dc6a50de1 0x48c38e42778682 0x57c00087b28247)) (q (w 0x10a140c331067e 0x27b2141c0191156 0x23240be848b07c6 0x125c48686150b76) (w 0xec027428989de 0x2d7c15680431646 0x25440fe8691002a 0x13ac2dd84651646))) (q (q (w 0x31dc156859909fa 0x62027c0430032 0xa220fec04307fe 0x6463b82090b32) (w 0x13c3be82898086 0x1a141e3404f838a 0x13c06681c48517 0x13ac3a9404f8086)) (q (w 0x7cc101804308ce 0x1efa027c043009e 0x80400c41c5809a 0x64026875883e7) (w 0x170c4748390809b 0x16f40fb802f0d8a 0x1343aa830b0d46 0x7cc02780430b32)))) (q (q (q (w 0x62101c76b03e7 0x7161018289038a 0x7f61568c9f03f9 0x7f60fe82890f29) (w 0x13ac30c850d0235 0xeac6a880f70696 0x33c252821d121a 0x1a8c2de8145005e)) (q (w 0x16642e181fd0616 0x10c00c8c770412 0x80c14481c5100a 0x18d43b54019809e) (w 0x71600c804f009a 0x660e280190251 0x6d2094c5c50f7d 0x134027833f03e6))) (q (q (w 0x13cc066404d8ed6 0xa0c0218019009a 0x1dc41a987728033 0x1e2c09487a08087) (w 0x13e0828106809b 0x1ca2066c2b90fa9 0x1e8a082c42306ba 0x8043aa41078492)) (q (w 0x71629c80188253 0x45448382750ea5 0x241c0c3875683e7 0x7ce5da81f307b2) (w 0x1dc41bc82590825 0x1dbc18f859d106e 0xde411f41fd87b2 0x7f42ce817b0403)))))))) (q (q (q (q (q (q (w 0x5ee0f98bb5113a 0xa5c1f686f90ef9 0x1dbc18f815b0116 0x5ac3bb41f38032) (w 0x22f2101c1f303fb 0xc7c20881d500ee 0x2a4a03bc0190112 0x47c51d81c10b3a)) (q (w 0x1ddc02a877d0206 0xe542f1816100ee 0x1de3b7831f0dc6 0x1e40b0c9070ee1) (w 0x45418a820300ee 0x1a9c0f9877680ef 0x22c46741c18996 0x2cc4b241d58032))) (q (q (w 0x7543bb80550efa 0x2a2c0ab80fc8167 0x2cfc372877d04e6 0x56c2c481f7055a) (w 0x1dbc18f86e30d9e 0x67413641578032 0xdd408e811f01ae 0x1df402a810308aa)) (q (w 0x55c3bb805513a2 0xc7c03b81c10166 0x1de1ca86e30ede 0x792059c2af0019) (w 0x640ad808b03ee 0x4762b7801881af 0xa9a0abc0ed067a 0x3442ae419d89ce)))) (q (q (q (w 0x2d1c37587a50f36 0xee458e8a8902ba 0x102c16482ad120e 0x1e220e0c0190402) (w 0x2ed410081c1120e 0x5ec03b8157113a 0x2ce059801880ef 0x98a0bdc0ed0239)) (q (w 0x70617781f5012a 0x276a0eacc75017d 0x241c28341f3955e 0x1182101c115062e) (w 0x80c18b81130286 0x1ee2089c11501da 0x71c0d684cb124e 0x71e0e387588287))) (q (q (w 0x1d5436f81ab0135 0xb9a04dc1c70eb2 0x102c3dc805508ae 0x1ee405a80190f16) (w 0xc5c43380190816 0x45413481130136 0x31cc174407780ee 0x6419e80ed180e)) (q (w 0x16bc34c824a8137 0x1f9412880550946 0x17143d94113855a 0x1e7440282e90662) (w 0x2b9c103855c8357 0x26c3ce81ab019e 0x102c3f282c90ed6 0x6ae00c8cb70032))))) (q (q (q (q (w 0x71e00c840b0225 0x19c02f83e51015 0x121422182a50a4e 0x1fd449484d30a9a) (w 0xe8c1d9824f14e6 0x1dac17482e70762 0x102c3f283d9022a 0x2ae440240678032)) (q (w 0x10d412782210696 0xbe411081c08407 0x269410188050206 0x102c1ec806701e6) (w 0x1e7410087b3058e 0x6ac0e38cb70032 0x643c2809b0ed6 0x6ae1ac88a480cf))) (q (q (w 0x2a344f180ed15d9 0x1dac154840b0fca 0x1e1403387c7062e 0x19e00c811500ee) (w 0xfcc0fb85af03c9 0x25a43bb815b0116 0x643a9859d055a 0x20dc05d877080ef)) (q (w 0x1dc1ec87530b3a 0x6203bc269176a 0x227410040bb856a 0x1c7c198811d01da) (w 0x2ed415a859d106e 0x70600c807700ce 0x71e36b83cf0e31 0x102c00c41e58e42)))) (q (q (q (w 0x81e0af811c8407 0xbd417c8285009d 0x17dc11085dd14be 0x3343df85af0726) (w 0x1ee42ce8a8907e6 0xf3a027c2ad0dde 0x13e103804f19ae 0x1e2c37383cf0ea9)) (q (w 0x13e10180eb009e 0x102066c3370239 0x1fd404982bb0a86 0x80c1fa8851050e) (w 0x792104c0190b3a 0x19c03b81c1009e 0x6415a8784809f 0x6ae0d587c680ef))) (q (q (w 0x253c2d7837d13b5 0x1fd20e0c7c70a46 0x87600c854d0576 0x2c2a184dd050d) (w 0x17542d7840d0082 0x276c1a5821d0b12 0xadc10183f50b22 0x6ac0e080190ed6)) (q (w 0x1dac3f280770f8e 0x1e743c287310406 0x45a020c067009e 0x16bc06b8777094e) (w 0x1d4c2f182ad07e6 0xccc10f404f8e36 0x11341ec8193113a 0xfcc3b885af08d2)))))) (q (q (q (q (q (w 0x1d4c02782ad120e 0x12b40d883f6809f 0x1d4c0fe83e10d9e 0x2f4c0b040678032) (w 0x77c16588970292 0x19e18780670956 0x35440e882cb112d 0x1ddc0ad84ad113a)) (q (w 0x1d4c156830f12d2 0x116203bc0190b3a 0xf640b1824f0fea 0x19c1bf80770956) (w 0x643c28041009e 0x1b8c1e78752809f 0x1e14027877300cf 0x1de5858018809f))) (q (q (w 0x5860af811794d2 0x620d5c3e10031 0x152400c41c18a9a 0x8fe2a3801883fb) (w 0x62124c3e90031 0x16a400c425187ce 0x9a60e283da84b3 0x6210bc2170031)) (q (w 0x169c00c42198432 0x9ce506801884db 0x6213aca1d0031 0x24a400c4283972a) (w 0x9161228018850f 0x62144c7f50031 0x312400c428d90da 0x3a60748018851f)))) (q (q (q (w 0x62148c4db0031 0x22f400c42958b22 0x56e0ad8018852f 0x3132045c08b0031) (w 0x11ec00c429f838a 0xa962bd80188543 0x62029c0530031 0x2f5400c406f80de)) (q (w 0x6660e28198855f 0x6215ac6cf0031 0x118c00c42b9871e 0x8c61188018858f) (w 0x620e2c1c50801 0xb5c00c41d383a6 0xb5e60380188597 0x62170cadf0031))) (q (q (w 0x120c00c42e585de 0x663ef801885df 0x31c17bc2170019 0x1e9217fc0eb0542) (w 0xb245028055120e 0x7341e3829b0052 0xd5c44e83d90402 0x28b40aa830b02c2)) (q (w 0x864006402986fe 0xa4150800c839b 0xdfc51681490166 0xa6020804f176a) (w 0x33c1828505018d 0x6b408f891b01ee 0x2692100c0550616 0xc360638305842e))))) (q (q (q (w 0xc7e16480551409 0x1cc407582a10619 0xab410187e5063e 0x13c01481610616) (w 0x57c17140298082 0x2ca186c02100ee 0x3b406640b385c2 0xa8417b8c84819b)) (q (w 0x75217bc0eb05c3 0x50e101830d0286 0x1a405b808d002d 0x2a00bc2490066) (w 0x55417e809d07ca 0x1d415c8093008a 0xfd41738017050e 0x92407680890406))) (q (q (w 0x5e066800d052a 0xcc130821500d1 0x10ac2a9844b070a 0x2c0c11a844c8067) (w 0x3412480330126 0xba412a838900de 0x50c0e680170406 0xce5da81e50ad6)) (q (w 0xb9404a809304c5 0x1a607682d7066e 0x57c156825305c9 0x8f203ac14905ae) (w 0x2541318389136e 0x7d41c882e505ba 0x4ac149042e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56628808704041),(1,69825498636343),(2,869294244086382616),(3,2435262984144724336646),(4,9334381299257760227349),(5,130856783429758),(6,1327236),(9,38386973738381490360885254),(11,5111620360884470163273591892475932),(12,17181941856),(13,1157564205341581376),(15,53331213066245),(16,9297992278596681211944),(17,819754096751550516),(19,15638003815),(20,1135013215815090228),(21,279253417023774751),(22,65289373785565913398018180),(24,1135012665723715612),(25,5111642644410341231250947095445570),(26,60480052191273),(27,2751758343),(31,131403317502055),(32,1135007168501137460),(33,7084387492799728574516),(34,130855172620390),(36,1139514621720789050),(37,35893233128425649829848624381592789045),(38,7084387493899240210457),(39,1135006068989509684),(40,1135012665723715637),(41,1139516271525101623),(43,9740061028098951421956),(44,9740205143287027277828),(45,76166901892171063005470745),(46,7969822190145161535621),(47,1153025969956569190),(48,5111645120289386626701987494502459),(49,88520887705732),(50,900819991166787716),(51,810716656833142836),(52,54710202871722335619825692),(53,463045192032510336915808641097),(55,15839191221),(56,42334754775069),(57,2150158273793320685286200870879248),(58,6752323572130380750950),(59,12148056104),(60,7121285486745731465244),(61,105559961894965),(63,139104060145760),(67,100067236438119),(68,14831845404),(69,15638012006),(72,653661659887337341432323244036),(73,131407411134566),(74,579411253420260862932535984230),(76,56631426015279),(77,1135013221117165596),(78,11678236816),(79,1153052359444095102),(80,8191345279406278180960),(81,69825901027369),(84,100062068416566),(85,4362510361),(86,52230493741087),(87,8389263401),(88,463924093772177476),(89,127556839186534),(90,90714608574489),(92,9445602261084834611240),(93,12953493657),(94,5131920103765214490192500893737057),(95,9298023757608678400028),(96,900773257962389536),(97,31133308239327159508197401),(98,9334863202010813382708),(99,869295345544495252),(100,131407277252710),(101,842274297670320254),(102,12550840348),(105,37782510828575276895772678),(107,1071967219078266921),(111,5192841617441487021953610480255072),(112,9445602261083358216288),(113,144295842330126387893386096123042989457414),(114,10268876828),(116,120960775823493),(118,12147925020),(119,4612122903878683533318),(120,5369339952),(122,810731505810702365),(124,61026586763311),(125,1153060604975251484),(126,3247018787734594723859),(127,68725986893872),(130,25257908040978033285827429449347563526),(131,102262970540085),(132,980477830959744084098140053510),(133,9334953327331822338106),(134,56631157776457),(136,10604445847),(137,76169705891853557223989273),(139,869298094457921576),(140,53331213451272),(142,12617949332),(144,14610384314612012646466),(145,819738703588761624),(146,138546787049525),(148,100064081748008),(150,819754098429009974),(151,56628540252201),(152,9334921797192333426836),(153,7121289991998519304295),(155,90069585724715153058209826),(156,69826371133531),(157,139101173956636),(160,980566988021306936996978204678),(162,139100503080984),(163,56524034345522247718912097),(164,100616522457190),(165,83571205996568),(166,1135012671898681373),(167,139104060186720),(168,69827377815600),(170,100617059360870),(171,12953493532),(173,13490225254),(174,8389238813),(175,12685058088),(176,106115154485288),(177,623980117222947127438556790813),(178,623977397139614287798200893513),(179,869299194237984938),(180,264937002018418704203653365764),(181,68725986893865),(182,1153024321225998447),(183,2150190462652821014788448889356316),(184,3800358072196287201305),(185,9334921799932655869977),(187,9298059833140847804519),(188,2535563666716813085216842899955718),(189,12617949212),(190,7248551953),(192,990910678767673506),(195,77378373740791127008395292),(196,9445602263833748349054),(197,139098422247448),(199,869299194237894807),(200,138546988474418),(201,14966546529),(202,56630687899670),(203,7969822202239789465736),(204,477431043625361412),(206,1004350549350727705),(208,6899892991977801023513),(212,106113677393948),(213,1646789),(216,7969876229490519842909),(218,139101174464608),(219,851279839670779932),(222,572013781887344681),(223,2150173130585392182801594914979868),(224,15839297700),(225,106115020038172),(226,11953886520516564033606),(227,684615867266768920),(229,1135009369000681513),(231,99516675170328),(232,106113677860892),(233,106115154485396),(235,396364600461156377),(236,900789751375470632),(238,3959857193),(239,106113677860960),(240,9298010292993311326236),(241,76472675630909606962905184),(243,7379517368183718060061),(244,572013784035156027),(245,83021651517527),(246,56628808589347),(249,837769594772398121),(252,12214657091),(254,15839592612),(256,3914958194266623243271604520853529),(257,13490364518),(259,12147916840),(260,55012803202940330916495456),(261,1153060608532774952),(262,144295842248967032570053571526378865795078),(264,102266662223896),(265,77378373727299021099221094),(267,12148056227),(268,12148056197),(269,6912761894),(270,8707755015583692734566),(271,869298094726373530),(273,68723839139846),(274,69825900912675),(275,837768495126904884),(279,56629211357231),(280,1067481769044418708),(281,9445602263284059193372),(283,869295343665283174),(284,8389140520),(285,7010609527556194615399),(286,855784545454309478),(287,15839592644),(288,58337570707452370258550812),(290,16980189286),(292,1613957),(295,1153050709974827110),(296,1679557),(299,9637876639002980559878188003693215748),(300,16980484301),(301,2576128490155725788160153524240390),(302,12483272744),(306,106115020038184),(308,178125984538628),(309,8634080633679129100385),(310,16980484331),(311,1135006070465757192),(312,15905701929),(313,139104127189044),(314,139103993299132),(315,139101173710876),(316,810704562675048500),(317,1153060605781303392),(318,9445602264933326004257),(319,1139516821214314524),(320,7121294492295584604215),(321,103366442524835),(324,1917125),(325,9445602264933326913695),(326,15839502500),(327,139103993102500),(328,129755861393428),(329,11476983911),(330,1482917),(331,120960776216724),(334,172879394470586140496024675668607914672134),(335,1459208065340842034),(336,100617461899397),(337,463906498901516296),(338,107760528613429),(339,423386197419933721),(341,56629546754083),(343,140754468823228),(346,15839338598),(349,8707921657567206424678),(350,436889300593090585),(354,128656887849056),(355,17181941948),(356,13422501913),(357,139101174423733),(358,32439150026777),(363,103366241050772),(365,139101174456416),(367,1153052359444062334),(368,100617461899412),(370,130854031769702),(374,311994441502579271313374969862),(375,15839035541),(376,463909248217538583),(379,12282405017),(381,102260353179668),(383,106115154485401),(386,1135006622973722748),(387,138544975364125),(398,7969862735186191491174),(400,1139516820744765464),(401,6789226047682825085001),(403,252569086863663180090412646433),(406,572025879535558743),(409,106115557187612),(413,139100906020892),(414,106115557138460),(416,139101174472732),(417,139100905971740),(419,2555838654725854418757746973753369),(422,7121285486197787238441),(423,105565196566553),(424,1135007170179334241),(426,5111615403986046228981493577556033),(429,3579091739248066535449),(431,8389156917),(434,68727664812109),(435,465520161911488201229320060953),(436,103366442524700),(437,2150165701433962252970064957636630),(438,19949231540658175953911812),(439,7181492283),(444,106115691405438),(447,106115691372670),(448,106115691307134),(452,105015911309438),(453,432381301912576028),(457,130855306838118),(461,60480052052003),(462,12214247431),(463,2150158270166174214993048353546246),(468,4612122903879489085446),(470,141304223744096),(471,68723906453510),(475,9334917296332894142489),(487,562986241667440646),(490,141304224292990),(492,141300197212256),(494,4538362960727824130103),(497,436897548205547551),(498,122606217838688),(504,1153052361390276734),(505,8389509168),(506,1638599),(509,1810557),(513,3800421132488486887432),(518,140753461821566),(520,14564270176),(521,140752388079742),(525,141300130111585),(527,16980353052),(528,314467903397437903324529893382),(529,314467903397406378127138299910),(530,1139516821349032090),(531,864794494897659968),(533,1917132),(536,139103052759068),(540,20937491124075077819245240001363460121),(541,6936818046012461400167),(542,140750240071791),(543,140754468438044),(547,1071961175321722977),(550,1071978769655718014),(551,141304224292960),(552,1004407183126257761),(556,972885281919991836),(557,436899746289295389),(564,1153052359041409150),(567,12396644407632368042000),(568,114912724066400),(569,77379369995618929576386656),(570,65289410742128094764662880),(571,114912656949392),(574,7248355345),(575,1153043563351040126),(579,9298023757608678498345),(580,106115691053182),(582,1135007169977892967),(584,1053954470373548087),(593,436889300727308313),(596,60755643707594021924503561),(597,14563876960),(599,119310501748832),(601,105563317854232),(602,842272647127662620),(604,55617339782617703163551817),(606,16980353120),(608,57430913249740346625294439),(615,311979932621640288056757059590),(616,37480611536681379310354460),(617,14832738400),(626,463901001746030614),(636,1058450378654703779),(638,7382859817),(639,40135731519513),(641,14966571105),(655,9445723876418527690848),(656,6510092313),(657,141304157175905),(674,3579064696205866115094),(687,4611983291740613484550),(689,37782916656944898505940998),(690,572010485164728393),(700,7181492294),(713,1837537374759501890),(714,4611983285142604193798),(734,1139516820879220884),(737,139101174407321),(738,572004985391734809),(741,1153060605781303405),(758,122602459422793),(776,106115422920857),(789,77379369959587935748825184),(791,1153060605781254240),(794,139101174407264),(795,14351864145614343290884),(797,14499438098204019703812),(799,14647012050793696116740),(800,1783450743219552262),(802,15089733908562725355524),(803,1841997538375368710),(813,1765436344710070278),(820,6912868399),(835,3219755),(842,990910678431096885),(843,3252549),(846,4612122915975123410969),(849,1139516820879220900),(850,1769972933713297474),(851,436899746289000473),(858,1153060608667132000),(859,10872717379),(865,109962035494984),(876,311979932621640291905047756806),(878,10872717398),(886,262470491963644309505084358662),(891,215421515808933400127878594564),(893,311980235037580650697946431494),(894,100066430844982),(901,2576121064631110260203554825437190),(904,163424709797464981081071755273),(919,158475367750253137817556353030),(929,15089873537195483340806),(932,38385830035745321546653702),(934,314473947251642101741538902022),(959,14610114065644726198278),(961,14462540113055049785350),(971,255035597656455968619560566788),(973,262470491963644302907209203716),(979,14647012061240600272902),(982,262470491963644306756775067654),(989,30829600855720030204313616),(1016,495452590436966473),(1023,140754468831328),(1038,532542),(1040,1630311),(1041,10201342041),(1042,3579078226250094084125),(1043,436897547534204957),(1050,16980459741),(1051,8389492795),(1052,1153060608667033781),(1055,3691421716),(1056,3959857188),(1058,3959857172),(1062,3557179433),(1063,69825901150270),(1070,13423018073),(1085,267426181904570926632681062406),(1093,1153060607593291957),(1094,1157564200911634496),(1096,105563988983872),(1102,8389402653),(1107,8389361723),(1111,869297544769233046),(1119,90067113599800497121017868),(1124,572024229395619902),(1128,139102986403949),(1131,12214247444),(1142,69823350890544),(1155,1024059),(1156,463904850171019305),(1162,26391030734853),(1168,4362412064),(1171,53332488560672),(1173,53330676416541),(1176,6510092317),(1182,3691421732),(1191,495449290224181289),(1193,68725986779165),(1195,53330676359197),(1199,436899197540294726),(1200,68725651185684),(1203,68725651185705),(1204,59380138057776),(1206,3691421737),(1209,118782532991115391225872388),(1211,9445602264933595480097),(1213,463904850171043881),(1218,3579060193707361017881),(1223,12396707466273219805200),(1224,3557105702),(1226,391843407506751513),(1227,2576168110282792601012865480335366),(1233,89070643478552),(1234,138549337817212),(1241,109961364119641),(1242,900819991233503286),(1243,855787295844008087),(1254,7248412737),(1261,4362584105),(1262,15905456176),(1265,328789163828871193),(1268,2576128492272046993798200480104454),(1274,16039903280),(1278,128656552149046),(1284,128656552132660),(1288,3557105684),(1289,40134926188561),(1290,48380189507591),(1300,69827176489054),(1301,122604070322279),(1303,69825901109307),(1304,15705145384),(1310,35738087710761),(1314,56629546836009),(1317,56630217924649),(1319,15053110678730052517934),(1321,48380659310599),(1323,102266796236867),(1326,69823350923305),(1327,26391030841349),(1332,869298094457921700),(1335,3246811620502199762961),(1337,138554170245244),(1341,43985633058864),(1344,26391030816776),(1350,4362313753),(1356,3246955758233149841433),(1358,35736879570961),(1362,69823350825001),(1365,110621361551682785256013870),(1379,29140413816857),(1380,3246811622151735681029),(1381,3579064689608527888401),(1392,69823350890537),(1393,463919145969852438),(1395,40134926172185),(1401,60479649685552),(1402,3578997142212260896793),(1407,6510092305),(1409,1067482317055287450),(1410,436900846807621664),(1415,3800425643785501351944),(1420,572016533216960585),(1422,1024107),(1424,9999654948),(1429,855784545655701656),(1431,3557105699),(1438,463906499438387236),(1439,1024092),(1442,8389402701),(1443,8389353501),(1444,8389402715),(1445,68726725288027),(1462,7247896585),(1466,3557007379),(1471,563003283292266521),(1473,4362313745),(1476,869299193969320086),(1480,7379517383582249967668),(1481,100059182440485),(1484,572013784035156041),(1498,1040509),(1507,69827377872990),(1511,7379508347242648707124),(1513,869297544769233062),(1522,29139809837081),(1531,3246955742287815188502),(1542,21103746033111262100430231726651916292),(1543,102266795630628),(1547,2576128492272046993798200681635846),(1548,14647012061240264728582),(1551,1139539363417735222),(1553,140754468577468),(1555,391847256133115929),(1558,98960409002033),(1563,869297544769232935),(1571,30239120105491),(1583,1153060608667033787),(1587,463904850170945558),(1594,53330676359193),(1602,824258248618221716),(1607,7382818883),(1609,14832099453),(1614,328789163828887577),(1615,3221561351),(1623,1135012663509033001),(1624,6913015815),(1625,810717758425038870),(1626,69825498644547),(1640,3556974611),(1641,51682952798215),(1643,532487),(1644,8389042217),(1653,69825901379654),(1655,35736879603729),(1656,9999654953),(1657,69825498636310),(1663,48383880929287),(1665,1139513522411446436),(1669,9298059802902398820449),(1686,16040960204),(1687,140754468855996),(1691,4501424438782214946858),(1694,102266795630643),(1697,436887651258654745),(1700,109957673058371),(1701,138554371817693),(1702,30240126771225),(1704,855785096552423587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471845 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d404a809305c9 0xbdc5da80330292 0xba452e81e08067 0x278c54681f701da) (w 0x321203ac2b70fca 0x25607582a1060a 0x80c3b580750966 0x1a40fa40b78f8e)) (q (w 0x92c0898221002e 0x278c02a8a8d03ee 0x1dac15b87e50e62 0x2543e380b70406) (w 0x10402780290066 0xa627f876a802f 0x2ed4019c1250f39 0x34c38c4041802e))) (q (q (w 0x13e00b839d12da 0x13c37380ef0e39 0x81412e404f802e 0x158a034c079127a) (w 0x1a42ce8cd90dbe 0x5c02082d1062a 0x25b438c404f809e 0x13c03d80ab00d3)) (q (w 0x33643aa404f802e 0x13e2f98017009e 0x1f2c1648a990eb5 0xf2c1e6815b012b) (w 0xf341018094816f 0x24f43ba40958796 0x1e3405b81f7012a 0x1dda027c04f0e46)))) (q (q (q (w 0x2de3a9871b057a 0x1e2a069cc2d11d9 0x2416c411380a6 0x4b63b7812d0f1e) (w 0x119c0a1c9dd0381 0x1ddc3a983d1055a 0xf440a141cd816e 0x50e23382bd055a)) (q (w 0x56c00187dd0ec6 0x1d540a1878e83ab 0x756091815b03aa 0xc0fb893d0ef9) (w 0x1d54573878e8007 0x7dc001871d03c3 0xa5402081d5048a 0xd8c085400383aa))) (q (q (w 0x1f740558c270f72 0x5cc0da410b8eee 0xb520eac77d069e 0x3120f2c2bf0012) (w 0x792062c75315c2 0x7542e280c50156 0x2e4c0f040c58216 0x62c0ad80c50ede)) (q (w 0x756136842a8217 0x7dc09682450189 0x316122818b0216 0x2a34076834305d1) (w 0xc5c681804d0217 0xc06286350316 0xc06282950082 0x27d406b40038082))))) (q (q (q (q (w 0x13c019404d855a 0x9cc15a40c5802e 0x732045c08b0166 0x22c3bb8753016a) (w 0xf5419f82c68167 0x1d640a187b8816b 0x2cc14a810b016a 0x5cc13f40b38116)) (q (w 0x364004878f0f72 0x2cc12288d70156 0x107c1a188d08013 0x1c642338957139a) (w 0x22c19087250e42 0x1c7403480090e36 0x9cc3ff40098012 0x9640ea408b875a))) (q (q (w 0x35e1d680188167 0xe00180c50012 0x91416481d70f9d 0xc3eb87230f1a) (w 0x13fc3f24003809e 0xad42c4804c8013 0xa63b580290fca 0x1c62026c017176a)) (q (w 0x134027c73119b2 0x106c301404d802e 0x2b9c0fb81c0818b 0x1d4c3bb80b707a2) (w 0x1dca05bc1450596 0x2dc037875318ea 0x2cc0018145056a 0x10a085c04d016f)))) (q (q (q (w 0x1dcc54689db0676 0x1bc03f814f0ea6 0x1340a2810b0166 0xd0430540438006) (w 0x2854009410b883e 0x53c164810b01b2 0x303427e412d856a 0xdc16c80db1322)) (q (w 0x33445188205165e 0x9b412c858905d6 0x4b6055807b025a 0x2f940a1c2cd0ead) (w 0x514096804282e7 0x1f5a021c003009a 0x2a62026c043176a 0xf2c1e687cb0592))) (q (q (w 0x1be059806e825b 0x1343ad82450259 0x1ca021c0430e46 0x1b7c4b384c7163a) (w 0xf403e8083010a 0x12940778b490072 0xa600b8029007b 0xb7c1f280c91655)) (q (w 0x93c144823f08fe 0xc021837f07b2 0x3d40d4851e809b 0x352c14b8443005e) (w 0x1ce0ad84110856 0x1d5c2ee8ac7030d 0x33642c489070bee 0x13602183d9009a)))))) (q (q (q (q (q (w 0x1f63b582b50011 0x1dac03e80730011 0xa41ec824f009a 0xb44021800306fe) (w 0x5c055807b002e 0x2c0a014c017009e 0x1dd2026c093088e 0x1c8c3eb809506be)) (q (w 0x35c05b80298052 0xd6a039c0430052 0x12940858603097e 0xdfc127842a80fb) (w 0x10c01483d50006 0x104c273807d04b2 0xa40a2837f07aa 0x10aa03ec0030086))) (q (q (w 0x93c3ff808384b2 0x2ac03d83d506fe 0x1cc055807b00fa 0xc0218029028a) (w 0xafc30887748007 0xc3c68a570322 0x1d6c570878c8053 0xa602080290f6e)) (q (w 0x31c020c2170d6d 0x5c3ba80eb0542 0x7ac45740438006 0x201418780610f66) (w 0x2f4c0e540618006 0x12ac02e89a50292 0x8dc3b581db00c2 0xa41878043176a)))) (q (q (q (w 0x1dd400b40438006 0xa840208c8480bb 0xc00b805d01d6 0x91c193829c8083) (w 0x21341d082c3154a 0x1c3c3eb82050552 0x10403d8bb50ed6 0x45401482eb0086)) (q (w 0x29455540298006 0x1b1c08c80570102 0x7435281990c96 0x20fc5a48b1d168a) (w 0x119c0018115127a 0x10e3aa875b0eba 0x17202bc7a30b29 0x8c2030c0030176))) (q (q (w 0x56c0fb8b21009a 0x13600184ad056a 0x1840268cd90085 0x972021c02906f2) (w 0x10c0308d3d109a 0x1f5c09280168087 0x1f2a021c0430f3a 0x1edc10182b101fe)) (q (w 0x13600b805d0fae 0x1b7c3aa875b0751 0xcc0268cd900a2 0x1f5a021c043009a) (w 0xc00b805d0412 0x11ca00bc0430052 0xf94215809d09a6 0xde4127841300be))))) (q (q (q (q (w 0xc25583d903be 0xcc66c8238809b 0x10c014804d00f6 0x336412e4043802e) (w 0x1460e5876a809b 0x10c00b805d809a 0x43c0a3818e802f 0xc18780cb115e)) (q (w 0x134030404386fe 0x14401480170086 0xa400b80610086 0x116417f81628087) (w 0x12ac1ec824f0512 0xa4001837f0086 0x1bac02b4043802e 0x10400b40578eae))) (q (q (w 0x9ac087823c8083 0x148c12784130a06 0x5c01480030712 0x17e020805d0086) (w 0x2642030ccd90445 0x1dac1c58cef099e 0x207466b817500c2 0xbac02e831b0742)) (q (w 0x10402f807b0562 0x5e01480170086 0x25b43c785650f29 0x8c15a860b097e) (w 0x6d409480030b86 0x1eea014c017066a 0x5f446483e30b76 0x1e5405489971322)))) (q (q (q (w 0x177416182bf0dce 0x4a40148589109a 0x170c19a81b50046 0x5c1ca80030636) (w 0x8c69e884c8053 0x5c00181290b86 0x113c00c40298052 0xa600b80290083)) (q (w 0xf5419a8d2f013d 0x17e12280168087 0x5c30182bb1069 0xf5402f83f50166) (w 0x44a014c0170052 0x180c302841f1256 0x4a420d82ad0166 0x1dba039c029002e))) (q (q (w 0x194016407d81a6 0x392032c0e9032e 0x1943c687550e92 0xac403e839d11da) (w 0x64059807f0036 0xc25584bd0626 0x5c03982450052 0xce40f9815e80fb)) (q (w 0x3416b80190036 0x12ac074807d01d6 0x5c0018073097a 0x9d404140738052) (w 0x1e3a040c60b00fb 0x1ddc3e587a5000e 0x163c14282ec8107 0x20c23389690bae))))))) (q (q (q (q (q (q (w 0x335c1d08399034e 0x44c158833b15fe 0x5c02f80290102 0x44c158892b00e6) (w 0xa600b80290102 0x10ac041c26d0575 0x17c1fa802909be 0x872014c073002e)) (q (w 0x20c215829504b2 0x5c014820307ea 0x5c03980d700e6 0x1ce05980c48053) (w 0x1df43b181dd0f55 0xc5c480f719e6 0xcd40598603074e 0x5c01480730102))) (q (q (w 0x33cc42087aa80e7 0x52407b8bd31966 0x120400681f7005a 0x11e4059831d051a) (w 0xa4187801700e6 0x1d4a016c05f0006 0x20e3b98777129e 0x1ec4ab81b30181)) (q (w 0xb420f84bf00be 0x1dda042c01700e6 0xb4042877308b6 0x5c03984bf083e) (w 0x234109402d80be 0xf5423f8503031a 0x1ce00b8003061e 0x27343a1858f149d)))) (q (q (q (w 0x119c4ed8921050a 0x1b8c3bb87530106 0xa2424240858ee6 0xe4c18080930256) (w 0x2360018149047a 0x7dc1b688410f45 0x3400782490382 0xcec08a80b3011a)) (q (w 0xd2c00180e50102 0xe840d9839919ae 0x5c042807b0562 0xa4016807300be) (w 0x11343008450801f 0x55412f838908d2 0x24c2c3804503e2 0x137c059842b051a))) (q (q (w 0xb400783f5002e 0x5a007c02900be 0x43c0f1402d80de 0x175c1a5845f0612) (w 0x16bc1d0819b0732 0xac400681490726 0x113c059807f0036 0x12f4255801901d2)) (q (w 0xa4016805f001e 0x1d4a001c0170006 0x3e38d87770946 0x32d41ce80ef06a1) (w 0x4c200bc1230046 0xa6188821901ce 0x2b41b0802b1609 0xd041578a088057))))) (q (q (q (q (w 0x268a016c3411846 0x9ea022c6c315ce 0x96435a405f875a 0xf346a1878c80df) (w 0x1bea039c39d01de 0x2b2c63384f1050a 0x8ac01a8103054e 0x1c6c3a9877d0002)) (q (w 0x1ee001876f0dc6 0x1ec03980690e39 0x43b84017802e 0x1a6001876f0ea6) (w 0x5e4118395002d 0xafc11589951009 0x1e143ce876b00e7 0x5e00180170e62))) (q (q (w 0xf8c278813f0309 0xccc10f81a50202 0xab41138b4b10f6 0x1b8c3ba88230b3a) (w 0x1d4c001877d0e36 0xccc260821e810b 0x1e8c01e408d8006 0xdcc046403d8422)) (q (w 0x214152803d0127 0x24c3d9403d8356 0x1e143b5808583ba 0xf60ab8017007a) (w 0x17f204ac17f0df5 0x16740d584ad0362 0x1e74187813c813b 0x2644126822b008e)))) (q (q (q (w 0x3943b58205055a 0x74404e8785095a 0xf40e1803d0006 0x10440448694807b) (w 0x13204ec7550356 0xf43a9809d0126 0x1a40518078809b 0x24e001876f062a)) (q (w 0xfcc11383d902d9 0xab42ce809302a2 0xf402680938006 0xa026c04d19b2) (w 0x2143ce407380e6 0x1e14398876b00e6 0x3b414b404d809a 0x45a039c4110112))) (q (q (w 0x1cc0264085867a 0x117c315404d807a 0x3940448296813b 0xf601e804d095e) (w 0x8c03d404d913a 0x8ec00140239046 0x2965f2876a80f7 0xf402687310f0a)) (q (w 0x47c2dc87108153 0x1f5c15382f909e2 0x40c115803d035a 0x20143ce848d0006) (w 0x1452056c0030ed6 0x1f5c38784ef0846 0x1eb205bc003035a 0xdbc1238825104e)))))) (q (q (q (q (q (w 0x1ecc156811b01a2 0x88414980f702ce 0x2dc1bf83010606 0x6b43b580ad0616) (w 0x1f5c39888051046 0xf4054804d0e1e 0x33c414b40a98006 0x1e9c08440ad895a)) (q (w 0x2b425f87d70e1e 0x13940bf848d01f2 0x1dac3c2879d12f6 0x1eca056c4970006) (w 0xc3c0ee8991186e 0x2a401e876b015a 0x2ec0268785100a 0x34b4206404d8152))) (q (q (w 0x10540e0848908e2 0x3d4012802f08ea 0x10440d5803d052e 0x2ed41fd804d07b2) (w 0x21a012c0031042 0x7d416f840d0702 0xbe00185830b02 0xb1420a80630a3d)) (q (w 0xa5407981c1005e 0x10440d582970302 0xe8c206402f87b2 0xa540e082e70b02) (w 0x18e24081ab023a 0x945da83fb005d 0x96001804d1042 0x21e3a980a30edd)))) (q (q (q (w 0x12c116843d0735 0x2c745a380cf073e 0x1d6c3aa883f02ba 0x12e00187530dbe) (w 0x2cfc05784bf0139 0xf640ef804b009a 0x58c01e804d095e 0x945da804d007a)) (q (w 0xf2012c0250176 0x943988785014a 0x7042c485d48097 0xab407989a5042e) (w 0x1dac2db848d03a6 0xc02580250356 0x134c0318a72813b 0x12c0128821005e))) (q (q (w 0xc026809d07b2 0x9bc06784a8805f 0x12341878a11055a 0xbc026876b0b6e) (w 0x2ec00180250f0a 0x58c019404b805e 0x94026803d0f0a 0xbc05d804b005e)) (q (w 0x1df40f48770804b 0xb343d5402f8006 0x4c38f40338e52 0xcc2778cd303d2) (w 0xc4118cb5005e 0xce0438002805f 0xc26f8491183d 0x14540d6810a807b))))) (q (q (q (q (w 0x1d4c21184ef04e2 0x16dc371871b0efa 0x42a025c003196a 0x1361a0841f00fa) (w 0x4e38c86df0025 0xd6c28b8a530841 0x412031c003035a 0x208c65a80630dae)) (q (w 0xcd401740638006 0x9c403184bf0c16 0x32d4025804d0026 0x9400185b71046) (w 0xbe15685d68027 0x35343be404b8846 0x109417d404d8f2a 0x11fc3be819301b2))) (q (q (w 0x4ec1ea804d06fe 0x1d52026c0250026 0xe540118be5130a 0x13401280130276) (w 0x12fc05986028047 0x11fc27384a506b6 0x4c09d83d50046 0xcd41084023804a)) (q (w 0x4c1ea8023058e 0xcfc0bd4013804a 0x108c2eb4023804a 0x6b42528c8f14a6) (w 0x48c026c0030b6e 0x132031c129055a 0xa0c0e7807d855a 0x18c18585bd02c2)))) (q (q (q (w 0x4c0118025067e 0x18e1ea82c68047 0x4c01180b50049 0x8e02080248027) (w 0x107c24240138026 0x15cc1cf404181ca 0x4a401e822500e2 0x323c0d580cf090a)) (q (w 0x4e446b80030b6e 0x1042db8033073a 0x9400981ab095a 0x7dc607403d8006) (w 0x137c034842b051e 0x6ac25684850086 0x317c0344043804a 0x9b44fe406984e6))) (q (q (w 0x1a4148883f04b2 0xf41ea8043019e 0x12a01ec013004a 0x28c2021c0030b6e) (w 0xabc61189fd025e 0xc1ea8341005a 0x12e1ea8068805b 0x10a034c3350265)) (q (w 0x125c3a986e30eea 0xc3c03440438efa 0x7a43ab40698006 0xe7a043c0030ec6) (w 0x1c427e803b0b1e 0x4e44c882251422 0x1c600185b7191e 0x1040218069010e)))))))) (q (q (q (q (q (q (q (w 0xf401281ab095a 0x72414540418026 0xf541bf847f0a06 0x9401e830f0082) (w 0x8c00980bb0026 0xacc12d870a8027 0x175c334859f0b1e 0x16dc09c84671632)) (q (w 0x16dc01a875d0006 0x163458c40238006 0x1f7437f8af3182e 0xcb45e3836503b2) (w 0x16dc0098c8f0bc6 0x4c68580258006 0x4c5e7403d8006 0x2c643ae40418006))) (q (q (w 0xc2db858904e2 0x10c038810a8087 0xc009804103b2 0x5d4582403d807a) (w 0xacc38586ed13d2 0x175c334859f0b1e 0x4e42338b1919fe 0x1c62020c0030b6e)) (q (w 0x1c92021c76b16fe 0x1d72034c7e516fe 0x5ac3a9407192da 0x21e00987850eee) (w 0x13944bd8a130129 0x10a04ac22b0002 0x83c048409d95ea 0x192c34b82d3053e)))) (q (q (q (w 0x17dc35281210bba 0x2d1458e8b4902fa 0x33643ae40918b3a 0xa052c0130fca) (w 0x1dac2dc8095812a 0x2a6001879d091a 0x3524054816b0121 0x4541ce80a50942)) (q (w 0x4c1ca8087002e 0x3c41064017807a 0xdbc0a080030cd2 0x1c43c7402b8056) (w 0x246157820a80e3 0x24419a802b0ead 0x3740ff863f0c76 0xe5404a883f127a))) (q (q (w 0x12846a48b7507aa 0xc23386690026 0x303c2e585d88057 0xac3aa8b93055a) (w 0xb41ce807108ce 0x4c00b83d50096 0x9e40074017807a 0x3e00180130eee)) (q (w 0x1e6a015c37f0119 0x2d246688b2f01b6 0x1e944228b45163a 0x1c9437a875d0056) (w 0xb60098d490fca 0x33fc27f80ef0ed5 0x3c016804f08ce 0x26cc6a48017007a))))) (q (q (q (q (w 0x119c34e400f8026 0xb63c287770e36 0x27439886d70b29 0x3c016804300d2) (w 0x3e00989b31a92 0xc3c02e82410005 0x1bd42ca875c805b 0x4c3f280438f96)) (q (w 0x13e4a980568097 0x2c3c0e2824314f5 0x1a4c40283ef0162 0x2dd400e81fb0c6e) (w 0x1dac3d98841108a 0x12842338cff009e 0x1ac183401d8006 0x12c2508d49003a))) (q (q (w 0x3c1878087005a 0xc00b803d0026 0x2c14138875c801f 0x6b41ad84bf0c06) (w 0x4c4d9813b028a 0x16bc1bf841309ce 0xf400783d505be 0x119c017401d802e)) (q (w 0x1e92016c7770ea6 0x4c3ae81dd069a 0x2c1413e85d6805f 0xb401784a108ce) (w 0x139c2d7801d061e 0x3c1ea841305be 0xf4009801706fe 0x9dc16d8142801f)))) (q (q (q (w 0x2ed40a587530ed6 0xc3c25c4017801e 0x213c2ad82f30eaa 0x1d7424d83ef15c6) (w 0x4c3b180170b6e 0x4b439140178006 0xe457186f4803b 0x243c2402d8006)) (q (w 0x17542c4814f0013 0x2ed40a585b7055a 0xc00b800f0026 0x5c1568150805f) (w 0xc8c3be40398006 0x1ddc019830f0006 0x113c62f40338026 0xf600987e50f4a))) (q (q (w 0x1cbc2ed81831451 0xf41fe884f19d6 0x175411480a70b12 0x264401b824d0bae) (w 0xab4019820503ba 0xbc01c85b70146 0xc0078395002e 0x43425d8324802f)) (q (w 0x6fc2fd859304ce 0x36c0ff864502d2 0xb042f488451082 0x1d6c36f802b0eae) (w 0x21743b183ef19a2 0xc009875d0e32 0xc0098b908057 0xce009875c805f)))))) (q (q (q (q (q (w 0x1e243cb83dd0f55 0x1774169820f020e 0xc5403c40378006 0xdc38f4039801e) (w 0x17dc019847d0072 0x5c66c859d120e 0x10e44b04037805e 0x3643c687950073)) (q (w 0x5e201ec0031a9a 0x20fc49e83ef0556 0xf4391871d0e52 0xdc0ae8b1d03ce) (w 0x3c00b802f073a 0x1d4a017c0030026 0x1df201bc00f0126 0xdc59f815d068e))) (q (q (w 0x5c3ba87770e36 0xde0018013001e 0x5c0078cd90055 0xe2015c037005e) (w 0x1c643ad876301b2 0xb437f402f8006 0x10c017801d0b2a 0xdc0158b1d02ba)) (q (w 0x4c007801710ba 0x1e14139814e8057 0x243b5402d801e 0x9dc02f81728013) (w 0xac0a5802d0012 0x2600b800f0026 0xbd41a585ed07e1 0xfbc24d848f05e2)))) (q (q (q (w 0x16bc3be802b8006 0x1dbc3a9822b006a 0xc1ec80130eee 0x12fc07280de805f) (w 0x1d6c2fe85630956 0xe7466c859d0eaa 0x5c1ec8013005e 0xbe007800903be)) (q (w 0x20142d7822b0055 0xc3f2848d0ed6 0xde1ec80130032 0xf6401780190f39) (w 0xbc01b800f002e 0x37a017c00f002e 0x58c25580e50112 0xf640ef80130be6))) (q (q (w 0x58c1198050806f 0xe601b83d9061e 0xb401c83d90031 0x5c004802f006e) (w 0x1dc1714009801e 0x8444e8009067a 0x22007c5f30012 0x55c004401784ca)) (q (w 0xc051876a8043 0x1b7c3ad8022805b 0x8e00180a30026 0x113c03782af1461) (w 0x28c011802d067e 0x8e0018bb50012 0x9c441c8041089d 0x1e3c3c6879d0eaa))))) (q (q (q (q (w 0x240098023136a 0x8e00185b7176a 0xcfc44582af183d 0x5e00b8022805b) (w 0xcfc01482830df9 0x2ed400b8035091a 0x2401183110b6e 0x6743ee40178006)) (q (w 0xde44bb83668047 0x1eac14d80090662 0xf641158171193a 0x1d8a017c7290006) (w 0xde420984e70186 0xcc3ab800307b2 0x4c007885d0e32 0x11943d6400f920e))) (q (q (w 0xab40578b4b048e 0x1bd43928c470b3a 0x7401a85b10456 0x5ac0018013001e) (w 0x104a01bc017001e 0x1c943d283790046 0xba011c3d90026 0xf6442e80230056)) (q (w 0x8ac00085af006e 0x5c009800f006a 0x8e3aa800f8006 0xfcc3c485af013d) (w 0x5ac1ec82ad120e 0x4c007878f0046 0x16c019400f802e 0xc00989b3001e)))) (q (q (q (w 0x12fc353843e8047 0x8c1ea833f1116 0x1401980170012 0x3272002c00f0012) (w 0x4c3f28731055a 0x14115828100c6 0xc00780170012 0x4c0078176800b)) (q (w 0x141ec862f0006 0xb2002c0170012 0x3c002879d07aa 0x22002c0170012) (w 0x16002800f8176 0xcfc01482830db9 0x5e0048311100a 0xa0c0fb82190089))) (q (q (w 0x4c042833d14d2 0x8e00480050616 0x4c3ae807d0e49 0x2b9c39440298046) (w 0x1cc4100876a8057 0xa401180050012 0x7dc01587628047 0xa45cc80230d46)) (q (w 0x1400989b3004a 0x22011c0030012 0x2ec01140258136 0xa0c36140238012) (w 0xc2c00987e5067e 0xa600280090542 0x622010c89d0041 0x2419e802507aa))))))) (q (q (q (q (q (q (w 0x6544024025800a 0x3dc00983d50fca 0x24185837f0606 0xae0018023000a) (w 0x1f940d68bf70171 0xac0c4833f0e62 0xc0c07b80131366 0x14004830b06fe)) (q (w 0x960118021004a 0xa400b849515c5 0xc0c07b80250042 0x14185802306fe) (w 0x44200bc0030012 0xdfc18183d901c2 0x5c00280090616 0x8e0078bb50043))) (q (q (w 0x18d43f282c902c9 0x24002830b0026 0xc01180170296 0x1f1a002c00f0042) (w 0x2600287850156 0x3e18b8113084d 0x6e4009c9210ed5 0x12d200bc0050966)) (q (w 0x5bc3b1402181da 0x8e001875b0eba 0x2ac51781a10ee1 0x181420d8430804b) (w 0x8141db82710c16 0x242db87730eb2 0x940018005176a 0x1400184b30b6e)))) (q (q (q (w 0xa60a88002804b 0x1f1c015c34302f5 0x143ac82ad0052 0x1dac0398074805b) (w 0xac40158029002e 0x142598025005a 0x1ffc00d807e802f 0x96059801b800a)) (q (w 0x2ed415687c7009a 0x1400b84b30eb2 0x142598017151a 0xa619d8080802f) (w 0x24f43d0843b0f15 0xc6410281dd076e 0x1d6439080170ee6 0xc401580050006))) (q (q (w 0x130c1ad402d800a 0x16c4005879b09ce 0xc2411085570b5e 0x177c161820f0712) (w 0xb643d0878b01ee 0x20fc2a28cd105aa 0x1bbc3db80d9059a 0xc25281ad104e)) (q (w 0x14007400b800a 0xdbc0f6879a801f 0xe2405e402f8006 0x3f401787a10092) (w 0x1bbc3db87bf104a 0x1f1c0d68ac9104e 0x2c3b984a5113a 0x1dcc00780050006))))) (q (q (q (q (w 0x1d6444e800b0f8e 0x143908017005a 0x3e44680fa8017 0x1bc21881d50c05) (w 0x1dcc66c87c7111a 0x143ac800b002e 0xe244db807a805b 0x1e840db8369062e)) (q (w 0xb400787c7120e 0x3e002800b002e 0x223403781d50035 0xd1c3df401b802e) (w 0xc00287b70f72 0x2bc537846e805b 0x1efc3ac80cf093e 0xb41fc8411052e))) (q (q (w 0x12fc26686a50d5e 0x17dc2fe85e50bce 0x5c00d87c70b3a 0x3c00587210f6e) (w 0x24398400b800a 0x3e290800a8013 0x3c00dc723038d 0xa438f402d8016)) (q (w 0x1c6c0a2871d000e 0x107c29087230dae 0x24c401680090016 0x1dd403340078016) (w 0x2ac00d40298016 0x22a014c00b0052 0x5c0a580090156 0x1e01480070016)))) (q (q (q (w 0x1b62004c0130015 0xc2ed85e90132 0xb401587308027 0x2c4988007001e) (w 0x8c4538756801f 0x169437b836a8047 0x20dc51e81ed0bf2 0x2c743d287dd0bd2)) (q (w 0xa60018a9d1242 0x17e409b8d370b25 0x4c34382cf106e 0x1e0c323863f0db2) (w 0x2a0401d822b0efe 0x1544f18c9d0546 0x245454e81a30052 0x74154892113b6))) (q (q (w 0x1cc42e8b1d0046 0x1c00780cd002e 0x9a200bc0030016 0x24542018405085e) (w 0x2451e877f0d2e 0x2c15483ef0e1e 0x20143b5800300aa 0x217400b87e50f66)) (q (w 0x1c03980cd0056 0x2a340054007801e 0x6c0a54007800e 0x1e0058007001e) (w 0x1a004c0b305dd 0x143ac400b822a 0x142438772801f 0x321410b8890802f)))))) (q (q (q (q (q (w 0x273200dc78b0542 0x16742fe83a10a1e 0x8e007801d8562 0x142f9801d017d) (w 0x1dac00ec023113a 0x1c25682968047 0x542cf81988053 0x25a44af8579080a)) (q (w 0x125c1f780b108ce 0xc15887630eba 0x3c011841f0052 0x3a00ac00701ca) (w 0xb6200ac0151262 0xa41b687b9003e 0x1dcc00b841f040a 0x39400a87b70dde))) (q (q (w 0x5e003800b000a 0x167c4af84d101c5 0xfbc2dc85b1139a 0x125c3bb808308ce) (w 0x1e1420f877d0052 0x39400e87750dc6 0x1c0028003002e 0x8a40088256803f)) (q (w 0x7744c8824d0586 0x327c102884d1422 0x7c1d081a70376 0xc00a8017056e) (w 0x56449380588023 0x22fc324806d02a6 0xb0c34482290c6e 0x264412680dd01aa)))) (q (q (q (w 0x284442681dd1832 0x1edc3778773040a 0x14001800b055a 0x5400882ad1256) (w 0xd52008c02b0017 0x1f1c00580eb052a 0xc003801d0022 0x255c3e34011800a)) (q (w 0x1dac002801d0022 0x14c08e4015803a 0x1c00a800b01d6 0x2c075801b000a) (w 0x444988005000e 0x2c25580648017 0x32bc3b94011800e 0x2c0128005001e))) (q (q (w 0x1dac36f8060801f 0xb4a00ac00f0ea6 0x7f43f881f70bbe 0x1d4c013875d0ec6) (w 0xa41d680b30b6e 0x2c00a84bd0032 0xc4c00840178006 0xf3c3c24011800a)) (q (w 0x13e200eccd70eea 0x3364028838b029a 0xa241cc834b003a 0x12ac0748485001a) (w 0x3c00b82b70016 0x17e200fc007000a 0x1e142af8c930026 0x2e0c25f8cd70eea))))) (q (q (q (q (w 0x2241cc83a102ea 0x8e00782b70016 0x17e410d822b0025 0x12fc66b85951926) (w 0x5d400580891706 0x3c15b83990742 0xff44c740138006 0x16e45258a450546)) (q (w 0x1f5c3d386b10c82 0xe640ba80230026 0x7c0448b830742 0x3c00582b719ae) (w 0x78a009c003002e 0x35441848477024e 0xfc14c808f012e 0x7f40f881ef0b0e))) (q (q (w 0x3412882890166 0x121400883ad004e 0x12f400c802901d2 0x1c00584ab0026) (w 0x7dc004400d8006 0x33c00a875305b2 0x740074009801a 0x1d3451540118012)) (q (w 0x175422f84330142 0x12ac2db81bd0bae 0x1c00182b70016 0x66c0cf81af01ae) (w 0x2400680e51242 0x12f43718775001e 0x46003800b0022 0x1b642db8c8f0e91)))) (q (q (q (w 0x6bc65889db0132 0x20fc1d085df033e 0xadc008884505aa 0x3406780e50012) (w 0x260038003001e 0x1c00480eb040d 0x3e170879c801b 0x1bb4484817f05f1)) (q (w 0x2d1c2fb815d0bba 0x91c5b681f70042 0x16e4004822b0496 0xab42ce85d50b62) (w 0x1e8400d8003001a 0x1bbc3db80eb120e 0x1f1c00280070012 0x7e41d74005800a))) (q (q (w 0x240758cd705c2 0x4d2008c0070006 0x67c0cd865b12e6 0x11c0108b831242) (w 0x92c52f87b303ee 0x8ac000822f167a 0x24075800b0956 0x1f5c387800d056e)) (q (w 0xc00380050022 0x4400480eb001e 0x7f2000c007000a 0xa401382950166) (w 0x240758001097a 0x380030016 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h30 h52 h56 h58 h59 h60 h64 h73 h84 h105 h107 h109
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4141 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u22 Z871 22),(R (R Z1839 u52 52) u164 164),Z3200⟩,⟨(R u7 Z305 7),(R u7 Z1146 7),(R u106 (R u105 Z2150 105) 106),Z3501⟩,⟨Z500,(R (R Z1389 u89 89) u123 123),Z2418,(R Z3924 u107 107)⟩,⟨(R u7 Z723 7),Z1588,(R u101 Z2729 101),Z4028⟩⟩,⟨⟨(R u1 Z45 1),Z917,(R u37 Z1885 37),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z336 7),(R u56 (R u22 Z1186 22) 56),(R u60 Z2240 60),Z3651⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1470 u30 30) u157 157),Z2482,Z3945⟩,⟨Z762,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u22 Z2771 22),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z976,(R u101 Z1932 101),Z3323⟩,⟨(R u71 Z370 71),(R u57 Z1242 57),Z2332,Z3757⟩,⟨Z602,Z1542,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3968⟩,⟨Z782,Z1654,Z2832,Z4072⟩⟩,⟨⟨Z185,(R (R Z1072 u69 69) u86 86),Z2022,Z3388⟩,⟨(R Z465 u42 42),(R Z1335 u89 89),(R u106 Z2373 106),(R Z3900 u84 84)⟩,⟨Z687,Z1565,(R (R Z2641 u113 113) u123 123),(R Z3989 u84 84)⟩,⟨Z804,(R u106 Z1752 106),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z877 22),Z1847,(R Z3208 u125 125)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1161 71),Z2188,Z3521⟩,⟨Z514,(R (R Z1393 u89 89) u123 123),Z2437,Z3928⟩,⟨(R u71 Z736 71),Z1592,Z2753,Z4034⟩⟩,⟨⟨(R u65 Z65 65),Z924,(R u101 Z1896 101),Z3294⟩,⟨(R u7 Z342 7),(R u22 Z1193 22),(R u106 Z2260 106),Z3666⟩,⟨Z579,(R (R Z1495 u89 89) u125 125),Z2486,(R Z3952 u107 107)⟩,⟨Z769,Z1637,Z2796,Z4055⟩⟩,⟨⟨Z153,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z3351⟩,⟨(R u1 Z398 1),(R u57 Z1250 57),Z2344,Z3821⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z1552 u86 86),(R (R Z2589 u113 113) u122 122),Z3973⟩,⟨Z790,Z1658,(R Z2856 u120 120),Z4078⟩⟩,⟨⟨(R Z192 u84 84),(R u22 Z1089 22),Z2029,Z3417⟩,⟨(R u106 Z481 106),(R (R Z1339 u89 89) u122 122),Z2383,Z3906⟩,⟨Z701,Z1571,(R (R Z2646 u113 113) u123 123),(R Z3994 u84 84)⟩,⟨(R u1 Z814 1),(R u106 Z1758 106),(R u57 Z3112 57),(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z882 22),Z1864,Z3226⟩,⟨(R u71 Z322 71),(R u71 Z1169 71),(R (R Z2195 u59 59) u171 171),Z3613⟩,⟨(R (R Z541 u73 73) u107 107),Z1432,(R (R Z2456 u64 64) u176 176),Z3936⟩,⟨(R u71 Z745 71),Z1604,(R u22 Z2760 22),Z4039⟩⟩,⟨⟨(R u65 Z71 65),Z940,(R u37 Z1907 37),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u71 Z361 71),(R u56 (R u22 Z1197 22) 56),(R (R Z2274 u107 107) u124 124),Z3691⟩,⟨Z591,Z1527,(R u57 Z2497 57),Z3958⟩,⟨Z773,Z1643,(R u56 Z2807 56),Z4060⟩⟩,⟨⟨Z158,(R u22 Z1025 22),(R u37 (R u7 Z1971 7) 37),Z3372⟩,⟨Z441,Z1288,(R Z2354 u42 42),Z3854⟩,⟨Z661,Z1556,Z2606,Z3979⟩,⟨Z796,Z1712,(R u56 Z2869 56),Z4089⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R u22 Z1100 22) u30 30) u150 150),Z2048,Z3427⟩,⟨(R u106 Z485 106),Z1355,Z2389,Z3910⟩,⟨(R u7 Z707 7),Z1579,(R (R (R Z2699 u84 84) u120 120) u124 124),Z4018⟩,⟨(R u65 Z843 65),Z1787,(R u57 Z3123 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4161,(R u1 Z41 1),(R u1 Z41 1)⟩,Z910,Z1868,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z331 71),(R u71 Z1175 71),Z2230,Z3639⟩,⟨Z557,(R (R Z1446 u84 84) u124 124),Z2464,(R Z3940 u84 84)⟩,⟨(R u71 Z751 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u56 (R u22 Z2766 22) 56),Z4044⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z964 u84 84),(R u37 Z1911 37),Z3318⟩,⟨(R u71 Z366 71),(R u56 Z1201 56),(R u37 Z2290 37),Z3746⟩,⟨Z596,Z1533,Z2541,Z3963⟩,⟨Z777,Z1649,(R u56 Z2813 56),Z4067⟩⟩,⟨⟨Z163,Z1060,(R u101 (R u71 Z1997 71) 101),Z3382⟩,⟨Z452,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2369,Z3896⟩,⟨Z670,Z1560,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3984 u84 84)⟩,⟨Z800,(R Z1734 u42 42),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4101⟩⟩,⟨⟨Z291,(R u7 Z1135 7),(R u106 (R u105 Z2144 105) 106),Z3469⟩,⟨Z494,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2398,Z3918⟩,⟨(R u7 Z716 7),Z1583,(R u37 Z2710 37),Z4023⟩,⟨(R u22 Z865 22),Z1818,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4142 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,(R (R Z1842 u52 52) u164 164),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z311 7),(R u7 Z1148 7),(R u106 (R u105 Z2152 105) 106),Z3505⟩,⟨Z503,(R (R Z1390 u89 89) u123 123),(R (R Z2430 u107 107) u109 109),Z3925⟩,⟨(R u7 Z725 7),Z1589,(R u101 Z2736 101),Z4029⟩⟩,⟨⟨(R u65 Z62 65),Z919,(R u37 (R Z1888 u5 5) 37),(R Z3262 u123 123)⟩,⟨(R u7 Z339 7),Z1187,Z2241,Z3661⟩,⟨Z575,(R (R Z1471 u30 30) u157 157),Z2483,Z3946⟩,⟨Z764,Z1633,(R u22 Z2772 22),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z982,(R u101 Z1934 101),Z3324⟩,⟨Z386,(R u57 Z1244 57),Z2333,Z3767⟩,⟨Z605,Z1545,Z2579,Z3969⟩,⟨Z785,Z1655,Z2843,Z4073⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z1073 u69 69) u86 86),(R u56 Z2023 56),Z3390⟩,⟨Z478,(R (R Z1336 u89 89) u122 122),(R u106 Z2374 106),Z3903⟩,⟨Z694,Z1566,(R (R Z2642 u113 113) u123 123),(R (R Z3991 u84 84) u107 107)⟩,⟨Z806,(R u106 Z1753 106),(R u57 Z3106 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z878,Z1852,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z319 71),(R u71 Z1163 71),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3609⟩,⟨Z515,Z1421,Z2439,Z3929⟩,⟨(R u71 Z739 71),Z1597,(R u56 Z2754 56),Z4035⟩⟩,⟨⟨(R u65 Z67 65),Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3300⟩,⟨(R u7 Z343 7),(R u22 Z1194 22),(R u106 Z2262 106),Z3670⟩,⟨Z582,(R (R Z1496 u89 89) u125 125),Z2487,Z3953⟩,⟨Z770,Z1638,(R (R Z2802 u86 86) u120 120),(R Z4057 u107 107)⟩⟩,⟨⟨Z155,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z3352⟩,⟨(R u1 Z401 1),(R u57 Z1251 57),Z2345,Z3823⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1553,(R (R Z2591 u113 113) u122 122),Z3974⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),(R Z2857 u120 120),Z4079⟩⟩,⟨⟨Z247,(R (R (R u22 Z1097 22) u30 30) u150 150),(R u56 Z2030 56),Z3420⟩,⟨(R u106 Z482 106),Z1341,Z2385,Z3907⟩,⟨Z703,Z1572,Z2676,(R Z3997 u84 84)⟩,⟨(R u1 Z817 1),(R Z1761 u97 97),(R u57 Z3116 57),(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z883 22),Z1865,Z3231⟩,⟨(R u71 Z327 71),(R u71 Z1171 71),Z2223,Z3632⟩,⟨(R (R Z545 u73 73) u107 107),(R (R Z1442 u84 84) u124 124),(R (R Z2458 u64 64) u176 176),Z3937⟩,⟨(R u71 Z746 71),Z1605,(R u22 Z2762 22),Z4040⟩⟩,⟨⟨Z87,Z943,(R u37 Z1908 37),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z362 71),(R u56 (R u22 Z1198 22) 56),(R u37 Z2278 37),Z3696⟩,⟨Z593,Z1529,(R u57 Z2499 57),Z3959⟩,⟨Z774,Z1644,(R u56 Z2808 56),Z4063⟩⟩,⟨⟨Z160,(R u22 Z1028 22),(R u37 (R u7 Z1973 7) 37),Z3373⟩,⟨Z443,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u106 Z2366 106),Z3866⟩,⟨Z663,Z1557,Z2613,(R Z3981 u84 84)⟩,⟨Z797,Z1724,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R u22 Z1102 22) u30 30) u150 150),Z2052,Z3430⟩,⟨(R u106 Z486 106),Z1358,Z2392,Z3913⟩,⟨(R u7 Z710 7),Z1580,Z2700,Z4019⟩,⟨(R u65 Z849 65),Z1788,Z3158,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4167,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z912 u84 84) u86 86),Z1869,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z332 71),Z1182,(R u60 Z2231 60),Z3641⟩,⟨(R (R Z569 u28 28) u140 140),Z1447,Z2465,Z3942⟩,⟨Z758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 Z2767 56),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z966 u84 84),(R u37 Z1912 37),Z3319⟩,⟨(R u71 Z367 71),(R u56 Z1202 56),(R u37 Z2291 37),Z3752⟩,⟨Z597,Z1536,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3964⟩,⟨Z778,Z1650,(R u56 Z2815 56),Z4068⟩⟩,⟨⟨Z164,Z1064,(R u101 (R u71 Z1999 71) 101),Z3384⟩,⟨Z454,Z1325,Z2370,Z3897⟩,⟨(R (R Z675 u30 30) u142 142),Z1562,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3985 u84 84)⟩,⟨Z801,(R Z1737 u42 42),(R u57 Z2923 57),Z4104⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u7 Z1137 7),(R u106 (R u105 Z2145 105) 106),Z3471⟩,⟨Z496,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2401,Z3919⟩,⟨(R u7 Z719 7),Z1584,(R u37 Z2712 37),Z4024⟩,⟨Z866,Z1819,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4145 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z875 22),(R (R Z1843 u52 52) u164 164),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z312 7),(R u7 Z1149 7),(R (R u106 Z2169 106) u122 122),Z3506⟩,⟨Z509,(R (R Z1391 u89 89) u123 123),(R (R Z2434 u107 107) u109 109),Z3926⟩,⟨(R Z728 u143 143),Z1590,(R u101 Z2742 101),Z4032⟩⟩,⟨⟨(R u65 Z63 65),Z921,(R u101 Z1889 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z340 7),(R u56 Z1189 56),(R u60 Z2242 60),Z3663⟩,⟨Z576,(R (R Z1472 u30 30) u157 157),Z2484,Z3948⟩,⟨Z765,Z1635,(R u22 Z2773 22),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z991 u28 28) u148 148),(R u101 Z1937 101),Z3327⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),Z2339,Z3818⟩,⟨(R Z621 u5 5),(R Z1550 u86 86),Z2583,Z3970⟩,⟨Z787,Z1656,Z2850,Z4074⟩⟩,⟨⟨(R Z190 u84 84),(R u22 Z1077 22),(R u56 Z2025 56),Z3412⟩,⟨(R u106 Z479 106),(R (R Z1337 u89 89) u122 122),Z2375,Z3904⟩,⟨Z699,Z1568,(R Z2643 u113 113),(R Z3992 u84 84)⟩,⟨Z809,Z1754,(R u57 Z3110 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4151,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z879,Z1854,Z3211⟩,⟨(R u71 Z320 71),(R u71 Z1165 71),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3610⟩,⟨Z519,Z1423,Z2444,Z3930⟩,⟨(R u71 Z740 71),Z1598,(R u56 Z2755 56),Z4036⟩⟩,⟨⟨(R u65 Z68 65),Z932,Z1905,Z3306⟩,⟨(R u7 Z344 7),(R u56 (R u22 Z1195 22) 56),(R u106 Z2264 106),Z3689⟩,⟨Z584,(R (R Z1498 u89 89) u125 125),(R u57 Z2490 57),Z3954⟩,⟨Z771,Z1639,(R (R Z2803 u86 86) u120 120),Z4058⟩⟩,⟨⟨Z156,(R (R (R Z996 u28 28) u52 52) u148 148),Z1958,Z3353⟩,⟨(R (R Z410 u41 41) u137 137),(R u57 Z1253 57),Z2349,Z3824⟩,⟨Z652,Z1554,(R (R Z2592 u113 113) u122 122),Z3975⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R u56 Z2862 56),Z4082⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R u22 Z1098 22) u30 30) u150 150),(R u56 Z2031 56),Z3424⟩,⟨Z483,Z1352,Z2386,Z3908⟩,⟨Z704,Z1574,(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z3998 u84 84)⟩,⟨(R Z833 u145 145),Z1765,(R u57 Z3117 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4157,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,Z1866,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z328 71),(R u71 Z1172 71),Z2228,Z3633⟩,⟨Z546,(R (R Z1444 u84 84) u124 124),(R (R Z2460 u64 64) u176 176),Z3938⟩,⟨(R u71 Z748 71),Z1606,(R u56 Z2764 56),(R Z4042 u107 107)⟩⟩,⟨⟨Z88,Z958,(R u37 Z1909 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z363 71),Z1199,(R u37 Z2284 37),Z3742⟩,⟨Z594,Z1530,(R u57 Z2503 57),(R Z3960 u84 84)⟩,⟨Z775,Z1645,(R u56 Z2810 56),Z4064⟩⟩,⟨⟨Z161,(R u22 Z1032 22),(R u37 (R u7 Z1974 7) 37),Z3375⟩,⟨Z446,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 Z2367 106),Z3868⟩,⟨Z665,Z1558,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3982 u84 84)⟩,⟨Z798,Z1725,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4093⟩⟩,⟨⟨Z284,Z1129,Z2055,Z3445⟩,⟨(R Z487 u73 73),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3915⟩,⟨(R u7 Z713 7),Z1581,(R u37 Z2703 37),Z4020⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1813 u97 97) u107 107),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z913 u84 84) u86 86),(R u37 Z1876 37),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u22 Z1183 22),Z2232,Z3644⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1468 u30 30) u157 157),Z2467,Z3943⟩,⟨Z759,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u56 (R u22 Z2768 22) 56),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z968 u84 84),(R u37 Z1913 37),Z3321⟩,⟨(R u71 Z368 71),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z2299 u41 41) u173 173),Z3754⟩,⟨Z598,Z1538,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3965⟩,⟨Z779,Z1651,Z2817,Z4069⟩⟩,⟨⟨Z178,Z1067,(R u101 (R u71 Z2000 71) 101),Z3385⟩,⟨Z457,Z1326,Z2371,Z3898⟩,⟨Z685,Z1563,Z2627,(R Z3987 u84 84)⟩,⟨Z802,(R u106 Z1749 106),(R u57 Z2925 57),(R Z4106 u107 107)⟩⟩,⟨⟨(R u7 Z303 7),(R u7 Z1139 7),(R u106 (R u105 Z2147 105) 106),Z3472⟩,⟨Z497,Z1372,Z2406,Z3920⟩,⟨(R u7 Z720 7),Z1585,(R u37 Z2716 37),(R Z4026 u107 107)⟩,⟨Z868,Z1825,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z876 22),(R (R Z1844 u52 52) u164 164),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z314 7),(R u71 Z1158 71),Z2179,Z3519⟩,⟨Z512,(R Z1392 u123 123),Z2435,Z3927⟩,⟨(R u71 Z733 71),Z1591,(R (R Z2748 u113 113) u125 125),Z4033⟩⟩,⟨⟨(R u65 Z64 65),Z922,(R u101 Z1892 101),Z3293⟩,⟨(R u7 Z341 7),(R u56 Z1191 56),(R u60 Z2243 60),Z3665⟩,⟨Z578,Z1476,Z2485,Z3950⟩,⟨Z768,Z1636,Z2784,Z4054⟩⟩,⟨⟨Z141,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z3328⟩,⟨(R u1 Z392 1),(R u57 Z1248 57),Z2343,Z3820⟩,⟨Z628,(R Z1551 u86 86),(R (R Z2588 u113 113) u122 122),(R Z3972 u107 107)⟩,⟨Z788,Z1657,(R Z2855 u120 120),Z4077⟩⟩,⟨⟨(R Z191 u84 84),(R u22 Z1083 22),(R u56 Z2028 56),Z3413⟩,⟨Z480,(R (R Z1338 u89 89) u122 122),Z2382,Z3905⟩,⟨Z700,Z1569,(R (R Z2644 u113 113) u123 123),(R Z3993 u84 84)⟩,⟨Z811,(R u106 Z1755 106),(R u57 Z3111 57),Z4113⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u22 Z881 22),Z1857,Z3225⟩,⟨(R u71 Z321 71),(R u71 Z1167 71),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3612⟩,⟨Z525,Z1426,Z2450,Z3935⟩,⟨(R u71 Z742 71),Z1603,(R u56 (R u22 Z2757 22) 56),Z4038⟩⟩,⟨⟨(R u65 Z69 65),Z935,(R u37 Z1906 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z360 u136 136),(R u22 Z1196 22),Z2267,Z3690⟩,⟨Z588,(R (R Z1499 u89 89) u125 125),(R u57 Z2493 57),Z3955⟩,⟨Z772,Z1642,Z2806,Z4059⟩⟩,⟨⟨Z157,Z1023,(R u37 (R u7 Z1962 7) 37),Z3359⟩,⟨Z440,(R u57 Z1254 57),(R Z2351 u42 42),Z3825⟩,⟨Z656,Z1555,Z2594,Z3978⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u56 Z2863 56),(R Z4087 u107 107)⟩⟩,⟨⟨(R u22 Z264 22),(R (R u22 Z1099 22) u150 150),Z2033,Z3425⟩,⟨(R u106 Z484 106),Z1353,Z2388,Z3909⟩,⟨Z705,Z1577,(R (R (R Z2698 u84 84) u120 120) u124 124),Z4017⟩,⟨(R u65 Z840 65),Z1773,(R u57 Z3118 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4160,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,Z1867,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z330 71),(R u71 Z1174 71),(R u60 Z2229 60),Z3635⟩,⟨Z551,(R (R Z1445 u84 84) u124 124),(R (R Z2461 u64 64) u176 176),Z3939⟩,⟨(R u71 Z749 71),Z1614,(R u56 Z2765 56),Z4043⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z961,(R u37 Z1910 37),Z3317⟩,⟨(R u71 Z365 71),(R u56 Z1200 56),(R u37 Z2285 37),Z3743⟩,⟨Z595,Z1532,Z2511,Z3962⟩,⟨Z776,Z1646,(R u56 Z2811 56),Z4065⟩⟩,⟨⟨Z162,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),Z3380⟩,⟨Z451,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2368 106),Z3895⟩,⟨Z667,Z1559,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3983 u84 84)⟩,⟨Z799,Z1728,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4099⟩⟩,⟨⟨Z288,(R u7 Z1132 7),(R Z2060 u120 120),Z3449⟩,⟨Z493,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2395,Z3916⟩,⟨(R u7 Z714 7),Z1582,(R u37 Z2706 37),Z4022⟩,⟨Z864,(R (R Z1817 u97 97) u107 107),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z916 u84 84) u86 86),(R u37 Z1883 37),(R (R Z3259 u123 123) u125 125)⟩,⟨Z334,(R u22 Z1184 22),(R u60 Z2233 60),Z3645⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1469 u30 30) u157 157),Z2480,Z3944⟩,⟨Z761,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 (R u22 Z2769 22) 56),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z971,(R u37 Z1914 37),Z3322⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),Z2329,Z3756⟩,⟨Z599,Z1539,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3966⟩,⟨Z780,Z1653,Z2824,(R Z4071 u107 107)⟩⟩,⟨⟨Z180,(R (R Z1070 u69 69) u86 86),Z2011,Z3386⟩,⟨(R Z462 u42 42),Z1331,(R u106 Z2372 106),(R Z3899 u84 84)⟩,⟨Z686,Z1564,Z2639,(R Z3988 u84 84)⟩,⟨Z803,Z1750,(R u57 Z2927 57),Z4107⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1143 7),(R u106 (R u105 Z2148 105) 106),Z3500⟩,⟨Z499,(R Z1388 u89 89),Z2408,(R Z3923 u107 107)⟩,⟨(R u7 Z722 7),Z1586,(R Z2722 u181 181),Z4027⟩,⟨(R u22 Z869 22),Z1831,Z3199,(R Z4140 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
