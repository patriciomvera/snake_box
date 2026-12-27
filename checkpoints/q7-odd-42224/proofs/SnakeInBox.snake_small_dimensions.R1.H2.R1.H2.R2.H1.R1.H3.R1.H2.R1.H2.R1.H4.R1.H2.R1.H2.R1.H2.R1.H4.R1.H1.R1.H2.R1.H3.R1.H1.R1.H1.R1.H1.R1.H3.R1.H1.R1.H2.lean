import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1855207 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 66526426865689) (lf 15302516836) (lf 9518817198302440767492)) (node (lf 7895918115861830975622) (lf 1941677) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6715398561535624495238) (lf 3391845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362444829) (lf 11274879016) (lf 4362444829) (lf 4362444829))) (node (node (lf 581639) (lf 14832804045) (lf 581639) (lf 581639)) (node (lf 12819112095) (lf 203416228479026) (lf 12819112095) (lf 12819112095)) (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 13087703092) (lf 581699) (lf 581699))) (node (node (lf 10805715081) (lf 13134568226422339960868) (lf 10805715081) (lf 10805715081)) (node (lf 8264866511433774596240) (lf 3326223) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11879702697) (lf 14362402902) (lf 11879702697) (lf 11879702697)) (node (lf 15906480325) (lf 1695802) (lf 15906480325) (lf 15906480325))) (node (node (lf 99516339658901) (lf 66527500738633) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517413531813) (lf 3473719) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148048020) (lf 92369446043676) (lf 12148048020) (lf 12148048020)) (node (lf 12544182333624451366932) (lf 14228676692) (lf 12544182333624451366932) (lf 12544182333624451366932)))) (node (node (node (lf 1204359) (lf 136904298930391) (lf 117661971955796) (lf 1204359)) (node (lf 10330573011789929414664) (lf 1957999) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 26940786663433) (lf 3359079) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705591) (lf 15033761832) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1630343) (lf 1826911) (lf 1630343) (lf 1630343)) (node (lf 14966841503) (lf 2040024) (lf 14966841503) (lf 14966841503)) (node (lf 3288719399) (lf 11543830572) (lf 3288719399) (lf 3288719399)) (node (lf 55531042054213) (lf 117659824472116) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 10134659219) (lf 13208364209916567371814) (lf 10134659219) (lf 10134659219)) (node (lf 1351717) (lf 3391779) (lf 1351717) (lf 1351717)) (node (lf 106114751766673) (lf 16644104312) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 13087801408) (lf 1695823) (lf 1695823))) (node (node (lf 117108525670533) (lf 15638257893) (lf 117108525670533) (lf 117108525670533)) (node (lf 125906229502117) (lf 3211591) (lf 125906229502117) (lf 125906229502117)) (node (lf 1396146124410372118) (lf 10469457948) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 120960574849172) (lf 15436636262) (lf 120960574849172) (lf 120960574849172)))) (node (node (node (lf 1597603) (lf 123709622493337) (lf 15034138710) (lf 1597603)) (node (lf 119307280507029) (lf 130857723298000) (lf 119307280507029) (lf 119307280507029)) (node (lf 10920940892388331913224) (lf 3539315) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 106115691372703) (lf 13087637548) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 684626317392527492) (lf 1013431976714698912) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106113677910169) (lf 3195139) (lf 106113677910169) (lf 106113677910169)) (node (lf 16040452267) (lf 12886007872) (lf 16040452267) (lf 16040452267)) (node (lf 98530627489893313900199942) (lf 13087719478) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 46731190542357) (lf 130857387475110) (lf 46731190542357) (lf 46731190542357)) (node (lf 24741763391493) (lf 3522857) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953460881) (lf 105563317338136) (lf 12953460881) (lf 12953460881)) (node (lf 1827023) (lf 117660629778496) (lf 1827023) (lf 1827023))) (node (node (lf 7822230220957683957892) (lf 136904835915945) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368103) (lf 3375445) (lf 1368103) (lf 1368103)) (node (lf 12282282134) (lf 15033663516) (lf 12282282134) (lf 12282282134)) (node (lf 1777753) (lf 14227767368) (lf 1777753) (lf 1777753)))) (node (node (node (lf 11074183301) (lf 1810525) (lf 16644833400) (lf 11074183301)) (node (lf 10604470418) (lf 129757943038128) (lf 10604470418) (lf 10604470418)) (node (lf 1044931881915957384) (lf 3539321) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11806492703664705503264) (lf 136350985551916) (lf 11806492703664705503264) (lf 11806492703664705503264))) (node (node (lf 1433759) (lf 1876069) (lf 1433759) (lf 1433759)) (node (lf 123708011454621) (lf 3482023) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737416605737) (lf 1695751) (lf 35737416605737) (lf 35737416605737)) (node (lf 13826097346) (lf 117659958689846) (lf 13826097346) (lf 13826097346))) (node (node (lf 99516071190675) (lf 57731273498665) (lf 99516071190675) (lf 99516071190675)) (node (lf 55528894341157) (lf 3506485) (lf 55528894341157) (lf 55528894341157)) (node (lf 3959873587) (lf 116558433779736) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 1597512) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 30238650343447) (lf 16712016041) (lf 30238650343447) (lf 30238650343447)) (node (lf 127005338443943) (lf 3359063) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959857197) (lf 98967321215016) (lf 3959857197) (lf 3959857197)) (node (lf 48934106505241) (lf 1032264) (lf 48934106505241) (lf 48934106505241))))) (node (node (node (node (lf 1106053) (lf 66526426767385) (lf 15436734566) (lf 1106053)) (node (lf 1253401) (lf 15906480301) (lf 1253401) (lf 1253401)) (node (lf 8486285992611741450374) (lf 3457381) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 3557138461) (lf 13892911144) (lf 3557138461) (lf 3557138461))) (node (node (lf 1122439) (lf 14832803997) (lf 1122439) (lf 1122439)) (node (lf 14966595743) (lf 206716776947816) (lf 14966595743) (lf 14966595743)) (node (lf 1062946280693907620) (lf 10201653272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 680003) (lf 12080185396) (lf 680003) (lf 680003))) (node (node (lf 11879456905) (lf 129757943210180) (lf 11879456905) (lf 11879456905)) (node (lf 87650737709102135901454371) (lf 3375385) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12953460911) (lf 1835143) (lf 12953460911) (lf 12953460911)) (node (lf 15906611405) (lf 14227767354) (lf 15906611405) (lf 15906611405))) (node (node (lf 99516071190661) (lf 66527500738601) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517145063557) (lf 3522871) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148048020) (lf 94568469331996) (lf 12148048020) (lf 12148048020)) (node (lf 12544200349672429617172) (lf 14362894422) (lf 12544200349672429617172) (lf 12544200349672429617172)))) (node (node (node (lf 1335431) (lf 123709622509721) (lf 15034122324) (lf 1335431)) (node (lf 10330573015638421454856) (lf 16040911023) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 10920940892388331929636) (lf 3457383) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 69823216672815) (lf 125355600674856) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 22541666164741) (lf 123160269275294) (lf 22541666164741) (lf 22541666164741)) (node (lf 1318945) (lf 1933532) (lf 1318945) (lf 1318945)) (node (lf 7449485359) (lf 12080701492) (lf 7449485359) (lf 7449485359)) (node (lf 55531042021381) (lf 15033860148) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1220629) (lf 13208337187768711561254) (lf 1220629) (lf 1220629)) (node (lf 24741763391523) (lf 3375401) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953460909) (lf 98966247473176) (lf 12953460909) (lf 12953460909)) (node (lf 647239) (lf 12885491776) (lf 647239) (lf 647239))) (node (node (lf 117110136348821) (lf 136904835916005) (lf 117110136348821) (lf 117110136348821)) (node (lf 125906229436549) (lf 3342663) (lf 125906229436549) (lf 125906229436549)) (node (lf 104465886920854) (lf 13087506460) (lf 104465886920854) (lf 104465886920854)) (node (lf 12617969311018801217558) (lf 16644595832) (lf 12617969311018801217558) (lf 12617969311018801217558)))) (node (node (node (lf 873787397950718084) (lf 136903762026649) (lf 125358687682646) (lf 873787397950718084)) (node (lf 88520954912905) (lf 130857723297968) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318121824421) (lf 3375481) (lf 97318121824421) (lf 97318121824421)) (node (lf 105565935485086) (lf 13892943916) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 9961593105864873607174) (lf 1013431976446263456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226791) (lf 1597575) (lf 12819226791) (lf 12819226791)) (node (lf 1035941177349128326) (lf 12214403126) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 46730922074117) (lf 1908841) (lf 46730922074117) (lf 46730922074117)) (node (lf 55528357437477) (lf 3375413) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084346957107568115856) (lf 13087473688) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1958095) (lf 15033958464) (lf 1958095) (lf 1958095))) (node (node (lf 1237015) (lf 16712016101) (lf 1237015) (lf 1237015)) (node (lf 30239321546787) (lf 3391829) (lf 30239321546787) (lf 30239321546787)) (node (lf 4362559541) (lf 125354795368476) (lf 4362559541) (lf 4362559541)) (node (lf 48934106603593) (lf 1835080) (lf 48934106603593) (lf 48934106603593)))) (node (node (node (lf 13221666949) (lf 15101305045) (lf 1835134) (lf 13221666949)) (node (lf 1286173) (lf 811091) (lf 1286173) (lf 1286173)) (node (lf 1044931881915941000) (lf 3219847) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12953567408) (lf 100067638165556) (lf 12953567408) (lf 12953567408))) (node (node (lf 1695903) (lf 13134568226422340206660) (lf 1695903) (lf 1695903)) (node (lf 106113677861009) (lf 3514795) (lf 106113677861009) (lf 106113677861009)) (node (lf 26941055115281) (lf 1105999) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832771277) (lf 15033876534) (lf 14832771277) (lf 14832771277))) (node (node (lf 99516339626131) (lf 66527500755017) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517145063587) (lf 3522869) (lf 99517145063587) (lf 99517145063587)) (node (lf 1387137825643986964) (lf 117657945423896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 46734814781461) (lf 1695811) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 47830836387863) (lf 1941613) (lf 47830836387863) (lf 47830836387863)) (node (lf 127005875314855) (lf 3408215) (lf 127005875314855) (lf 127005875314855)) (node (lf 3959857181) (lf 100066832859176) (lf 3959857181) (lf 3959857181)) (node (lf 66526426882073) (lf 14228774996) (lf 66526426882073) (lf 66526426882073))))) (node (node (node (node (lf 1204357) (lf 123709622509781) (lf 16644694136) (lf 1204357)) (node (lf 84628054144109948558278664) (lf 15906676909) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1384489) (lf 3506533) (lf 1384489) (lf 1384489)) (node (lf 69823350956091) (lf 116559507521576) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1237127) (lf 14832738461) (lf 1237127) (lf 1237127)) (node (lf 14966579355) (lf 206716307046488) (lf 14966579355) (lf 14966579355)) (node (lf 1062946280693907596) (lf 10470088732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1614019) (lf 13893009460) (lf 1614019) (lf 1614019))) (node (node (lf 11879587985) (lf 129757741613220) (lf 11879587985) (lf 11879587985)) (node (lf 11208532131) (lf 3408153) (lf 11208532131) (lf 11208532131)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738445) (lf 1835066) (lf 14832738445) (lf 14832738445))) (node (node (lf 117110136316053) (lf 57731139051561) (lf 117110136316053) (lf 117110136316053)) (node (lf 125906229469349) (lf 3522881) (lf 125906229469349) (lf 125906229469349)) (node (lf 1396149973036711974) (lf 98966515908636) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 120960776315076) (lf 1835203) (lf 120960776315076) (lf 120960776315076)))) (node (node (node (lf 1335443) (lf 136903762043033) (lf 125358553464916) (lf 1335443)) (node (lf 10330573015638421438472) (lf 16040960177) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 10920940888539839889416) (lf 3482023) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 69823216672799) (lf 136350717116456) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 22541666230281) (lf 122609909481630) (lf 22541666230281) (lf 22541666230281)) (node (lf 18143888220177) (lf 1720444884026638398) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (node (lf 1026932878448541828) (lf 125356405981236) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 46730922074131) (lf 1071984270166769830) (lf 46730922074131) (lf 46730922074131)) (node (lf 55528088969251) (lf 3408169) (lf 55528088969251) (lf 55528088969251)) (node (lf 106114751733905) (lf 100065759117336) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712335) (lf 13893107776) (lf 1712335) (lf 1712335))) (node (node (lf 117110136283269) (lf 16712016103) (lf 117110136283269) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 3408201) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12752183462) (lf 10469572636) (lf 12752183462) (lf 12752183462)) (node (lf 122060287959238) (lf 1597566) (lf 122060287959238) (lf 122060287959238)))) (node (node (node (lf 10000343173) (lf 136904298930329) (lf 15302656100) (lf 10000343173)) (node (lf 972865490711134356) (lf 130857723101360) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 128104447402149) (lf 3408249) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015575691422) (lf 116559775957036) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 1433745) (lf 6913040483) (lf 1433745) (lf 1433745)) (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450033) (lf 589831) (lf 1450033) (lf 1450033)) (node (lf 99135754527523827993837576) (lf 13893025846) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 46732801155093) (lf 66527500755045) (lf 46732801155093) (lf 46732801155093)) (node (lf 55528894308389) (lf 3391797) (lf 55528894308389) (lf 55528894308389)) (node (lf 3691421747) (lf 10201137176) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 125357211287616) (lf 5839167571) (lf 5839167571))) (node (node (lf 30238247673875) (lf 15638241449) (lf 30238247673875) (lf 30238247673875)) (node (lf 30239724216359) (lf 3473749) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362559533) (lf 136349911810076) (lf 4362559533) (lf 4362559533)) (node (lf 66526426882133) (lf 15301640264) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 13221798021) (lf 15101305037) (lf 136354743648356) (lf 13221798021)) (node (lf 990879889489084556) (lf 811059) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 32438613270563) (lf 3416479) (lf 32438613270563) (lf 32438613270563)) (node (lf 12953567392) (lf 12080070708) (lf 12953567392) (lf 12953567392))) (node (node (lf 1695919) (lf 13134568226422340206628) (lf 1695919) (lf 1695919)) (node (lf 123708011454617) (lf 3547567) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751783085) (lf 1695879) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906513101) (lf 125356540198966) (lf 15906513101) (lf 15906513101))) (node (node (lf 117108525670547) (lf 66527500754985) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517413499043) (lf 3359031) (lf 99517413499043) (lf 99517413499043)) (node (lf 1482916) (lf 15033630744) (lf 1482916) (lf 1482916)) (node (lf 12544200349672429731908) (lf 1597519) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 47832447000599) (lf 1941733) (lf 47832447000599) (lf 47832447000599)) (node (lf 127005875298467) (lf 3473751) (lf 127005875298467) (lf 127005875298467)) (node (lf 3959791645) (lf 105564391079976) (lf 3959791645) (lf 3959791645)) (node (lf 66526426865737) (lf 14362992726) (lf 66526426865737) (lf 66526426865737))))) (node (node (node (node (lf 1597573) (lf 136903762043093) (lf 1695870) (lf 1597573)) (node (lf 10330573015638421454868) (lf 15906480301) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 22542605918217) (lf 3539301) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 117659019165736) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 1368199) (lf 1008927826794610844) (lf 1368199) (lf 1368199)) (node (lf 12819095703) (lf 2040040) (lf 12819095703) (lf 12819095703)) (node (lf 1062946280693858444) (lf 11275395112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1630403) (lf 116560312827956) (lf 1630403) (lf 1630403))) (node (node (lf 14027071633) (lf 1892455) (lf 14027071633) (lf 14027071633)) (node (lf 11476967587) (lf 3522841) (lf 11476967587) (lf 11476967587)) (node (lf 11879686313) (lf 15436144742) (lf 11879686313) (lf 11879686313)) (node (lf 15906480269) (lf 15301640250) (lf 15906480269) (lf 15906480269))) (node (node (lf 99516339626117) (lf 66527500509225) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517413499013) (lf 3547567) (lf 99517413499013) (lf 99517413499013)) (node (lf 1396149973036711958) (lf 100066027552796) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 120960776315028) (lf 15302418532) (lf 120960776315028) (lf 120960776315028)))) (node (node (node (lf 1597587) (lf 136904298930389) (lf 14228111444) (lf 1597587)) (node (lf 88520954929301) (lf 15906709681) (lf 88520954929301) (lf 88520954929301)) (node (lf 10920940892388331929608) (lf 3359091) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115691372719) (lf 11543199788) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 40134926082057) (lf 1013431976714764496) (lf 40134926082057) (lf 40134926082057)) (node (lf 106113677910173) (lf 70927023808577) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226795) (lf 1105978) (lf 12819226795) (lf 12819226795)) (node (lf 56630687899719) (lf 105565330604086) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 15944596496389) (lf 127558852591782) (lf 15944596496389) (lf 15944596496389)) (node (lf 29140078370853) (lf 3457321) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953460905) (lf 10201022488) (lf 12953460905) (lf 12953460905)) (node (lf 1695943) (lf 116561118134336) (lf 1695943) (lf 1695943))) (node (node (lf 7822122132367603810436) (lf 15638257833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8412490009117514285188) (lf 3457353) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12752183446) (lf 13892812828) (lf 12752183446) (lf 12752183446)) (node (lf 122060220711062) (lf 1695816) (lf 122060220711062) (lf 122060220711062)))) (node (node (node (lf 10000375941) (lf 1008925627905638552) (lf 15436873830) (lf 10000375941)) (node (lf 972865490711117960) (lf 130857454665904) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 792726454291169416) (lf 3473785) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1581121) (lf 15033794604) (lf 1581121) (lf 1581121))) (node (node (lf 1695889) (lf 6778806307) (lf 1695889) (lf 1695889)) (node (lf 106113677893777) (lf 3416479) (lf 106113677893777) (lf 106113677893777)) (node (lf 26941189365801) (lf 1105992) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695949) (lf 116560447045686) (lf 1695949) (lf 1695949))) (node (node (lf 46732801187861) (lf 57731273498697) (lf 46732801187861) (lf 46732801187861)) (node (lf 55528088969221) (lf 3473717) (lf 55528088969221) (lf 55528088969221)) (node (lf 3959857203) (lf 13892780056) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 126456722931776) (lf 5704933395) (lf 5704933395))) (node (node (lf 47830433718291) (lf 136904835899561) (lf 47830433718291) (lf 47830433718291)) (node (lf 56628540153895) (lf 3490133) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362559517) (lf 94569274638376) (lf 4362559517) (lf 4362559517)) (node (lf 66526426882121) (lf 16643981384) (lf 66526426882121) (lf 66526426882121)))) (node (node (node (lf 188423) (lf 15101304989) (lf 188423) (lf 188423)) (node (lf 10805829783) (lf 679987) (lf 10805829783) (lf 10805829783)) (node (lf 11678343330) (lf 3359103) (lf 11678343330) (lf 11678343330)) (node (lf 12953452704) (lf 105565196386356) (lf 12953452704) (lf 12953452704))) (node (node (lf 927837191354318982) (lf 13134550210374361710628) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 123708011454609) (lf 3211535) (lf 123708011454609) (lf 123708011454609)) (node (lf 106114751783081) (lf 14228185172) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738501) (lf 1597498) (lf 14832738501) (lf 14832738501))) (node (node (lf 117110136283283) (lf 57731273269289) (lf 117110136283283) (lf 117110136283283)) (node (lf 125906229436579) (lf 3408183) (lf 125906229436579) (lf 125906229436579)) (node (lf 1482900) (lf 125354526933016) (lf 1482900) (lf 1482900)) (node (lf 12544200349672429731860) (lf 1695939) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 118209782145171) (lf 1941709) (lf 118209782145171) (lf 118209782145171)) (node (lf 127005875364007) (lf 3539287) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362510381) (lf 13087604776) (lf 4362510381) (lf 4362510381)) (node (lf 48933972287513) (lf 1835215) (lf 48933972287513) (lf 48933972287513))))))
set_option maxRecDepth 524288 in
private def p1855207 : Prog := (q (q (ReplayFast.packedGroup 6 0x59c23680af027e066a0a6c0b7029a067a1c7c42505f50c0e1e08333043a0f7a17bc30303b9023602a808c85d3017c036832e857709f40df8242840f081c0f641d783aa075c125800105d206820a0c01900dd023606a808d053a0a6c0a0815a811b035415d407b871e05ba027c2ef05c1006e0f281e7003606b2015c02b009e023203bc07b00ee10a211bc0d3088106ae0a5819e8113078417b808883230a6c0ee416788da067206bc0e902b9019e21f84250356035c233405b86e2016c0338012819b08dc06640f3833e06440ce40d180560342065c0cb01e6042a03ac16500ea059a1f2c27f01eb0fec07a43e3855609fc19ec357000e0cf21efc27f0555062e13e818a86c709fc1a3418d84fe0ca2056c02d015a02320c5c40104fe00440038362806706340c58032819b033411e433d86ae0cf2183c2ab04fe0c161c180070022003c18541918322050a07ac00701e90aee11f8307060a0b6c15d815b053e11821eec19f033a064409e4329879a0ca2188c00706210f6617782d685db06a40da823f087e0bb21e4c20907a50efe17a8427047d0da6140836887630aac1d0c27f0721043e16882bd021d0d1e1d28346821f044408780c901e205840b8804b00e60222053c16d02e2029c040c04901010e461da8011000e003c195438f82e204cc062810286ff08d41254333800e0cca1b5c27f065b001c19641c38386056a1b4c39304fe0d06003834086c7003c186435383ae077a1a4c3a5055609fc1a3c011001e001c19343298022003c0038328868b0aac1438006868709b41534341801e0044179433f81ee1174165810a867b0044007832286670044007832e86230044007831081eb0044199407581ea01d2196c011001e0cb203ac0f300e90b0e04482c3056106060c0836302ea0da20c0c17703020e3a19dc0d302210cde20a82630711070e16a82de8383070c0e081e88667003c1924331834a07a2006c0090019004e1a1801286470c8c1a9432d86920f22195c32d07610ca619883a0864f0cac1c84325867e0efa18ec34106fd0c6e1a3836a86230c9418e430d868a0c6a185c32706210bce194830c85cf0cdc18541b9867a06e20e5c33b05cd069e01481a68367073c0d941b1867a0bca0d0c1cb034206c20dcc3330371004600881b8800f001c0dc400f801e06e2009c3e500250d4e1a9801287930fac00943b18762004a1d0c3c900250e461d0801286ff0f8c009436b87d2004a18ec36b00250c6e1f3801286230dfc009430d8722004a185c3d900250bce1ef801285cf0f7400941a7834e004a0d2c1a50025000618d800085a30b9c16840c3863a030a177c30d06150b2618682ee85430c4415040c38592030a006c00f001901d600f807483eb07d417941bf834a06fa12ac25508b50ac60ac8456836300840d84031804600c2040c0250101040e01381028203009c080422b83a208aa0d6c1a5035908b60e8822c8367069c0d9401580460052000c2b100010c5e07b810c84830c5c2138240808b0114221432184ce0a92160c321058104960e181c5024911ee0dd81c3052911e613082a488ef07f41f9447584c20e02239c1d1039a08ca238c20106b90b1e0ad82c70215076e14d81db047d11be053803e88db06440c7803e88d7074c0e6829688b307540f5444f80e607aa049c145033500560208015012600c2220c23504b21164166823c80eb01e403a842888670354224442f81e205c211dc1a904750b3e0ad829f03bd0b1e22082ce857f0824154414980fa059a09ec149027a00fa15ec2bd058d029610782a880670afc0194099814a0262211c44f059d0ae615c82ce87c310cc152400d801a01242178171026605ba0c3c08d010e00b40c342f383aa0a941f081de856f0adc17943ed87da101c0dc827f08450c060ee821905550bce179830108cd0bde17b82f2859b10fc16644698192057211dc2350475119e11f829b03c110ee0d4843a88cb06a40f1420d841a0aa2231c2150551118602a81e088bf07f412dc25b05490ace14382aa81a30344088418782b201d403c800105620acc15f803301ea061c0b24423880e0fb420d84230555117607b816488b3096407b810a85f303dc12f810c837f11640df81b882a30c8417c414382a2050c01f445b846a08f222cc2ab04fe06e222bc18902cd11560ab83c4883f016c0af42d986860f9420f414185b2078208cc1410231114e06e815c88a30a04155444f85720c5a226c0e102b9112e16d815a889305540ad4447846a095411f444582f60f12181c303061a0bd2221c12d014200fa0b5c18f02d5110615c82d688431084180413f827e00fa21fc31d060110f606d815c887707540f0443980b2057a15bc2b7062a0a921f0c42506290efe1f08012865f0efc1978012886f09cc15342cb88620b2a16ec20705510b0e16e8321058510d60b68171014e0202135c26b054d0c7e02f815e85c70af4171430f86420c7a16dc2bd05b50bde18e82c485b30aec16c42c1861e0a8215ac033056a0b0215dc2bb05ed031e0938125018e047a109c213055110ce218831286130c84184443186420b72217c013020601240b8442d800a0034077442b84f20a9a214c00100660ac418d82be884f0c3418142e5857a0b92212c31d05e5108e10e81b888430c7418a42d5863a0b5220fc15d02be016403180db0025) (q (ReplayFast.packedGroup 6 0x28c115416d887e08fa089c37100b6107c08981628217042c1e9414382860d220b2c0f7004d054e0bb83c48283037c0a04143844a0d1a0a0c0eb065504fe22f81a9054104f607683d28277057c1d5406381b6038c009405980b2018c0094139846a06a417b823e826f0aac08ac225015d041e0d481068227039c009410b82ea0f12079c3d3075603b60b983c4817702ec058801e81a3001c00780110619033e13283f6819b088405740cb800e003c008831c815f003c0038011002502b6133826307e9024600380ec8117003c00880070635021600882e680c3018401f4023882a08ec20b40018002008a03ac00102c9019e00081be80cb000409f4061800204f202bc001015d013600082ba808b0004079403f80020f72003c001000d003e000800e807b00041a240118002004201bc00108d900ce0008044805700040a1401f800200fa00dc2cd047d0006000802b079a0ffc00d8357042a021200dc00103a6073400d802b079a0a441f7826d08060ffc15f83fd035e09e41c1801f08020a540a5839301a608d4129802f03f2029417683fa8057000400d81cd03a600ac13c82908057065c000801b039a074c1c1829104da00cc1da802b05520e941ff800107de007c20080a5042a0fec0468356806700040e981cd00360a44136840307de0e0c1ff82bf07fa013c23183568057006c01e8037039a074c14a81ed02a5007e00081d3039a006c13982908003000400d81cd03a60a42000c40500020ffc0e6801b03a60a5409a8253036e101c15782a306320b9417e81cd03a206dc0c28199015605dc118821f05fd000600d81cd03a60f340008383029e0a52000c3cd04a6101400d81cd03a206dc0e9801f076a0ffc14a813502960e4c16482ab05fe101c10c821b07f60184152831306320c5421882bd05a21094065802b00020d5c10583fd03ea012c02b815f0749000606583db067207240688051009a02b40ef8001006601d2015c2ab04360fec03081b703a2073416482ff07b60ce40e48233010a02ac1ab802b00a2061c1e0406183e208040b6402782b2019a00fc3cd003e0d5c030802707fd01860e781d103e207ec08a4027839a006c0e9829502960e4c00f835704a6073c0e881b7054a0c6418a82db084a0b2417f82ab0432086c1fd805103ea0ff4013803b074a033c167403b82ba05040af401f839a006c0e9829502960e4c0db801f074a05e417e401f803606dc155815d0872057c00c81b100c20194062822702e20244042401b84fa042c01d81130802006c1e682810726034c202840107fe04e4129827b039a074400f835707de064c1fd821b042208ba00fc253003e0fec0c983ee803f07340e8821b045e07c41f7802f0256091200dc4010216094c01d8405022609ec1ed81c9039a07440db836901a60fbc0c983fb07fe0b2400d821b05fe0ff4117823103ee084405582a506ae0c6418a802f057a0b4421f8245011600ac06681370276007a0c9c1fd03520904152410b80761014089827d03261004131827b039a074c14b813502960e4c069810b0806095421f8315054a06541ff410b8802098c0eb80f107fe042c0cac1cd03a207c4171821b045d064e0898281020a0bea0b6c357010b02f4239403b8316044c13d828107260a9c147826d08060fbc0ca8237055207c411c8105039e00f401d81d102ba057c00c80ef018a05b40b881930122067c1ab8081015600bc103808507f60b1421f823a846f0e940bc81b4832b09b42018195072608dc09c819b079908de1da823707250c0e06a810c83db057407380dd02be00140d841138502044a08ac1ed07f9044e1c18303072607340e98113079a053c14b811507820574188411386060e4c089817f0749044e193846b02260572193c11502b90c0e1c98303078205d41e64303829e0f04181831182f20e92181c43d033605740af819501c605c402481b085f700f401b81cd03a6054c14b42e387f607f41f742c98172087c11842a18842111a0b2c2870021019e0c4816480a7014c033404d809a0d4a14dc44b0631010e02183b0849710941674043843e0eea011c023033e0674096804308dd0916132833a8347096411a80f708660f641254077834601da0ebc1cf03a6093203bc29b03ad01d60d18074803f007c03b400d83e60bea002c005001908ee12b823a83870e4c1a041b3880a0cb2014c029036505a60aa8055038605a20f4c2e30541078611a81d5035e07cc0d4824b05920782027c0f704be013a042c15f02e2012c042406980d20174193408580e60212012c0250869079e11282aa835b095c1bf407f835a07a2013c07f03dd0096012802702e1017e0f381e500be06920dfc27d037e091207ec0fd02e102360ff826501190bfe1b783108037081410d801a853b10141b54195807600f40ca424981be057211ec05703e904a614e81290549042e085812b88460a92094c421047902de0958129049102be05b80af007d0bf61e08332853f02d40cf41eb84aa1084152404f80fa07e40d782fd03d60a7c14d8169009e092a17ec2ff05fa0b8c1778169053a092a17dc07d035e1162164c2ef05e904f605b80af08da04f2046c1a9011904f609e819a836b0c0c1e24167873a03541e34075853e01d2083c257046a041a0a6c271054d041e17d82fd087e0b24177823f036a041c125413f829a) (ReplayFast.packedGroup 6 0xfc403380e500720e1407580df064a10e41ac83c301ea09f406483ed0016079c00283b702ca0b2c051409187c20592043c0f3065100e6066803880eb00440484005800a057a039c0750089015e0558057010e01cc0b540b1829e066a057c041055102a602d82aa8047008c02d83de805b096401640a384be047a001c2310005028605f8002812702cc001408f817a000a03cc205000501b6105800280b708740014059843e000a024c2110005011e10a8002808308240014035841e000a014c0b90005008e008800f000e072a00cc4630005004e13a804c8013080c12d40038082008c20c808b0046106400183ab001208342088013082a0b641c4817704320314154821303e2102c02c83f303aa0e5c06981388013008c20c82a9018a0dc41ae8047081601440f881770432000c1d5802308320fcc1538253001209dc0cb8415046a06a40f182f5084e11a411f400980060eac0ae80470046106410b806d018a05dc00c806f0092002402c842c8013002401480a3045602a40ce402582ba057c00c842d01de009401d402382ee04540bb80f307a6011c00183ab006a01641cb80230776057c022805b00ea0016002803a80eb02ec058802a80b705740af801900c610b4077803b011e03f202cc2810296042a011c0350712106c02d825d01ee016415280230625016e01a838902ee0864023840b00c6105419b83f308ee0a9418a8425087e016a031c00b0099016e0d480d3032208fa02cc0350712011c2058471002610540698337046a03dc1e28159004e06240ba82df03b205b2011c4310045004e00183ab08720924009805902e5011e05780cd07bd00d601a804181e60f4a01ac003075610f4031840b00da016c04d8059029e067c0cd80350142007c0208047023610540ae80c9029e01d40cc8171053101d609f83f280b3000c02c83aa80db000c09d4063863e004c031806c80070f1400180788047009c1e24003800603342284003827a000c011841901260e24205805500ea02dc18c82db01c502de1c4840b04020c841f9400380461064049840b01da0eec00180b681db015410080ed02a2094c081804d0829040e02a820101da06541f940ed86320c5416d842508920324033841501b20e5c228821903c606a41f9409386ba024c0768388817701140cd818f017503b60a7829f016f11141b840938046106403a81050816024c20a8337016d038e22a815a818b05c409b40b787e611dc0d48153054a0adc13d8315084a10fc0c0409382aa0f1203ac0c901aa019c20a402381da02dc205843701c60d741f98055082a0f4c0d481ff0206053411a825700ea08640f182f5084e008c11f827b019203641cb81450126049c09181c5025e0312071c17707e6105410c81b5041a10440ea81a903e6077417880e3046a022a0aac17902f60e5c1b88285026d02de0668075836a01d403cc179072d01d603a803d0556004c143800e80cb0afc1d5402d81ee08d40aa805502d211240d182c700fa01e416982d703420c2415c82eb016e0c0c01682b48007000c03240618006018200ec0030039058e00183308177000c05d405f8006017a02bc00300ad01160018044807f000c01f4037800600da019c003006500ae001802a803f000c00f415184020a9207dc19901f605420a4c18902b2069c218830f004e0ac422e814901e201cc0b1831d03de0a2411482ac8327000c19181a503e2080400981930649020612380808053091c014408b8686022a07ec0fd0115008e1238022829b05340454005848e001207fc0ff011503e607c808a835b0a2c04540fb81f6022a0ccc26f0115065e138808a82c709440454161849a022a0a8c24f0115002e134808a801309ac04540038016000c0048151002608740dc4151855609fc0dc411f805e0c5a062c011023d0306054822c807309f41554035806a00e4060408b882e0314155827f0115031610e808a80db01b40b14025818a0b7401240e382ae0b02052c21308c6102a044c1b90022001c00781a503c9006e11a81a904ca006c17c407b88560aa41e483cb014a065c1a882a704e60f540f8834307ae0df404483d1035e013c1d7816100f601cc1e9820f01c60f3a052c2a704e60f541be839f02a20d4404683cf014a0f4a0a8c21507a502261e5808907a503761df81128113065c05283cf086e0f5402582bf07a202241a180a701ba0f5a044c19706a20ebc0ff81a903aa01f4089808905e200bc0a8837d001a05341eb419788c60f4a040c081014d0656101847880eb01d4155418d831a0aaa0c9c21b03c9046e0728275023500a601481ee8207065420a40818102040a0c0c1db060102060538039026602040b7414382860d920bbc1710555007600e81a482eb08d40f4845c8273095c09c415384c2064a098c1bb037a0aaa066c21b0199039e0ea843b05e206bc0a8844f01cd044e0f9843a81bb03c406e4085801e001c04240f381e606d40bb81750226087c092c3690555044e0c082ff043a0aca083c04f0779036e20f80db02b9039e184842f0359038e083845881bb095c0f040db81ba038406d80e305e503761bb80e701ba0c2a079c19701e5044601782670221042e11380c7824a071423d8131018d03ce0a9810b01e60e5c2298112832b0e2404683f2830f089419e418585aa092a0b9c0eb02c505c613f80ae8147))) (q (q (ReplayFast.packedGroup 6 0x2a4182814f0006021400780070022005c00c80990326002418a8425010a0aac00982190122033401b80d100a2119200cc08f033d005e0a7800303320a4c0d6801f033d000e13f8007002e006c00183050332053c0cf801f014200c402b400387da005c04c827f000e00440078193003600741d0818b06d209f413d80d30252000c1a3802100320f92010c011000e033402f807900fe0214065804b05d200bc03e401d84fe001c008800f034e062c1b4827d04f603ec18280b701a60574094800306c5006e13f80070022003c00b819303160da413d81eb019203640ae8346802f09fc00b83e5003607f4042401b811e09fc0038011001e069c1f68069008a067c1d0828d051e04b40a782fd060a040402e81608033054c0424017819a01240444003804e000a00ac219012200dc00a81b3047a0d1a00ac05b0195000e0bf818300060244155827f05fd00360928039001a028c04c400d801a008c049804d07da04940058083007201cc0d982fd01a20044003800f0402098c152831302920e44030803a801b0da40798125001a0df404380a50189003603980bf0609002e154800d00360ecc00c808b07f2005c079807b03e200d4019842b066a0d541c0801500ca002c00e81b48037005c006823901e601ec154842b008206d4010836d003605ec032402180520164015806301090036154801701e601ec00c8035008200cc0108025005a0264045805108560e1c1bd8113071e0032016c025004203cc03d8035006601040f8801700320264045842b00a2039c1c34025804203cc03d80350066005c00c80250132041411c808d00360192012c01704ca0084079807b006a00cc02080190132022c0468051046a019400580d300d602041dc402181e601ec01a8033004203cc03d8017004a006404c808b011a0194021800b01a601aa012c1050472006404c808d00ca002c0168024804310ac1b08059060d005e21b82a907ea022c0108373007a00640828041002e006c032817b036900f6215838a8043062c0f380d0803b034c12c823501ee05940c4815905be0b840ba805305de01dc08e80c28037026c00580190049005e209810706bd005602a81a30042035400e400b855200d40268047007e002c06080af009e057c00a803d013e0d6c1c3808b005e019c00d831d00ea0da40648017016900f60af80c100ce0b9c01e805b000d019e0238035083e02ac04e403f855202bc01a8047007e0ee41d9809f02bd00fe00580af02be02fc01f404f81e601ec0af80af002a008c209838b07ea028c033804f0551028e04780bc813f03cc03d804f013e005605180b10172067c00f80150266045a04fc0db013a016c182409d807a0aac03780b3001d013e04c8041020a00fc0ae80c90176013402582a704a6022c02783bd046a020203ec07d058502060d480dc807f030401f8081013e029a039c09d00e5000e0908002818b031c039406180c201ca012c121004903062298072817f1134039403f807e01ca05ec1ab00e502ee06b8072807b00f403940b9828a01ca05bc12101dd02d6093807281670a0c03940a5828e01ca051c0e100e5027e07f801e813b0a1c0a580c708a102661f1805b0679024e066812480ff033403f409180b6016417f40658116019403383a680cb00641a583a303fe0a9c13c8379086e0eb40a1805100ca0ea402780e7073501d60a5807280d700bc00d4069811e067202ec25d0121000e02680730006088c0c64003844600a400182fd0022003c003816300d605e4034400384460aac09881c1038e000c02e8099013901ce1b480a9038500ae0cd819d012600aa033c0350551018e09880c10005010e021836680af03e408c404d87ca013200fc0930142007a026c0a901e900de02d80f480670a9c1f88279070a022c019819b033e02941ac8037076e013c057840880670f0c1538273081a09e41c282530116103c09a814b00560e540698033008a0132019c1350066027c0b7804d816e0eda01cc05b010d00b60148044804710dc002400b81e601ea002c0050016021a00ec0230059001603380c900720fb4002801d020a018c00580f505fa06cc1a3807502ae0974013833d02f60bfc05a8057062610c40b2804c80af001c008800f007203d422f82e6809b00fc1c8402780aa0a6c0a8401d801609f4033800f00220c1400e82750485002e13e80a8800b001403380e5060a016c1834005817202cc051804d04a6019c06f80eb019200141978439069e00bc0a8831900160b4417c8056800b028c05980b903fa0fb4026825300ce0324013800500e610e405d81110846054205dc253017a0d32039c253017a0502002c0b3009a01cc017800480e7028c05980b903fa0134129807302a2043c18c4073800a0132013c1fd04a6009c09580ba806f028401b402787da094c033802f02120a941898431004e01cc002c06701ca09f401c800b000a0aaa039c34d08720502002c073030e001205dc13500ce0fb405f8057087202ec0a0405784a6019c072827d0072015c19e834d0016079c002405783fa019c13e80c900720544086831901e20af4062814102be00ec022804b00ad0316054800e817f07f412980bd8122002a05cc06701d209f41cc81b5036605f40f38374816f05640c4833e8167019c06f80eb04fa0aac17380ab80b6003a051c04d0072) (ReplayFast.packedGroup 2 0x4c4068800384c20212000c00b00020a7405481b28003000c05480030556001c0088009020a002c0098001000a003405b815c8003023c0668059000e003c0058071002a01b404a8001012d004e06680370122016410c800f000e00440048099032601bc02882a5062a057c1a3818502f6008c0b340098006)) (q (ReplayFast.packedGroup 1 0x16005800300020e3401180cf0839000e011800300020014056838a800b000c000826308e9000e000800504fe000c0c54005829e000412982990046) (ReplayFast.packedGroup 0 0x808700720f7a000c00b0002094c001829d000a053c14c81310365))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1855207 : (runProg 5 (evenMask 217) (s1855207,get4 s1855207 0) p1855207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  intro h28 h30 h48 h58 h59 h92 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1855207 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2239,Z4121,(R (R u1 Z18 1) u5 5)⟩,⟨Z541,(R u126 (R u120 Z2794 120) 126),Z541,Z541⟩,⟨Z964,Z3776,Z964,Z964⟩,⟨(R u30 Z1514 30),(R Z3987 u100 100),(R u30 Z1514 30),(R u30 Z1514 30)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z2372 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z739 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1076,Z3881,Z1076,Z1076⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4021,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z365 71),(R Z2567 u58 58),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z806,Z3390,Z806,Z806⟩,⟨(R u120 Z1215 120),Z3924,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u101 Z1937 101),(R Z4055 u93 93),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z478,Z2661,Z478,Z478⟩,⟨Z901,Z3577,Z901,Z901⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3960,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R Z2141 u58 58),Z4086,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2255,Z4132,(R u65 Z25 65)⟩,⟨(R Z570 u28 28),Z2806,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z976,Z3784,Z976,Z976⟩,⟨Z1566,(R Z3992 u48 48),Z1566,Z1566⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z751 71),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1135 7),Z3902,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1726,Z4026,Z1726,Z1726⟩⟩,⟨⟨(R u65 Z415 65),(R Z2616 u59 59),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z864,Z3479,Z864,Z864⟩,⟨Z1222,Z3934,Z1222,Z1222⟩,⟨Z1958,Z4066,Z1958,Z1958⟩⟩,⟨⟨Z484,(R u120 Z2674 120),Z484,Z484⟩,⟨Z908,Z3644,Z908,Z908⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z3964 u93 93),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R Z2168 u105 105) u122 122),Z4094,(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2262,(R Z4140 u48 48),(R u65 Z33 65)⟩,⟨Z576,(R (R u120 Z2906 120) u128 128),Z576,Z576⟩,⟨(R Z996 u28 28),Z3841,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1585,Z4004,Z1585,Z1585⟩⟩,⟨⟨(R Z189 u100 100),(R Z2485 u128 128),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z790,Z3319,Z790,Z790⟩,⟨(R u71 Z1171 71),Z3910,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1787,Z4037,Z1787,Z1787⟩⟩,⟨⟨Z453,(R (R Z2646 u113 113) u123 123),Z453,Z453⟩,⟨Z876,Z3515,Z876,Z876⟩,⟨(R u120 Z1228 120),Z3945,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4071,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z491,Z2682,Z491,Z491⟩,⟨Z917,Z3707,Z917,Z917⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z3973 u48 48),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2223,(R Z4105 u100 100),Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2329,(R Z4150 u48 48),(R u65 Z69 65)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R u120 Z2911 120) u128 128),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R Z1021 u92 92),Z3864,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1631 u28 28),Z4014,(R Z1631 u28 28),(R Z1631 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),Z2541,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z800,Z3335,Z800,Z800⟩,⟨Z1193,Z3918,Z1193,Z1193⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z4042,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117)⟩⟩,⟨⟨Z469,Z2651,Z469,Z469⟩,⟨Z882,Z3569,Z882,Z882⟩,⟨(R u57 Z1248 57),Z3951,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2119,(R Z4080 u100 100),Z2119,Z2119⟩⟩,⟨⟨Z499,(R u120 Z2691 120),Z499,Z499⟩,⟨Z950,Z3716,Z950,Z950⟩,⟨(R u30 Z1505 30),Z3981,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2232,(R (R Z4113 u100 100) u127 127),Z2232,Z2232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2243,Z4123,(R u65 Z19 65)⟩,⟨Z546,(R u120 Z2795 120),Z546,Z546⟩,⟨Z966,Z3780,Z966,Z966⟩,⟨(R u30 Z1517 30),Z3989,(R u30 Z1517 30),(R u30 Z1517 30)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z2374 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z740 71),(R (R (R Z3074 u28 28) u58 58) u59 59),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1124 u94 94),Z3896,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4022 u100 100),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2588 u113 113) u122 122),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z833,Z3432,Z833,Z833⟩,⟨(R u120 Z1217 120),(R Z3926 u48 48),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u101 Z1939 101),(R Z4056 u93 93),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z480,Z2662,Z480,Z480⟩,⟨Z904,Z3579,Z904,Z904⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3961,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2143 u58 58),Z4088,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2256,(R Z4133 u48 48),(R u65 Z26 65)⟩,⟨(R Z571 u28 28),(R u120 Z2839 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z992 u28 28),Z3789,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1571,Z3993,Z1571,Z1571⟩⟩,⟨⟨Z155,(R (R Z2432 u109 109) u127 127),Z155,Z155⟩,⟨Z758,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z758,Z758⟩,⟨(R u7 Z1139 7),Z3904,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1732,(R Z4027 u48 48),Z1732,Z1732⟩⟩,⟨⟨Z440,(R Z2618 u59 59),Z440,Z440⟩,⟨Z865,Z3508,Z865,Z865⟩,⟨(R u120 Z1223 120),Z3942,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z4067 u100 100),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z485,Z2675,Z485,Z485⟩,⟨Z910,Z3651,Z910,Z910⟩,⟨(R (R Z1388 u89 89) u92 92),Z3967,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z2194 u59 59),Z4098,(R Z2194 u59 59),(R Z2194 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2265,Z4141,(R (R u65 Z34 65) u69 69)⟩,⟨Z583,(R (R u120 Z2907 120) u128 128),Z583,Z583⟩,⟨Z997,Z3858,Z997,Z997⟩,⟨(R (R Z1603 u93 93) u127 127),Z4007,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z2486 u128 128),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z794,Z3320,Z794,Z794⟩,⟨(R u71 Z1172 71),Z3914,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1814 u100 100),(R Z4038 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z455,Z2647,Z455,Z455⟩,⟨Z877,Z3563,Z877,Z877⟩,⟨Z1229,Z3947,Z1229,Z1229⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4072 u48 48),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z493,(R u120 Z2684 120),Z493,Z493⟩,⟨Z919,Z3708,Z919,Z919⟩,⟨(R u30 Z1501 30),Z3974,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2225,(R (R Z4107 u48 48) u100 100),Z2225,Z2225⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2367 126),(R (R Z4152 u48 48) u127 127),(R u65 Z70 65)⟩,⟨Z652,(R u57 Z2926 57),Z652,Z652⟩,⟨(R Z1022 u92 92),Z3868,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z4017,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z2562 u58 58),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z801,Z3337,Z801,Z801⟩,⟨Z1194,Z3919,Z1194,Z1194⟩,⟨(R u101 Z1933 101),(R Z4043 u48 48),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z472,Z2655,Z472,Z472⟩,⟨Z892,Z3570,Z892,Z892⟩,⟨(R (R Z1312 u28 28) u58 58),Z3952,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2126,Z4082,Z2126,Z2126⟩⟩,⟨⟨Z500,Z2753,Z500,Z500⟩,⟨Z952,Z3718,Z952,Z952⟩,⟨(R u30 Z1506 30),Z3982,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2233,Z4115,Z2233,Z2233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2250,Z4127,(R u65 Z21 65)⟩,⟨Z568,(R u126 Z2797 126),Z568,Z568⟩,⟨Z970,Z3782,Z970,Z970⟩,⟨Z1557,Z3990,Z1557,Z1557⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z2375 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z746 71),(R (R (R Z3076 u28 28) u58 58) u59 59),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1126 u94 94),Z3898,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4024,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2592 u113 113) u122 122),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z840 65),Z3433,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1219,Z3928,Z1219,Z1219⟩,⟨(R u101 Z1940 101),(R (R Z4058 u48 48) u93 93),(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z482,Z2663,Z482,Z482⟩,⟨Z905,Z3619,Z905,Z905⟩,⟨(R (R Z1363 u28 28) u59 59),Z3962,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z2164 u105 105) u122 122),(R Z4090 u48 48),(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2259,Z4134,(R u65 Z31 65)⟩,⟨(R Z572 u28 28),(R u120 Z2889 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z994 u28 28),Z3830,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1572,Z3996,Z1572,Z1572⟩⟩,⟨⟨Z158,(R (R Z2434 u109 109) u127 127),Z158,Z158⟩,⟨Z769,(R (R Z3237 u59 59) u61 61),Z769,Z769⟩,⟨(R u71 Z1163 71),Z3906,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1761 u100 100),Z4028,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩,⟨⟨Z444,(R Z2643 u113 113),Z444,Z444⟩,⟨Z868,Z3509,Z868,Z868⟩,⟨Z1225,Z3943,Z1225,Z1225⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4069,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z486,(R u120 Z2678 120),Z486,Z486⟩,⟨Z911,Z3653,Z911,Z911⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z3968 u100 100),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R (R Z2217 u105 105) u123 123),(R Z4102 u127 127),(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2268,(R Z4147 u48 48),(R u65 Z63 65)⟩,⟨(R Z595 u92 92),(R (R u120 Z2909 120) u128 128),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,⟨(R (R Z1605 u93 93) u127 127),Z4008,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2490 57),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z796,Z3328,Z796,Z796⟩,⟨Z1182,(R Z3915 u100 100),Z1182,Z1182⟩,⟨Z1842,Z4040,Z1842,Z1842⟩⟩,⟨⟨Z456,Z2649,Z456,Z456⟩,⟨Z879,Z3564,Z879,Z879⟩,⟨(R u57 Z1239 57),(R Z3948 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2067 57),Z4073,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z496,(R u120 Z2686 120),Z496,Z496⟩,⟨Z922,Z3712,Z922,Z922⟩,⟨(R u30 Z1502 30),Z3977,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2226,(R Z4108 u100 100),Z2226,Z2226⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2369 126),Z4155,(R u65 Z71 65)⟩,⟨(R Z702 u94 94),(R u57 Z2927 57),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1028,Z3875,Z1028,Z1028⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z4018 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z2563 u58 58),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z803,Z3339,Z803,Z803⟩,⟨Z1210,Z3920,Z1210,Z1210⟩,⟨(R u101 Z1934 101),Z4044,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z473,Z2656,Z473,Z473⟩,⟨Z895,Z3572,Z895,Z895⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z3953 u48 48),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R Z2138 u58 58),Z4083,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨Z503,(R u126 (R u120 Z2790 120) 126),Z503,Z503⟩,⟨Z958,Z3721,Z958,Z958⟩,⟨(R u30 Z1508 30),Z3984,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2237,Z4117,Z2237,Z2237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2252,(R Z4131 u127 127),(R u65 Z23 65)⟩,⟨(R Z569 u28 28),(R u126 Z2799 126),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z973,Z3783,Z973,Z973⟩,⟨Z1564,Z3991,Z1564,Z1564⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2377 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z748 71),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1128 u94 94),Z3900,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4025,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u71 Z369 71),Z2594,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z843 65),Z3439,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z1221 120),Z3930,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u101 Z1941 101),(R Z4059 u93 93),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z483,Z2667,Z483,Z483⟩,⟨Z907,Z3620,Z907,Z907⟩,⟨(R (R Z1364 u28 28) u59 59),Z3963,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R Z2166 u105 105) u122 122),Z4092,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2261,(R Z4139 u127 127),(R u65 Z32 65)⟩,⟨Z573,(R u120 Z2898 120),Z573,Z573⟩,⟨(R Z995 u28 28),Z3833,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1584,(R Z4001 u93 93),Z1584,Z1584⟩⟩,⟨⟨Z161,(R Z2482 u128 128),Z161,Z161⟩,⟨Z787,Z3271,Z787,Z787⟩,⟨(R u71 Z1169 71),(R Z3908 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1773,Z4035,Z1773,Z1773⟩⟩,⟨⟨Z451,(R (R Z2644 u113 113) u123 123),Z451,Z451⟩,⟨Z875,Z3512,Z875,Z875⟩,⟨(R u120 Z1226 120),(R Z3944 u93 93),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4070,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z488,(R u120 Z2680 120),Z488,Z488⟩,⟨Z913,Z3656,Z913,Z913⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3970,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R (R Z2222 u105 105) u123 123),(R Z4104 u100 100),(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2271 u100 100),(R Z4148 u48 48),(R u65 Z66 65)⟩,⟨(R Z598 u92 92),(R (R u120 Z2910 120) u128 128),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1017 u92 92),Z3862,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1606,(R Z4010 u48 48),Z1606,Z1606⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2497 57),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z798,Z3331,Z798,Z798⟩,⟨Z1183,(R Z3916 u100 100),Z1183,Z1183⟩,⟨(R u101 Z1889 101),Z4041,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z459,Z2650,Z459,Z459⟩,⟨Z880,Z3568,Z880,Z880⟩,⟨(R u57 Z1242 57),Z3950,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2074 57),Z4074,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z497,Z2688,Z497,Z497⟩,⟨Z926,Z3713,Z926,Z926⟩,⟨(R u30 Z1503 30),Z3980,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2231,(R Z4111 u100 100),Z2231,Z2231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z2371 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z736 71),(R u57 Z2928 57),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z3880,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z4019,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2565 u58 58),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z804,Z3384,Z804,Z804⟩,⟨Z1213,Z3922,Z1213,Z1213⟩,⟨(R u101 Z1936 101),(R Z4052 u93 93),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z476,Z2657,Z476,Z476⟩,⟨Z899,Z3574,Z899,Z899⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3954,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R Z2140 u58 58),Z4084,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩,⟨⟨Z535,(R u126 (R u120 Z2793 120) 126),Z535,Z535⟩,⟨Z961,Z3724,Z961,Z961⟩,⟨(R u30 Z1511 30),Z3986,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2238,(R Z4119 u48 48),Z2238,Z2238⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1855207 ok1855207)
