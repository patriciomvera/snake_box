import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2475420 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 123705863938193) (lf 7969930299079227113608) (lf 16040960235)) (node (node (lf 647185) (lf 139652204838996) (lf 647185) (lf 647185)) (lf 1400875) (lf 5704933395) (lf 8255283293)) (node (lf 954846693886673028) (lf 16174686381) (lf 6510321693) (lf 3309861)) (node (lf 51129505521685) (lf 69823216672815) (lf 9445746397716005191888) (lf 1105999))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 1925327) (lf 132507057627309)) (node (lf 3288473613) (lf 1417261) (lf 1761367) (lf 17181958382)) (node (lf 118208171548823) (lf 3422855189) (lf 1008927826794610844) (lf 3326271)) (node (lf 990878240020267148) (lf 140750441873568) (lf 57731139018789) (lf 10201194520))) (node (node (node (lf 1237127) (lf 15302418532) (lf 1237127) (lf 1237127)) (lf 1026915284114751620) (lf 14832738501) (lf 132507192058031)) (node (lf 1543675923) (lf 8707655931444491223180) (lf 123709622509781) (lf 3252619)) (node (lf 88520954929301) (lf 101167352037526) (lf 123710025162911) (lf 3162451)) (node (lf 14966579351) (lf 125908377215173) (lf 495453140528185382) (lf 13892812828))) (node (node (node (lf 13490135177) (lf 14362992726) (lf 13490135177) (lf 13490135177)) (lf 11208532105) (lf 1712209) (lf 1007715)) (node (lf 1946361877) (lf 16040452267) (lf 6376104027) (lf 3178773)) (node (lf 10404369013426501156891) (lf 12550750362) (lf 123710025212121) (lf 3211631)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 15638257893) (lf 117659287601196)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 1216014783430770704) (lf 16107880534) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 10994736881380318601250) (lf 1744981) (lf 8188166236)) (node (lf 30238650343447) (lf 12953460881) (lf 105180088500219139439820828) (lf 3326247)) (node (lf 88521223397525) (lf 96114251522628260181950494) (lf 9445746397715736690848) (lf 15033491552))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 6778298403) (lf 1053962173398220994) (lf 1080994218401956012)) (node (lf 3288604689) (lf 59926672416805) (lf 52232641372183) (lf 141304358904033)) (node (lf 118209782145171) (lf 3355738132) (lf 69825498701911) (lf 3342661)) (node (lf 2214846487) (lf 1630403) (lf 468429893160960036) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 13422420040) (lf 40133852209157) (lf 40133852209157)) (lf 1324087980348203042) (lf 14832738445) (lf 141303419363561)) (node (lf 1812127763) (lf 1433647) (lf 123709622509721) (lf 3350935)) (node (lf 101715094462601) (lf 106115288719513) (lf 140202699579551) (lf 3244381)) (node (lf 35736342749213) (lf 125907840311429) (lf 130857454854342) (lf 125354795368476))) (node (node (node (lf 95117487743109) (lf 15302516836) (lf 95117487743109) (lf 95117487743109)) (lf 12416508041) (lf 12396576851988690042896) (lf 811059)) (node (lf 1946329093) (lf 35737416622125) (lf 14967087323) (lf 3227927)) (node (lf 120407194837147) (lf 35738356244527) (lf 141302345490649) (lf 3342703)) (node (lf 87046200935750735069642768) (lf 44535120453701) (lf 132506789388489) (lf 16107536428)))) (node (node (node (node (lf 1335431) (lf 116560715481146) (lf 1335431) (lf 1335431)) (lf 8265006124671624741008) (lf 876623) (lf 7315693613)) (node (node (lf 1695889) (lf 16107962464) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 50583239802900) (lf 69827243532351)) (node (lf 47832447049751) (lf 450611) (lf 123709890928845) (lf 3178801)) (node (lf 121506572230797) (lf 4362584096) (lf 6778806307) (lf 17046757502))) (node (node (node (lf 10000375941) (lf 16107700288) (lf 10000375941) (lf 10000375941)) (lf 10773348923200854310916) (lf 7315529805) (lf 69826438324327)) (node (lf 10805715085) (lf 97318390292621) (lf 51682885550102) (lf 141304291786976)) (node (lf 7896026205551422750854) (lf 34638307581975) (lf 69825364418591) (lf 3162443)) (node (lf 4228112407) (lf 46734143692805) (lf 1892455) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 123158724870216) (lf 84122371432581) (lf 84122371432581)) (lf 15503515811) (lf 663631) (lf 141303419314353)) (node (lf 10134659219) (lf 7449485359) (lf 119311307448473) (lf 3326217)) (node (lf 6789122479188201341064) (lf 1531963) (lf 53332690051153) (lf 3244383)) (node (lf 53330676293663) (lf 8412670170696942895236) (lf 130857387475110) (lf 100067101294636))) (node (node (node (lf 95118293049477) (lf 1966287) (lf 95118293049477) (lf 95118293049477)) (lf 15637880997) (lf 132506252353737) (lf 1867988)) (node (lf 86321931657363) (lf 11879702701) (lf 1810525) (lf 3244315)) (node (lf 102815008776339) (lf 35738356211743) (lf 141302345490593) (lf 10201653272)) (node (lf 123705863954589) (lf 468418346611163204) (lf 1925227) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644080675) (lf 1679555) (lf 132507057873069)) (node (node (lf 1695903) (lf 139653278580836) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 14564368581) (lf 69827176415294)) (node (lf 87421443301523) (lf 3959873587) (lf 1008927827197329612) (lf 3326257)) (node (lf 720662262378037388) (lf 141300197695649) (lf 13060772241828668530722) (lf 102264782405656))) (node (node (node (lf 13221666949) (lf 1695939) (lf 13221666949) (lf 13221666949)) (lf 11611185285) (lf 7315628109) (lf 132507192090855)) (node (lf 14027071633) (lf 130303739125901) (lf 999917878962077846) (lf 3162371)) (node (lf 17593863946260) (lf 34088551759894) (lf 123710025195735) (lf 3293515)) (node (lf 10805829783) (lf 11953940565911115702276) (lf 61029808136231) (lf 105563585773596))) (node (node (node (lf 13490004101) (lf 139651399532616) (lf 13490004101) (lf 13490004101)) (lf 127005875298467) (lf 1712335) (lf 8892402629997261095088)) (node (lf 1220629) (lf 7449468967) (lf 977398781112287384) (lf 3244303)) (node (lf 7969822190145161576584) (lf 549471593488007194) (lf 53332622934048) (lf 3309923)) (node (lf 35736342732817) (lf 1468220762757857351) (lf 7047274569) (lf 109962706092076))) (node (node (node (lf 918820095555379332) (lf 123159530176596) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881714614408) (lf 8265082710607389065360) (lf 1007675)) (node (lf 117108525703317) (lf 16174686383) (lf 6241869853) (lf 3277089)) (node (lf 981871590655615122) (lf 34638576148511) (lf 141302345474209) (lf 12483354682)) (node (lf 88521223381137) (lf 119310502125765) (lf 7449960547) (lf 116560447045686))))) (node (node (node (node (node (lf 286739) (lf 16107618358) (lf 286739) (lf 286739)) (lf 123708011454621) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 385055) (lf 123159664394326) (lf 385055) (lf 385055)) (lf 32438613270563) (lf 6107619411) (lf 8188166236)) (node (lf 1237015) (lf 106114751766673) (lf 6241820749) (lf 3211559)) (node (lf 144131132739452940) (lf 69823216672799) (lf 8302034753247350751392) (lf 1695879))) (node (node (node (lf 2483200005) (lf 12885549120) (lf 2483200005) (lf 2483200005)) (lf 93469629776035) (lf 1794243) (lf 130307497500845)) (node (lf 2214731785) (lf 59926672416811) (lf 52232641470535) (lf 17181958366)) (node (lf 118209782161559) (lf 409636) (lf 1826911) (lf 3350935)) (node (lf 990879889489035404) (lf 140750441808032) (lf 59930162274341) (lf 13892780056))) (node (node (node (lf 1368199) (lf 15436636262) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 15906480325) (lf 140203907735727)) (node (lf 1812111379) (lf 1062946280693907596) (lf 119311441764553) (lf 3285391)) (node (lf 119307280507029) (lf 101167352037526) (lf 140202833862815) (lf 3227987)) (node (lf 999887088878043286) (lf 117111478853765) (lf 495452590436827174) (lf 116558702215196))) (node (node (node (lf 7379382255801213173892) (lf 15033172047) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637733541) (lf 53331750395977) (lf 1007699)) (node (lf 46731190542357) (lf 16040452263) (lf 6241869907) (lf 3195157)) (node (lf 10404369013426501148690) (lf 12550750362) (lf 123710025212113) (lf 3244399)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 132506789404873) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 647245) (lf 7315742821)) (node (node (lf 1187975) (lf 139652339056726) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 51132995624981) (lf 884828)) (node (lf 47830836387863) (lf 16174817457) (lf 123709890978005) (lf 3195179)) (node (lf 88521223397517) (lf 1581121) (lf 9445746396616225063072) (lf 15301927012))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 3020201989) (lf 1679437) (lf 1067481769849749676)) (node (lf 5436088337) (lf 216197523944275980) (lf 51682885648454) (lf 141304358904001)) (node (lf 118209782210711) (lf 294932) (lf 53332690001951) (lf 3211591)) (node (lf 4228128799) (lf 1613893) (lf 486445941139210276) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 13893173320) (lf 40133852274697) (lf 40133852274697)) (lf 1324114368627269666) (lf 15906480269) (lf 141303419363537)) (node (lf 3422740499) (lf 3288719403) (lf 119311441666201) (lf 3178761)) (node (lf 119307280507017) (lf 12416639129) (lf 8265145767599913156766) (lf 3277149)) (node (lf 53328528793629) (lf 125908377182341) (lf 130857454854310) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 15435874383) (lf 95118293082253) (lf 95118293082253)) (lf 15637880999) (lf 132505178579145) (lf 679987)) (node (lf 5704491029) (lf 35737416605713) (lf 14832853147) (lf 3277079)) (node (lf 102814874558611) (lf 35738356244511) (lf 123710025179297) (lf 3252619)) (node (lf 87046201075363972919820304) (lf 40136939708425) (lf 16175145189) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 876635) (lf 7315497005)) (node (node (lf 1302663) (lf 139653010145376) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 46734747664404) (lf 69826438225983)) (node (lf 10256632915856673923090) (lf 483379) (lf 123709890928797) (lf 3244337)) (node (lf 121506840682645) (lf 35738289045536) (lf 7181492323) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (lf 11611185315) (lf 5436448781) (lf 69826438291503)) (node (lf 10805715081) (lf 130304007577771) (lf 122610110881991) (lf 141304291786944)) (node (lf 1253401) (lf 34088551858214) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 6375596055) (lf 55530236715013) (lf 61029942616135) (lf 94568469331996))) (node (node (node (lf 9731907717) (lf 125357748158536) (lf 9731907717) (lf 9731907717)) (lf 12282355879) (lf 647239) (lf 132506789224625)) (node (lf 10403094675) (lf 4228243499) (lf 123709622395033) (lf 3178765)) (node (lf 7969714099905612644488) (lf 279255615845777434) (lf 53332690051105) (lf 3277151)) (node (lf 18143888220177) (lf 8412670172895966150788) (lf 1908841) (lf 102266124582956))) (node (node (node (lf 112710479093893) (lf 17046683727) (lf 112710479093893) (lf 112710479093893)) (lf 15637880969) (lf 123709085524113) (lf 1040507)) (node (lf 117108257235091) (lf 106114751783085) (lf 6510321755) (lf 3277083)) (node (lf 120407194820755) (lf 69823350956087) (lf 141302345474265) (lf 10470088732)) (node (lf 106113677910169) (lf 468414498119122952) (lf 7449976939) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 16107651130) (lf 1089541) (lf 1089541)) (lf 2886000675) (lf 1794253) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 16108011622) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 14564368533) (lf 69826371108926)) (node (lf 100615582834835) (lf 3691405347) (lf 1008927827197329564) (lf 3211583)) (node (lf 8117288054694580748428) (lf 141300197630113) (lf 1876069) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 15369347237) (lf 14027432133) (lf 140203907735787)) (node (lf 14027202705) (lf 130304007577741) (lf 122060287959190) (lf 3187075)) (node (lf 13745371906056) (lf 101167352037526) (lf 140202833862875) (lf 3342667)) (node (lf 14966595743) (lf 117111747322053) (lf 495453140528414790) (lf 13087506460))) (node (node (node (lf 10268844169) (lf 14227767375) (lf 10268844169) (lf 10268844169)) (lf 127005875364007) (lf 1695943) (lf 9445818464107209818288)) (node (lf 1677893651) (lf 7449600047) (lf 1008925627905540248) (lf 3260687)) (node (lf 7969822190145161560200) (lf 12550750362) (lf 436900847076114464) (lf 3178861)) (node (lf 53328528777233) (lf 1468229558850879559) (lf 7047258185) (lf 11543371820))) (node (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044936279761125512) (lf 8855446076609906966672) (lf 8523833451)) (node (lf 117108257235077) (lf 132504104607919) (lf 6510321749) (lf 3178789)) (node (lf 981886983952621714) (lf 69823216705591) (lf 141302345441489) (lf 12886007872)) (node (lf 106113677893785) (lf 110514274869385) (lf 8255299691) (lf 117659958689846))))) (node (node (node (node (node (lf 141839281831940) (lf 139650191573046) (lf 141839281831940) (lf 141839281831940)) (lf 106113677861009) (lf 8560262138234951729288) (lf 16040943787)) (node (node (lf 647199) (lf 125358687682646) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 5839151123) (lf 999532)) (node (lf 30238247673875) (lf 132504104607917) (lf 6241820701) (lf 3227943)) (node (lf 414348759850500116) (lf 96111964126363120197550110) (lf 9445746397716005191840) (lf 14228185172))) (node (node (node (lf 4630683653) (lf 13893107776) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 1925315) (lf 1080994218402152652)) (node (lf 3288473609) (lf 59926403964965) (lf 52232641470487) (lf 140754603065566)) (node (lf 100615985488019) (lf 409620) (lf 53332690034775) (lf 3178821)) (node (lf 1302559) (lf 1153027619828400288) (lf 486445941139456068) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 1966275) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 13758931085) (lf 8855513644349823500462)) (node (lf 3422724115) (lf 1062944631225090188) (lf 119311441764505) (lf 3293443)) (node (lf 88520954929289) (lf 12282282134) (lf 140202699612375) (lf 3277139)) (node (lf 1318945) (lf 125907571875973) (lf 131407277777095) (lf 117658213859356))) (node (node (node (lf 9887797121270329483268) (lf 15034081376) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416589991) (lf 53331750395921) (lf 1007667)) (node (lf 1677893637) (lf 1071953480082866342) (lf 6241869851) (lf 3227925)) (node (lf 87421711769747) (lf 12550750362) (lf 123710025212065) (lf 3285391)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 16175145191) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 12482895930) (lf 1597573) (lf 1597573)) (lf 8264866511433774596240) (lf 745549) (lf 7315742765)) (node (node (lf 1302673) (lf 125359358771296) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 46734814781461) (lf 2089087)) (node (lf 47832447000599) (lf 16174686353) (lf 123709890977949) (lf 3309867)) (node (lf 121506840682651) (lf 35738356162593) (lf 6913040483) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 6778363941) (lf 5436448837) (lf 1080994217999302828)) (node (lf 5436219409) (lf 486415151055273996) (lf 51682885648406) (lf 141304358772929)) (node (lf 6715326495144419672198) (lf 1499191) (lf 69825498701855) (lf 3227975)) (node (lf 6375612447) (lf 55530505183301) (lf 130307497435301) (lf 126454038577176))) (node (node (node (lf 1188963496839159812) (lf 116561655005256) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11745419427) (lf 8707854109071898083468) (lf 132507057856721)) (node (lf 5570224147) (lf 3288719399) (lf 123709622493385) (lf 3211529)) (node (lf 119309428007061) (lf 12953526425) (lf 9371954918371161129118) (lf 3342685)) (node (lf 35736342749209) (lf 7822338331541218279556) (lf 1071984270166769830) (lf 16107405340))) (node (node (node (lf 112710479126669) (lf 15436734566) (lf 112710479126669) (lf 112710479126669)) (lf 15637733513) (lf 132506252353741) (lf 67076786634802)) (node (lf 5704425477) (lf 1369121227842879504) (lf 14967070875) (lf 3326231)) (node (lf 120407060603027) (lf 69823350956091) (lf 141302345490641) (lf 3187075)) (node (lf 88521357631641) (lf 57729796874309) (lf 15638241481) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 2617548835) (lf 1486246157188972620) (lf 13429720636300764741676)) (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 50583239688212) (lf 69827176546398)) (node (lf 10256777031044749778962) (lf 417827) (lf 123709890863261) (lf 3260721)) (node (lf 121506840682637) (lf 4362469408) (lf 6913024035) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 15369281699) (lf 6241755205) (lf 13503516619794991923246)) (node (lf 14026940553) (lf 95119232770189) (lf 122609976533143) (lf 141304291655872)) (node (lf 18143619768341) (lf 34088551858198) (lf 105785658228184424664121374) (lf 3244363)) (node (lf 6375858207) (lf 11953868503918762827780) (lf 61029808365639) (lf 100066027552796))) (node (node (node (lf 10268778629) (lf 126457259802696) (lf 10268778629) (lf 10268778629)) (lf 15503581351) (lf 778319) (lf 9445818464107210014928)) (node (lf 10403111059) (lf 7449468971) (lf 1008925627905638600) (lf 3162383)) (node (lf 7969822190145161576596) (lf 549473243359494186) (lf 53332555735073) (lf 3318163)) (node (lf 35736342732825) (lf 1630279) (lf 7047274597) (lf 105564659515436))) (node (node (node (lf 112711552835717) (lf 17047347326) (lf 112711552835717) (lf 112711552835717)) (lf 828759099600830600) (lf 132505178546321) (lf 1007723)) (node (lf 117108525670547) (lf 132503030849709) (lf 53332555816989) (lf 3326235)) (node (lf 120409073901723) (lf 69823350956079) (lf 141302345474257) (lf 11543830572)) (node (lf 123705863954585) (lf 468418346611163144) (lf 7315742819) (lf 12214460470)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 3615787041520735256611) (lf 1925325) (lf 132507057823949)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 121510330671253) (lf 141304358887647)) (node (lf 118207768879251) (lf 3691405331) (lf 1008927827197264028) (lf 3244351)) (node (lf 990879889489084564) (lf 106115221553312) (lf 59930162520101) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281669) (lf 14832771277) (lf 132507192090799)) (node (lf 7674638256168252833928) (lf 792728653582860428) (lf 118761685827734) (lf 3195139)) (node (lf 17593863946248) (lf 12349530278) (lf 123710025195679) (lf 3178833)) (node (lf 10671579287) (lf 125907840344261) (lf 495453140528414758) (lf 109961632350236))) (node (node (node (lf 110511187435657) (lf 14228774996) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 1827023) (lf 9445818464106941382832)) (node (lf 1946329107) (lf 16040468655) (lf 1008925627771322520) (lf 3293455)) (node (lf 1269787) (lf 1532074) (lf 53332622835744) (lf 3244397)) (node (lf 53330676293661) (lf 1468229559387799623) (lf 132506789404901) (lf 13892943916))) (node (node (node (lf 918828892453707908) (lf 126458065109076) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044936280432230536) (lf 5839167571) (lf 8523833435)) (node (lf 117108525670533) (lf 12953460909) (lf 53332555767837) (lf 3195173)) (node (lf 1286173) (lf 69823216705583) (lf 123709622460577) (lf 1597575)) (node (lf 123705863938201) (lf 128107668906183) (lf 7449960491) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 8560262142083443769480) (lf 130857723322538)) (node (node (lf 647215) (lf 126458199326806) (lf 647215) (lf 647215)) (lf 10994736881380318609451) (lf 12470404365078758055954) (lf 999516)) (node (lf 47830433718291) (lf 132503030833297) (lf 6241755165) (lf 3309863)) (node (lf 414348759850500108) (lf 96114251527134608856825886) (lf 9445746397716005126304) (lf 14362402902))) (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 3020202019) (lf 1925339) (lf 1080994218402152620)) (node (lf 5435957257) (lf 26941055082509) (lf 47834326425623) (lf 17114710238)) (node (lf 118208171532435) (lf 3355738132) (lf 69825498701915) (lf 3227973)) (node (lf 2214846491) (lf 1614019) (lf 486445941139456036) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 15906611405) (lf 9372022478413690945710)) (node (lf 5570207763) (lf 1062946280693858444) (lf 123709622509769) (lf 3326211)) (node (lf 119307817394327) (lf 12953526455) (lf 140202699612319) (lf 3178845)) (node (lf 18144022470681) (lf 117111747289221) (lf 131407143297191) (lf 123155772080156))) (node (node (node (lf 86321394720901) (lf 15301640271) (lf 86321394720901) (lf 86321394720901)) (lf 11879637129) (lf 53331750363153) (lf 811091)) (node (lf 5704458261) (lf 1450033) (lf 6376087579) (lf 3211543)) (node (lf 102815008792731) (lf 35738356244535) (lf 123710025179345) (lf 3309935)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 15638257865) (lf 126455380754476)))) (node (node (node (node (lf 1204359) (lf 13893058618) (lf 1204359) (lf 1204359)) (lf 8265006124671624773776) (lf 745551) (lf 7315693645)) (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 129204361732267) (lf 50583239802948) (lf 69827243663423)) (node (lf 47832446984211) (lf 132504104607889) (lf 121510733455517) (lf 3326251)) (node (lf 86322065875085) (lf 4362584112) (lf 7181475939) (lf 1966215))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 6778298373) (lf 6241787981) (lf 1957999)) (node (lf 9731940489) (lf 97318390292645) (lf 47834259308566) (lf 141303419248833)) (node (lf 7895918115861830975622) (lf 34638307680279) (lf 69825364451415) (lf 3342663)) (node (lf 2080595991) (lf 55531042054213) (lf 1062977070777794724) (lf 16107372568))) (node (node (node (lf 1188989885118226436) (lf 117661166649416) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12282290339) (lf 1695823) (lf 141303419347121)) (node (lf 3025491222364862709779) (lf 4228259887) (lf 123709622493337) (lf 3227913)) (node (lf 119309428007049) (lf 105565532897432) (lf 1843297) (lf 3211615)) (node (lf 53328528793625) (lf 8412634141899923931268) (lf 127558852591782) (lf 139648446742556))) (node (node (node (lf 112711552868493) (lf 1966159) (lf 112711552868493) (lf 112711552868493)) (lf 11879620745) (lf 132505178579089) (lf 1876181)) (node (lf 83418980732527781374738436) (lf 11215908654132681342992) (lf 122060556427418) (lf 3195163)) (node (lf 120409073885339) (lf 35738356211759) (lf 123710025113761) (lf 3219847)) (node (lf 106113677910173) (lf 44535120437257) (lf 16175145161) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 2885984291) (lf 1695949) (lf 132507057873125)) (node (node (lf 1433759) (lf 16107995236) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 121510599237829) (lf 69827176546366)) (node (lf 10256777044239291965458) (lf 417811) (lf 121510330736797) (lf 3309873)) (node (lf 121506572181645) (lf 141300197695665) (lf 7181459491) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 1597519) (lf 11074183301) (lf 11074183301)) (lf 125905692565667) (lf 7315497029) (lf 13503584176538449985582)) (node (lf 11879587985) (lf 130303739125925) (lf 122060287959238) (lf 141303352131776)) (node (lf 18143619751945) (lf 30239925518358) (lf 105785658223678075989245982) (lf 3260747)) (node (lf 10805829787) (lf 11953940561512800755716) (lf 61029808365607) (lf 102265050841116))) (node (node (node (lf 110511187370117) (lf 16107765832) (lf 110511187370117) (lf 110511187370117)) (lf 15503646887) (lf 909391) (lf 9445818464107210014896)) (node (lf 84672462880915) (lf 4228243495) (lf 1008925627905638552) (lf 3211535)) (node (lf 7969822186296669536392) (lf 549473243359494170) (lf 53332622934096) (lf 3342687)) (node (lf 53328528777241) (lf 56630687899719) (lf 57731273498697) (lf 13087637548))) (node (node (node (lf 112711552966797) (lf 117661971955796) (lf 112711552966797) (lf 112711552966797)) (lf 1044936280432230564) (lf 132506252353681) (lf 1007707)) (node (lf 86321931657349) (lf 12953460911) (lf 6241869909) (lf 3178785)) (node (lf 120409073868947) (lf 69823350956063) (lf 123709890896033) (lf 12214919222)) (node (lf 123708011454623) (lf 468418346611146760) (lf 7315742763) (lf 13893025846)))) (node (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 1794255) (lf 132507057823917)) (node (node (lf 2214731789) (lf 17047617662) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 990910679573102740) (lf 140754603065566)) (node (lf 100615985504407) (lf 3959840803) (lf 995415378645057692) (lf 3277119)) (node (lf 990879889489084556) (lf 140750441873584) (lf 59930430971941) (lf 109961363914776))) (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 125905692565637) (lf 15906513101) (lf 140203907735783)) (node (lf 1204243) (lf 1062946280693907620) (lf 122060220711062) (lf 3227907)) (node (lf 17593863929864) (lf 12349530262) (lf 140202833862871) (lf 3342673)) (node (lf 14966579355) (lf 112713432342661) (lf 468430992672604198) (lf 10469629980))) (node (node (node (lf 13490069641) (lf 14362001487) (lf 13490069641) (lf 13490069641)) (lf 11879637157) (lf 1958095) (lf 9445818463007429755056)) (node (lf 5704425491) (lf 11745452199) (lf 1794139) (lf 3326223)) (node (lf 10404368998033204142098) (lf 1532058) (lf 53332488618016) (lf 3342701)) (node (lf 35736342700049) (lf 127008023060679) (lf 128108608659657) (lf 116559775957036))) (node (node (node (lf 253969) (lf 16107864148) (lf 253969) (lf 253969)) (lf 1044936280432214152) (lf 6107603027) (lf 8523833403)) (node (lf 702645114753925252) (lf 11879686289) (lf 6510321741) (lf 3227941)) (node (lf 18143888236565) (lf 69823216705567) (lf 141302345441441) (lf 13422878792)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 7181459499) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228644b85d51135 0x228e27a85250ab1 0x2296256866b0669 0x229e088852b06e2) (w 0x62454c10d095d 0x95c13e4425884a 0x190c35048ab8bca 0x22be10183a2915b)) (q (w 0x22c610081f10135 0xbb436a876d0e21 0x22d605488b38112 0x1a1245bc3010cad) (w 0x1b2436348b98cf2 0x182434248bb800a 0x1afc3b58734917b 0xc9a45fc005082a))) (q (q (w 0xc4419248c18622 0x231618983229187 0x14360c6c10d7d 0x1af43b786d6918f) (w 0xe42464c0050112 0x2d432f48cb83ba 0x23362f5830d04fe 0xc34467c06b058d)) (q (w 0x234e23b858691a3 0xc9246ac1e30721 0xeac24948d78626 0x236e304868891b3) (w 0x23760fb820b0135 0x9e246fc3050745 0x88412e48e18486 0x2396116832291c7)))) (q (q (q (w 0x1562473c06b0179 0x1b2436f48e98a02 0x1b7e39786c98112 0x1824475c4f10d15) (w 0x23be0b3835e91db 0x23c618581f30749 0x23ce23e85050921 0x9fa47ac2070135)) (q (w 0x1a1a47bc323044a 0x143421448f98a0a 0x95c2e748fb8a2a 0x23fe0ea839491fb) (w 0x4b2480c5290ab1 0x172a096c1bd01aa 0x17ac42b49038bc2 0x241e1b9838e920b))) (q (q (w 0x105436b876f0e65 0x6fc0bc49098112 0x2436185865c9217 0x195a482c90510a5) (w 0x824446490f8616 0x1de400c4911905a 0x217404d49139012 0x17542d449158f0a)) (q (w 0x11c420349178b1a 0x20ee41d80189233 0x246e1a682fd04e9 0x1c2a48ec53d09dd) (w 0x3cc0ab470b8ede 0x17b413c491f89a2 0xc2c3f449218476 0x20c2492c7d51247))))) (q (q (q (q (w 0x249649282fd0602 0x1b9c377c76f0ddd 0x11c4357865e924f 0x24ae30f83051253) (w 0x54a496c47d0925 0x87c120492f8412 0x26a498c27f04fa 0x94c13e493385ee)) (q (w 0x93c19d493585ee 0xcea49cc019126f 0xc44199493b84a6 0x24fe4968882927b) (w 0x641d383a90809 0x250e12782749283 0x20c24a2c92504fd 0x93413c49478bde))) (q (q (w 0x25263318686849b 0x624a5c6790d0d 0x1844342494d849e 0xf7c25e494f8ce6) (w 0x132c49f887892a3 0x18fc350493f89a6 0x255600f832a92a7 0x9ea4abc25704f5)) (q (w 0x8ec13f427b846a 0x94c04d49598602 0x9f410f827e92b7 0xab42fb8288843f) (w 0x6dc1af42898556 0xab629486988557 0x54a49fc4d1127d 0xa441b1495d83fa)))) (q (q (q (w 0x2586052839492bf 0x1a8a4b1c1670135 0xae40cf49658a7e 0x25a6399841492cf) (w 0x26a4b5c16b01ad 0xa344b1496d851a 0x25c6146835c92df 0x25ce4b888ef0135)) (q (w 0x25724bac6650d0d 0xdec19a497789a6 0x7ec0fe882a92f3 0x190c17c865c92f7) (w 0x25fe035897292fb 0xd524c0c6650d31 0x2bc03149838cfe 0x9dc13c834b0052))) (q (q (w 0xc9433584928053 0xfc24c2c0e7015f 0x12b24c3c3f3014e 0x13b42a6498988fa) (w 0x17e42d2498b837e 0x19cc34245f98be6 0xd7c27686a6931b 0xf942f383e0931f)) (q (w 0x264e3b786bc9323 0x10524cac58d0b4d 0x26a35dc6bb0e62 0xe9216ec0b705ba) (w 0xbec04d4997869a 0x17bc32f4999861e 0x18fc12b85ca9337 0x15c1e18404933b)))))) (q (q (q (q (q (w 0x267e17c809a80af 0xe424d0c2250645 0x47c04d49a3838a 0x269e29c84b6934b) (w 0x26a611f82370031 0x3bc35c876d0dc1 0x2dc04d46e1800a 0x1d9438f40b78376)) (q (w 0x2241c4871f8db6 0x81418489969357 0x111c3018428935b 0x26c6073832a935f) (w 0x169c4d9c6610d09 0x26de2f08276936b 0x177e1ef85df0b9d 0x4e247ac1f511e9))) (q (q (w 0x88414f49b98206 0x1dc16349bb85be 0x26fe12185be937b 0x1b0e20a86c30e6d) (w 0x93c19e47378e96 0x27060a282748e97 0xcfa4e1c1c50729 0x271e09189c58696)) (q (w 0x68a4e4c0e70925 0x48c19f49cb83f6 0x273e1d78494939b 0x273a496c3af1259) (w 0x4e24e7c0eb09fa 0x11f424749d18aa6 0x27560ea839093a7 0x124239ac7350829)))) (q (q (q (w 0x17bc44f49d788fa 0x276e0ee839493b3 0xcca4eec2570679 0x1db436a49df8486) (w 0x278623480890e7a 0x23924f1c58d0b75 0x1b5c04449e58626 0x279e16387ea8daf)) (q (w 0x27a618182f30135 0xcd24f5c3d70b7d 0x148c25f49ed821a 0x27c6335849093df) (w 0xc4419149f3864e 0x27de331849093eb 0x12424fcc3df0b91 0x165445f49fb89f6))) (q (q (w 0x199434449fd8b26 0x27fe4dc893a8d13 0x279a500c0e7027d 0x22fa4f3c6090c22) (w 0xe42501c6770cea 0x9a41a24a0586ce 0x3841924a07867e 0x282e18883369413)) (q (w 0x1972506c6090d15 0x1cec20a4a0f8c02 0x284e28086869423 0x27c41924a158cf2) (w 0x24ea50bc0eb13e3 0x18fc2e44a19868e 0x1b3e3b586ce9437 0x79a50ec06104f9))))) (q (q (q (q (w 0x1c9a50fc0e701d6 0x1ae400247278ed6 0x7e40d14a218eda 0x28964b9897f1447) (w 0x1a62511c06b1445 0x14942554a278ce6 0x19042e54a298906 0x5ac0ce4a2b84aa)) (q (w 0x8e4460801901b2 0x88a516c2250466 0xa4415e4a2f8522 0x181414e4a318466) (w 0x40c29184ba9467 0x28de3518832946b 0x27c251cc9750649 0x28f62788a3b81ce))) (q (q (w 0x1a1a51fc7790135 0x106c28d4a418ce6 0x25d4191451b8a42 0x106421185188a43) (w 0x291623e84ae9487 0x123a523c4f10a41 0x280a524c6870cc6 0x28e430980df10de)) (q (w 0x89c11586870d16 0x1482501c4f1148e 0x292e4168a47845a 0x29361a6830b0749) (w 0x122428d8a4f83f6 0x291c3d54a518d56 0x13c451e8a4b14a2 0x116432e4a479406)))) (q (q (q (w 0x28342d74a4b88be 0x148452482250756 0x13c45018a470bd6 0x19542b1869e8a43) (w 0x239441685eb0c2e 0x10a431d83110d52 0x209440f85150a1a 0x3ac1924a038a42)) (q (w 0xc4450187b9148f 0x158c3514a038fde 0x23741d14a518d52 0x1a9418586a90c86) (w 0x26bc1724a538d52 0x190c4be865b04d6 0x13a42a183a50136 0xc2c3548a530aca))) (q (q (w 0x9ac10583a284d7 0x1dc43ce830b0d52 0x265a135ca510f46 0x280c185826b0412) (w 0x9ae2908a3d0d52 0x26c020803f02b1 0x280e2c4845d0a86 0xe82528c8450851)) (q (w 0x20c41048a53869a 0x28f43d7826b0a42 0x1ab44184a5584d6 0x14841358a5514af) (w 0x2956091815884d7 0x20a252bc6a914ad 0x56406c812313ae 0x46c4a64a5982b6))))))) (q (q (q (q (q (q (w 0xd2c02a833f067a 0x29642b086a2929b 0x1dec4a6834b09e2 0x1594351494d903e) (w 0x1584501494d929a 0xe9417b86a30ac6 0xd2c4a68209135a 0x158e18489328ac3)) (q (w 0x1a8c2b28543074a 0x1e6c3b887a3068e 0x28f41358a570ac2 0x150c352426b8a42) (w 0xea41ff45219332 0x290444f4561874e 0x146a499c26b09e2 0x10a24a6c1fb0412))) (q (q (w 0x197432f84470c02 0x295e129833c9407 0xd34030830b11ed 0x18443d888990bd2) (w 0x25d4343868b0ce6 0x17ac2d74a5989e2 0xc8c304822514b7 0xeac1d788990d16)) (q (w 0x256a52ec3111492 0x256e19f833d023e 0x253452fc30b0739 0x297440283490912) (w 0x296427887b110b2 0x29762788a4094b3 0x29044194a5994b2 0x28f4135893314b2)))) (q (q (q (w 0x8ec2d7426b89e2 0x6408e84ba9267 0xd8c41482910996 0xeac1e2848f08fa) (w 0x1dec40f823b0b5e 0x199c24685a8947b 0x13ac2748a3c891b 0x8ec2d784410a32)) (q (w 0xc8a51ec48909e2 0x29663458a490b46 0x2962530c6630d05 0x39c24a4a598622) (w 0x16bc51e83ab0f36 0x1f5452c882d0476 0x252c40388ed04d6 0xa541ae4a3d89e2))) (q (q (w 0x1ee4286842914c7 0x2996412881f01d6 0x2992533c19106c5 0x230c07587b90a2a) (w 0x201c13587d5147a 0x251c3f784f11296 0xbcc1818962928f 0xa54457896386c2)) (q (w 0x299632186a4947b 0x230a2b2c56511ba 0x186432d4a6981d6 0x17bc5014a6b8c76) (w 0x29be02f80bc94db 0x29c618285ef1495 0x29b2539c1c50745 0x18ec29087dd0fae))))) (q (q (q (q (w 0x1dd43eb850d11f6 0x1ed2290c4710fba 0x13c43f888fb142e 0x11c41828a6b14e2) (w 0x18fc32e4a6b8d5e 0x25dc3b84a6d8bc6 0x25de020803f0ee6 0x29d640488fb0f6d)) (q (w 0x39c4bb85650745 0x1abc18280d901d6 0x29c45358311064a 0x285c3d949778d5e) (w 0x1abc27889770a42 0x148452e87ea8a43 0xf4e1d383d28a43 0x12242f7892b0ce1))) (q (q (w 0x1124035851e9257 0x1584501451f817a 0x1486495852092ef 0xc2c495c34d0739) (w 0x239a535c94d1407 0x107c28c48e788ea 0x13ac1af4a71882e 0x29e64b782c294ef)) (q (w 0x29dc28c84490332 0x205a53dca710a36 0x146253ec7ed14b2 0x29ee53b8a7b088e) (w 0x239a535c48914d5 0xb1a473c30503fe 0x1244112866311b6 0x13c406c819713e6)))) (q (q (q (w 0x29fe1468360832f 0x29ec0c681ef0136 0x205a540c51b14e2 0x1a0c30485a30b5e) (w 0x125411286630756 0x1fb407388c10922 0x252c0cb8a810f32 0x2a0e244851b09e2)) (q (w 0x39c542c22513e5 0x10c3b88279150f 0xc1427885ef1506 0x239e244851b11ce) (w 0x239a544c609058d 0x16ba473c52114d6 0x18242d187e50bd2 0x125433183ab0d06))) (q (q (w 0x39c46082250922 0x2a0a545c7d10f2a 0xfc02f83050bde 0x14845358a8b11ce) (w 0xcc4257452189e2 0x1b6e3b286da91cf 0xe1c38fc71f0111 0x2a2e4a6892a94d7)) (q (w 0xbf44a38a8d8912 0x251c29087e9128e 0x252c40d4a8f84d6 0x13ac21e85189523) (w 0x17c0cb8199017a 0x146c0ff830300d6 0x17b453e4a938912 0x65c3c78a8314f6)))))) (q (q (q (q (q (w 0x13c44a584890a36 0x206a53ec2fd1526 0x13c44a584891502 0x29f40c98a930f1e) (w 0x1fa417e84890a36 0x9ac4a38521151e 0x1bf63b786fc94fb 0x2a0e22e84590b11)) (q (w 0xe8a547c2fd1519 0x15cc1d14a938d5a 0x298c47d45738406 0x15841398400952b) (w 0x15d454a83a70752 0x80c2b988af073a 0x9ce27888711522 0x89415f866311b5))) (q (q (w 0x15864f982950922 0x66400a800d0201 0xd8414a82b111f6 0xbcc101809b02ce) (w 0xbf413942f38606 0x9cc50b87cc84e7 0x148453e87e909e2 0x20b2139c26b128e)) (q (w 0x147a181c5eb14b2 0x29dc02d8519087a 0xb0a290c77b14f6 0x6540fc81ed12da) (w 0x13c434186090a42 0x65628d877b14e2 0x20b4290c61f1265 0x198c24783ab075e)))) (q (q (q (w 0x201c0cb8303032a 0x122428d84f11296 0x1bda0cac26b124a 0x79c181c6d50eda) (w 0x65441841e78112 0x26c09380d6832b 0xa3414881278032 0xafc035819100e2)) (q (w 0x29c45218197058e 0x182449284890a36 0x198c23e86831052 0x39c46089fb044a) (w 0x252c40381950f36 0x1dec3f788211056 0x656139826b09e2 0x8e400c4573951a))) (q (q (w 0x5ac5188447137a 0x1ac53b81990a32 0x65c5218a8103fe 0x1e1a2bac4890a36) (w 0x39c4fd847d097a 0x10402287890ee2 0x12242b984dd0aea 0x12e22bac273032a)) (q (w 0x15d237bc7870a46 0x12aa2bac19505fa 0x222457c55707d2 0x17ac54843038606) (w 0x198c34186090b5e 0xeac4f982250922 0x252c3cc80e7092a 0x1fb452c88170ae6))))) (q (q (q (q (w 0xbf42ba84f11296 0x18fc32b4195832a 0x64c54045738d56 0x2a2c3ea419383fe) (w 0x1f54491826b0912 0x23bc4cc457584d6 0x16bc2f587e891b7 0x27ec33186830c12)) (q (w 0x23041128a590fca 0x1e5407384950756 0x6542ba87e30fa2 0x123a0cac26b09e2) (w 0x20b42ed83af091a 0x3640cc816b1352 0x1dec40f822513e6 0xb1430c8830891b))) (q (q (w 0x201c14a8a67091a 0x1ee447d81fd1296 0x207c4128821142e 0xb160ca827309e2) (w 0xebc47d861b1131 0x198c339848f108e 0x123627886090d06 0x23ec14a8a670585)) (q (w 0x14c429789088aeb 0xb1654782c491df 0x1e6a491c94b0fd9 0x251e16284f11476) (w 0x80c4b6c6af11bd 0x12343568a3c94b3 0x296442288fb0aea 0x23ec0738560891b)))) (q (q (q (w 0x13c4246877d0ee2 0x17ac438448d85fa 0x18242d783af10d2 0xeac1d7868310d2) (w 0x124424a82250cc6 0x12343d180e713e6 0x2a1415e448d89e2 0xbcc47d829514ce)) (q (w 0x1e7c3bf883501ce 0x13c4244848d1096 0x644038812685e7 0xb1c147829300d6) (w 0x182417e8197057e 0x198c23e86831026 0x39c4f98491044a 0x1de4404879914ea))) (q (q (w 0x5f4278894b101e 0x17ac3e6412785e6 0x1a0c3e486090b5e 0x89433183ab075e) (w 0x39c4f98491092a 0x49c50b87930f7a 0xb141398195128e 0x236c1d1412789e2)) (q (w 0x9ce35783a2832f 0x6543f48203124a 0x65613581270faa 0x1eca162c6010d41) (w 0x1f441888195148e 0x147a093c26b024e 0xb1c00c843d005a 0x26bc0c6816b0a32)))))))) (q (q (q (q (q (q (q (w 0x29dc183806b0522 0x290c4b9835d06be 0x187c2d7419594e2 0x12364a5880685e7) (w 0x1dec24484f1032a 0xa4400c41959062 0x15861a3839c8a3f 0x64e17e84890326)) (q (w 0x1dc2300c0e713e5 0xc141a489bd150e 0x104021878f0676 0x29dc28c84470326) (w 0x4e20c9c4f10912 0x40c4a5879901ce 0x7fc0f7809b1432 0xd1c1ce81c5129a))) (q (q (w 0x122453884f10912 0x251e09381950326 0x251a3bcc94b0ef1 0x13c40c9877905fa) (w 0x12320c9c195024e 0x209440f84f10aea 0x209440f88fb0c32 0x1a820cac1931062)) (q (w 0x1840ad448d8c76 0x65413589248aeb 0x1de61018560832b 0xcea47dc80f147d) (w 0x26c4a3c0410086 0x65417e8778935f 0x1ee20c9c1270326 0x6560c984f1142e)))) (q (q (q (w 0xd1c1ce8579073d 0xd1228dc4890a36 0xb0a2bcc0410086 0xcfa3bcc4470892) (w 0xbf428d4a3d8256 0x64e0938193032a 0x47c0a882670675 0xd2418482f70136)) (q (w 0x146e1a3839e832b 0xbdc1d081ef135d 0x1f7428d83470612 0x28fe1a4839c935f) (w 0x26a4a6c489129a 0x7140ff81ef13fe 0x1e540738347073a 0x25363ee8775129a))) (q (q (w 0x3c407b811f1271 0xc2417b81950136 0xe6c3ee87750fae 0x6564d7894d072e) (w 0x13c40ca8a3b0f29 0x3ac27889f0832b 0x64c3ea81950f66 0x1be2093c26b024e)) (q (w 0x1d820c9c7150eca 0x105431a87330ede 0x1436086f0832b 0x6bc076826b82be) (w 0x235c19182170192 0xc4419a835506ae 0x13ec4a543978cf2 0x1c5608c80d68d83))))) (q (q (q (q (w 0x26c00c816701e2 0xafc038828d0522 0x1cce163806b058e 0x10a40b7896706c1) (w 0xaf23b2c6210c32 0xd7249cc19f12de 0x3dc28f42b98572 0x1ac51182c301e2)) (q (w 0x253653c819e8a3f 0x147c4a682b506b9 0xa441ae451f8e66 0x7b44b8809a8e67) (w 0x1d9428f494d83f2 0x17fc0af83588a3f 0x140c1cb841506f2 0x1c8c39d867909ee))) (q (q (w 0x1afc3b586f10d8e 0xc441918219000a 0xe5e46b80df01da 0xbd618382f50135) (w 0x252c24583970cd9 0xe5e33c8311064a 0x642ffc16b06bd 0xafc163829100e2)) (q (w 0xac21f80bc8d7f 0x5ac30181010852 0x68c0cf82bd02de 0x131c2c046c79272) (w 0x285a39dc53f08e2 0x24e63dc87658a0a 0x209440f81270a3e 0x253228fc8310ef6)))) (q (q (q (w 0x147c49c877b104a 0x8642fa88be8a3f 0xc4c33686850646 0x3b406f848b0cf2) (w 0x140c27b8313064a 0x1db43ad86149273 0x24e2398c4150e62 0x147c403894b1046)) (q (w 0x1ae43b686fa8a3f 0x40235cc0050462 0x68c0cf803702d6 0x259e46b8806929b) (w 0x25be07385051471 0x1b1e35f82b90d8d 0xad4214816f06b5 0x298c363894d00ee))) (q (q (w 0x2536094833e86b7 0x25bc3dc835b12cd 0x209440f81270912 0x147c3cd80e70ef6) (w 0x27fe3398682935f 0x110c01e80b312e5 0x5ac0c484290032 0xaf4148835f02de)) (q (w 0x180411286bf0572 0x26bc3bd8825103e 0x1e6c4b787b914c6 0x8044b942b98a3e) (w 0x209415c84fb1056 0x25bc3dc89af0ef6 0x39c4b3851f0f36 0xd1215cc51f0f36)))))) (q (q (q (q (q (w 0x249415c426584ca 0x13ec4f942b98542 0x1afe46b881a8a3f 0x1a0a4b3c2250a3d) (w 0x148c353496f89f6 0x10a40b68018935f 0xafa0b6c28f0516 0x644d4828b8526)) (q (w 0xa4e0b481650852 0x26a643783971035 0x5b6149816d0135 0x21c2149c92b0571) (w 0xafa4f9c5870d5e 0x28b43634a438c12 0xafc304896e945b 0x89404d828d0cc6))) (q (q (w 0x1804248806b02ce 0x13ec07381a3033a 0x3441f879d0202 0x29662448a2d002a) (w 0x1ff436380e712cd 0x296424487f10f2e 0x259e02982748d8f 0x1b044a588631271)) (q (w 0xf8c06884bc9273 0x17842f6810109ba 0x1c40b685af033a 0xb1c15f881700d6) (w 0x204c30485a3137a 0x198c23e83ab12de 0x147c4fd8495044a 0x1e6440a80e709f6)))) (q (q (q (w 0x122436389391012 0x28b2080c293024e 0x12240938293108a 0x5b43f8835a82db) (w 0x49c24483a30d5e 0x5b608082930572 0x26a21adc6bd0009 0x5f415c83a30d5e)) (q (w 0x235a080c16d0202 0x1e5c3f6851f81ce 0x406149816d0202 0x5ac0ce80d1097d) (w 0xb1c14880710032 0x25bc4308609057e 0x11744fd866308fa 0x346112845b1072))) (q (q (w 0x219422e845913e5 0xe5c40788c101a2 0x49c073817d089e 0x1fdc14987a30572) (w 0x158415c40d18202 0x1c7c1c240d181a2 0x5b635583a28203 0xe5e00289930dcd)) (q (w 0x1f1a35ec6db0111 0x1f22139c4fb04e6 0x18241d585a314b6 0x1f3c13989ff092a) (w 0x2304112876502da 0x5b63c987cd01ce 0x9ce23e810d0959 0x34415c829302d9))))) (q (q (q (q (w 0x3443b287b50eca 0x16f2068c2b90ac2 0x11cc04d416d8b1a 0x4b6020812c8527) (w 0x28ca15cc45d1315 0xea41f146c785c2 0x191e22f864687c7 0xf921f0c3a907c1)) (q (w 0x11742a543e58752 0xf461d383d08a97 0x15321e7c3a7079d 0x10c12e454d88ba) (w 0x191622f864484bb 0x4c236dc2df11c5 0x10409741318082 0x11ee22c847a825f))) (q (q (w 0x18a23cc45908f1 0xe9c1e64063807e 0x2de22e80b6879b 0x28aa16ec45f05b9) (w 0x115429a471f8bca 0x14ce22a85328a6b 0x18d229bc4550a6d 0x1144234463588ae)) (q (w 0x18de22b863688d3 0x2562404c3471269 0xc644bc48e38bd6 0x24e61d48990926b) (w 0x15a4acc5d51329 0x1784499405789a2 0x23c61a688f09267 0x15920cac4570329)))) (q (q (q (w 0x292c4bb45658d5e 0x256e1a5895a92ef 0x222002c6c50009 0x1b5404446c58db2) (w 0x22636e80888dab 0x121a20ac7390829 0x1d0424346d98e8a 0x121e3a184868dbb)) (q (w 0x1b522ccc7590b31 0x1db436e46d58eda 0x1b8e3b786e28dbb 0x25a21adc76f06b5) (w 0x1dac39647398ede 0x1b963b586e48e5b 0x1bfa374c76b0dd1 0x1dac38246ff8ed6))) (q (q (w 0x121e3b584868e0b 0x222002c7550009 0x1d5420a40898eaa 0x1b4639186d0882b) (w 0x1bd2376c7230dd9 0x1c8c38446f58e46 0x1c3e391870e8e13 0x1c8238cc7230e31)) (q (w 0xe9c00c47218e46 0x106620c8018874f 0x621d4c3a90031 0x20dc00c44238846) (w 0x1d0641c80188e47 0x623a1c8350031 0x211c00c47458fae 0x1d6642080188eab))))))) (q (q (q (q (q (q (w 0x623b5c7bb0031 0x20f400c476d9086 0x1eee40f80188edf 0x623ebc7f10031) (w 0x20fc00c479d8f3a 0x6642280188fe3 0x10a200ac0150851 0x5c214400d801a)) (q (w 0x10a63be8428802f 0xf6a1ecc45307b1 0x114c1ee43db88a6 0x1d063c1874087bb) (w 0xf821f1c45b07c5 0x116c1f243e188b6 0x1b6e02186da87cb 0x1c8a1d4c0450751))) (q (q (w 0x1e0c21447238f02 0x1df622d89388853 0x1d123a1c77f0e85 0x1e443aa47458eea) (w 0x1d663c587588eab 0x1db23b5c7730ed5 0x1e1c3b7476d8f1a 0x1dce3c2883a8edf)) (q (w 0x1f5a3c2c77b0f75 0x1dc43ce47bb8eee 0x1f5e3c487f08f3b 0x65a00cc78f0031) (w 0x543c241978d56 0x344128291052a 0x8c23f8c825052a 0x231c37d87350c1e)))) (q (q (q (w 0xd403c481f9442 0xa443a0809a906b 0x543b94741851a 0x20e60bb8422906f) (w 0x4c241dc3110669 0x20f60ad8151098a 0x13e428386750e69 0x35a41fc68b0d0a)) (q (w 0x19b208cc11902e2 0x1b0c36c88bb0b22 0x1b6629385291422 0x21060ba850b1239) (w 0xd7a421c0530179 0xc5c46348459072 0x5bc1af4847862a 0x17423a80bc923b))) (q (q (w 0x34e069835e9273 0x298c00a4969893e 0xec31282c692f3 0xbf449546258796) (w 0x24ec02d809a9257 0x3cc08d811902a2 0x88e12782229317 0x23224c8c2910466)) (q (w 0x1b243ab49938e46 0x6b427085330152 0x289c1c8838f0d0e 0x9a40aa47578ce6) (w 0x90c19b810302a6 0x11dc354865e932b 0x11dc354858a9353 0x28ae43188c893e7))))) (q (q (q (q (w 0x28b60de80d50261 0xf7622986df07b9 0x1a8a36fc6f102bd 0x1d4c2994a338a46) (w 0x20de00b88369497 0x296600b80150ed5 0x299e00b80151225 0x29c600a80170e89)) (q (w 0xa16002870d0509 0x39c192470d8bfa 0x54006878494eb 0x12042484a79802e) (w 0x29c60068a7094f7 0x29f6293852d1211 0xf6a533c00d14cd 0x1eea540c6c50e5a))) (q (q (w 0x1fdc00b800d002a 0x78c0ea87c6950b 0x11a435d873c950f 0xdd41bb86c48d77) (w 0x29660068a589517 0x20da53cc82514f1 0x11c09f4837801a 0x2a3e29184ee951b)) (q (w 0x15721bfc37f0d31 0xdb434c4a9188c2 0x19fc296837e952b 0x115c22a869486ff) (w 0x7ae18181ea952f 0x2a660d581ad0d31 0x4e21cbc397022d 0x14ca54dc1cd0366)))) (q (q (q (w 0xdac1c84a9d8e9e 0xd6c3814a9f839a 0x11542ae4aa1804e 0x10b424a4aa388a2) (w 0xc4c1ab4aa5885e 0x2aa60d88138954f 0xe52555c8470e69 0x21c45284aad83c6)) (q (w 0x20de42e883694a3 0x11321bcc3790669 0x7341c84aaf80ee 0x2ace038803c9563) (w 0x4fa55ac1df0d89 0x36446c4ab78096 0x2ae63ed890891b3 0x2aee22884550aad))) (q (q (w 0x226239bc7370a11 0x2af644b888d0d52 0x123a55fc1df0729 0x9642e54ac188fe) (w 0x164446342598bc6 0x18ec34f4ac38e6a 0x2b1e33385be958b 0xde618c810906f1)) (q (w 0xd5a564c2d10329 0x19e447c41a7834e 0xdac0d383909597 0x12062408492834f) (w 0x2902566c4fb0d0d 0x13dc3434acf8a0a 0x2b4e294869495a3 0x19cc56ac3730d31)))))) (q (q (q (q (q (w 0x2b66354848c95af 0xd6a56dc53f096d 0x196218dc31b063a 0x121445f4add88c2) (w 0x96c4d24adf8906 0x96e1a4833d067e 0x16124d2c6650d2d 0xa4a570c50b0a76)) (q (w 0xa4e2c2858b0a86 0x2b8e288846d0b15 0x1cd2572c4710811 0xcd2573c3d90e5a) (w 0x267a574c31106e6 0x88414e499f861a 0x2bae11783268443 0x1132110c2df0441))) (q (q (w 0x7140ad4aed88d6 0x7441c84aef81b2 0x1fb2579c37115e3 0x75c09c4af58cf2) (w 0xedc45d872895ef 0x2be61eb85ba8e53 0x29d257dc1dd0ab5 0x19ac2564afd8622)) (q (w 0x1a5257fc10d13da 0x199c2dd4b018cfa 0x2c1617382749607 0x2422583c04707e9) (w 0xecc4234b098cfa 0x2c3623e84aa9617 0xf4a584c67b1611 0x18fc2e843d38882)))) (q (q (q (w 0x2c461d585a4961f 0x2c4e294852b1355 0x1a0a2fdc5fb0cd9 0x3040894b158cc2) (w 0x2c6612185c0962f 0xa7a58dc1d711d1 0x1c416382bd0c06 0xddc4844b1d8472)) (q (w 0x3641954b1f86ea 0x90c2e14b21844a 0x2c9630587349647 0xcfa593cb150b49) (w 0x36c1924b298372 0x1b5c362835b108e 0x2cb607288469657 0x1692597c32b0646))) (q (q (w 0x14944844b318cc2 0x7941ca4b338a56 0xdbc0f28908966b 0x2cde1c7839515e6) (w 0x10e459cc4f30e69 0x1a1a59dc6870d0a 0x2cfe2798b3d8cee 0xf325a0c66b095d)) (q (w 0x1d3c29a4b438876 0x2d1e1eb84b0968b 0x27ea5a4c2290645 0x231a4a4c4fb1292) (w 0xbb25a5c735042a 0x19d433b89090c26 0x1b5438886870d16 0x19d43068684969b))))) (q (q (q (q (w 0x28445a8c2ed169f 0x1c445a684f309fe 0xdbc1b886c90daa 0x2d3610a83228e23) (w 0x100a247ca61091d 0x17bc32e4a6180be 0x2d5656384aa96a7 0x2d5e05380a30ab9)) (q (w 0x14fc5acc6a90d3d 0x2cc6598868496b7 0x265a5aec5dd1435 0x11141e64b5f83f6) (w 0x24cc16380350cde 0x1ea5b0c61f0476 0x11260ce81990892 0x1a825b1c4c3096d))) (q (q (w 0x7bc04d4b658d56 0x2da618089bc96cf 0x27e25b5c6390b95 0x7fc5b34b6d8c72) (w 0x2dbe11682ec96cf 0x16a25b8c229118d 0xc925b9c3230cd2 0x211c1ad8b7581ba)) (q (w 0x286a5bbc229045e 0xebc0574b798bca 0x2df61a5833c96f7 0xb342de4b7f84ae) (w 0x1c143624b8185a2 0x2b40da86c49707 0x2e16167855f0ab2 0x56c0ab81b9133d)))) (q (q (q (w 0x2e1e1a5825704fa 0x2e260ad81b902ad 0x2e2e1a5811f02b1 0x1a9a4abc34b12ad) (w 0x13f450b4b8d8c7e 0x288439283b489fb 0x2e3e3328684942f 0x2e4611686110646)) (q (w 0x1a1427c85071649 0xc544ba88c7164b 0xc8c06e80e90cca 0x211c5924b938656) (w 0x2cf2592c66512ea 0x182c39a8b3d89f2 0x374463883f0c1e 0x8a41178b25064a))) (q (q (w 0x2d92592c80d1726 0x38451c4b958c7e 0x37440f4b978a02 0x2e6651c8229045e) (w 0x2e6e09184c50979 0xd0a5cec11b123d 0xbdc04d8343823e 0x2b0a5cfc34d0612)) (q (w 0x95c1a0458f8b1e 0x13d429385589587 0x2e8618888e489eb 0x2e8e24986670b49) (w 0x2e96308822d1369 0x2e9e33a860b0d09 0x1a0a5d4c6ab073d 0x1f0452c4bab93ee))))))))) (q (q (q (q (q (q (q (q (w 0x8d41d485ce8f83 0x19cc5094a59847a 0x3ac07087a4975b 0x2ec629d86a2975f) (w 0x1260728049027d 0x2ece07c84d1093d 0xff62e583fd0ba1 0x23225dac1bd025d)) (q (w 0xe341aa82170596 0x17c13f4bb783ca 0x2eee030827e9773 0x11ea5decb670739) (w 0x8f413f4bbf887e 0x1a5a5e1c0591783 0xd7a5e2c3750c66 0x2ef4184809b037a))) (q (q (w 0x2f1e19f833d04a6 0x231a5dac0d51769 0xf142014bc9844e 0x2b1c2574bcb80b2) (w 0x2f3e11c827e979b 0x157a5e8c2ff00a6 0x19cc34a4bd38a02 0xeb41d988be97ab)) (q (w 0x2f6623383f697af 0x27aa5edcba71675 0x6824f5c5d70b1a 0x119c2ae4bdd82d6) (w 0x119c0f2855e97bf 0x2f8e09484be97c3 0x2d9a5f2c2510b95 0x2f9e1cf83a105ee)))) (q (q (q (w 0xf825f4ca3d0135 0x17842e743e1808a 0x14a42938ae697d7 0x2c463048b1095cf) (w 0x2faa4b3c23912cd 0x2efc2d74bed84ae 0x2efe2f683c51796 0x2112581cb03095d)) (q (w 0x5e25f7c0130012 0xd7c05e844d031a 0xec01682af056e 0x169a0bcc0690012) (w 0x28ea157c58d0bae 0x8c07742b789f6 0x5c00a875497e3 0x8bc2d44bf390ea))) (q (q (w 0x144400b43b38766 0xc0432c4bf58a16 0x2fe60868af697ef 0xd8a5fdc3671075) (w 0xebc2d44363852a 0x2fca2ebc58d0bae 0x1b125f9c875001a 0xe3c1ca836903ca)) (q (w 0x1c40b5875497fb 0xa2a5ffc1a3033a 0x1141f14237846e 0xf8e02283e48517) (w 0x20d21f2c0450ef9 0x3cc08c477d888a 0x203e4078a668233 0x2db241ac7dd14e1))))) (q (q (q (q (w 0x1aac4564a678bc6 0x2db62f68bc294e3 0x259a5e1c5ed1795 0x186c11b496785fe) (w 0x2f2e1898a08846f 0x2da2568c67715a1 0x178452c4b698c42 0x3006437890894b3)) (q (w 0x2f1a58ec00b1639 0x11545734bc7868e 0x2efe11e8bbe95cf 0x262a53ec45514f9) (w 0x2a0c149498b8696 0x23be22a88ee8527 0x2c4a541c4551665 0xd43124b1388aa))) (q (q (w 0x2cce2f28b868c4b 0x1b625c2caa31709 0x107431646d988aa 0x13ec52046278c4e) (w 0x116c22f85cc8c5b 0x10c02285cc970f 0x2fbe0078bee9807 0x262a5b0c30116c1)) (q (w 0xf1c312498b801e 0x13be0b784ee8c4b 0xa5430c86390c0d 0x301e0b781a0980b) (w 0x7a2517c233145d 0x2cb45ed43038606 0x1a2a596c32b0646 0x68a604c60f09fe)))) (q (q (q (w 0xd72605c1ff00ce 0xa3415e4c0d8c06 0x304609387f8981f 0x304428b850f1509) (w 0x304e33787fe9823 0x1eea608c38b1821 0xa6e2ff835d0536 0x196c32b85ef08f1)) (q (w 0x248c14c8360982b 0x2d9c0c684f11822 0xd72608c7770fee 0x29744024c178532) (w 0x30640cb89229833 0x304427887770fee 0x304604487669247 0x306634c82db0d29))) (q (q (w 0x266260dc071058d 0x1aac1cf83a103de 0x307e3558ac4983b 0x231a610c30b0745) (w 0x13cc39a83590506 0xc9452080db09fe 0xe741a687970626 0x308435787fd0616)) (q (w 0x17c460f88050cfe 0x59c0b487ed150a 0x5743e887f5037e 0x307e491801b033a) (w 0x6742138c1702f5 0x1ddc04d89230012 0x27943ff4c238fee 0x309656687f90cde)))))) (q (q (q (q (q (w 0x308c542816f0fda 0x1abc40287fd0ce6 0xe8c491819d0d56 0x1fdc03d8c1f1332) (w 0x248c0d187d10eee 0x1abc61287fc983f 0x1fb43e88c210cf2 0x309614b835c9847)) (q (w 0x59c0b5809b0f76 0x6743bb87f71846 0x307c49181a300e6 0x308e06c88d6983f) (w 0x364613c22d0655 0x59c612809a9853 0x30963bb87f706be 0x2a143fc80fd1089))) (q (q (w 0x182430b861d12de 0xe452d48458eee 0x1fe252dc7bb006e 0x211452d80f51292) (w 0xe8c35787fd184a 0x19cc61487ff11b6 0x1ddc3fb8197100a 0x211660f80d90fa2)) (q (w 0x21143f68c23183d 0x176c1d78ba2908b 0x65c46b87ec9293 0x296e06c87770fee) (w 0x211a5d1c5eb04f1 0xe8a60fcb3b0456 0x307a187c845061e 0x1ff4192832b169e)))) (q (q (q (w 0x2014339830f0d5e 0x3643e887f514b6 0x5bc14d8a84861f 0xc8c15286848537) (w 0x1fb2152c31306b2 0x248c60582a50536 0x68c036867302ba 0x248c18787d1033a)) (q (w 0xa943e8406d908a 0x65c3f68af502ba 0xc3c0ce87f70eee 0x1b603688051246) (w 0x290a187cc230fd9 0xc8c3428281044a 0xc4c57a830506b2 0x6740ae806d0fda))) (q (q (w 0x2a12187c923061e 0x1eea422c6210c32 0x68c07e80f51462 0x63c4af87ba9487) (w 0x6720c7c07101ea 0x1dc038818f0536 0x1ddc06887f91486 0xe2c0368305061e)) (q (w 0x2114161406d9246 0xa341b0816f0316 0x1fe45c88c12831f 0x1f4433987fd159a) (w 0x29c44028999031e 0x80c3bb87f716ce 0x195a0c7c06d03de 0x1ffa14dc65d087e))))) (q (q (q (q (w 0x174c5d2830f8bd6 0x8a41878276908b 0xd640af86f1118e 0x894189828105be) (w 0x89c4638b3a8503 0xa0415f87d1169e 0xc8c4c682250c12 0x39406d84f306fe)) (q (w 0x1fd418983251482 0x3074402867f0f2e 0x7bc4cc8b6702fa 0x1ff40fd87f70eee) (w 0x63c3f6806d0406 0xafc1708c148503 0x2d9c57a8b69117a 0x1ddc0f7899903fe))) (q (q (w 0xa041cc82030fee 0x1cd2187c18f00da 0x2b4c5a7866d090e 0x13fc07280db13fa) (w 0x2904566832509e6 0x190c32088051002 0x2bd442286570c5e 0x1fb418987970fea)) (q (w 0x248e30488b8908b 0x1f443f687fd108a 0x7bc4cc8b67061e 0x80c0fd87f70eee) (w 0x1b41408399031e 0x89446287ec80db 0x1b6401806d031e 0x211a0c7c0e70921)))) (q (q (q (w 0xdec199428181d2 0x211618889ec861f 0x11324afc6730559 0x9445174a438a2e) (w 0x296e28b81a2945f 0x1a6257aca210d95 0x49c4134c13946a 0xbd431082c2982b)) (q (w 0x1ebc15b8890983b 0x39c3d54c1f90fe 0x263443a4c2390f6 0xc3e18c830e984b) (w 0x2e1e2f28257170d 0x117422f86a71849 0x30a63538874984b 0x2562612c6091849))) (q (q (w 0xbac36b4c2b845a 0xcca616c73905d2 0xe3a617c31106e6 0x18244c64c3186ce) (w 0x30d617589089867 0x30a261bc0c1066d 0x30e622e845f0ce6 0x207a253c4a70b7d)) (q (w 0xc8c3368229018e 0x2f6c5d38685108e 0x16342278ba50766 0x19cc5208c3b89e6) (w 0x2f6c4238324987b 0x8e460d4c3f889e 0x30f41d98c3e9837 0x21d443286730b1a))))))) (q (q (q (q (q (q (w 0x212c32d86ab0d5e 0x17bc185886910da 0x117c41285eb0bca 0x174c612887108b2) (w 0x31062f58868987b 0x1b22621c3af1491 0x117c5ac4c4583ca 0x161a5acc87108ba)) (q (w 0xb9c3288395038a 0x21b2328c45908ba 0x17a42ee884b15f2 0x17d42f9860b10d2) (w 0x2a44844c478ba6 0xb4421c84e11532 0x263452083910be6 0xdcc48386990d2e))) (q (q (w 0x2d6443a8c498ce6 0x29046144c4b889e 0x30fa614c45d08be 0x212c2c683b31876) (w 0x17942f7886910da 0x21c44328c290bd6 0x19b2434cc390ba6 0x1d1c2fa8c470dba)) (q (w 0x38406d85090e6e 0x22fa36ec439089e 0x1cc406e8c398452 0x2e6c4308c470e6e) (w 0x113c19086dd0f46 0x122421c887108b6 0x1a541bb85328dbb 0x1cd42f98c470d2e)))) (q (q (q (w 0xc8c42387510a67 0x19cc438844f0dba 0x130443046dd8872 0xed42df849f07ae) (w 0x18d42d482490756 0x1d8c39287070c2a 0x211c51080050eba 0xc8c3348315062e)) (q (w 0x1d7a61dc48901b2 0x1d0430a80bf1176 0x19b403882190b3a 0x89419082bf058e) (w 0x1a541b6880f1876 0x13843e08a271832 0x1b7420984e3167a 0x2640488421082e))) (q (q (w 0x174c6128783083e 0x13c4328854f0542 0x19cc62587f710e2 0x2d6443a898d0872) (w 0x211c5a488c68dbb 0x218462387350e62 0x1e8c0fe85830992 0x37c07384f70f82)) (q (w 0x105c36e885d01d6 0x107c210845908ba 0x13c41508871089e 0x2d6443a898d0872) (w 0x19cc22785328dbb 0x2f8c43045338ea2 0x1c442583d70e82 0xafc16385ef0b7e))))) (q (q (q (q (w 0x306434a86350492 0x104c59e84e10f82 0x143b187070a66 0xc5418b8847044a) (w 0xc94195880f0cd2 0x117420b86dd11ae 0x107c04c80910842 0x174c612878308b6)) (q (w 0x21c427886510a9e 0x10e43398c4b0fee 0x2465ac8875131a 0x116c22e84c1096d) (w 0x3944aa813e8133 0x19460e281fd0f46 0x12431a81df1821 0x12ac3d1884b07ae))) (q (q (w 0x19442c184cf099a 0x21741bb809910c2 0x1f045138c190d2a 0x138c59e84e109ee) (w 0x116422e84170826 0x13c4227841f0842 0x8bc62044178ce6 0x1cdc6238860883f)) (q (w 0x1e8c42e8b9b01d2 0x107c1958b2f01da 0x10e404884170a66 0x312c43a87f7131a) (w 0x30a4434854f16b2 0x30f4438845b089e 0x1f745c88c408123 0x2cd2048c8710122)))) (q (q (q (w 0x30c5db441785d6 0xd5c011838f0722 0x231446b836d0cfe 0x242220fc31306fe) (w 0xd2c3a54421815a 0xc2c35386b488b7 0xd02299c45d08be 0x117c5fb43418236)) (q (w 0x21c40488c2508b2 0x1b7618588248ca3 0x24432a85330cb1 0x117c22c8c2510e2) (w 0x13c40e285828a67 0x116422e8a41072a 0x21d441282e708bb 0xf5c2ec83f48ebf))) (q (q (w 0x28c0558b8710da 0x2d3c1ba87f71212 0x13dc54c838f120e 0x113c52083950a06) (w 0xb9c18087dd0ce6 0x116461288710cb2 0x2184425885d08be 0x1d7c26784c909a6)) (q (w 0x1abc354882510ea 0x24432a86590a66 0x117c22c8c2510e2 0x12ac1eb86348a67) (w 0x1384430884b0d2a 0x264266841309c6 0x1da42a7885d0a12 0x242436484f70e9a)))))) (q (q (q (q (q (w 0x26345a783750c26 0x7540ef81cd071e 0x1f7422e8a41072a 0x209443a86730ca2) (w 0xb9c22786af0d52 0x21c404886550cb2 0x1e8c22f8459184a 0xb9c55640998a66)) (q (w 0x196404c88650dba 0x116461288710122 0x24629987a308be 0x87204cc1030961) (w 0x3dc0d1421d8b22 0xa04195444f80e2 0xd240fd839c8503 0x117610a88c888b3))) (q (q (w 0xfda22fc3d70955 0xbf406845338146 0x36c07288ba8b23 0x1b760fd892a8ca3) (w 0xcea3afc8bb0e5d 0xe423c1c2430206 0x10bc2ae47a386da 0xf0424f47dd8ab2)) (q (w 0x209610081a28fef 0x3240af8927022d 0x217628684ee9097 0x9f2430c0db1175) (w 0x23f2432c0b50176 0x127a434c5e707be 0x8e413c802f0056 0x21c6114881e90db)))) (q (q (q (w 0x127a43aca59136d 0x23f607e88c9878e 0xaf43bc80370345 0x13ac0bd477980ee) (w 0x22c20bdc1990346 0x24404d48b18122 0x249e04889728137 0x23d246ec09111b9)) (q (w 0x2444bf48f58122 0x25ce048899892ab 0xbd24bfc0911449 0x2444ad42f58122) (w 0x65e048819692b7 0x236a2b2c0910ac9 0x24400b48db8122 0x258e0488962802f))) (q (q (w 0x262a4ccc09113d1 0x2444bc498b8122 0x56048801492f3 0x267a006c0910019) (w 0x24412d499f8122 0x27a60488b6684b7 0x2fa2512c0911665 0x2445e34b338122)) (q (w 0x2d260488be6966b 0x2ef25acc091173d 0x2445fa4b678122 0x158e0488562970f) (w 0x172a048c0911839 0xb3c5954b9f8c7e 0x2ef630488ce976f 0xa4a5e3c1b10279))))) (q (q (q (q (w 0x190c04d42939162 0x10402284bc97c7 0x2fa61e1849e97cf 0x2d6a5fac1030279) (w 0x145c47e4b5b8c7e 0x15562aa894a91fb 0x1db25fbc0e10f65 0x5400b8c11801a)) (q (w 0x5400b83a6983b 0x3400b87d6984b 0x5c3b74c29802a 0x162261dc00d002a) (w 0xea425b4c3d898e 0x13045c3800d002a 0x2c41084b878a22 0x30fe0ce81a10372))) (q (q (w 0x30a2620c43507e1 0x176c42b4c4782de 0x11c1f94c4b912e 0x2cd64a38b34989b) (w 0x6bc4254c4f868e 0x1b603687b4835f 0x172a425c50b170d 0x1a8a1f2c5d107ca)) (q (w 0x17cc5644b878a8a 0x2b0e1a58ac29593 0x56a628c05d0135 0x148c3524c5380a2) (w 0x19c01e4c558c5e 0x93c13d4c57847a 0x31664a3895a84f7 0x1d9a62dc99f1155)))) (q (q (q (w 0x29dc2774c5d800a 0x5400b875889df 0x7e404d4a77801a 0x318600a879c98bf) (w 0x22da631c5450d3d 0x7cc04d48b78bca 0x110428c4c65840a 0x319e25a86a68a33)) (q (w 0x9f612b8b5904f9 0x5ea5acc5490135 0x11d4536417b80d6 0x31ae23083f098d3) (w 0x3dc02881f902a5 0x3400b8c6080a3 0x31b611687e298c3 0x1325accb590d45))) (q (q (w 0x1db2637c3f3130e 0x247c0ab80fb126e 0x13145cd828b00c2 0x226a638c34b0246) (w 0xec2014c738d52 0x46c4b5402d805a 0x3c407b877298eb 0x3c407b876e98ef)) (q (w 0x30640ca869498f3 0x95c2f285ce98f7 0x31fe07c8c7698fb 0x31ea640c0710ee5) (w 0xa041914c838be6 0x2a062298a808503 0xc92642c5291619 0x32e58b81130196)))))))) (q (q (q (q (q (q (q (w 0x652643c37715e1 0x322627984ff0be6 0x1b125bac31716e9 0x33a645c1c903b2) (w 0x76c5ef40cf82c2 0x76e592881682c3 0xe52628c03f18a1 0xf5c3de4c8d85d6)) (q (w 0x662648c7cb191f 0x16d43364c9383da 0x1b9c0654c9595a6 0xb6c2e04c978e72) (w 0x2a6405581e69933 0x326e60c85590aae 0x327630f82f5058d 0x2a5264fc5530721))) (q (q (w 0x24ec04d4a958cfe 0x12244e384d49943 0x27be4f785589947 0x1dba650c9471941) (w 0x24e410f827f0066 0x222403085ef133e 0x26a49cc9890067 0xd2c49c8ca594ae)) (q (w 0x295c019809a9273 0x51c49c85290696 0x46c08f84cb0206 0xce65189c50082) (w 0x54449cc1ed18bd 0x16c0fc815098bf 0x329e1eb83f29947 0x13d434a86311421)))) (q (q (q (w 0x2a8c3e28b090d92 0x321c1c883750fba 0x213c3e281dd02c2 0x15743ee842089eb) (w 0x7741bb8631072a 0x324434c8695178a 0x12c4331848308a6 0xbb227ac4f5095a)) (q (w 0xc8c38b80e91792 0xdd45458089064a 0x321c1c881610cd6 0x7745ba8395095a) (w 0x21ac42a88870f96 0x2a4432a44f589ea 0x182448485ef03ca 0x2634317863110fe))) (q (q (w 0x13cc5ea8bc5190e 0x14a43398a4109fe 0x134443b887d10b6 0x7945ef4a918996) (w 0x13fc27986311212 0x29045ea8bc5190e 0x2f7e42f884f0ce6 0xc8c19286e517e1)) (q (w 0x114c34a86311676 0x12c43358663090a 0x32225efcbdf095a 0x29045ea898d1832) (w 0x13d40be8bdf0ce6 0x29f438b8b5097bf 0x29f629684550112 0x2f1453e809d12b5))))) (q (q (q (q (w 0x290421c8553072a 0x14a444386730d0a 0x40c020812317be 0x4cc35a8a91138a) (w 0x26a019c03316fe 0x3dc62f4a7d83da 0x90c5aa4a9180aa 0x26244144b518676)) (q (w 0x13445a3882096ab 0x48c4148b55104e 0x2dfc41789c50206 0xa2c25f4b478066) (w 0x14a441481230996 0x2dfc0198b470a46 0x2d1e12189ea8067 0x9225aac0f10fad))) (q (q (w 0x16fc5f8c35b0e06 0x19943348315178a 0x2dd4195832301d2 0x1a4c58c833a98bf) (w 0x322610a8a2a9633 0x24da53ecca314f9 0x3dc5aa4c918696 0x267c4d0827496ab)) (q (w 0x199c2df88910486 0x17641eb84af0cd6 0x32a6441878910a2 0xc0c446858d1701) (w 0xe3c17380a916da 0x2db2655c8630722 0xf1462b8bbf133e 0xc5418b8bf0977f)))) (q (q (q (w 0x22342c6866d0b7a 0xdd43498691177e 0x5f43c4801b1956 0x1a443a587d68d23) (w 0x20ac1a5832d0266 0x9ec5df87d68d23 0x1e242e985d5111a 0x60a655c34b0d22)) (q (w 0x322c0b183950142 0x2f144638a2b0de2 0x24fc3328315004e 0x2dd446b83250656) (w 0x14c465587c701d6 0x21e423e89890a5e 0xf8c4418ca909a2 0x46c08f81430296))) (q (q (w 0xd2c4e281030246 0x20ac4318b7f111e 0x94c13a40338066 0x60e0f68ca08143) (w 0x24fe1a58ca302a2 0x9fc016847512b5 0x47c030834b133e 0x28ae3c889d9113e)) (q (w 0xd2c515874b0ea9 0x24fe030893f0236 0x26a515c99f113d 0x9d4654c2f105fe) (w 0x24dc3aa4cab8466 0x24fc0a180f701e2 0x122427e84d50f9e 0x2dfc4e383e30696)))))) (q (q (q (q (q (w 0x12ba0a1c0331126 0x9d249fc4850182 0x90c4d087911456 0x12bc33586670b7e) (w 0xd2c081811f0296 0x134442c83d70bb2 0x50c4e2889d1102 0xcc5bf89c71116)) (q (w 0x50e230855e8067 0xf2515c6031875 0x2b42ae4c3b8786 0x24240f28395195b) (w 0x2f145ea8c870c62 0x14a452084ff09e6 0x10dc50b4caf8ce6 0xffa659c3151963))) (q (q (w 0x324a65ac3c10bd2 0x22bc4e94c9382ce 0x18b443e48af88fa 0x32e60d884ac996f) (w 0x17641eb809916a1 0x46c07881568133 0xf8c5c48bbe96a3 0x9ec4a089cd01ee)) (q (w 0xd2c0308b510bda 0x32ee08d833e977f 0x9ec20283c51282 0x32f6030834b0bda) (w 0x25022d5c3ab0b55 0xfc0ab4cbf843e 0xf042f684049983 0x32fa662c0611987)))) (q (q (q (w 0x1842f7899f00ae 0x178452c895680af 0x7e40c14a5984ae 0x264410806102b2) (w 0x20c20c1c34b0a52 0x18b443b4cbf80ae 0x55c3168c76998f 0x3326316884c98ef)) (q (w 0x31de1a5893718ed 0x40c2588453195d 0x264664806118ee 0x331c294834b196e) (w 0x56c0fc8ca498ef 0x271408f80f90696 0x32dc02d8ca4996f 0x251c63b89c5023e))) (q (q (w 0x31de4e3834b0066 0x2782652cbad0f89 0x83c2ae87dd013a 0xc9406c815b038a) (w 0x12c41f3866b08a6 0x40c08f84f5095a 0xdd41bb834b138a 0x13d66528529144e)) (q (w 0x1844e2810317bd 0x4cc652852909ea 0xcc4e38c770c5a 0xf9631783e489eb) (w 0x209a27acb7f09e9 0x47c410862d197e 0x14a40c180990236 0xcc4e383e31052))))) (q (q (q (q (w 0x60e417877b0696 0x60c4f0cbad0f71 0x60e1a584f513ba 0x13d60ab8c9116a9) (w 0x2624428810300c2 0x13d25efc34b0132 0x2d4434844f58696 0x18427a811f0696)) (q (w 0x93c6558c6c8d23 0x1a4406c8b550656 0x47c3c4834b0baa 0x223227ac06109ea) (w 0x56227ac4f5177e 0xe42348cb191346 0x19ac349832515de 0x1a4408184af1606))) (q (q (w 0x1a4604c83d70bb2 0x16ec2df86311695 0xfd4216802713fa 0x14bc348804707e6) (w 0x17641eb809918be 0x1f5a1f9cb75065a 0x55c48f80fb1922 0x224248fc0610696)) (q (w 0x2ac35e49a380ae 0xfd458c86eb0722 0x291402381030196 0x4cc2ec83d70d22) (w 0x2142065c531065a 0x2f7c29880cb09ea 0x271c44183e308fa 0xd2c01985050f8e)))) (q (q (q (w 0x2f14520878910c6 0x32e339888f1056 0x17641eb8c4d0d21 0x13d44d1885089eb) (w 0x127c08d811f0756 0x3e44e2888307c6 0x223c3c4834b138e 0x220a27aca4109e2)) (q (w 0x214414583f31736 0x268a1f9c88f10c6 0x48c08d811f07c6 0x13d43e383f3123e) (w 0xd2c01980cb10f2 0x2dfc0c1882b0f12 0x14a41a580988197 0x118420088588307))) (q (q (w 0x13d609184ba87e7 0x157c1ea83e907e5 0x56c08181c5095e 0x124406c83ab02ae) (w 0x23121f9c47d13a6 0x13ec1f94691844a 0x224c4e3888b0696 0x1af21f9c0cb0066)) (q (w 0x5543758a7d0592 0x119c24880d9162e 0xfd429581030aa2 0x17641eb84ab148a) (w 0xfcc023806110b2 0x22744e3888b08fa 0x21cc019832d0266 0x13f43e7834b0f22))))))) (q (q (q (q (q (q (w 0x22045bf80cb1126 0xc5c37043f38196 0x8543704551862a 0xc8c2df86eb8046) (w 0x19ac3338485064a 0xf5c4e28103095e 0x227a48fc1330bb2 0x1845a88b8900ae)) (q (w 0x222c1f1891f10b2 0x12243c8889d138e 0x15e07c817d0696 0x15a48fc22d16e5) (w 0xcc1f9834b13ba 0x2d1c44c40578196 0x2e6c445866f067a 0x22741a588590516))) (q (q (w 0x2e44ec84069347 0xd2c0ad8b89041e 0x8944a149d980c2 0x3cc07d832b0eaa) (w 0xe5417389d901b2 0x268c03089c707c6 0x1f3c44981dd0696 0x20cc01983f300ae)) (q (w 0xce1a589dd0196 0x15e1b9836d0fd9 0x32e336868f0b79 0x66401e84eb0a31) (w 0x17320ccc0710346 0x32b21f9c62f0486 0x1d7c1ed44eb8152 0x1a3e08e896a8a33)))) (q (q (q (w 0x1d7e21c84e10b1d 0x31124a1c035079d 0x3c4347496b83a2 0x27660b7800c9347) (w 0xd8e0b583630029 0x16ba53dc0df14f5 0x327c56a4a7d878a 0x2bbe33983731482)) (q (w 0x28d619a8a35144d 0x6543b484650d91 0x304c41d44658c6a 0x2c6606c88c2962f) (w 0x2d1e42382270645 0x105e1ad84170dad 0x1eea5a5c2f1181d 0x9e25cdc2390466))) (q (q (w 0x37c2404bbf8472 0x2f7e49282c68903 0x157a622c0ed15d5 0x37c1924c4d815a) (w 0x278e2ea89e298bf 0x2f7a636c05502ad 0x1e125efc0710472 0x209a4d1c9a30e66)) (q (w 0xcc31687f915de 0x10cc153806498ef 0x58c0c2818701d2 0x1af436a86f30da6) (w 0x157c5c280ad0502 0x1b145bb828080cb 0x30437541638dae 0x30bc57488cb13ea))))) (q (q (q (q (w 0x6161b98311064a 0x13cc5698c831319 0x29042948caf09fe 0x6143fa87fb0ce6) (w 0x13140c2c4890266 0x1eec01a82c6830f 0x1f4439983011736 0x1ffc3048b911006)) (q (w 0x127c337898d0d1e 0x107c27880f90fda 0x1fd45d68a410f6a 0x31dc019818715de) (w 0x61663b8033030a 0x12c42558331158d 0x17e20c3c5d907ae 0x17842e442a78bb6))) (q (q (w 0x2424299855c8663 0x20b42ed82a708ca 0x18bc41183ab0662 0x17942e44331905e) (w 0x61c317882f1062 0xf84294895f17aa 0x131426888291042 0x20a43398b168867)) (q (w 0xd740b787f08a67 0x1f544d188fd06be 0x19bc41685db174a 0x1f52347cbad0f72) (w 0xf0c55946d391ca 0x278403089a30472 0x2084337882d0da6 0x14cc1bd88070d1e)))) (q (q (q (w 0x10cc58c83111052 0xf840c383308a67 0x306456984a11042 0x257c1c186730a52) (w 0x1ccc2ff83a6830f 0xf041e1882d0da6 0x13cc403849f030e 0x326c1bd84f109fe)) (q (w 0x14a45d687b912be 0x4cc58c84330a66 0x19cc188877b1046 0xcc0c287ef18ee) (w 0x6a40758302830b 0xe4419282cd0152 0x4cc41d8c2f071e 0x21e4415837310c6))) (q (q (w 0xcc0c287fd0622 0xcc652387c6830f 0x8c16680a91911 0xc941c7839113ea) (w 0x20ec617810f0222 0xc441b984c51106 0x14ce11289f48867 0x1a3e119825104f1)) (q (w 0x1a5a369ca990605 0xdcc3368c2f0b6e 0x90c1f245b78622 0xf961b98c2f0d2e) (w 0x289c5e284a50ead 0x19cc1b985b71076 0x28d41f245b790c6 0x223c188867306e6)))))) (q (q (q (q (q (w 0xcc3fe84330b6e 0x6160c381851056 0x24f405482cd08b9 0x105a0c3c38f0722) (w 0x313436b43e5844e 0x1ce459b836f071a 0x19dc21b8187082f 0x2bcc34580ed0cea)) (q (w 0x27c44fa8acd1492 0x13ec439831118be 0x201444988811066 0x61a219c1850066) (w 0x61e011883b0182 0x2bcc5a78c35166d 0x19dc307841688bb 0x1a1c3458ba7030e))) (q (q (w 0xc441928af313ea 0x16de05f8754882f 0x216220bc873082d 0x1541eb82790bde) (w 0x90c1258755095e 0x227c19b87330a6e 0x31c060881d09d6 0x1c44381874f017e)) (q (w 0x1b841b7836705ce 0x61c3f58b370e72 0x2e9c112822f0452 0xc9457989f511ca) (w 0x13cc18888730266 0x2262375c50109fe 0x1bac449866f082e 0x1224449866f1132)))) (q (q (q (w 0x6144198033100a 0x30b459b40338866 0x149c34c418595e6 0x1b3402744178cfa) (w 0x2d3c118443386b6 0x211c51087350df6 0x27244c680270b46 0xc5c27b85030656)) (q (w 0xc9451d866b062a 0x18b43d4886301ce 0x13dc55546eb8066 0x249a379ca39064a) (w 0x2d3c379474f91a2 0x23465ab813c8de7 0x1cfa4afcb4f1869 0xfbc234804f0da2))) (q (q (w 0x157c09f80a7154a 0xb5c2de43ef892a 0x168c21b87308da3 0x125401083ee8e7f) (w 0x183c3414021827e 0x268e305868287df 0x32724f0c61f0cbd 0xd41e6423f847e)) (q (w 0x1a341c586ea93e3 0x5ac61f80d68dd7 0x2a960ef86d6946b 0x257a555c2d11165) (w 0xe3c1c882e9039a 0xf5c34985c09567 0x2c0a2e0c0990bb2 0x2642ec83d70d26))))) (q (q (q (q (w 0x2ba623e845e958f 0x256248cc5ef1231 0x246444d4aef8c12 0x2dde02d815a962f) (w 0x26a5cdc3e31231 0x2ee62f7899f1772 0x496092816501ad 0x267c5dc825304ed)) (q (w 0x9c4234c2d8bde 0xa34458819e985f 0x86c1254c3586c2 0x6261fc3550437) (w 0x6740d1816b00e2 0x2ad60e68ab498bf 0xd8a63bc1ad0605 0x2a925eecbdd00ee))) (q (q (w 0x140c1f74aa5839a 0x317e3998c5e87df 0x2912458cb4b1161 0x2a842494c838206) (w 0xc5418b85bd0492 0x11f4192832b0cd2 0x2a864aa82c68927 0x32263ca89c70fc1)) (q (w 0x14c4168895f1169 0x289c34b838f0722 0x290427b85030ce6 0xe3c1688756916b) (w 0x1a5c375854f116a 0x271c40147578ce6 0x325c4c448b586e6 0x1702648c6930be6)))) (q (q (q (w 0x134c42b8ac70f06 0x324434a85230b0a 0x22241a589dd1136 0xdcc1bb88b51006) (w 0x21bc346838b0d66 0x13dc28184f1131a 0x1bac3d781fd1482 0x1d5c33988f90f9a)) (q (w 0x1bcc35c45c190de 0xcac4e485a3004e 0xc943358315062e 0x290428185c101ce) (w 0xcd22e0c86f131a 0x4ac04d431b8636 0xc5c19247838082 0x1eea4e4c0df116b))) (w 0x113e2ff8733089e 0x3ddc05b04e9 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(16,3579082728196762968084),(20,574464631271698234794514161798),(22,8560226109437932511365),(25,139653010686105),(36,40134322102277),(40,7969700589106730508421),(43,837769594772398143),(49,900803498022609028),(50,1081711380995159264246401440870306898413592594),(54,106115086336028),(68,1824000733125787664),(72,72845344576067833320013958),(76,6789226034488081571913),(77,95668115996806),(80,6789226074625692434568),(87,5704810516),(91,1004400035360940166),(101,314468205850267247214774861862),(103,46857112471322310882193662088403124243),(104,6494033124651220770880),(105,12550578323),(128,193137991266184148706750873616),(140,959369535638675603),(146,824246153520513171),(147,14831755328),(150,100065961246871),(151,963857191877664914),(152,963870386419851410),(161,114905475416096),(176,436900845800628241),(177,3726593608951045267472),(182,495453140528439334),(188,36225682133948456856493475803564220549),(189,460565986559529553624057397393),(193,55314001523069623900758089),(194,262472608100391528860559532077),(195,23576451838468267098488853),(199,50583239802905),(201,2498849),(202,4095654622005155168302),(203,77077913200373681049804934),(204,4543784690086724127251892030996613),(211,549474892626935839),(215,3320801272524366372887),(237,125356808290333),(243,193137990638882247014594314256),(245,237708063957665923211175624720),(269,1324114368627302439),(270,3726467505962992566307),(271,1044936280432205960),(272,128654404575399),(273,100616723792035),(283,1058471818326024355),(287,72846230019776773100716165),(294,8560081979953923776648),(300,8892402627246401446051),(301,8523265057397478129798),(302,1035927981531652258),(306,101717107941526),(309,27202085455049552476389380),(313,423386199433338905),(317,8560320675683251806344),(318,574474000815771167786938728582),(320,26642513949),(322,32038231518424479794610180),(324,737829794609565677363315097612),(325,15436677319),(329,5192928275965058066074050271355014),(333,9445818464106941358256),(338,67074169085978),(339,499958389288804420),(341,12550676639),(342,572024229395619902),(343,486445391383437348),(347,6510256153),(348,139653010940059),(354,140754603057387),(366,1076457628526428294),(377,8892375604548789969060),(378,1085464828586475654),(385,237708063293524588113074257936),(391,69822948237350),(397,1769948742108233732),(408,1008892084881104946),(416,828762947891437715),(417,828762947891486873),(429,216056316706820),(433,8043699253277296402579),(444,32439284260889),(447,69825498406943),(459,25993897523213369436422148),(467,887298196832829572),(468,109412279795844),(473,468429893161000965),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026942225304035460),(492,179226167279687),(493,179227241021511),(494,3763523139640452431888),(496,14362935495),(497,15436792007),(498,1967586869847082422320599216046084),(503,67076987985997),(505,1044962120431427623),(510,1071983719471456422),(522,1824016129241759820),(523,69825498669118),(524,923326993851793540),(527,572010484225024059),(528,262470492148165809931658051614),(529,986377388634980484),(530,1058434982672908420),(532,128657491853447),(537,2656484278898184495108),(548,51989713908682455394680964),(551,544750141283028358406811623478),(556,869295345208893593),(557,12282257561),(558,240187571330339487295050465325),(559,463922444504809545),(562,2251609940124851391568269034242078),(564,1513254010118275088),(572,1008921229187940496),(573,1080987069898653840),(576,5704810515),(579,14647120165776485146642),(582,140754603090155),(583,59379802611780),(585,272378244514514779920966991892),(595,31435871780660140518457367),(629,53332622581777),(631,122060489056413),(634,999917878961954969),(638,6510256157),(652,3763460089244863840260),(653,140750441865392),(655,5704736793),(656,1085495068914647213),(665,1351735),(666,12913288357932669026334),(667,12913288357382577635358),(677,1008928926708973726),(678,1144037465621479582),(680,3099282703358974140420),(682,53331750248481),(688,106115154444448),(689,106114751643782),(690,77077913344507563037958278),(697,77077913394053208803385520),(698,7969898764533436194964),(700,1499271),(711,30529029805962833669799940),(712,7121222423157345525824),(716,14905446649199623692322),(725,887268507200036900),(731,1144003374653358099),(736,131949918855233),(747,463926292661215268),(751,1040457422434017446),(764,499958389490360388),(765,499958389087551538),(767,12550643859),(768,50583239426073),(786,72544183212479280890355845),(787,131957302001836),(790,8523620437),(794,1648378493627318318),(795,1648386740300103726),(802,1080995317913796782),(803,1144045712696983726),(808,224852409786389),(836,7248511027),(839,8560329678483788947592),(840,1351739),(860,3689546993468761587716),(861,32039854998555396720361488),(862,1805986334616305680),(863,16107651092),(864,6510256187),(865,1806001730732277836),(866,1783468336479453200),(867,131403183644834),(868,1842015131635269648),(871,3252489),(872,4058752127208773902383),(873,2576168106050445346638701862780944),(874,1751943139087859728),(875,1765453937969971216),(876,172883715272957970601425180759861584084996),(877,126456052408487),(878,106114483200153),(879,14610226646838981910546),(880,25388696716618210033680388),(881,3219733),(882,3252501),(884,3252503),(885,123153825833025),(886,3350807),(887,3219739),(889,3136297815086020591620),(890,3350811),(891,7969885235041178214486),(894,3219749),(895,3252517),(898,3252519),(900,3350823),(901,3219755),(902,33549388792942766262992900),(903,3350827),(904,29319329110498870263422992),(906,716157013416116371),(908,3350833),(911,16175128751),(912,3350847),(913,89070240825423),(915,3252549),(916,30225949719762041823182852),(918,3252551),(920,32947139744651717431099436),(921,12550774947),(922,1783483732595425356),(923,262472305979671137239970709532),(924,1769972933713313868),(925,77380661380305079072645321),(927,32947139699609123483385893),(928,463041867043928677747883294852),(929,900808995714924616),(930,774708206148550700),(933,12349530275),(935,72846488337252447765635206),(938,1144003375592931454),(939,572003887155257406),(940,1026909785281298532),(943,269901457594041389006287159300),(946,696349),(949,729668911339962396),(950,1035916984536039526),(951,963859390498111574),(953,954852191243370580),(956,61963942288379895728021637),(958,108312365498509),(961,968374536876777616),(962,864780198695960640),(974,729666712316706840),(977,69823350923296),(989,6789194543930004414609),(992,1053962173263609884),(1003,1008895386771816544),(1006,53332622811168),(1016,65893984305373307922112576),(1019,8449599696438547783828),(1028,1044941228704391304),(1031,1053962173263855674),(1039,2211045117290069408411910976716804),(1042,8302025711408915816588),(1050,1053962173263740972),(1051,1053962173800874068),(1052,8080516166485946712196),(1053,4161200150),(1054,4320608862524291282464005604655240),(1055,217710550695965),(1056,1013430326977323167),(1057,7674638256168252833925),(1058,47832917008409),(1059,26642636804),(1061,8634089658472852021461),(1070,1013431976647418013),(1072,1841990940970098692),(1074,1044950024864448657),(1076,127008023060663),(1078,574470677118448055489593131141),(1080,2211045120615058287336146059018244),(1082,8523427187535362965650),(1104,131956832239721),(1105,436899197472735261),(1106,423386197889835030),(1107,436896996973273119),(1108,391858252256043033),(1109,8892371076209278582920),(1110,140754603090095),(1111,3579091739247999885385),(1112,557129541343800235982140309638),(1113,2877912777172151681040),(1114,163859),(1115,9445818464107210006701),(1116,884795),(1117,224852409729028),(1118,1941626),(1119,32039854985043495507607556),(1120,3691282452),(1121,450580),(1122,483364),(1123,218255339962372),(1124,8117540287063461625989),(1125,53330676531229),(1126,77380144848955213675266193),(1127,8707655931444088512657),(1128,3579091706258489786385),(1129,77380144799411771899379857),(1130,53330676531225),(1131,483348),(1132,108311895253074),(1133,8892199941072303136902),(1134,1013416030708703366),(1135,1153054008711422112),(1136,1044931881580167207),(1137,1085493416627118216),(1138,6778404909),(1139,3210102802482041643047),(1140,53332622442525),(1141,1810540),(1142,1941725),(1143,38387305910397901178519568),(1144,1153054008711307417),(1145,47834460299284),(1146,1013405584475758726),(1147,1044936280431984690),(1148,8187977757),(1149,837765198806908986),(1150,972894631258988677),(1151,35737349365785),(1152,572010485164728352),(1153,130857387729062),(1154,128106527227976),(1155,69823350890544),(1156,32039854985043496313012240),(1157,1004422574141300882),(1158,9445818464106941382849),(1159,9445818464107210014913),(1160,8412440461270913384512),(1161,837758600931737658),(1162,954858789118541908),(1163,56631627382820),(1164,8892344072204908544136),(1165,7121222426457894232200),(1166,14698373277),(1167,57181383196717),(1168,8449514106052710547592),(1169,1941563),(1170,11878793260),(1171,842268248611356806),(1172,72846488539943020782952624),(1173,106114483224729),(1174,454911396825079828),(1175,68010047216041584393093256),(1176,70126110081705203691749508),(1177,1062976521021980845),(1178,69822948237334),(1179,101167352012950),(1180,783714856385847430),(1181,101167352111254),(1182,4161200166),(1183,47833453600787),(1184,574469467638996418572978274436),(1185,1026932878649893005),(1186,8560118002701748928556),(1187,12349530247),(1188,486444290798067732),(1189,753723),(1190,118209849516179),(1191,8523653165),(1192,1040450275608436886),(1193,140754603090151),(1194,842268248611332230),(1195,8560329682331475583112),(1196,59380540940324),(1197,100615582777478),(1198,68010047053911997807755400),(1199,222852783929048794871502315550),(1200,35736275525641),(1201,58337570675921678262050950),(1202,140754602959063),(1203,828757450333233285),(1204,8117540287062857965715),(1205,15089873544343584096289),(1206,1085491218207842464),(1207,67077457846357),(1208,12550791341),(1209,1085473624947933318),(1210,753715),(1211,5192893615759615162255549444726960),(1212,981896881503576211),(1213,725165861937872960),(1214,9445881516150992011439),(1215,66497819940297229447889030),(1216,69825297104947),(1217,571991241496346666),(1218,5704810521),(1219,468414498119122961),(1220,51682885672982),(1221,7859155249146639884435),(1222,1040492),(1223,140203706245307),(1224,102816619536547),(1225,3286111874179291240596150509764612),(1226,65288156192370657375739954),(1227,1153027619291398297),(1228,869292046472691846),(1229,9445818463005819084976),(1230,1148550411701772471),(1231,132503030710406),(1232,1351730),(1233,67077390770268),(1234,69826370846771),(1235,1013430327178879174),(1236,77077913394053208400593041),(1237,311984466277949306299178270736),(1238,140750441619601),(1239,17114710111),(1240,5704548377),(1241,884835),(1242,59380608049188),(1243,8523427187535362965668),(1244,83015275585556),(1245,128655344099495),(1246,8707786537483153735837),(1247,752158319288533062),(1248,55617081703874596701413527),(1249,10805059632),(1250,12282175638),(1251,14429905049),(1252,696339),(1253,8117436673482216865932),(1254,118209849516185),(1255,454916894383218717),(1256,3579096243393221804052),(1257,50583374045252),(1258,35738288889881),(1259,50583374045204),(1260,8633995063634928296069),(1261,53330676416541),(1262,15503655095),(1263,91813382119474),(1264,77380144830940816776495277),(1265,60480052568134),(1266,6778478637),(1267,76773283538110211515326565),(1268,869290396399935622),(1269,463926292795432998),(1270,391847256133091353),(1271,7932991746891208949792),(1272,954875284611965069),(1273,77077913344507014825640081),(1274,450596),(1275,67626139820052),(1276,1071984270166909129),(1277,53332018872340),(1278,31133492715770148257153028),(1279,8523710556),(1280,46731391868936),(1281,132504104468633),(1282,35738087776288),(1283,12282151049),(1284,3355680793),(1285,3691298838),(1286,1941596),(1287,77380144853462115059105968),(1288,1837526928123871308),(1289,8188076061),(1290,6510043165),(1291,25390246441303525124358148),(1292,106115154436246),(1293,1148550411701772486),(1294,8560194574893215695001),(1295,87045795246994351309627408),(1296,213857293451268),(1297,8117346601489669456017),(1298,596756922371453720033125007494),(1299,8523595838),(1300,53332421566534),(1301,8744738593318530015318),(1302,117659959255191),(1303,127006143783075),(1304,842269898952695948),(1305,17181958239),(1306,554663635604321151516067135635),(1307,1153043563283464256),(1308,753684),(1309,6174711833),(1310,118209849516191),(1311,869295345208918169),(1312,1040476),(1313,71334482607099957166186636),(1314,47834460635158),(1315,5704663069),(1316,6174711876),(1317,14757827656764711682078),(1318,1153054008711315609),(1319,1153054008711291033),(1320,131957100593356),(1321,140750441676953),(1322,65289927187904618030112904),(1323,12349530287),(1324,8523427186984063484040),(1325,7859236301295347466380),(1326,1810559),(1327,132504104665248),(1328,8560226109437932765329),(1329,15772115117),(1330,1153061708514443439),(1331,1085496718316462281),(1332,5704704029),(1333,311984466314865314643757482000),(1334,77380661380308376802107568),(1335,7674750854956036792460),(1336,140203907358895),(1337,140750441807905),(1338,5704663065),(1339,1053967671761666148),(1340,1053962173263904832),(1341,6174711827),(1342,8707908163812029923461),(1343,102816082665626),(1344,3763460089245669244944),(1345,32040113316027771239383056),(1346,1053962173263822902),(1347,1008892082800304153),(1348,792728653180010605),(1349,14610393306415957008400),(1350,75318694191124),(1351,120960977158239),(1352,55617007876359857164566661),(1353,1148541612991053984),(1354,69825297129531),(1355,8523825231),(1356,69827175915551),(1357,427877700808679444),(1358,14462679751585358856222),(1359,35738087579673),(1360,71333523232275341860118662),(1361,6510207008),(1362,14462598670296438546457),(1363,67074370527258),(1364,283744370790965268),(1365,4095528492075443273744),(1366,53330676416537),(1367,71334740861516989100040349),(1368,35738288906265),(1369,27203708975713965090119705),(1370,14610172622886114959385),(1371,328780366661976081),(1372,425883413369146834369548369936),(1373,6510313551),(1374,1157550457016320096),(1375,35737349333009),(1376,50583642480708),(1377,127005875183766),(1378,1153061708514549982),(1379,455617247499204223765121064982),(1380,4095668132804037279793),(1381,5704736797),(1382,8188076117),(1383,8523522077),(1384,745557),(1385,572024230268117079),(1386,572024229194113079),(1387,69825297129527),(1388,140203907703009),(1389,1148541614534877382),(1390,8892402629997260832849),(1391,32039744327098153717481476),(1392,77380661308244186231382176),(1393,77380144799408472895103136),(1394,72846340934460285912645768),(1395,38387305919409498479984711),(1396,463922444504834121),(1397,55528692809733),(1398,72846488485888830138253452),(1399,130299040931876),(1400,53330676531231),(1401,53330676473887),(1402,145687572529156),(1403,436865108451442708),(1404,4058752127208774099017),(1405,3579091739247529959453),(1406,5704704025),(1407,423386197889835033),(1408,69826371108955),(1409,4058752127208035762198),(1410,828753601908244529),(1411,617050328923709510),(1412,38387933023129164310626320),(1413,1787984582302801971),(1414,51682885673030),(1415,1148550411634393254),(1416,1067461420562292834),(1417,240189082819596848264777154576),(1418,7248568412),(1419,69521536635562380563120230),(1420,1220663),(1421,53332622417945),(1422,6862981524623493144709),(1423,314468809833471633321965903888),(1424,1351829),(1425,752161617823416390),(1426,102261359853597),(1427,486445941139406916),(1428,101167351996575),(1429,23575750736078931868385284),(1430,4501460470879043747865),(1431,26642513945),(1432,59380608049220),(1433,7932928714643535429766),(1434,869297544769233053),(1435,262472608100391528860559532080),(1436,14610298741271021862988),(1437,1783492529762345038),(1438,745501),(1439,794715),(1440,47833453846550),(1441,954878033391034500),(1442,14462814860124271362078),(1443,218256078299140),(1444,1153027619828244614),(1445,842269349196890252),(1446,3355762723),(1447,876589),(1448,65288783485254154289569928),(1449,9445818464105330712752),(1450,8264871014483444801632),(1451,53332622319625),(1452,9445881501853448011910),(1453,1148550411634614487),(1454,1148550411634647238),(1455,1153027619291373721),(1456,1085494519158866093),(1457,999917329072070854),(1458,140203907727553),(1459,7121271971552024567942),(1460,1085480221749313693),(1461,1085496718383702182),(1462,1031434827935907973),(1463,11216075287318893994000),(1464,1787984579886465028),(1465,57181383196708),(1466,237587),(1467,7969822190145161560209),(1468,140203907670214),(1469,55531042054164),(1470,12282282137),(1471,15503646873),(1472,468430992672432175),(1473,1328604774115033104),(1474,14610258206123582955552),(1475,140754602909911),(1476,7969822189595405746312),(1477,7969817686545936883848),(1478,140203907670238),(1479,884787),(1480,827437),(1481,55530571989021),(1482,140203907670209),(1483,6509797401),(1484,2211045120615132128374328593260573),(1485,72846267147483991946895496),(1486,64382716314359581811826824),(1487,1148550411701772454),(1488,6778445869),(1489,8892362064610836381832),(1490,6980149293),(1491,876645),(1492,1148550409084141744),(1493,59379802611732),(1494,8523620381),(1495,116558433329173),(1496,140754602959067),(1497,8117526769666905841817),(1498,117658147291287),(1499,193137688518112311398983925764),(1500,72845197051657038970732678),(1501,8560194574893215678617),(1502,6494033126851788021869),(1503,8560081978854546145413),(1504,8560320675682781823109),(1505,1031438677367636101),(1506,572024229798092847),(1507,283744370790965256),(1508,1787953793560887300),(1509,3959660569),(1510,3837386685926659637270),(1511,8560118009301302313093),(1512,1044936280230731909),(1513,53331682918429),(1514,8523726942),(1515,262473817026211141840735059986),(1516,3837359656632179630088),(1517,1783492529426800718),(1518,66498963701488990584733843),(1519,8707642411847032242220),(1520,436899746289295377),(1521,9408924976504311513222),(1522,130857454854307),(1523,14497276039),(1524,8117540287063193190533),(1525,127008962560166),(1526,127008962560183),(1527,14698373267),(1528,1992455546986249207812),(1529,1144042962843959422),(1530,83015275585544),(1531,774704900767686677),(1532,3579060193705750372372),(1533,35738087776278),(1534,119687235161515096971542558),(1535,5152276789468475225108085965226110),(1536,72539460291987127899766800),(1537,130857454854279),(1538,1085496718316232877),(1539,8117553783565471350924),(1540,6778789965),(1541,8117436673481881297029),(1542,15906726075),(1543,6899875013320668119180),(1544,70730646931626592939688038),(1545,7969961783589587107863),(1546,121510263521344),(1547,15772115119),(1548,69827176415279),(1549,1062946280693801093),(1550,1053968771273293926),(1551,131956429455512),(1552,140753663172768),(1553,1026937273474383893),(1554,8634058123378244501636),(1555,6778363924),(1556,1053965472738410592),(1557,59380540940333),(1558,72845197051661986773057670),(1559,218257689042981),(1560,35738087776304),(1561,1941631),(1562,557139515498361420934120833158),(1563,247725469846380563),(1564,262473817026211143487854886916),(1565,64382716224268346938425477),(1566,77379554490086765215948960),(1567,727945619100716894483107921959),(1568,3837341646082565283910),(1569,55531511914569),(1570,55531041865733),(1571,70730425507637967457575008),(1572,69824223387703),(1573,131956697792617),(1574,436899744678412305),(1575,106115422937245),(1576,905319193217540233),(1577,65288783381669163501232261),(1578,140754602025055),(1579,69218235003760929485684869),(1580,101167351931024),(1581,72846303856306408943321222),(1582,201762665545732),(1583,72543666586538431497871508),(1584,1053962173263577112),(1585,1153061708313092311),(1586,869290396399902854),(1587,1148548761293217943),(1588,77380661380308376332140689),(1589,941309501624598596),(1590,7969822186296669536389),(1591,79792941346134117385961476),(1592,8486470664936548933734),(1593,1157565307403640934),(1594,6899906528621112754323),(1595,237713202408908119448901320720),(1596,7895936133009253769302),(1597,38387896255756103330775116),(1598,132506654916791),(1599,729669461565677652),(1600,64079451742694310860136532),(1601,83018967064646),(1602,572010484829167686),(1603,69825498456095),(1604,824253295580512280),(1605,14610172622886114959389),(1606,35737148063761),(1607,7379400247656378327068),(1608,1416248423590164541026362654648759520671809560),(1609,6899798442230055862412),(1610,314473646016451012196487979058),(1612,3837386676580341112870),(1616,828762947354542224),(1617,6789108968389319229585),(1619,3837386685926861209608),(1620,97318390186118),(1621,55616971023409604486824070),(1624,32946327961800136819097604),(1625,32946327961800137959948292),(1626,72846230213461798211363014),(1628,423386199232077855),(1629,101167351931027),(1630,69218973071709751813021830),(1632,7969822186296669536391),(1633,8449581680389965529224),(1634,8449581680389965529241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475420,get4 s2475420 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475420 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27324a1c4451285 0x3d463a4c978692 0x315e0298c5698eb 0x32aa64dc34b18b1) (w 0x1c5484c9d8022 0x8fe003823e9523 0x9f25ffc73317fd 0x115c232427d868e)) (q (w 0x5e6046817888cb 0xa92032c2cf00c9 0x11543af42a58cf2 0x5e620d81788ebf) (w 0xf924afc2e912bd 0x2a463b43e58456 0x1db263bc391071e 0x30fc1874c9f81ee))) (q (q (w 0x1db261fc3190cfe 0x26944f64ca58bfe 0x32ae0b5876c934b 0x1692656c2570689) (w 0x1c243b44caf8c1e 0xb642fe8c3f0c6a 0xc6418789830d2e 0x17642ea8852987f)) (q (w 0x145c2878362996f 0x1e7251aca35197f 0x3182663c0f501fa 0x314a664ca63123a) (w 0x3ec00c4c5381f6 0x333634985ba9997 0x40c3498b230675 0x2c8e1eb8a4515d2)))) (q (q (q (w 0x2e6a667c227117d 0xd2c03089c713ba 0xec1d34b9b89a6 0x2fa607d8be88077) (w 0xce2668c1f51715 0xfce08689a507e6 0x26962368621155d 0x2abe27084830955)) (q (w 0x27b2669c4830959 0x304c49a4b419682 0x3d400c4c138cfe 0x3d407e87d699ab) (w 0x2cf418b881e99af 0x3366192898d174e 0x336266dc6210cbd 0x3366114822f045a))) (q (q (w 0x2d0266ec0fd0345 0x90c19c4b41821a 0x338623b858299bf 0x338e309860d1421) (w 0x29045a784390e6d 0xec43794ce5931a 0x338a1d8c0e7130a 0x13845644ce789e6)) (q (w 0x2b264c68a410872 0x338a674c61d0b5d 0xcaa675c2271176 0xd8c3b64ced844a) (w 0x2bfa677c7e70e66 0x2dfc42a4aff8a52 0x249a5bfc5d50bb6 0x269404e83d1000e))))) (q (q (q (q (w 0x183c3058cc9163e 0x2b3c3428ad10f26 0x1e843cc87950ce6 0x33c62e0894f06da) (w 0x16342eb83b310e1 0x33cc4e3884e99e7 0x2a7463d4cf396fe 0x153c6798a970e72)) (q (w 0x124a54ec673152e 0x284464888bb01da 0x2a5c2c6866d062a 0x16a2249c47d1392) (w 0x3b42c7866d0642 0x22ee23e83af125a 0x1b9c1ed8113095d 0x124c45d87390e56))) (q (q (w 0x13dc4e48a9d08fa 0x26345208a9707de 0xddc1b98673174e 0x253c6788b7f06ea) (w 0xf5c666809887df 0x277443b887d0b1a 0x21345bf834b138e 0x113a1f7c3ef0f4a)) (q (w 0x1f4456787b503fa 0x1e5c3fc8057089f 0xfbe1b9894f07de 0x27744428ac71129) (w 0x1bb4089834b138e 0x1ffc43387ab19c6 0x272452084f7131a 0x68c07b83d08927)))) (q (q (q (w 0x247453b8077134a 0x1f921e8c1fd14c6 0x2b3c3e483d10926 0x214c43d88170b82) (w 0xdcc1b683ef0f56 0x5ac61a43d186ee 0xefc3ce800f07df 0x33243998077134a)) (q (w 0x253c3ca8acf0f26 0x1e942e0836d0f32 0x22ee5cd85c08927 0x22ec02b894f089d) (w 0x2e6c43f405786e6 0x124c1b980570ff2 0x22ec3ff405787a2 0xf4402b87ab10f6))) (q (q (w 0x1bac3d2405786e6 0xf46346838b0066 0x15e1e88a5d00ad 0x1ccc62f80f70031) (w 0x3c003879c889f 0xbb40c981e88927 0xe4416880a91532 0x253c0c9c697071e)) (q (w 0x15c1e8854f0ce6 0x219c3ab41e9959e 0x2b020f4c05703d2 0x253c43d46eb89ee) (w 0x29040c08cd89177 0x21ec42d83911726 0x22ea496c1e900ae 0xf442a7819303d2)))))) (q (q (q (q (q (w 0x15e339892d00ae 0x10620f4c3bd19d1 0x269403b83c907de 0x1dc43998cc90a2a) (w 0xfbe5a388c68793 0xfbc000822b0511 0x242439a870f013e 0x26345a7839519c6)) (q (w 0x13dc281895f1392 0x8ac195409f9482 0x1c3e1f780ed0513 0x1e641e4809f0f29) (w 0xf441b6837706ea 0x1e4c3d787a100ae 0xf263d08757159e 0xdd41bb836d013d))) (q (q (w 0x2c8a04fc673152e 0x1f643f387310bea 0x238c02d895a8eaf 0x3222496c34b128e) (w 0x140c4c6892d0eae 0x27742cd8a4109ee 0x9723abcb9b0696 0x248417185c70e66)) (q (w 0x11c403086591232 0xc0430f85eb09a6 0xb1c03883cc8b8f 0x171c56787b516d2) (w 0x187c11d830105e6 0x17ac54b87570fa2 0xdcc04f867300ae 0x171e1e883c90b82)))) (q (q (q (w 0x171c3f6892d0fa5 0xf241b68373013e 0x1b4a04fc5c100ae 0xe3c1c882eb05d2) (w 0xf442a78673159e 0x171e04f8673152e 0x153c3398acf0325 0x27e2e3809f07a2)) (q (w 0x27c20c9c7330ed9 0x32a460d43d1888a 0x22ca222c019000e 0x5d43e045c7814a) (w 0x1a6454d8aaa8da7 0x2ad464647578d2e 0xa0c4c149199516 0x163c2d44283863e))) (q (q (w 0x16a63398a96863f 0x2802496cc2f1361 0x2cac55a8395014a 0x2bc18a8027125a) (w 0x16a407389b114ea 0x251e1bb8375125b 0x39c17486730ead 0xe4405481cd125a)) (q (w 0x1d5e2d48947071e 0x8722e3c5c7027d 0x183c345421d850e 0x24b6309868a850f) (w 0x263c48549478a06 0x192435b495b8d4e 0x242e276890a8c93 0x29ba4f8c1e31545))))) (q (q (q (q (w 0x2afc4844a01933e 0x2f8a52ecb4f12be 0x1aa435186a10a86 0x114c586885e94df) (w 0x2a7642f89089537 0x2a12555c2b70ff9 0x17c435489a51762 0x1bcc45f88030fa2)) (q (w 0x26c405780270756 0x13dc28185050f6a 0x28e418a831709e2 0x2bf43fa80e7064a) (w 0x2afc57e8aaa957f 0x2afe56888be9557 0x32e2554c1ab1551 0x115454d4ac1836a))) (q (q (w 0x21c1d882309537 0x1c043928389076e 0xd6c0028a210e36 0x2bc34280270b46) (w 0xc5c28189b11552 0x28e43328313062a 0x2aac1968757064a 0x1d3c60f400581ce)) (q (w 0x9c30486f30fc6 0x26c40578685044a 0x140c28288150f8e 0xc9451c86650626) (w 0x218c07384890266 0x336a1d8c2b70f12 0x2fca183c46f060e 0x17c44d283b7923a)))) (q (q (q (w 0x1bcc45f889f0fd6 0x26c405780270756 0x141418a83170f9e 0x29d427884f70a06) (w 0x224c07388731472 0x1bce40e8757056e 0x1628f8757000a 0x191223fc47f0921)) (q (w 0x1ff228fc60505c2 0xd7a380c81506ce 0x1aa4401472589da 0xba460047898ffa) (w 0x26965688947169e 0x2592555c00511a9 0x141c84ac78d52 0x300657e87b49647))) (q (q (w 0x1f9a60fc0e716f5 0x30be40c878d124e 0x30f261ac0270d71 0x30f635484710a7e) (w 0x1a1453782251779 0x140c55987e11362 0x29d451c866509ee 0x39c42f87c50f0e)) (q (w 0x2ace002838f05ce 0x1a1401385a30e51 0xc5418b89b1015e 0x28ec2818a750cca) (w 0x1cea394c0e707ce 0x151c351473b8d52 0x2ef646188029477 0x322618883130fd9))))))) (q (q (q (q (q (q (w 0x1ff2469c20111a5 0x7545914c919186 0x266e23a899a9953 0xec2479c0e311e5) (w 0x30d40574ac7958e 0x7340ef89a51362 0xe3c5918315062e 0x166c56380e714ea)) (q (w 0x2b1e00284890ce2 0xe3a456c8ad0135 0x27cc5374c35859a 0x220c6548ab2999b) (w 0x2b1c4448aab158e 0x1e341eb877e9557 0x27cc2918a6f161a 0xf840e2858516ba))) (q (q (w 0x2c8c35484f109b2 0xec451c87290ce2 0x39c56384890266 0x2a8440d43b19556) (w 0x894304878f0f9a 0x26944d886850fd2 0xc4c17381cd03be 0x32a41c78b230cca)) (q (w 0x161d8800514ea 0x1d5c53a83130de5 0x8e401e4005800a 0x5e43a743b180a6) (w 0x8627d80208ce3 0x1bce28a850d0851 0x1ca631f85e50b95 0x24f23abc53b10b9)))) (q (q (q (w 0x7c027485d859a 0x2696112874e809f 0xa4a4d8c22f16e1 0x8ac595429392fa) (w 0x130456d49f393ea 0xc3430e89a89543 0x190c31d8915106e 0x27d411389f29557)) (q (w 0x184411682ae93e7 0x19dc27f88be855f 0xc9406d83ee9567 0x199427f8735158f) (w 0x2b6e5a786850d16 0xc9407286850cee 0x13cc3434b23971e 0xc8c59786650e6a))) (q (q (w 0x184c30682a916e3 0x2b1e4238ac6971f 0x32a639a86771675 0x336628b850f1851) (w 0x336e5ae8b5b07c1 0x2ab2674c1031075 0x9da591cb23171e 0x95c5874b8f846a)) (q (w 0x33c607088c2961f 0x23342d783cb00c5 0x8ec30f85eb11c6 0x8ec1e082f2919b) (w 0x144c14943c18bde 0xa4e2f78471099a 0x14da61dc0591875 0x157c37484e10ea2))))) (q (q (q (q (w 0x45e056811709d6 0x84404782ff1639 0x189414a82bc8423 0x30ea312c071007a) (w 0x2c7611c875180e2 0x13aa603c50f180d 0x5bc0ce4c3b8a46 0x68c155809a99e7)) (q (w 0x1c1e385170762 0x33d611c80711696 0xe54175871111a9 0xa741b24cf783c6) (w 0x2ed619f8bb515b2 0x2aaa67cc61d0cbd 0x1a8c3508bb10a86 0x184c39b4aab8bd6))) (q (q (w 0x252c5e5868509ca 0x2ec65a78679054a 0x2e4443d8aab10fd 0x21e2555c0050fbe) (w 0x1f7c42d8aab1646 0x1aa443f4aab800a 0x216c67b88791647 0x2c8a67dc0050fbe)) (q (w 0x13cc6674b23800a 0x15645b880e501b6 0x78c0da8aa90fba 0x2b1c07288d696e3) (w 0x2d3c5b886c51356 0xe5417582e911aa 0x2c8c43c8b7183c6 0x216c3ef8aab19f6)))) (q (q (q (w 0xa2a555c68d000a 0x2b14425873b16b6 0xe3a425c53f1542 0x333e1b78b2385d2) (w 0x198c33b85350959 0x120c27084ac8a6b 0x14d4343868519c6 0x14d635e86c90ea6)) (q (w 0xdc44594cfb821a 0xe541c880a506de 0x33ec4444cfd827a 0xe44175837110de) (w 0x27ca67dcccf072a 0xbac174839106e2 0x340642f8cff872a 0x14d422984550961))) (q (q (w 0xba41c883710a6b 0x3404086839505d6 0x27ca680c54f0d1a 0x14d2681c85f199e) (w 0x340c682c10d199e 0x1a3468081cd03be 0x19ac47b4d018a9e 0x6d409e84ad008e)) (q (w 0xbac17489ab0362 0x23de1ca839105ce 0x2b1e563822b165d 0xba41c782d71931) (w 0x17641eb8ac7156a 0xa4c3f98cdb1002 0x17ac47b81d50f6a 0x1fec5d88b910ffe)))))) (q (q (q (q (q (w 0x1468087770fea 0x4cc1a7854f0d1a 0x341444448f78716 0x200c67d81cd03be) (w 0x23de2a7868d11ee 0x85459581df19f9 0xcdc4fa836f06e2 0x43419280e5108a)) (q (w 0x1f6c3e887e10622 0x23de555896511ee 0x13aa4b2c0c70cd9 0x235455687111466) (w 0x218c67f4a338fb6 0x2ec455187109763 0x27ca5d8c39505d6 0x2ec40ef81e310c6))) (q (q (w 0x2ad25d8cccf06e2 0x23541c88863158e 0x1f8a5d8cbb1199e 0x28ce47b8bb11466) (w 0x14d2646c1df1919 0x33da29ac883021a 0x2ac264cc1e31546 0x326429a4ab186e2)) (q (w 0x14d65588ccf191a 0x1f8c08681e319f9 0x14d629a87db0fc2 0x1fd43e88b710ff9) (w 0x23de47b868d1466 0x333c558886f13e5 0xa2a4f9c6a9191a 0x2ec2259c4b3171a)))) (q (q (q (w 0x16924f9c8f713e6 0x1aa43f44a33886a 0x12fc26184b29563 0x40c27585230976) (w 0xe5446a8cfd0e22 0x2ac435b87e303c6 0x23dc1c589f30fb6 0x2ac429a44b39556)) (q (w 0x23dc25989f30d1a 0x1a345b887888967 0x23dc25987d10fea 0x6ae0d58bc68967) (w 0x14d61eb85d90b7d 0x1e261038c650065 0xe3c16582a31165 0x19e43428355034e))) (q (q (w 0x4be0dc812e8547 0x23de3b685d50eb1 0x27ce5d38b4f0fc9 0x1082558c0411981) (w 0x2a8c2188675036a 0x1a2c3438b1b0abe 0x140455682cf167a 0x19d4484442183c6)) (q (w 0x157c34586870862 0x78c2ac81b51546 0x26762f2899c9637 0x32724f0c5eb13c1) (w 0x3d451a4b8d849e 0x2ec65a78b3a946b 0x12b425581111501 0x12ac0878518978f))))) (q (q (q (q (w 0x18aa28cc47d1312 0x1a5a64cc41b084e 0xb561be835505aa 0x143429d88d314dd) (w 0x234e2ce896486fb 0x1a1411782290dc2 0x1b0446288d7142a 0x231a64ec3130cf2)) (q (w 0x234e5ed868511a6 0x1cd2660ca7f13d1 0x33de3458cdb89fe 0xf243d24cfb969e) (w 0x33fe2ed89b48793 0x257c63d85530729 0x13fc3398c87169e 0x19bc3d54d0189e6))) (q (q (w 0x341629484b09a07 0x289c34b8ac9071d 0x1ccc3ca4ac98ce6 0x34261b68ac89a0f) (w 0x147e1ae851f0d41 0x2f7a4d1c6751345 0x31542584bdf8542 0x251262ac10d1606)) (q (w 0x2fe24a2c225045a 0x19e43364bf981c2 0x304e1bd8c129a17 0xd82686c0231655) (w 0xeec6124d0f9216 0x32241914c258786 0x30410a870c9a23 0x24d418789830d2e)))) (q (q (q (w 0xc3e16a802306f6 0x17f410b80c30509 0x8c4c183570d2e 0x6c408a40c385aa) (w 0x32ba08ac3370666 0x12142418adf17ae 0x1c3633683b30bfb 0x29f208ec11d0979)) (q (w 0x15140194a7d8bda 0x1cd24d3c4b7134e 0x251e5a7894715a2 0x1a1c33a8b3d1731) (w 0x19b25ccc68b0c22 0x1cdc2ce8caf89c6 0x252c5d386850872 0x29d4689c6790626))) (q (q (w 0x20944934d158626 0x2c542d3482592aa 0x2afe4e48abe92ab 0x19b258ac0db1169) (w 0xf5c62a4d178bea 0x258409f4c558bb2 0x3840ea816312c3 0x2f6c4d88b2c9a33)) (q (w 0x2cba68dc673165b 0x1d3c3f34d1d9362 0x185268fc78d158e 0x14241ca84130552) (w 0x347c3a4875d156a 0x166c002886b044a 0x1d7621c860902fa 0x2741ca82eb185d)))))))) (q (q (q (q (q (q (q (w 0x21ac5978a8b156a 0x226a68fc36d06ea 0x29044c68d1f0eba 0xdb440c83750a9e) (w 0x29742e3475d9592 0x29041ca850709f2 0x7544ea837706ea 0x1d743e58a5d81c2)) (q (w 0x339c342475d90d6 0x24746084ce78d0e 0x30463998a630bfe 0x32690c6731139) (w 0x345a691c6170c3a 0x1a1c21c8abf0916 0x67a692c8d70626 0x1c466e4d279982))) (q (q (w 0x27d40c3832499bb 0x86a694c319034e 0x69c16680a91706 0x30c41c8833306aa) (w 0x86e33c83670632 0x2e6c5bf4b8390d6 0x2bcc0c34b7f912a 0x46c6518c9a9737)) (q (w 0x1eec64d4d2b8696 0x1db43ddc34b049e 0x108621088ca9a5b 0x226a697c09f10f9) (w 0x1abc44d4d318616 0x159439d4d33911e 0xdec61f4565987a 0x7140a1897c8e77)))) (q (q (q (w 0x23c44d683a50136 0x22920a1c30b0d56 0x42409c8aa9035a 0x11c42668cb48213) (w 0x194c539855c835b 0x196c352852308c2 0xe8c4f486430cae 0x19dc27986828ca7)) (q (w 0x29ce27d868a91e3 0x19d4524873f0d15 0xf9456684fb15a2 0x37c4fa818706de) (w 0x2bcc188886b064a 0x188430c8c1c8e7f 0x324c17a8c3f858e 0x32d607c878d180e))) (q (q (w 0x1c403b891d19dd 0x268465a4cef8fce 0x225269ac7e719de 0x34d469bc66f1742) (w 0x206439f887d0622 0x301c61f4d359706 0x36c1f287e719de 0xdbc173822501b2)) (q (w 0x23545568323064a 0xc444358d350f5a 0x206439f887d15e6 0x2cf403243e59706) (w 0x774465850116ea 0x2e0c1f287cb13b6 0x2eda032caf310d6 0xe540d880a5003e))))) (q (q (q (q (w 0x78c09c813f0722 0xf9619283150656 0x36407c89fb10f9 0x3ec0798d2c8e7f) (w 0x13f44ed887d05ce 0xf943d6873f0f96 0xc94195866b044a 0x194400886b01b2)) (q (w 0x221c58988e88e7f 0xd4464d8c71013a 0x21f40ee80651002 0x276c46582cf09fa) (w 0x27ec50a881893f7 0x1b9437849fb8f96 0xd64063815f01de 0x1cc42fa85f70cda))) (q (q (w 0x327427f84f30552 0x122433c86870d0a 0x27ec0be813310d6 0x235c46280230626) (w 0xaa4360887c8553 0x1bc61c8836b0553 0x206437881d10551 0x19b42fa85988553)) (q (w 0x31c33c8685193a 0x1b9436080ef0006 0x7941b48bfd0112 0xaa41ca838f03a2) (w 0xc4c46b88c50046 0x5f4099886b1032 0x33bc65a42a993f6 0x19bc44a46f18fce)))) (q (q (q (w 0x894378822d1627 0x1f9c5c88b128de3 0x1e344ba84f112fe 0x1cc2378c6f10646) (w 0x10dc2d18abf044e 0x292434583230046 0x2b44332867513ee 0x1bc443e8acd09f6)) (q (w 0x1cfc43589fb0552 0x11bc338876c8553 0x1ccc04680910c42 0x30bc6778a351822) (w 0x2dc41a8878d0fce 0x21f41c5854f10d6 0x1cc2338c7ad000a 0x129433685f50ebe))) (q (q (w 0x13ac052813d022e 0x1a1427f84f31166 0x2a7c33c8b711296 0x1f2c33888190626) (w 0xe5407080e5059e 0x78c58a83e50722 0x19443582a90f5a 0x347c4d287e680cb)) (q (w 0x29044c68d010c12 0x1f2c20f88190f1a 0x1eb446a886b14ba 0x153c1c5868d0066) (w 0x2eb444e406580ca 0x45e032882f0d56 0x22743d6834d0285 0x1e345d68501172e)))))) (q (q (q (q (q (w 0x22542f58065105e 0x1aac46d86528287 0x1a2c44e88190c12 0x20bc3c68a411296) (w 0x39414442a980ca 0x194e5638bb08513 0x2062338c31306b1 0x18b444e81970d82)) (q (w 0x194417878d03f6 0x1bc415b87ac8de3 0x50c3e58b1310fa 0xa340c582c28287) (w 0x2e3a378c9e91982 0x1545e0473f849e 0x20bc18584588ebf 0xfa42fc48db80ca))) (q (q (w 0x228c3ee8d0518f6 0x4040e581b10aba 0x5841568ad31832 0x221c50a86730a52) (w 0x21ac4e7887d18e2 0x236c3e58065065a 0x5860a188550bb6 0x72e35589ad1935)) (q (w 0x17bc4048c650739 0x20bc1a3830b00c2 0x22740b0878d00ca 0x586032882f0396) (w 0xe7a0e5c30b1751 0x20bc1a388a38616 0x2c5459648db80ca 0x1aac44e8673134b)))) (q (q (q (w 0x21ac0b087ad11b6 0x586032882f0286 0x188430c850f1839 0x67246dcbdf19ba) (w 0x5ac07a89ad997e 0x236e39988db0eda 0x188430c816f1839 0x1e3446d86f11982)) (q (w 0x45c3e5882f0616 0x21f43f3873b1032 0x2274339862d11ca 0x50c032882f0d56) (w 0x45e0b088010622 0x1eb439dc34d073d 0x194417830b172e 0x293c41748db822e))) (q (q (w 0x236c3e5811700ca 0x2e9c55982a880cb 0x8a406d88c717b6 0x1eb41918325045e) (w 0x21ac46d87cb00ca 0x58440083110286 0x67466e8caa80cb 0x3d40c941178e66)) (q (w 0x3dc0c9414381fa 0x624660416181e2 0xaa62658a548327 0x9fa46dc9b10e69) (w 0x251a4e7c061069a 0x9c19549f787de 0x3312057c0ed015e 0x51c50c49fb89a2))))) (q (q (q (q (w 0x9c1944a4f98ca 0x326a194c3b9004a 0x19444d43b980b6 0x29563998ca480cb) (w 0x2ace24b849d02b5 0x24aa061c67f0185 0x19fc1874b1398ca 0xaa450c8c64861f)) (q (w 0x3332154c0610246 0xe92596ca6f0402 0x2bf44008a5711ba 0x20bc032888f0f1a) (w 0x226c18587ad000a 0x2dc63d68005105e 0x20bc5c7c0651a65 0x21f45b887ad000a))) (q (q (w 0x23744dc8a1896e3 0x194447878d038a 0x26e618888010f5a 0x2e3c4dc8d310749) (w 0x2d243e549b9864a 0x1eb43c689b901c2 0xdb406149b9971e 0x344c4668894971f)) (q (w 0x3843e588c50526 0x21ac3c686a9064a 0x1f9c18984890f5a 0x1944478d09113a) (w 0x226c4dc882f16e2 0xc3445e89a89763 0x17ac3ae889d14de 0x1eb4032888f0f1a)))) (q (q (q (w 0x22f44728894917b 0xc4c33c8bb11136 0x32925d8c9b9105e 0x28e25dbc7331836) (w 0x8bc45f8bc189f2 0x2c54192832b062a 0x2ff6070860b0c1e 0x1f9c1808bb70f96)) (q (w 0x21ac34286090c22 0x226c5d888190f5a 0x8944588116976f 0xc8c2898cef0fce) (w 0x36407087cb11ca 0x1e345db8665064a 0x2dc4032888f0f5a 0x2ed2458cbb11032))) (q (q (w 0x23342598a570e96 0x1aa442583e3035a 0x22c444a875d113a 0x26e441787ad1136) (w 0x20645b88065111e 0xd1c40041ad9762 0x1441781ad15fa 0x1abc61048b18f5a)) (q (w 0x6b2466c065111e 0x28243d641ad868e 0x1f2c0d688010622 0x19444788cd0406) (w 0x80461741ad9136 0x223c28982a1022e 0xd44458887d00ca 0xa4c2ed8854919b))))))) (q (q (q (q (q (q (w 0x184444e89b50d52 0x223c3c6894f045a 0x226c458887d00ca 0xc4c68983228527) (w 0x22c4032886b1373 0x50c4664a0982fa 0xa4c3f38a091032 0x30720a1c8b110fa)) (q (w 0xc344d48ad90c3a 0x22743548a6f06fa 0x50c44a85eb0eba 0x1eb4032888f0f1a) (w 0x50e44d81ad105e 0x20bc45e86650649 0x1f2c070889b035a 0x3462149c7ad0286))) (q (q (w 0x2754167866b1582 0xdf607088ff064a 0x212c3aeca5d1139 0x221c032888f1136) (w 0x1f2c149889506fa 0x1eb40d6882f0286 0xa4e458887d10d6 0x1f2c14986a90eb9)) (q (w 0x223c435889b0286 0x6b441787ad00ca 0x6b63b2887c8287 0x223c3c6897111e9) (w 0x3482149c14300ca 0x142c3438c1d158a 0x226c149858509e2 0x50c032888f099e)))) (q (q (q (w 0x343a149c7cb035a 0x1d7660e8979052a 0x21042768a7f0135 0x194447878d0eba) (w 0x223c44d84770f5b 0xa4c3e581ad00ca 0x142c103858a9083 0xa4c420875d0f5a)) (q (w 0x19444781ad099e 0x1d72149c7cb0286 0x31cc44e47258e4a 0x194447887d013e) (w 0x223a3aec1430266 0x26a3d6c06518e6 0x30740ba850b19c2 0x25c4531835f11ea))) (q (q (w 0x1d7426787ad0d66 0x223c3c682930e4a 0xa4e1c5814300ca 0x54a359c0fb1191) (w 0x35447a809b00b6 0x4641ae835f051a 0x1ccc359876d01e6 0x223c3c684cf0a22)) (q (w 0xa4c0d6814300ca 0x185c32b42938f96 0x1aa4186863b0bd6 0x223c47288951136) (w 0x2282359cc1d00ca 0x8b430889b516fe 0x50c032888f112a 0x1c9614987e70cde))))) (q (q (q (q (w 0x1f9c3928d371001 0x242c1af42938526 0x1b1c1ae47258026 0x1b1e35086a30e4a) (w 0x6b63e582930359 0x2e641148507117d 0x230c4fa80e901ba 0x306a149cba7167a)) (q (w 0x68c52a84f1141a 0x1f9c67781610602 0x226c0d681fd1722 0x5860a18065111e) (w 0x267c4d48be30cad 0x1d5c60e47258d52 0x19444786170c3a 0x1c940468a6e8eaf))) (q (q (w 0x58444a85eb0eae 0x19444781ad0f1a 0x19bc69741619136 0x50c0998161113a) (w 0x1c944a788948e4b 0x144c07c81170fce 0x7f40b0889d1a5e 0x4cc032888f035a)) (q (w 0x342440c41178286 0x333444d4161822e 0x7f43c684cf0a26 0x6b6032888f0286) (w 0xc9407680df13ed 0x21ac0d6887d0e4b 0x227408b88190626 0x2b8435941ad82c2)))) (q (q (q (w 0x1aa4537820715c6 0x291c43e84cf1136 0x223c3c681ad0f96 0x2064189814300ca) (w 0x5860b0889d022e 0x3b419182291a49 0x19e41898b7b0d0a 0x56c5c68c9e835b)) (q (w 0xd2c1dc8b5119a2 0x194447814303fa 0x20040d6885509a6 0x21f452387cb1706) (w 0x50c032888f10d6 0x1f9c08b88190626 0xf8c58b46b382c2 0x1845c18801138e))) (q (q (w 0x1acc26781171032 0x1d5e0a18065111e 0x2314114859d0e19 0x1a14638860b110e) (w 0x21ac5c185db1002 0x206433c83130286 0x1d5c42a86b3022e 0x1f9c471889a8d67)) (q (w 0x2e0c400834b02c2 0x45c40c86b3112a 0x2e0c40083b90286 0x45e08b88190286) (w 0x29320b0c9c913ed 0x226c35781430412 0x1944478117105e 0x14e0298bbe80cb)))))) (q (q (q (q (q (w 0x33a08bc017053d 0x231c37780db020a 0x1ddc1c3871d0e36 0x33e0208043068a) (w 0x1dda04fc005013d 0x30425641058af2 0x8a45d386e115be 0x19bc3ee88e90f16)) (q (w 0x3640118153038a 0x10429183250646 0x3c3eb803f0f02 0x12240998011000e) (w 0x4141888be70f0e 0x1a8c32486a68287 0x1e141ca82e704f2 0x1c007804303f6))) (q (q (w 0x54c0e281430022 0x89401f804101b2 0x50e08283110646 0x22c0a1834d041d) (w 0x3640a98ab10126 0xc44192803f0082 0x7ec0a94143820a 0xcc5d6876b01f2)) (q (w 0xfc02081430f22 0x44003800f0fae 0x275c37b85588287 0x412107c0450082) (w 0x13ec3eb429f9186 0x3c00381430ee6 0x17ec0c245798022 0x1943ba89fd0b76)))) (q (q (q (w 0x1e3c2f58b5d0a42 0xebc1f683e90f16 0xeac21684010efe 0xcc23e89d30a4a) (w 0x12e40fd87870f0a 0x3ac29184610ed6 0x83c2ac855f01da 0x1040e2857914f6)) (q (w 0x1f5c022803f0f02 0x1c0a187730622 0x50e0828011001e 0x54c107c0d9053d) (w 0x50e01f80410286 0x9ce139810d13a1 0x19bc3c589b11181 0xcdc16b86c5020a))) (q (q (w 0x12b4452866b090a 0x4e448a80a30aa6 0x43408482730276 0x254049808b0f02) (w 0x8544694109820a 0xc443c088c50cf2 0x1aac3514273820a 0x854305881e87db)) (q (w 0x1dfc2ed831f0b4a 0xd7414a84290776 0x1d1413988fb123a 0x23942c783370ed6) (w 0x39406d84ff09e6 0x1e2c1d5831101c2 0x39c48a866f093e 0x1e040088007001e))))) (q (q (q (q (w 0x13c404a80930116 0x41408480d9021a 0x3c3eb8be70f0e 0x440a18493000e) (w 0x42407389d68213 0x9ce00881430926 0x1e2a18fc3d700c9 0xfa4153878f0bba)) (q (w 0x1e342328a811806 0x120c569862f0b72 0x155c25681e10cc6 0x14a468283831202) (w 0x434188833705ae 0x1742153c105108a 0x1e3a1f4c0450086 0x1d541f4842d8c7e))) (q (q (w 0x50c2498109054e 0x44003800f0fae 0x15e60728aea87d3 0x1dfc0678cc30f16) (w 0x12b41eb852b0a4a 0xb5c022803f1152 0xc4419b8245108a 0x231a067c105021a)) (q (w 0x1c7409c813d003a 0x1e04535838703c2 0x6d40e785588bf7 0x252c06784850bf6) (w 0xfa4032824517f2 0x211419b82d7054e 0x1c00787d70622 0x124c082810d0212)))) (q (q (q (w 0x9cc48a80110286 0x33e04580950126 0x9ce082836f1635 0xc6c1c982cd0dad) (w 0x149405382730672 0x4f42ac855f003a 0x33c0f188a70272 0x3c3eb8781021a)) (q (w 0x440a18493000e 0x672053c109020a 0x33e15c854d09d2 0x29e0538be70f0d) (w 0x18bc3c685e71805 0x198c19b8ad30b72 0x14a468284ad0cd6 0xff2084c105021a))) (q (q (w 0x1e340a1c42d0086 0x9c2d24273814e 0x78446842a792b2 0x6ac00e84328573) (w 0x7c460431b9552 0x4ea00ec105003a 0xc6c4c9801d01ca 0xf9c13982450572)) (q (w 0x3c3eb81090eaa 0xb5c2428011000e 0x19ac4f6810d066e 0x50c053401d820a) (w 0x2c0c31786a6803f 0x50c33788f68287 0x148c251801f00ca 0x4243aa810d003a))))))))) (q (q (q (q (q (q (q (q (w 0x44003800f0fae 0x192c353401d820a 0x11401f84030d46 0x1d543c785ef0932) (w 0x7425685230212 0x29c25084db09ae 0x1f5c0828493021a 0x760088007001e)) (q (w 0x287c09d804f1181 0x1b2c35e86f9020a 0x130c3b987810daa 0x743c380a707ce) (w 0x7840e782d703c6 0x1c00787d70926 0x1554535401f8022 0x33c2ed868d07ea))) (q (q (w 0xf745f584bf0f16 0x36c4c982450f1a 0x10409d80d901ca 0x24c02280430f02) (w 0x78c0e781e1038a 0xb5c3c381d70ed6 0xcdc00f877f003a 0x1f5c2498105066a)) (q (w 0x7e0088007001e 0x41400f81371185 0xa7a00fc0110926 0x44249801f026a) (w 0x17bc1858278803f 0x13e3c78043007e 0x26c43c583011745 0x13fc3c787450e6a)))) (q (q (q (w 0x1a143458adb0cea 0x44003800f11e2 0x2c54021803f0f02 0x426337878a819f) (w 0x50e3c08681134a 0x50c022804113dd 0x3c3eb8323019e 0x130c3bf8049000e)) (q (w 0x124c00e8787014e 0x764d0801f0022 0x143bd8225009d 0x137408280e71182) (w 0x1c007801d0ee6 0xc440088493014e 0x179418f401d820a 0x2942e9878f07ea))) (q (q (w 0xb9c388827908ce 0x414021803f0f02 0xcdc1eb824a803f 0x3bc00180c1127e) (w 0x1b5c36286e30e0a 0x7c1ca89db03ca 0x61c112802306de 0x4cc3c083250646)) (q (w 0xc44268877f0912 0x13143c38785114e 0x1f5c08280a7003a 0x7e0088007001e) (w 0x207a027c78119d5 0x13c34386750f02 0x2cf45ba85010d16 0xc4419183250046))))) (q (q (q (q (w 0x26dc3c640cf820a 0x14d43c5834d05fa 0x1d1406782150452 0x1a2c3438661009e) (w 0x10c2808b3d16ea 0x44003800f0fae 0x13143c384d10efe 0x89400f80a7003a)) (q (w 0xc4419283230046 0xd3441e404f820a 0x364027876b03f6 0xcb4049803f064a) (w 0x740088007001e 0x7e00f81050622 0x67403b816f0851 0xd340a8404f8346))) (q (q (w 0x10c01f891a814f 0xc945cd8322819f 0x1c3c287810622 0x1f5c0828011001e) (w 0x50e0088007001e 0x7c3b984fb1491 0x44003800f0fae 0x24241c68c4c839f)) (q (w 0x1a2c33a8437166e 0xdc40e78acd15a2 0x1e043c2814306de 0x7c3b984fb020a) (w 0x44003800f0fae 0x89406787448287 0x1e04057832302c2 0x740a181050622)))) (q (q (q (w 0x3c003801f0ee6 0x28143c2401d8022 0x3640a981c50412 0x2f2c3b88325099e) (w 0x440038041001e 0x414188801d007e 0xfc020895c803f 0x23146898108819f)) (q (w 0x122400e854f0f02 0x1c0078913003e 0x29c3b8401f8022 0xfc02080a795fa) (w 0x1c00f8773020a 0x741018011001e 0x6a41c84109841e 0x235c0c3883b0287))) (q (q (w 0x4143c08367118a 0x44003800f1226 0x424534876a839f 0x7c3b981cf0ef6) (w 0x4140088007001e 0x1dc4267892e803f 0x10407580e1122a 0x254049808b007e)) (q (w 0x133c067410981b2 0x80c4b6878e839f 0x3c3bd81090ed6 0x741888325000e) (w 0xd72107c1050022 0x83c03d841d053a 0x25404585130346 0x4243b5820301b2)))))) (q (q (q (q (q (w 0x740828311064a 0x1dec003800f0022 0x29c3b9407b803e 0x4243b5820300f6) (w 0x104007832501b2 0x7401f8011000e 0x1ee3bd81050622 0x33a053c4f708fd)) (q (w 0xe8a067c4cf01f2 0xa4c3c5410985fa 0x29a448a87810cde 0x41404580950126) (w 0x44003800f0ed6 0xdbc55a8cfc841f 0x43458a822d1362 0x19bc249878b108a))) (q (q (w 0x743c08011019e 0xc44191820f00f6 0x5843ba40cf820a 0x8c067877314c6) (w 0x1c00783250646 0x41418887810022 0x13243b840cf803e 0x14fc3b984b915fa)) (q (w 0x3c06787871542 0x11400880070082 0x1e42020c105003a 0x4143c080411892) (w 0xd3c582404180f6 0xfc0e281fd072a 0x8941c5832d0086 0x7410783110646)))) (q (q (q (w 0x245201fc10500f6 0x12cc0b08771039e 0x254049808b0f02 0x13c0828775065a) (w 0x3640118755007e 0x1bcc19283231892 0x7c03d820f0082 0x1c007801d0622)) (q (w 0x1e08287810022 0x192007c6170ca9 0x22ac03240118bba 0x7e2d8828a803b) (w 0xf8a01fc5b10c8d 0x18fc03240418b62 0x1162d888a08087 0x192027c5c900c9))) (q (q (w 0x172c032407b8b9e 0x24e2e680648117 0x97204ac5d100c9 0x16c432240cf8b62) (w 0x73e2d886da820b 0x192107c5e300c9 0x1784032425d8bce 0xa2e2f2806484e7)) (q (w 0x19214fc5c500c9 0x18e4032425784ae 0xc7e32080648637 0x19219cc3df00c9) (w 0x954032425184a2 0xe4e4a8806484ab 0x1921eec5df00c9 0x29b403243df9436))))) (q (q (q (q (w 0xfa6499806487c7 0x1921fec71f00c9 0x15cc032425984b2 0x96e12d80648807) (w 0x192214cb5d00c9 0x255c032442d92a6 0x119e5b580648867 0x19223fca6700c9)) (q (w 0x27e40324493944a 0x128e5b080648933 0x19225ccb9500c9 0x28bc03244d797d6) (w 0x1496602806489bb 0x1922aac87500c9 0x2b0c032457390d2 0x9f613e80648b8b))) (q (q (w 0x1922e4cb5b00c9 0x22dc03245cb98b6 0x173e63480648b9b 0x1922e8c90300c9) (w 0x31f403245dd94b2 0x178634780648bbf 0x1922f1cbed00c9 0x2f9403245e593ba)) (q (w 0x17ee65680648bcf 0x1921f9c3f300c9 0x2e7c0324639961e 0x190639480648c7f) (w 0x147a322c99d00c9 0x2de4032451f8b62 0x16c6339865280cb 0x191e2f7847514c1)))) (q (q (q (w 0x62324c5630745 0x1c289849b165a 0x3fc3ce80050ee6 0x2c8441240ff8eaa) (w 0x289c1b6880f0e9e 0x346c3eb873709c2 0x643a2876b09e2 0x183c3048a41162a)) (q (w 0x26344a78bfd174e 0x108c212866f0eb2 0x143b984190e46 0x19dc4384425800e) (w 0x1a1c34583230af2 0x2e9c58a8b9112ea 0xf9407f87d68937 0x3fe099872301b2))) (q (q (w 0x1cdc1d6860f1661 0x1dbc3a1837d0bb6 0xea43eb8aa1099a 0xe9c24f87550e46) (w 0x3fc3378759174e 0x143b984f1084a 0x2e9c3918cdb000e 0x1dcc33787591a3a)) (q (w 0x10b21becb15000a 0x1dbc3a18aaf07ae 0x6455084cd0d52 0x127c1be84f30fae) (w 0xea4212875501fe 0x13c40028773074e 0x19bc3ac40ff800e 0x143b987230936))))))) (q (q (q (q (q (q (w 0x38457b40ff81fe 0x14b454c855886fb 0x1b603687ee884b 0x26a1e3c3c71485) (w 0x1de4163828d02f2 0x1c40b3818d1332 0x5e6003843d088e 0x2a7c68683691645)) (q (w 0xc4c1918227064a 0xa942728ce2831b 0x14b633c86851296 0x2c4a0c6cc8d0319) (w 0x30341ae822105be 0x192e0038349067a 0x884347c3470679 0x21fa359c35d181a))) (q (q (w 0x64068844719ba 0x24742ff89e914a2 0x1ebc6068b970f9a 0xacc39989710c96) (w 0x1c1ae88310d66 0x1c46e8a928c97 0x1af432588908d7b 0xd7435982b312e2)) (q (w 0x1404345464b9062 0x8ac06e83ee8d67 0x1af64fa88c3107e 0x200a36dc5050d15) (w 0x158a377c64b14d2 0x10fc0cf8587037e 0xb141d186290896 0x29cc44886ad0406)))) (q (q (q (w 0x2a4a379c0070c12 0x63c3d746f78406 0x25bc068866303f6 0x266437b889109f6) (w 0x640388d2702ce 0x17fc09386f30e66 0x20c430486ef0f9a 0x1f320c7c00710fe)) (q (w 0xe8c0e289e911d2 0x189a159c0070566 0xb8415986278cde 0x63c29188910d42) (w 0x15ac32442b39062 0x20c41af81bf0566 0x62432442b3800e 0xacc4b4849f1216))) (q (q (w 0x6fc52884470886 0x63c1af82c509da 0xd7435180071062 0xace00385628313) (w 0xb163e686090d65 0x302c04d828d0c4d 0x68a2b1c00701fa 0x6414b89e91632)) (q (w 0x2944223844b0ac6 0xb142ff891d02ce 0xa5e00386031122 0x249a04dc0070135) (w 0x1c47a42c5800e 0x2de00380b68897 0x25ca014c0070051 0x1c16e4563800e))))) (q (q (q (q (w 0xbd600382f485bb 0x3420cbc007032d 0x1c20c40d1800e 0x15ae00389628833) (w 0x108a313c0071281 0x1c1d34423800e 0x19260038740874f 0x20e2377c0071331)) (q (w 0x1c4cf46f3800e 0x96e003825a8def 0x124a37cc00713d1 0x1c5994493800e) (w 0x1c7e0038b488e37 0x242394c00716cd 0x1c13e4091800e 0x172e00385ca84fb))) (q (q (w 0x25fa3a0c00718c9 0x1c65e4757800e 0x1d3e003874e8ebb 0x2ee23b6c0071859) (w 0x1c5004771800e 0x1dde00388ac8eeb 0xea2c8c0070b21 0x1c49c403b800e)) (q (w 0x1dfe0038c248ef7 0x1e223c0c0071981 0x1c6934787800e 0x159600385648f13) (w 0x2d62378c0070de1 0x1c0c9478b800e 0x1e360038a4e8327 0xd7a003c0070551)))) (q (q (q (w 0x624356835d052e 0x206c3258803031e 0x30cc44f41899062 0x7cc37741898312) (w 0x317a0c7c3a1073e 0x1ccc378801901ea 0x1204076858e852f 0x192e08689348553)) (q (w 0x5ea0a1c143030d 0x295c64d877b011a 0x26a0bdc34b1a56 0x1e3e5488187823e) (w 0xaca3c8c25716f9 0xaca3d6c35f02ce 0x1ff23e5c34d0686 0xe423f3c311138e))) (q (q (w 0x26a400c36b0392 0x27d43fe405380a6 0x20663a08158901f 0x24a412ca3b0135) (w 0x10c34f482f8516 0x47619c811c9073 0x1e2241ec1f30ac5 0x15ac37782b102ce)) (q (w 0x46008863e8563 0x287241fc8e51119 0xc4441f4841869a 0x19bc43c483f8fc6) (w 0x215611581611097 0x20fc3f1886313ea 0x110421e8408907f 0x21a616d8636887b)))))) (q (q (q (q (q (w 0x20fc3fe83470395 0x20ac3378aaa8397 0x20220e5c7a90396 0xc2c0d58729008e) (w 0x24644158385068e 0x1f1c5138c19054a 0x1cd459e84e109ca 0x29044c68b4f0c26)) (q (w 0x1c740e588930ce6 0x1f8c43185eb158e 0x72e3d4883f0ffa 0x2232394c3470bc9) (w 0x72e3f181cb1722 0x2242404c6f9032d 0x90c19e41cb8396 0x215419186690b7e))) (q (q (w 0x220c1eb82af111a 0x273442885d910c6 0x20fc3fe81cb0fc6 0x72c41f87fd0696) (w 0x21e4057816090ab 0x30aa0b0c86309a2 0x1d74446486b8c22 0x1f8c020816110d6)) (q (w 0x215441f87fd0396 0x21e45aa833082c3 0x19bc3f3893702ae 0x132c091834b00c2) (w 0xcc4435888c8663 0x1ff43f1885502c2 0x72a0b0c1cb107e 0x58441f87fd0b8a)))) (q (q (q (w 0x172c03083e08663 0x22443f3c34b0c72 0x584198811f138e 0x5860e5883f0ffa) (w 0xf844a785e31119 0x974030827c8663 0x1f5a13ec1230662 0x17b4159873f16da)) (q (w 0xca44c343318692 0x1cd447787270653 0x18cc4c6866b0c26 0x2c0c2578a450c62) (w 0x17641eb80990a5e 0x253c446833110a2 0x47c091888304fa 0xd2443181030236))) (q (q (w 0x19ac19488ee84fb 0xf5c58184af0c66 0xca45ba81128653 0x338c376853119ca) (w 0x263430987350e4e 0xca629785d9169e 0xca428284590f8d 0x1a1c04c88910ac6)) (q (w 0x19cc09988631106 0x325c42887fd0692 0xcc63fe88930066 0x17ac185875f0fad) (w 0x9f44488349126e 0x11663fe88930066 0x70c28281650f8d 0x26434385230652))))) (q (q (q (q (w 0x7cc51e825b1106 0x19cc0998863011a 0x1ff4428827d0692 0x59419885c482cb) (w 0x224c019827d08b2 0x5420b2c59b0ffa 0x21e20e1c97b16aa 0x70c4fd87c711f2)) (q (w 0x24dc03080070082 0x19cc0b2833b04ae 0xcc13e83490716 0x1ff40e581611126) (w 0x2232003c7e3107e 0x5844498007129e 0x16c13f40078fc6 0x5961028b7682c3))) (q (q (w 0x10a0e1c3191a15 0x72e25b86a5003e 0x1b1a12dc2510c81 0x9f63558a711012) (w 0x2b22198c5051755 0x2ff4342434986e6 0x116607083250cca 0xe4416781b10b8d)) (q (w 0x4e400382a1072a 0x2a1c3e380e110c6 0x1b1e002884a8b8f 0x68460381690421) (w 0x180c66c8c2919ba 0x1c407e8c1b057a 0xd3c13f4169800e 0x1ccc51a87d68423)))) (q (q (q (w 0x345446246ed800e 0x1bb637688150fc7 0x5f44318b6902d2 0x224418086c7111a) (w 0x1443c85c7000e 0x1bb20b4c38b0266 0x1b1c44681690472 0x1443c85c702fa)) (q (w 0xe2c00388630266 0x171e348881482d3 0xc9419180dd1361 0x218c5d387350f8e) (w 0x19e434386850872 0x1a4640a87c7167a 0x1a42363c9bb0581 0x21e4337888d0626))) (q (q (w 0x1a4640a87c71596 0x26e2376c5ef1775 0x1dc36341ad835a 0x19bc1e646c7883a) (w 0x15417982770d8e 0x6b444688e30bd6 0x1a440be86ed10a2 0x171c00388630602)) (q (w 0x5a43d486850c12 0x171e44888150cf2 0xd2c3fe87011a51 0x5a43d488630b8e) (w 0x203a2e3c8150cf2 0x8cc11c87d71976 0x5a43d48007044a 0x2a440388b4a8d23)))))))) (q (q (q (q (q (q (w 0x1c39985ff0fae 0x9d402a87d68d8f 0x40c19b82430bfe 0xa4c3e387330d8e) (w 0x171c00388630622 0x1b1e34881690f52 0x1e4412189eb1105 0x1b1c3fe833d139a)) (q (w 0xc0434886ed10a2 0x1a460b487a9000e 0xdbc0608c5d0c6d 0x24f419b85bd174e) (w 0x27d419280230452 0x1b1e18885d50b1a 0x12242ff81990fad 0x3043e386e10ef6))) (q (q (w 0x8a406c83370526 0x218c4fa83250046 0x66618887a9000e 0x1b843458503157d) (w 0x8a40118ba70526 0x9540cc470193ea 0x90c13486c704b6 0x171c1c580330d1a)) (q (w 0x2234348834b0ffa 0x210a0ccc1690f52 0x2d2c326809b0ef6 0x1c460d82791926) (w 0x1ccc2ff87d700aa 0xc9406c82930f8e 0xc042e388630332 0xd2c3fe8311000e)))) (q (q (q (w 0x5a43d4888d0d22 0xc940a183348333 0x6620a1c31113ea 0x1a441a587fd0a66) (w 0x6660b487a9111a 0x21442ec8ca71105 0x53c0a4801f097a 0x4413c804700c2)) (q (w 0x1ea4019830104ee 0xbcc1d5838b02d2 0x1c0cc823b0bd6 0x15439987d68023) (w 0xafc0034149800e 0x19641ea8c6a829f 0x53c0e780430852 0x171c0a488e30696))) (q (q (w 0x5a43d480330602 0xbcc1d5861f0716 0x66411d80110bd6 0x19bc5a14149800e) (w 0xbcc18080430cb2 0x53e30f85eb0476 0xafa134c34b1975 0x240a78269039e)) (q (w 0xcc18088510292 0x8ec1c581690f52 0x4400381990c3e 0x1ccc2ff87d68023) (w 0xd2c3fe8a690f8e 0xf1437688790067 0xc042e380110782 0x17ac17981690f52))))) (q (q (q (q (w 0x4600381990476 0x1c42885d90945 0xf1401986ec8293 0x4433788790292) (w 0x66411d85eb05e6 0xc042e381690f52 0x20aa008c891000e 0xce00380110dba)) (q (w 0x9dc13a85ed00c5 0x52611d82bf05be 0x1ea40be88630fc5 0x19bc446414f8066) (w 0x235c0738879029e 0x311a019c0330f52 0x1bc43c086210c32 0x3364679414f800e))) (q (q (w 0x335c31086191852 0x26b20b4c0070e66 0x5a460d87d702d6 0x53c068887919ae) (w 0x1c399882b05fa 0x4401988151122 0x53e67887a88067 0x1ea41a380e11921)) (q (w 0x1c17e892b073a 0xcc3e380111056 0xcc0a787c682d3 0x25c4003414f8ffa) (w 0x44415814f0e82 0x33b4163414f82d2 0x20ac17e898d0c12 0x256a0ccc0070022)))) (q (q (q (w 0xcfc1af810501aa 0x3840cc88930d56 0x23c10280b10f52 0x179453180330f8e) (w 0x1c1a382fd073e 0x26a003c0111056 0x832058ca570556 0xd1c0038b291936)) (q (w 0x20ac0198169029e 0x2cf461c40078022 0x182c07480dd118a 0x19e434283250c1e) (w 0xcc3e388630626 0x212a008c007102a 0x44189888d148e 0xcc3e38007102a))) (q (q (w 0x46538878a800f 0xce4cd8aef0b9d 0x1d0412989c11431 0xbfc178809a829f) (w 0x1be43778c0e82d3 0x15ac15e419983de 0x6ac1c882ee840b 0x4f41cb808300fe)) (q (w 0x6ae46d87308107 0x257a106c4a50cd9 0x290427984ff190e 0x3945a38b2a8527) (w 0xe541758aa307ca 0x321c551891903c6 0x78c1ca88d5059e 0x306c30c8bf28557)))))) (q (q (q (q (q (w 0x157a16fc30116d2 0x33da177c46309fe 0x2c5468e4335974e 0x15640568a828ad7) (w 0x21bc32945c78abe 0x23140d588b88b9f 0x15ac33788168c9b 0x17c432688111952)) (q (w 0x78c5518b15000a 0x14da2b5c4f309fe 0x13ac2e1813d0952 0xbb431b807f014a) (w 0x1d4c38b8767042a 0x22fc4fe8ac7165e 0x13cc65486c3082a 0xe5446a82cf09fe))) (q (q (w 0x2a8c1f280e5162a 0x2b1c398407f83c6 0x2e1424d86770862 0x1fc34586870abe) (w 0x78c551839511aa 0x2e1427f8b3880ff 0x115c2dd449b9546 0x19bc42d44a988a6)) (q (w 0x25f42258c3c8b87 0x216a225c4710d52 0x16b44e74653813e 0x194c411830b1252) (w 0x101c020844b10e6 0x19bc030847115ca 0x2102225c5eb09a6 0x13ec2e145ad8616)))) (q (q (q (w 0x1a4600386539576 0x1454d85651045 0x112c3d0866f10b6 0x21242d488730d22) (w 0x159643784a90bb2 0x159443385d50951 0x15943308a968acb 0xc8c01182308d23)) (q (w 0x1b3402646c79186 0x27241fa802306b6 0x216c191832514ea 0x176422f885f1542) (w 0x114c228801f1092 0x199c334808108aa 0x159434888730b2a 0x29d422587a08d23))) (q (q (w 0x219c43786910cd2 0x219c2e185650b1a 0x219a225c5650b1a 0x15962b2858d0cde) (w 0x159442d84fb0aad 0x112c003845508a2 0x6060c083248897 0x12ac2b2c6670951)) (q (w 0x127c07c87be8b87 0x13142ab84f10a02 0x2aea348c45508a2 0x248c40646cd89f6) (w 0xa2c18581970806 0xf841ef44038896 0x27c43d086910de3 0x6043df84031046))))) (q (q (q (w 0x21cc366885b07ce 0x11442ab844b0516 0x100e55181c508aa 0x18e435384b50689) (w 0x12ac3fa885f04ae 0x1154229866b0622 0x100c25ac44b0086 0xfc2201c86f10e6)) (q (w 0x100c1d5845308a2 0x176c32988668807 0x1bc2201c5a90806 0xa2c2d488730b92) (w 0x1c1f3844b10de 0xce403d44038806 0x194e586885a8b93 0x5c00a800d0e45))) (w 0xd23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,5704785945),(3,1835104),(6,128657491853445),(7,77380144857965714686648528),(8,9445881516149851037840),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,8892159406476566265958),(15,13423403111),(16,436895895246807060),(20,70125077059533475927064717),(22,8560226109437932511365),(25,633902378027351097178099327012),(29,108312969625746),(31,1144045712696524903),(32,14362927207),(33,140203907735654),(34,131956697014375),(36,40134322102277),(39,130857454583910),(40,7969700589106730508421),(41,70124191575283891954761861),(43,1026937271796375576),(49,900803498022609028),(50,140203907399782),(54,100059853537308),(61,127556637737062),(63,4649056944766667202585),(65,413797648472187309437575947209886192959492),(68,1824000733125787664),(69,130857454321766),(72,8892253976570780434572),(73,1071984267951915110),(74,130855172620390),(76,6789226034488081571913),(77,11678236816),(79,116556756066369),(80,6789226074625692434568),(83,6107602964),(87,696325),(88,842274297670279312),(91,122607426191521),(97,38385682434769485039968277),(101,314468205850267247214774861862),(103,819750800901554279),(104,792728652911124544),(105,12550578323),(127,729663412841750553),(128,193137991266184148706750873616),(130,1080995317913337959),(132,140750441783456),(138,84023517550922875531362322),(139,8634058123377506631851),(140,959369535638675603),(142,7969961824273598406758),(146,824246153520513171),(147,14831755328),(150,100065961246871),(151,963858841145106578),(152,963870386419851410),(161,42885316067383),(164,4787215698616868668629395648413828),(167,58337460022480482633785497),(176,8560118009300698472593),(177,3726593608951045267472),(178,7969862735735947427985),(180,11879686302),(182,495453140528439334),(188,547231461933678811951114969221),(189,6863013049270055149716),(192,51130646405149),(193,55314001523069623900758089),(194,262472608100391528860559532077),(195,824254399589310608),(196,131957300658234),(198,351316509022593049),(199,1153027619828375705),(201,7121285480700766822549),(202,4095654622005155168302),(203,9408924951217490362525),(204,58337570657902331346264204),(211,549474892626935839),(213,269902968419197943424187932690),(214,3726674691339409907740),(215,3320801272524366372887),(225,53881573171255),(229,77380661380303429536768200),(231,100067035111527),(237,125356808290333),(243,193137990638882247014594314256),(244,8892375604549394178212),(245,237708063957665923211175624720),(258,58337570657905630082474124),(262,4501446958981254103063),(263,132506789159014),(264,70124781907124696812552328),(269,459410047307833399),(270,49515893028487522547644576202355933219),(271,1044936280432205960),(272,128654404575399),(273,100616723792035),(283,1058471818326024355),(287,8892362062961031872645),(294,8560081979953923776648),(296,11208515686),(298,11745419366),(299,12282290278),(300,8892402610752518905958),(301,140203907113062),(302,15638012006),(306,101717107941526),(308,12282175635),(309,27202085455049552476389380),(313,15638241382),(317,8560320675683251806344),(318,1148550409084166316),(320,26642513949),(321,571991241496305699),(322,32038231518424479794610180),(323,6778749005),(324,3020103685),(325,16175145062),(329,4685909886771397009453),(331,39881627066971937688081545669721170052),(333,9445818464106941358256),(335,131407277514854),(337,2877984843563289427984),(338,3959791642),(339,3984965150914137309189),(340,250093812170479059723797168149),(341,572010483352444953),(342,572024229395619902),(343,56631627423789),(344,8117436689976502100125),(345,12953460894),(347,6510256153),(348,436900842579345425),(354,102815948316816),(362,572024226845179951),(366,131403519107230),(367,628946385781164590099921412222),(375,53331481927712),(377,8892375604548789969060),(378,132503030833310),(385,237708063293524588113074257936),(387,9445818460806594273425),(391,38385571736290644273176597),(397,132507192090726),(399,132507191599206),(404,1416237533059163290002768692512915739082334232),(408,59379332390932),(410,14610307750669568393294),(412,118210990497894),(416,828762947891437715),(417,828762947891486873),(420,69825834000439),(429,216056316706820),(433,8043699253277296402579),(444,32439284260889),(446,53328260309014),(447,69825498406943),(457,972895730502123622),(459,25993897523213369436422148),(467,108312768168068),(468,109412279795844),(472,7231902881003271716997),(473,468429893161000965),(475,9371999943919993593982),(476,12282175625),(480,1085493418573504685),(483,71334482607099954548801669),(484,954846692409614360),(486,954875284611965060),(487,1026932878649892996),(488,116561655931021),(489,1026942225304035460),(492,179226167279687),(493,179227241021511),(494,1031442525658071142),(495,1148550411701502054),(496,14362935495),(497,77380661380295731948421222),(498,436892049170702356),(500,1062975419295572070),(502,140203907596481),(503,218256078159876),(505,574464024742419781414476505113),(510,16174669926),(513,647241),(522,1824016129241759820),(523,69825498669118),(524,112710814679172),(527,572010484225024059),(528,53330676260889),(529,120407396073604),(530,572024229395660831),(532,1148550411500175462),(534,140754603090022),(537,8560113499103262998630),(542,8560284664479895593096),(546,72544256819292347972165778),(548,51989713908682455394680964),(549,843855),(551,594277716676922830830563434642),(556,55530571931673),(557,12282257561),(558,240187571330339487295050465325),(559,463922444504809545),(562,274854729019146898384798203934),(563,1085496718383169638),(564,1513254010118275088),(572,1008921229187940496),(573,1080987069898653840),(575,1085496717242605670),(576,5704810515),(579,14647120165776485146642),(582,140754603090155),(583,59379802611780),(585,72845750449464104683896934),(588,1071984269093052518),(589,14610298741269008359456),(593,1085493417700860006),(595,31435871780660140518457367),(596,57181517660239),(601,1148517972080861209),(602,140203906424883),(604,140203907358822),(619,125907370295398),(622,102815948365926),(629,53332622581777),(631,122060489056413),(634,999917878961954969),(638,6510256157),(652,252568180981094834244925276164),(653,140750441865392),(655,1153061708447047783),(656,1085495068914647213),(658,1085496715363328102),(662,224305607041069),(665,1351735),(666,463924643527991334),(667,12913288357382577635358),(677,1008928926708973726),(678,1144037465621479582),(680,3099282703358974140420),(682,8449437544858575323238),(688,106115154444448),(689,132504104607902),(690,57181517537359),(693,71031254528055179475255321),(697,118210990366822),(698,7969898764533436194964),(700,55528692850693),(711,30529029805962833669799940),(712,869289846576422976),(716,14905446649199623692322),(724,1040463),(725,887268507200036900),(726,8892375589155425796249),(728,572010484224860185),(731,1144003374653358099),(736,131949918855233),(737,3837386689776091521094),(738,100615582826598),(739,262472608174219037550970257440),(740,1044953324540182630),(741,8892159406475358306406),(742,9445818464107209531494),(743,1080930987288141849),(744,130857252995174),(747,463926292661215268),(750,8449433028613221974118),(751,132504440201318),(752,8560081978854344818790),(753,125907370434662),(754,12349530214),(755,130857454297190),(764,499958389490360388),(765,12282151014),(766,17614380564842424918034218487638147076),(767,12550643859),(768,50583239426073),(786,39881160489835827805021905232883417221),(787,70125667436400930001584260),(790,8523620437),(794,1648378493627318318),(795,1648386740300103726),(796,1148550409419677798),(799,1148550411701239910),(800,140203907137638),(802,140203907276902),(803,1085478024404041873),(804,56523665410635824920395908),(805,572004985391734809),(806,32039854985043497185542162),(808,224852409786389),(809,954814803888169030),(824,67074169061402),(836,7248511027),(839,12953510054),(840,128657491853391),(857,7248551965),(860,3689546993468761587716),(861,32039854998555396720361488),(862,486431644400853021),(863,16107651092),(864,6510256187),(865,1806001730732277836),(866,1783468336479453200),(867,10773348929249040760866),(868,1842015131635269648),(870,6510256207),(871,3252489),(872,4058752127208773902383),(873,70729687561298432180314140),(874,1751943139087859728),(875,1765453937969971216),(876,172883715272957970601425180759861584084996),(877,7248453661),(878,106114483200153),(879,14610226646838981910546),(880,25388696716618210033680388),(881,3219733),(882,3252501),(884,3252503),(885,6107603012),(886,8892235968219987607705),(887,106114751766686),(889,986391133604241540),(890,3350811),(891,16174686366),(892,106114550341789),(894,3219749),(895,3252517),(896,32644723723208886161940498),(898,3252519),(900,3350823),(901,3219755),(902,20272877128660011303106057144096931874),(903,218258762735634),(904,29319329110498870263422992),(906,716157013416116371),(908,3350833),(909,968375087236759696),(911,140750441873565),(912,3350847),(913,89070240825423),(914,46734479081517),(915,3252549),(916,12953509990),(918,3252551),(920,32947139744651717431099436),(921,12550774947),(922,1783483732595425356),(923,262472305979671137239970709532),(924,1769972933713313868),(925,140750441808025),(927,8560320675683251912867),(928,106114550341785),(929,900808995714924616),(930,774708206148550700),(933,12349530275),(935,8892393595856011690141),(936,64382716264809540818731141),(938,1144003375592931454),(939,8117409660680814141588),(940,1026909785281298532),(942,8449581673792694313113),(943,8560320675682781962373),(946,696349),(949,729668911339962396),(950,8892235968220457369758),(951,963859390498111574),(952,8892235968219853389982),(953,954852191243370580),(954,72845455382627567585599628),(955,1153061708513919120),(956,61963942288379895728021637),(957,95668317429913),(958,108312365498509),(959,1053962173867958469),(960,7121285480700766822554),(961,968374536876777616),(962,864780198695960640),(963,1144009973669503121),(964,66498041364285305107202188),(965,1153061706769219728),(966,977387234293719193),(967,55617339994316576826458245),(968,12282175590),(974,729666712316706840),(977,69823350923296),(982,106115422888093),(989,824255499839234201),(992,1053962173263609884),(997,869295345276076185),(1006,53332622811168),(1009,3726674691338470129689),(1011,77077913294947074067079270),(1016,65893984305373307922112576),(1019,8449599696438547783828),(1024,35738087579677),(1036,65289115531160426537730184),(1039,2211045117290069408411910976716804),(1042,1153061707037655184),(1047,1085498365368909926),(1050,1053962173263740972),(1051,1053962173800874068),(1052,1153061708514443366),(1053,4161200150),(1054,1085473624947957913),(1057,7674638256168252833925),(1058,47832917008409),(1059,26642636804),(1070,34088551850031),(1072,1841990940970098692),(1074,1044950024864448657),(1076,1648386740300103743),(1077,6913040429),(1078,574470677118448055489593131141),(1105,140753663172792),(1106,423386197889835030),(1111,3579091739247999885385),(1113,2877912777172151681040),(1114,163859),(1116,884795),(1117,1026937271796531245),(1119,32039854985043495507607556),(1121,450580),(1122,483364),(1123,218255339962372),(1125,53330676531229),(1127,8707655931444088512657),(1130,53330676531225),(1131,483348),(1132,108311895253074),(1135,1153054008711422112),(1136,1044931881580167207),(1137,1085493416627118216),(1138,6778404909),(1139,3210102802482041643047),(1140,53332622442525),(1141,1810540),(1142,1941725),(1143,38387305910397901178519568),(1144,7248552027),(1145,47834460299289),(1150,972894631258988677),(1154,128106527227976),(1155,69823350890544),(1156,32039854985043496313012240),(1158,9445818464106941382849),(1159,9445818464107210014913),(1160,8412440461270913384512),(1163,56631627382820),(1166,14698373277),(1167,57181383196717),(1168,8449514106052710547592),(1170,11878793260),(1174,6174646317),(1176,70126110081705203691749508),(1178,69822948237334),(1179,101167352012950),(1181,101167352111254),(1182,4161200166),(1183,47833453600787),(1185,125357748953229),(1186,8560117987306237329445),(1187,217709007192109),(1188,486444290798067732),(1189,753723),(1190,118209849516179),(1191,8523653165),(1194,486445941139406884),(1196,59380540940324),(1200,292751569643012113),(1202,549493033964576787),(1203,828757450333233285),(1205,15089873544343584096289),(1207,67077457846357),(1208,12550791341),(1210,753715),(1211,5192893615759615162255549444726960),(1212,981896881503576211),(1214,9445881516150992011439),(1216,69825297104947),(1217,571991241496346666),(1218,5704810521),(1220,51682885672982),(1221,7859155249146639884435),(1222,1040492),(1223,140203706245307),(1224,102816619536547),(1226,65288156192370657375739954),(1227,1153027619291398297),(1229,9445818463005349118097),(1233,7181475932),(1235,8080646800015084748953),(1237,311984466277949306299178270736),(1239,17114710111),(1240,218259836411922),(1241,884835),(1242,59380608049188),(1245,128655344099495),(1246,8707786537483153735837),(1247,752158319288533062),(1249,10805059632),(1250,12282175638),(1251,14429905049),(1252,696339),(1253,8117436673482216865932),(1254,118209849516185),(1255,8560194579841018003609),(1257,50583374045252),(1258,35738288889881),(1259,50583374045204),(1260,8633995063634928296069),(1261,53330676416541),(1263,91813382119474),(1264,9445818459157528182957),(1265,60480052568134),(1266,6778478637),(1267,76773283538110211515326565),(1269,463926292795432998),(1270,391847256133091353),(1272,53331616079897),(1273,15302230123),(1274,450596),(1277,1031441426146705561),(1278,31133492715770148257153028),(1279,8523710556),(1281,132504104468633),(1283,12282151049),(1285,3691298838),(1287,77380144853462115059105968),(1288,1837526928123871308),(1289,8188076061),(1290,6510043165),(1291,25390246441303525124358148),(1292,106115154436246),(1296,213857293451268),(1297,8117346601489669456017),(1299,8523595838),(1300,53332421566534),(1301,8744738593318530015318),(1302,117659959255191),(1304,842269898952695948),(1305,3984965149814424313933),(1307,1153043563283464256),(1308,753684),(1311,869295345208918169),(1312,1040476),(1314,47834460635158),(1315,5704663069),(1316,6174711876),(1317,14757827656764711682078),(1318,1153054008711315609),(1320,131957100593356),(1321,140750441676953),(1323,12349530287),(1325,7859236301295347466380),(1326,572000037991850009),(1327,132504104665248),(1329,15772115117),(1330,1153061708514443439),(1332,5704704029),(1333,311984466314865314643757482000),(1336,140203907358895),(1337,7248552021),(1338,5704663065),(1339,1053967671761666148),(1340,1053962173263904832),(1342,1062975419631042693),(1344,3763460089245669244944),(1346,1053962173263822902),(1348,792728653180010605),(1349,14610393306415957008400),(1350,75318694191124),(1351,120960977158239),(1352,6789185531782209126533),(1354,69825297129531),(1356,69827175915551),(1358,529870376669163829950157144080),(1359,35738087579673),(1361,6510207008),(1362,14462598670296438546457),(1363,67074370527258),(1364,34636696854548),(1365,1148534464755277849),(1366,53330676416537),(1367,51133398310982),(1369,66801010733993954571919496),(1370,14610172622886114959385),(1371,328780366661976081),(1372,425883413369146834369548369936),(1373,6510313551),(1374,1157550457016320096),(1375,3911092592480805470212),(1378,1153061708514549982),(1379,26642587673),(1380,69825834000446),(1383,8523522077),(1384,745557),(1385,572024230268117079),(1386,572024229194113079),(1387,69825297129527),(1390,8892402629997260832849),(1391,32039744327098153717481476),(1395,38387305919409498479984711),(1396,463922444504834121),(1398,72846488485888830138253452),(1400,53330676531231),(1401,53330676473887),(1402,145687572529156),(1404,4058752127208774099017),(1405,3579091739247529959453),(1407,4685909891718998056985),(1408,69826371108955),(1411,617050328923709510),(1412,38387933023129164310626320),(1413,1787984582302801971),(1414,51682885673030),(1416,1067461420562292834),(1418,204819),(1420,1220663),(1422,7859218294043663564933),(1423,314468809833471633321965903888),(1426,102261359853597),(1427,486445941139406916),(1429,23575750736078931868385284),(1431,26642513945),(1434,869297544769233053),(1435,262472608100391528860559532080),(1437,1783492529762345038),(1438,745501),(1439,794715),(1440,391851654649405465),(1442,14462814860124271362078),(1445,842269349196890252),(1446,3355762723),(1447,876589),(1449,9445818464105330712752),(1451,53332622319625),(1455,1153027619291373721),(1457,999917329072070854),(1458,140203907727553),(1462,1031434827935907973),(1463,11216075287318893994000),(1465,57181383196708),(1466,237587),(1470,12282282137),(1472,468430992672432175),(1475,140754602909911),(1476,7969822189595405746312),(1477,7969817686545936883848),(1478,6789226072975619637384),(1479,38385793115233927297277973),(1480,827437),(1481,55530571989021),(1483,6509797401),(1486,64382716314359581811826824),(1488,6778445869),(1490,6980149293),(1491,876645),(1492,1148550409084141744),(1493,59379802611732),(1494,8523620381),(1495,116558433329173),(1497,8117526769666905841817),(1502,16107618324),(1504,6107144212),(1505,1031438677367636101),(1506,572024229798092847),(1507,252568180981081323446043262992),(1508,1787953793560887300),(1509,3959660569),(1510,3837386685926659637270),(1511,8560118009301302313093),(1512,1044936280230731909),(1513,53331682918429),(1514,8523726942),(1515,262473817026211141840735059986),(1516,3837359656632179630088),(1517,1783492529426800718),(1518,66498963701488990584733843),(1519,1062944630352420928),(1520,436899746289295377),(1524,8117540287063193231493),(1527,14698373267),(1528,1992455546986249207812),(1529,1144042962843959422),(1530,83015275585544),(1531,774704900767686677),(1533,35738087776278),(1534,490947889955315737),(1535,628940037776913478527738871934),(1536,819740899792879641),(1539,8080633273820288024716),(1540,6778789965),(1541,8117436673481881297029),(1545,972895725535322167),(1546,121510263521344),(1547,15772115119),(1548,69827176415279),(1549,1062946280693801093),(1551,55531042054169),(1552,140753663172768),(1553,1026937273474383893),(1555,6778363924),(1557,59380540940333),(1560,35738087776304),(1561,1941631),(1562,35738289037351),(1563,247725469846380563),(1565,122602056458257),(1568,3837341646082565283910),(1569,55531511914569),(1570,55531041865733),(1573,131956697792617),(1574,436899744678412305),(1575,106115422937245),(1576,905319193217540233),(1577,65289853400915678338359429),(1578,77380660758732454326886425),(1579,8449491577607535337605),(1580,101167351931024),(1583,72543666586538431497871508),(1584,1053962173263577112),(1585,1153061708313092311),(1587,1148548761293217943),(1590,7969822186296669536389),(1591,79792941346134117385961476),(1594,7859155249146438557843),(1595,237713202408993703785947955224),(1596,7895936133009253769302),(1599,729669461565677652),(1600,64079451742694310860136532),(1601,83018967064646),(1602,572010484829167686),(1604,12483739699),(1605,14610172622886114959389),(1607,7379400247656378327068),(1609,6899798442230055862412),(1610,314473646016451012196487979058),(1612,130307430506668),(1613,12282175632),(1614,55531847245848),(1616,828762947354542224),(1617,6789108968389319229585),(1620,1783483733065187404),(1623,549493036850831410),(1624,32946327961800136819097604),(1625,32946327961800137959948292),(1627,125357748199527),(1628,423386199232077855),(1629,101167351931027),(1631,8154420250116200046739),(1635,7859042644861767557144),(1636,7527113850322108481560),(1637,8855396511171925418130),(1639,35737819275309),(1641,51683154124822),(1642,8855396511172193853572),(1646,8117526754271327133829),(1647,91813382119446),(1649,1837528577391312941),(1650,38386936952996779717402652),(1651,1837535724686655533),(1652,10133946423),(1656,3691225113),(1658,64382863901817473080656005),(1660,77380144830940816776732848),(1661,14610307748470075277357),(1663,59380406493220),(1665,117108189724696),(1666,572010484829044758),(1667,842262750716854296),(1672,12483739684),(1675,549499085104234546),(1677,4685927911616139173906),(1678,218259836313618),(1681,1085497817693896837),(1682,36876259271303111750467588),(1685,824245053740449939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475420 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65e0cb8a710df1 0x1a266c4cd000d 0x1ab400342038406 0x133e26780068d5b) (w 0x1a357c6af000d 0x80400345698ad2 0x7f60fe80068403 0x1a289c513000d)) (q (w 0x145400346a98d52 0x144628880068a2b 0x1a236c46d000d 0x14ec003453f8a7e) (w 0x14f629e80068a77 0x1a2a1c543000d 0x15c4003456d8ada 0x15062a080068ae3))) (q (q (w 0x1a238c471000d 0x15ec003447388e6 0x15be2b780068af7 0x1a23bc477000d) (w 0x15dc003457d8afa 0x159e2b380068aef 0x1a269c4d3000d 0x132400344c7898e)) (q (w 0x15fe2bf80068993 0x1a260c4c1000d 0x142c00342098412 0x143628680068a17) (w 0x1a29cc539000d 0x7d400341f783ee 0x7c60f8800683eb 0x1a105c20b000d)))) (q (q (q (w 0x162c0034207840e 0x16062c080068b17 0x1a2c2c585000d 0x160c00345878b0e) (w 0x1e2c480068b07 0x15322a5c54f0a95 0x153c23d454d8a9e 0x11e62a7847888f7)) (q (w 0x136a2c4c54f0d6d 0x153c28e44db8a9e 0x13562a784d48a3b 0x1ac235ac54f0d69) (w 0x13445f4454f8a9e 0x14862f585208d63 0x299235bc08f0f0d 0xd1c1d046f18d56))) (q (q (w 0x476265811c8e2f 0x16b20b2c34d02c9 0x2343ba45ad8bde 0x53e1a6814e8eeb) (w 0xb522c8c38b0b21 0x10ec00642d58cfe 0x1722202c407080a 0x159422f478784a2)) (q (w 0x11c432f456588aa 0x115422985c28f53 0x15962ec85648b87 0x21ca3e3c53f1589) (w 0x159421487d78b52 0x170e2ed85c28acb 0x43443986390fe9 0x219c2e184b10b52))))) (q (q (q (q (w 0x1e8442483e10aca 0x130426784cd10be 0x1596437845508a6 0x170e23685110b01) (w 0x1f5a3fec4031091 0x142c348831b0d4a 0x170c3fe84710b02 0x12a22b2c86f0aca)) (q (w 0x219c2b285d50b1a 0x8240aa44a98cde 0x11fc3bf83fe8acb 0x11c426685390672) (w 0x150c4a788728d23 0x1f6e18087db0dee 0x11c43ed83e30fad 0x100c225884910de))) (q (q (w 0x12a633788670952 0x16a443986a910dd 0x1f5e55d84a98952 0x13c42808bb30f7d) (w 0x12e441147db8952 0x16a443984a913e2 0x1f5a404c86f0896 0x1ff440487a10fb6)) (q (w 0x4344ca87a08faf 0x1fd419b885f01ea 0x12641fc82430e46 0x96c32284b50f7e) (w 0x140402183df0c7e 0x2a8c2ab8873038a 0x115422b845117aa 0x212410783c30952)))) (q (q (q (w 0x21bc3eb844b0806 0xfe4366885a87f3 0x11541fc86528807 0x14fc25b43f988a6) (w 0x131c2d4887308a3 0xfe454e83390806 0x102c04380850102 0x2063fe8411081e)) (q (w 0x12da042c0b70b01 0x82c0034087898e 0x112c04040b788e6 0xfe60fb809a8103) (w 0x100e3ca80050fa9 0x1e4a200c4730801 0x102e5d787c314ea 0x162a207c2570ba1))) (q (q (w 0x2044d5441188da 0x114e04089fc8897 0x1b1222ac081103d 0x20439a44578102) (w 0x12d604086d48953 0x1b5a044c0810111 0x20436445a98102 0x18fe0408a108ba3)) (q (w 0x1b0a329c0810e71 0x20420a46c38102 0x1b160408736882b 0x2422364c0810e61) (w 0x20454546cd8102 0x7ae04081ea8dab 0x2b7a36bc08114d5 0x20438847238102)))))) (q (q (q (q (q (w 0x1cc60408b368e23 0x2cea39ac0811655 0x2045c947378102 0x1e860408bd68e73) (w 0xc0a3dfc08117b5 0x20464543038102 0x107e040841e8faf 0x4020f3c08103cd)) (q (w 0x2044b541018102 0x163e040858e8fb7 0x11723fac0811611 0x2040c2445d8102) (w 0x1ff604088b2830b 0x31da0b1c08102c5 0x20455a48098102 0x203e0408aa4901b))) (q (q (w 0x339240ac081163d 0x20445f481f8102 0x20ae0408ce29047 0x1aea151c0810545) (w 0x20438646bb8102 0x20fe04089468e1b 0x2afa420c08119f5 0x2042fe48498102)) (q (w 0xf9604083e48bfb 0x63235ec0810d79 0x2042d8418d8102 0x212e0408d1a8b63) (w 0x3492296c0810a59 0x20410d48518102 0x21560408a5c8437 0x339a42dc08117f9)))) (q (q (q (w 0x204154485f8102 0x1c9604087248553 0x1162194c0810651 0x2043f144598102) (w 0x6b604081ac8fc7 0x50a380c0810e01 0x2040d541438102 0xa4e04082928357)) (q (w 0xcd2431c0811951 0x20432643358102 0x28e05181ea8103 0x1aa417a85430d49) (w 0xed439384a883d7 0x3e18d800e8c9b 0xce45b1820f0d21 0x14442858bf28d23))) (q (q (w 0xb4454c87fc90cf 0x19cc1c783910152 0x10e42f986c890df 0x19cc270868510e3) (w 0x21d604e82c490e7 0xdd41bb8811096a 0x1d6c3e1869906da 0x17cc438861509f2)) (q (w 0xa84439898d0872 0x21ce520859b0ce6 0x1b5243cc7630c69 0x34743e1881110ea) (w 0x21bc58a885b06da 0x21cc43d8057131a 0x5ac640486f8542 0x21ce399819d0346))))) (q (q (q (q (w 0x259243ac0b30135 0x166620a88230b32 0xc92439cc7f10e5 0x167418b866d018e) (w 0x17c13c487d9362 0x3743a787c29107 0x211c4638811064a 0x183c03f8863193a)) (q (w 0x21ec114822f0c16 0x182411285eb0516 0xd2c0b08c9a910f 0x1f0c21087a502c3) (w 0x6ba3a7c3010e9e 0x19c433681af894a 0x29409e85f70bea 0x36c3fe81ab09d6))) (q (q (w 0xda41b584f309fe 0x23543438325072a 0x5843d281e3172e 0x1d3c40883130cf2) (w 0xa843048225110e 0x12963fc868d0602 0x1ea23a7c53f0d45 0x2c1c13a47a98bde)) (q (w 0x221e1eb89eb0486 0x30c41c880a90545 0x20da151c31906ce 0x101a18cc6210c32) (w 0x17bc32b488d88e2 0x17cc16886cc911f 0xe3c05486971532 0x1a1c21c86730722)))) (q (q (q (w 0x22463398827131a 0x1292449c5390b01 0xe4446288b906ce 0x1a8a252c7df03c6) (w 0x21fc44084a50a76 0x22541b68890912b 0x26a448c4df0716 0x196a0fbc1f70416)) (q (w 0x131c2c0489585ea 0x227602185cc9137 0x2bc2450c5430d45 0xc2c4bb436b86d6) (w 0x17bc4be48a78bde 0x1bc41fc80069153 0x131c238853f016e 0xfe6100809a816f))) (q (q (w 0x5ec0608bfb0ff1 0x36440887a50dc2 0xc040b0417b8f86 0xd6c11385eb0fbe) (w 0x8940b185a910f6 0x22ae04e8c9a898f 0xd9c1b487f9098e 0x2ebc46280231002)) (q (w 0xd4a456c8d701ba 0x50c3fc84c70596 0x2ebc46280230626 0x2a40bf88d701ba) (w 0x235c456838f0722 0xd4e43f88111002 0x1fe464d818d0f49 0xc0418687df1862))))))) (q (q (q (q (q (q (w 0x1e8c44044c785ce 0xfdc41b81370c76 0x195c1d584610876 0x224430f852113c2) (w 0x21342f5818d0fbe 0x1fe209bc313064a 0x1e94400c1610546 0x17644628225026e)) (q (w 0x4de26385eb109a 0x200646282251001 0x584121893d0ff1 0x1842f5822504f2) (w 0x34aa456c8c50f4a 0x9ec11e877318fe 0xd9c3fc81610696 0x1842f587c3115a))) (q (q (w 0x58609b84c70f4a 0x1ea4252841f1101 0x5840c687df0c3e 0x20da09bc4c7026e) (w 0x11ac0f1855f0ad6 0xc6432f87a908c2 0x27943ef83011122 0x1e920b0c5ef1022)) (q (w 0xc042f781611002 0x204443d89e50fbe 0x6b45d3807e82c3 0xc6609b887b0d1a) (w 0x5ec18c8b8f1101 0x8a43ef8161109a 0xc9446289e50046 0x2044189813710f6)))) (q (q (q (w 0x2be209bc35310fe 0x22ec3ef41618bb2 0x1a5c317886f081e 0x19e41b6821b0ff2) (w 0x86c32287f882f7 0x17720bdc17b1102 0x231a10dc5c50236 0xb2c10b880d0046)) (q (w 0xe4446288d7162a 0xc661898355071e 0x4dc0bdc17b10fd 0x1c940d541379022) (w 0x25d433a84370646 0x2b443438a490d16 0x3c43aa43539392 0x1ccc5ff835581ee))) (q (q (w 0x211c40e883f0fd6 0x143d8832511ae 0x345c0404437815e 0x207418986791172) (w 0x20fa252c7eb17fe 0x36424584a507de 0x140c3e781fd086e 0x2bc1a984f10a0a)) (q (w 0x143d88ad11392 0x129611583ee886f 0x131e41f89c90e1d 0x15ae1a984fb086d) (w 0x9601380250655 0x3c465181250135 0x89437641258236 0x177627d83528b8b))))) (q (q (q (q (w 0x1c3e145825708cd 0x20062f784710811 0x1c6a41fc5130f9d 0x24fc370471b94ae) (w 0x19d42e3486f87ae 0x17cc0b048918d0e 0x19d434288ad8bea 0x22ce09388809163)) (q (w 0x145c45948b78a1e 0x20cc3c488b717e6 0x22ce03084928f13 0x201444087b109a2) (w 0xc4406c80eb01c2 0x176c42c83230656 0x22de44f89b512b2 0x2e9c380c4550e01))) (q (q (w 0x3741e088990452 0x230c4fa888101d2 0x22ee59e87eb14d2 0x238c11287391131) (w 0x22ec402834b04fe 0xc042f7813300c2 0x216c34248bb8fd6 0xc941e086651132)) (q (w 0x1ec400280e11102 0x22da1e0c7eb1176 0xf0242dc22d0c22 0x3743d043c18542) (w 0x19d433b83250b4a 0x176c34286650cc2 0x21641e0889e9177 0xf0645b82291176)))) (q (q (q (w 0x182c59e8b750355 0x22f639c88bb8c1e 0xf0642d87eb0782 0x285a45fc85b1179) (w 0x1b6c06e84350f42 0x19dc19285a50d16 0x1a1433286610cea 0x201467887b08db7)) (q (w 0x175442c8729139e 0xbf436d85d30bb6 0x22dc1128229045e 0x1e8642d87eb117e) (w 0xf063d083c11065 0x162a3d0ca570135 0x216e23881fd09a6 0xb1c03885ff0ea9))) (q (q (w 0x5e43aa48b78e66 0x1e220bcc73302d6 0x5e45f947898716 0xad43c4417982de) (w 0x22da0bcc17906c2 0x13ba0bcc17905fa 0x5e42238bf309d2 0x66411c875482f3)) (q (w 0x2ffc3c0818b02d6 0x26a0ccc1790e66 0xb1c146843f017a 0x1d5401b87790056) (w 0x1dc0cf816b02ce 0x6640c983b70e66 0x812015c1790562 0xd8c3aa80710472)))))) (q (q (q (q (q (w 0xac20e8427052a 0x11b41e6402b8e66 0x5e6357890e806f 0x64e116861119fd) (w 0xc8c5b98b0b10c5 0x292a0ccc9b50c16 0x28c09d42058d86 0x1abc1cf40a38272)) (q (w 0xd1c15ac30b0563 0xede1b9814286c7 0x12ac1ed872d10f1 0xab434d86630cf6) (w 0x2ac2ab443f8a52 0xfdc21a819489df 0x24c2e9843f16ae 0x155c121862f07aa))) (q (q (w 0x198c25585b908ca 0x4444c0833305b2 0x19f434d867b114a 0x92a0cac529055a) (w 0x10d41fb804d0002 0x2f1c3fa86cb0e0e 0x155c0ca84b50112 0x16e404984650ba6)) (q (w 0x12ac12182d907aa 0x19f433d862f0666 0x1a6c4c081110cc6 0x2bfc29488a5055a) (w 0x184268815a8003 0x19842da8ad2809b 0x32e25380ca832b 0x14a433381950955)))) (q (q (q (w 0x32e0658336832b 0xab6335832f0959 0x169c139828b112d 0x8542e986350be6) (w 0x17cc31a42738496 0x10fe2778558865f 0x67a128c2510845 0x2a02211c19d0062)) (q (w 0x321464a8b0d087e 0x14a423e84fb055a 0x19cc00083810706 0x341408681e688cb) (w 0x18c423483db0aba 0x1744366873d0e5e 0x1d021edc529096a 0x334c366446985ee))) (q (q (w 0x17cc0f38463021a 0x27fc2ac843f0aae 0xe041c183730a52 0x16e406544a78002) (w 0xe0c54081950b66 0x32e29482ad0702 0x14a408682b90962 0x1e4c6838cc6832b)) (q (w 0xf5404a42ad8f32 0x282c25883d70486 0x18bc000810d032a 0xf6a04ac52917aa) (w 0x32c0f38a290fba 0xe041c183730a52 0x1eac47287948197 0x2740cac66f058a))))) (q (q (q (q (w 0x14a45ea83110196 0x1e4c000837b0f32 0x68a065cbad012a 0x19bc0ca894303fe) (w 0x129c26d84f1093e 0x1e643c980cb07ce 0x128458c80950f36 0xc44000837b06e6)) (q (w 0x2565d6852917aa 0x14a427d88af08c9 0x1d9c13980928197 0x199c1ea85b90e0e) (w 0x12b425880890486 0x1e9408682b91416 0x2f5431780950196 0x41c083830a52))) (q (q (w 0x25639988728127 0x2d3c2cc872308bd 0x27d41158227064a 0x7ec04a87df1742) (w 0x13ec41387c31022 0x129c27884ff09e6 0xc44000837b06e6 0x14a45ea86730126)) (q (w 0x297c43f40cb975a 0x209c3e181fb069a 0xdcc5d680cb08ca 0x12b2000c0930002) (w 0x1f0a049c485021e 0x134c2ba40cb8cde 0x6563578c20821f 0x79e26684710b15)))) (q (q (q (w 0x161c2c2847109b1 0xae646387d684e7 0x332a1c0c66f0089 0xe0426e438381e6) (w 0x9e21c1c1530706 0x6a43fe43db932a 0x11961218a0a8353 0x312c1c981030b92)) (q (w 0x21fa1c9c5d3008a 0x132c26187af000a 0xf21c9cc4b0726 0xefc03a823901ee) (w 0x5a402943bf8032 0xd740b38019051a 0x1ff2029c35f0bfe 0x154c4e944a7859a))) (q (q (w 0x8a42d083910a32 0x12ae2ed88c506ce 0x17fc53183bf14a1 0x206c26e8061123a) (w 0x1ebc3e684d30956 0x21fc0028a69188a 0x11444b87e90622 0xefe1c988891896)) (q (w 0x137412180530f99 0xd9c40d8a0b06fa 0x13343d7810d108a 0x174c3f483bf09a2) (w 0xe4c4448c4b008a 0x32fc48e8bdc80a7 0x36411287510032 0x1f3418888c30646)))))))) (q (q (q (q (q (q (q (w 0x1fa4002887f19e2 0x4c43bd815286fb 0x3dc0388c931696 0xcb42ff86270472) (w 0xd92098c7af00c2 0x29441c18295145a 0x1a423d850b0aee 0xf0c21e803d0812)) (q (w 0x115a1c1c5d30d62 0x282c49e811106de 0x90c12a809b013a 0x6408c816904f2) (w 0x37411289b10706 0x230c191887f01b2 0x18409887cd14d2 0xcb426e837d0f5e))) (q (q (w 0x174c44b87e90622 0xe4c4448c4b008a 0x33a40a9404580a6 0x9e2088c2e71386) (w 0xc44030811113be 0x235c06c83670ba6 0x1eba088c8c5044a 0x206c1b38111108a)) (q (w 0xe4c4448053008a 0x272438040459896 0x230c5d3800515a2 0xc44191822f0452) (w 0xd840b3816880a7 0x301c5288295057a 0x17fc00c807119ea 0x22ec36d41118e66)))) (q (q (q (w 0x21fc08887cd0233 0x894114822f00a6 0x206c461832301b2 0xc4444b80450546) (w 0x206a022c66f0fd2 0x7f462f40538546 0x3641a984f109f6 0x143d787e91186)) (q (w 0x11443f8a690f9a 0xba422b404580a6 0x11cc04d405385d6 0x956103809a8263) (w 0xc9407688511171 0x2021bec6790626 0x140c27b866d0b2e 0xc941a9837d01be))) (q (q (w 0x20633c831308fa 0x2224264853f09e9 0x143d786c10102 0x170444f80451006) (w 0xb1402880188103 0x1eba028c5ff0e66 0x1144018005138a 0x13c40fe844e86fb)) (q (w 0x46c3b283530f9a 0x200c3f480050f5e 0xe0e040881b008a 0xe2c351858906fa) (w 0xcfa1bec5c1113e 0x1f341c18757029a 0xd4c278850509f6 0x200c3f480050f5e))))) (q (q (q (q (w 0x536040881b008a 0x234091854b0705 0x1f34162891d00a2 0x206c1be814d0eca) (w 0x1fa402288030102 0x14626380050f5e 0x225a040c66f112d 0x536337812391ca)) (q (w 0x114188805110fe 0x19bc188812286fb 0x8e411980188247 0x1841a58433173a) (w 0x4621c0c5d30702 0x46639c822f0452 0x21fc3f483810102 0xdf440187cd00a2))) (q (q (w 0xe4e020821a8707 0xefe03089c713f6 0xefc44b886b0bc9 0xe0c028887f0696) (w 0x1121bec37d1006 0x43c1a588031742 0x7f407c87f7112e 0x21fc267837d0a26)) (q (w 0x317c40d437d80a2 0x6b428981fd01f2 0x2e943f481190f9a 0x14443f88971896) (w 0x26a1bec37d10ae 0x208a0fac20703ea 0x10f65a783838456 0x14443f866f06f9)))) (q (q (q (w 0x113e337887e86fb 0x116444b847b80a2 0x317a22cc37d0f5e 0xb14192820101b2) (w 0x1112255c6850cca 0x111662f8bdd03e2 0x137c22280fd19a9 0x12ac304860f0952)) (q (w 0x206c3f484dd088b 0x1f8c68e8ba71722 0x1ebc58a844f112e 0x11643e6851306fa) (w 0x1112255c05110fe 0x2c5468e8ba70e66 0x21ac3f487e31036 0x144c1be87af112e))) (q (q (w 0x14443f84590f9a 0x14443f866f0956 0x1116260845086fb 0x182c0cc887d0e6d) (w 0x1a1c2ed84ff0d0a 0xed601283b488a3 0x1eba22cc87d16e5 0x11642cf8381165e)) (q (w 0x1c9c27f8803076a 0x1a1c34287e9008a 0x14443f8b910f7e 0x11ec44b845110ae) (w 0x22ec345404586fa 0x4443e685010703 0xc9440d822501b2 0x199433c87e90646)))))) (q (q (q (q (q (w 0x11ec44b80451722 0x116028887f06fa 0xc62028c6b91189 0x112a088c67f06da) (w 0x199c25743199552 0x28fa1bec3d70a6a 0xc2464d43b58f1a 0x53c1ce43b5876a)) (q (w 0x5520a7c34b0f96 0x1d041a58165030e 0x564133839c830f 0x94c3a0834b076a) (w 0x1d041ce4267829e 0x99c1a5811f0566 0x2f320a7c14f04a6 0x3ec3b7426787ae))) (q (q (w 0x98419d444b81e6 0x2062130c14f0696 0x2df222cc34b1432 0xacc1ce447b84c6) (w 0x1d0412f8a3e8957 0xe7212fc14f04a6 0xacc1da84590282 0x50612f834b0686)) (q (w 0xd2c0a08a57030d 0x5141ce4141876a 0x504137834b04c2 0x27c4264141829e) (w 0x1d0c08d8a06829f 0x1a8a0c3c05508b6 0x2164691864f0a7a 0x21340a785af09fa)))) (q (q (q (w 0x5420a7c0fb0072 0x2a443de814f1386 0xb9c37b82f9023e 0x9a43a1823d0ebe) (w 0x2084429845b030e 0x174c2ec85d510ae 0x2f3a0a7c1410696 0x21ac3ec415180aa)) (q (w 0x1d0c11e823910a6 0x16c186827f043e 0x11ec0c3c34b18b2 0x9860a78ba484bf) (w 0x271408189af1311 0x1214241845484df 0x8a43538523095a 0xeac5b985a50bf2))) (q (q (w 0x47c04d8069007a 0x1f6400d858d0206 0xcfc07d884f0c5e 0x16f4317826f109a) (w 0x271c42782430b1a 0xc0413a8253029e 0xd2c02a82610fb2 0x30e06188d681f7)) (q (w 0x247c4ac80c51965 0x9861168c2711ca 0x4643048c1b0f79 0x9843ec8301131a) (w 0x3ec42c80570912 0x17ac0a781330036 0x5044108187120a 0x30c46240fb84be))))) (q (q (q (q (w 0x1eec1868c9a8187 0x97c07d8743030f 0xbc405040fb90ae 0x3ee13480fa8143) (w 0x2a9a12fc1711941 0x35a130c67f06da 0x165435c40d784be 0x2fc212fc53513d6)) (q (w 0x94c12a426f85b2 0x1dbc02a827502b6 0x1141a586f7030e 0xc44214255899e) (w 0x81c2b4856d02b6 0xc61ca82e71426 0xc40ee86a90089 0xd2c31786a70d42))) (q (q (w 0x1d2c121876f0b7a 0x19943348c9b067a 0x952018c3b90696 0xd2c19f811f1426) (w 0x3ac43b8323044a 0xbc6134832501b2 0xd2c2678b8904a9 0x148c47442558772)) (q (w 0x16f431783b58d4e 0xb9c33082750486 0x9544ed81dd05e2 0x3ac43b8323044a) (w 0x53c1a5832501b2 0x53c01882690772 0xc61a589cd04d2 0x31b212ac09f10ed)))) (q (q (q (w 0xd2c49b876f0896 0x11661a58a5685e3 0x1e8c130817f11ad 0x116402d809a82ff) (w 0xae2130c34b02b6 0x199418b822b178a 0x98406c83250656 0x1cfa130c213038a)) (q (w 0x1140b188850bd6 0xb9c17582e906ee 0x1f8413083950722 0x5fc409834b1322) (w 0x56c35b87a082c7 0x58c3b7844b00aa 0x9541a582f1023e 0x2cc06b41639116))) (q (q (w 0x46c079898b02ae 0x204c12a834b02c6 0x112a06bc88b02fe 0x177a0abc34b0e96) (w 0x20a403083e101ae 0x35c24941638282 0x55c0a0882902c6 0x504414888b04aa)) (q (w 0x35e0a08829008a 0x95406b8bad099d 0x35e0a088291116 0x8e466e8ab30079) (w 0x1f84399876f00e2 0x31d40a3814b174a 0x107c2ed8813138a 0xd2c26884cf109e))))))) (q (q (q (q (q (q (w 0x4cc2cd805701f2 0x1f140a088291116 0x301c515414781ae 0x23f411c8c1b057a) (w 0x47c3b7816900e2 0x3e44e28c750e66 0x1a6416a8808823f 0xc4c1b6867f083e)) (q (w 0x47c5d287e08297 0x166c02b814b1026 0x504414888b0266 0x47e0a380d70f8a) (w 0x175442788b30089 0x3e40a3811f0bb6 0x222c099859b00ae 0x35c3e281411052))) (q (q (w 0x47e2f5804481af 0x35c442866f04a9 0x35e0a088291116 0x35c0a080311051) (w 0x2db405d8bc2828f 0x315c01887c48177 0x504414844b0796 0x55e1f085e301ae)) (q (w 0x1a8a0b1c30d0089 0x58c421857b0ace 0x35c0a0882909aa 0x1f14033808f0ef6) (w 0x56c1f085e3028e 0x51c3e2877b18f2 0x178c1a5808f02ae 0x1e3a0a3c05507c2)))) (q (q (q (w 0x51c64d41578696 0x58e134876e828f 0x51e1a5874b028e 0x9ec1e28cbb0edd) (w 0x956030834b0bda 0x222412a86471935 0x51c030821b0082 0x86e0208256828f)) (q (w 0xd2c64d833d0c8e 0x1f9c44442559112 0x98606b8c9b011a 0x309c19185d70aa1) (w 0x50441481330062 0x51c442884f01ae 0x1bdc13f822504f7 0x2341a5801b1112))) (q (q (w 0xd2c498427f80b6 0x23444486f700b6 0x51c3f0827f1936 0x58a130c2611936) (w 0x16c1308b8d17a2 0xd2c12a8c9b011a 0x95611685d682c7 0x1f1401e806702ad)) (q (w 0x112c13480310ede 0x9b4131825510ee 0x5044148253049e 0x9ea033c84f01ae) (w 0x19c5be4253845a 0x58c444828b0bde 0x61a033c147110a 0xec40ab41878466))))) (q (q (q (q (w 0x1f140508c7900e2 0x9a401883b90ede 0x35c0a088290696 0xd043b74031830e) (w 0x61c01882630472 0xa2c2f780670fc2 0xc61a581631112 0x53c2c68a890b49)) (q (w 0xd2c180801d0dda 0xd41d58147110a 0x1f841dc88890062 0x32ec018803b074e) (w 0x1db4444401d8696 0xc4134803b0696 0x2212033cc9b011a 0x74033814704a6))) (q (q (w 0x9a41d3801b04ae 0x1d2c1a5833d0062 0x223200dc9c70696 0x2d1200ec06109a6) (w 0x1c2431f40318ca6 0x35e11285aa80cf 0x10040ac83d51905 0x51e04d8c51040e)) (q (w 0xb20abc3010dd9 0x17bc00e402d88ea 0x26c016893082b3 0xb62f786f70ee2) (w 0x90413a876d00c5 0x82c0dc80090026 0xd1c19d83a5025e 0x182c30781aa8027)))) (q (q (q (w 0x58e26084bc825f 0xe741cf854f03ed 0x81e23a8774830f 0x1abc105c1f70749) (w 0x82e356820a8467 0x336066810d090d 0x1e52120c4cf0ac9 0x1aa421642538282)) (q (w 0x986354874e84ab 0x1b12131c25d0f0d 0x24fc137426d8a5e 0x16344f583d702c2) (w 0xc8c01182290f22 0x9ee00d832d064a 0x9be4f5826f02c1 0xc5418b83b30bca))) (q (q (w 0xd2c196827b0cd2 0x1fa213dc01b0bb6 0x326c52b808d005a 0x1f64030859b0696) (w 0x6c250804104f6 0xc5c0128cb0805b 0xc8c5b989b5062a 0xd2c01685e484f7)) (q (w 0x1f9408f87d4805b 0xc343af411f805a 0x1fa465d8c9b0e8a 0x1f945be824f023e) (w 0x1f7a016c34b005a 0xb4201811f8cde 0x2fc418a8b4c849f 0xb64124427f962a)))))) (q (q (q (q (q (w 0x16ec2df870305ab 0xb542df42f186b6 0xb5c61a42d58b76 0xb441c7433b8492) (w 0x11c432c42d185b6 0x263442582e70c12 0xb444068637072a 0x1c0c19d85bd0c5e)) (q (w 0x9ec117822906b6 0x2e9c1f385d50b1a 0xcee58a8d1d0ec6 0xbb40528bf50689) (w 0x1e543ea880d072a 0xf8a1dcc713005a 0x11c43f583c58d52 0xb9c16788d51592))) (q (q (w 0x100612a87ea87c7 0xf8c1c78aad06ea 0x347419d82570772 0xcb43f485ef162a) (w 0xb420187950faa 0x20a19dc24f0fca 0x124052866d062a 0x1b542c6845f072a)) (q (w 0x30645138635101a 0x142427084e30d2a 0x2634520884b0c1e 0x2e9c2ed81190ce6) (w 0x34743b187490e26 0xb4431b4083962a 0x90c0b6825685a3 0x2e0416b838e82db)))) (q (q (q (w 0xf821f1c58d0b7a 0xf8c31c804318ce 0xb440b683450772 0x1d8c5d385db0fd2) (w 0x20c3f58b151a3a 0x93c3f2833b0fb2 0x1f5401687950806 0x19bc64c402d865a)) (q (w 0x5844cd87d88107 0x20c33787e50b1a 0x209431787e10ac6 0x29c435085450a8e) (w 0xb435586a3085a 0x138c0d540838fbe 0x19b406388c51296 0xc4c19286850c16))) (q (q (w 0x5843ec416d8cf2 0x1f4a127c1e70fc2 0x10b42c6819702da 0x93a0b6c42b0d56) (w 0x10b43a781f70a22 0x2e5c129424f8d56 0x20d40b687b3049e 0x1f94317863b0b1a)) (q (w 0x19bc2168a710d42 0x1f7c041802d0d56 0x5b6159820a8107 0x1faa041c0830fd1) (w 0x1f92105c083131a 0x144c0f3424f8cde 0x2ae219dc6af0406 0x10e427981e11532))))) (q (q (q (q (w 0x196423085570aba 0x14a431785f30c66 0xee6304867315a6 0x1f92201c6af0f51) (w 0x23145b68059128a 0x313c3a587d30e8a 0x1ecc1dc87e1129a 0x18242f78403172e)) (q (w 0xd1c2f281410f2a 0xb41c589250fd2 0xac4228824e8773 0xee43ec802d068e) (w 0xe2c339820b124a 0x20c3f5802d0fbe 0xc4c06140838fd2 0x82e52b82328187))) (q (q (w 0x20c19280e704a5 0x1f4a129c313005a 0x94e0168253166a 0x94c04187650f65) (w 0x94e35787e88107 0x1740a388d902b5 0x17623e84d3011e 0xb601683470105)) (q (w 0x20e01688c30fa1 0x30da0a3c6790fa5 0x19dc25442b1863a 0x134c0a9431d8cea) (w 0x14d402a81030fb2 0x85408a87451416 0xc8c374816b0426 0x19d418e87d31046)))) (q (q (q (w 0x114c0ce866d0cf2 0x140c27d84f703fa 0xc4406c84f10916 0x37c076802d0fa2) (w 0x3ac3d980e70f2a 0x12a42fa86848427 0xd4c24584f70cda 0xb43e88311063a)) (q (w 0x20c06f80ed118e 0xee428183528773 0x107e245866c8773 0x19cc1918a410432) (w 0xb43e880830622 0x84c21643b98772 0x1fac1a984fb0d52 0x20e04187e90772))) (q (q (w 0x21ba109c5350fc1 0x1f443a787e118aa 0x12cc3ca43b9805a 0xb419d885b0faa) (w 0x84a19dc6a90a26 0xee410a82190e9e 0x95419d87d90046 0x5f404187df0d52)) (q (w 0x1b8410a825e8427 0x1f4462a83d7127e 0x93a1dcc023005a 0x17cc2de444b8452) (w 0xc7443186850b26 0x1b84463813505de 0xc8c01182b11416 0x51a09ac5d90622))))))))) (q (q (q (q (q (q (q (q (w 0x1ae43ea8451032e 0x8c01680db0966 0x18fc3ed855888b3 0x19dc2d2860f0d02) (w 0x1f542c684758cda 0x48429186f716be 0x12dc3f289f30756 0x31c337849f097a)) (q (w 0x11643ca86e1098a 0x1f842258135048e 0x1f7c00f85d90772 0x8c06c817d0106) (w 0x1f4418883230426 0x4d621687d9005a 0x20c0be84590dc1 0x1f4418883250046))) (q (q (w 0x115419a43b9805a 0x8a422889b10cee 0xac433787e513e6 0x20c19287df0046) (w 0xcd601687d10622 0x1a941ef853f07c1 0xf7e35480430516 0x7c4f581630fc1)) (q (w 0xf9c505810307be 0x1f7c19a802d0fa2 0x20d428b813482c7 0x18ec3518545064a) (w 0xb43e883110d42 0x23ac24f433587ce 0x148c23a83ab0b46 0x19d43ca84c5096e)))) (q (q (q (w 0xee406c8459018e 0x1aa446184510faa 0x1f4418883350d56 0x7c11485db005a) (w 0x84a063c58d07ce 0x12bc24288c30772 0x1f4406387e107ae 0x31e3208229005a)) (q (w 0x10c2e18c631069 0xcd629f86a9158a 0x1f521dcc50b1069 0x2c643e8425384a6) (w 0x2b5c3ea4459805a 0x148c29f82090fd6 0xb43e885810b16 0x19cc56a825288f7))) (q (q (w 0x1f44291853f0fd6 0x4643d94253805a 0x11ec129858303fa 0x11ee02186a684a7) (w 0x1ad45d689cb0f65 0x11ec3f444878fd6 0x11ee1f384b7003e 0x198c0a182d708e9)) (q (w 0x11440b187d50cc2 0x1fa43558b73174e 0x1224243847b0a46 0x1f942ed84590622) (w 0x11d601687d1098a 0xedc3d981350fd5 0xc443ea8119064a 0x26a23dc02d0fa2))))) (q (q (q (q (w 0x121e2a48a7102ca 0x7cc0df819b0f65 0x121c3f5854d175a 0xa7c32f41f388f6) (w 0x48400f85630cb6 0x11ec0f984bb096e 0x116412984750fd2 0xeac4a184430876)) (q (w 0xf9c3f285db098a 0x116424f41f38836 0x1f4a0f9c4c503e6 0x18f41728c130532) (w 0x11ec41a824305f6 0x14e4505809b0fd6 0x40c090853f0ada 0xfc41ea84bd096e))) (q (q (w 0x1f44129846108ee 0x116424f83ab005a 0x13143f285db03e6 0xd340ad412187ce) (w 0x29c45d687ea84a7 0x94c0fd87410f66 0xbc090847508f6 0x127c1d58943079e)) (q (w 0x13141f381f308b2 0x19bc3f487e50bb6 0x2e9c2ce870c805f 0x8a42ed8673131a) (w 0x37457a8c6e8243 0x4d403287b307ae 0x133c24f83ab0d52 0x3641f383e10266)))) (q (q (q (w 0x1fac11488c30046 0xc442ed83230242 0xbc3f0866f0fca 0x1152032c02d0fa2) (w 0x7ce01186b301ba 0x1f5441d836f018d 0x1ecc37081970182 0x19e433b87d303e6)) (q (w 0x90c0328451174e 0x8a409087eb02c6 0xc4446183230046 0xb43e8866f0fca) (w 0xbc3f081330912 0x183c31f402f8fd2 0x1142032c9a30d06 0x20c3ef40c78cf2))) (q (q (w 0xb429987d08243 0x7ce002805682c7 0x1ff2129c471000d 0x26c410e429997c2) (w 0x16a422b870b06b6 0xc44505893d0362 0x47e041811e8363 0x46210ec6a90f8d)) (q (w 0xa7e08f87e50bb6 0xe54307836f1121 0xbee0ee86b31196 0x12cc02081590f29) (w 0xdcc3f586a9085a 0xfc601687d10fd2 0x2a40e4885d0ff9 0xbec1f8838f0722)))))) (q (q (q (q (q (w 0xb43e8811f0fca 0xbee3f0829f0fb2 0x1aa42918a270fd5 0xe440e281e70b06) (w 0x140423884cd09e2 0x175408c43f18fd2 0xdcc3f586a9085a 0x1fa417d850107e2)) (q (w 0xb43e8811f0fca 0xa7e3d9829f0fb2 0xb43e883730801 0x25f40fa81e685f7) (w 0x4821f8c4710d52 0xee42c0429f853e 0x1aa429f821d0b86 0x1aea10ec4c308e2))) (q (q (w 0x1a2c1ca8431015a 0x87428081dd0abe 0x48414f87e907ce 0x1ecc08f89f3167a) (w 0x140414c89da843b 0x9861b8836f04c2 0xcd429f801f096d 0x1f6413088cb0982)) (q (w 0xa7c3d987e9043a 0x87601687d10242 0x141c05481c90d99 0x29045648391178a) (w 0x1fac1b98673120e 0x1ecc59e89f3043a 0x72608f802d0fa2 0xe4416680a90351)))) (q (q (q (w 0x1f4449e883b071e 0xdc43fe41a9805a 0xb43e881a906de 0x98647082b0843b) (w 0x230c4fa89b102c6 0x17bc1f880610936 0x27cc3f2802f0fb2 0x1fa41c682e7023e)) (q (w 0xdcc3f584b30f2a 0x1f7c01687d10352 0x157c28941638106 0x874056816309e2) (w 0x20c3ef81c9071a 0xbc3ec41638352 0x1aa4289879510b6 0x194c39887e9101e))) (q (q (w 0x1a1c34586770c1e 0x20c3ef81c90fca 0x6a41b987eb06de 0x58c1ca811f13e6) (w 0x11ea0e4c02d0fa2 0x1aa417d81e70baa 0x1f7c08f87e50716 0x6a41b987eb0106)) (q (w 0x1f440b18395038a 0x1fa40e484f1005a 0x13fc27987308107 0x27cc0b181c90106) (w 0x20e01687d1023e 0x21f42ce8caf0951 0x182c30783231482 0xc4408fc673131a))))) (q (q (q (q (w 0x93c01687d102c7 0x208c23188868353 0x28a4492834d0d72 0x1f5412f83d7042a) (w 0x72a0e4c2250106 0x1f8428e84c50a8a 0x1e540d581c90856 0x65c3d980e101ba)) (q (w 0x1a2c3e986750cee 0x230c011894b0d0e 0xc443ec85d90646 0x1fa4355802d0fa2) (w 0x20c3ea81a90fd6 0x199c2fe41c989e2 0x148c37d845f0462 0x1764225869f1442))) (q (q (w 0x1f8404187d50d56 0x3742f887c70c76 0x144428587b3106a 0x230c01181c90426) (w 0x1f4418887d90646 0x1fac3f486ab005a 0x72604187d50352 0xbc09a8bf70f29)) (q (w 0x1f543f486ab0392 0x230c0d487eb0106 0xbe01687d10fb2 0x1fa404184b90fa9) (w 0xbe0d487eb005e 0x65c19d81470e6d 0x38406d87b31362 0x24942f789cf0f2a)))) (q (q (q (w 0x20c3ea87e513e6 0xc9401781a90fd6 0x1f441888323044a 0xb63f4866f005a) (w 0x4c2017c925111d 0x7dc2c2858b0a86 0x13b40df854a8107 0xb601681208263)) (q (w 0x48639d846914a5 0x302c0b38c170135 0x144c10180fd033a 0x139c115826a826b) (w 0x1a641bf83230192 0xc4449a83570506 0x43fc40c98cfe 0xdec1ab400190ee))) (q (q (w 0xda0a3c3130cfe 0x7c41fc403788e2 0x19941158322832f 0x6a6420868507de) (w 0x1b420dfc2d70491 0x6cc22f41c985b6 0x1c1c2428089095e 0x16ec16c82d517e2)) (q (w 0x7942d441cb87ae 0x1b5431b41d183a2 0x149c58042138ec6 0x1e9426087a6843b) (w 0x93e26084b68493 0x12c4241810b0d99 0x4f212fc3d708be 0x2ae02583f50156))))))) (q (q (q (q (q (q (w 0x76a135c0f50ea9 0xc1c01641db9796 0xa662808afa8507 0x5b214fc3050059) (w 0xbcc016416d8a86 0x306421f85a885af 0x18fc390838485e7 0x584333845e85f7)) (q (w 0xcd627f892c860f 0xcee59f8ccf08ba 0x16021bfc1f5000d 0x14d21c2c4710d52) (w 0xf5c330866311ce 0xfc62958cb88773 0xfe610486ad0749 0x87c0674401869a))) (q (q (w 0x11e4432808f016a 0xb205ac65d0536 0x1443b429b8476 0x541d444318f4e) (w 0xe7a221c017001a 0x25c437c4305860a 0x3f407a87588897 0xdfe238837e88b3)) (q (w 0x1b1222ec61f0059 0x5fc0a5446389c2 0x1eac33783c88297 0x22f4681417f929e) (w 0x11a60bf898d0792 0x19cc5e283751591 0x11d6404869886eb 0x68c47e857d078d)))) (q (q (q (w 0x24745ee80770f3a 0x1e641568cc90e66 0x11a43c9847506da 0x2634278860906ea) (w 0xb433983c90d0e 0x1f6c1ca417f82fe 0xdd4339829310be 0x20542f98bd48527)) (q (w 0xe3c1ca81e50aa6 0x154c34c446989fe 0x2e41624475871a 0x1dc20c81a3078e) (w 0x1ccc48e8cc917ba 0xe441b68799055a 0xa4c016846908ea 0x26343c984f10c12))) (q (q (w 0xf245098b3f0d0e 0x126205cc67302fe 0x14fc41c417f841e 0xf5c4f1420f8d52) (w 0x26c034823e878f 0x263c0ba86f3020a 0xb2c3fe417586be 0xf2629c85848597)) (q (w 0x17bc01982251105 0x11d605c879a8067 0x49c3dc885b1041 0x1e4c08687c488f3) (w 0x121600d87ee88f7 0x1ce215ec2bd0059 0xe0643585010702 0xe72243c28d0059))))) (q (q (q (q (w 0xe2c01689250896 0x122e02288308897 0xe7422481bd0565 0x11441881fb0dba) (w 0x164401641bd80aa 0x5540de815a8567 0x11441881fb02ca 0x90c1eb84d682ab)) (q (w 0x89c37082b1127e 0xf8444488970456 0x1314472832310ae 0x1c945de887f09a2) (w 0xc440aa813302fa 0x11441881411006 0x55436e802c82ab 0x3220aac0451062))) (q (q (w 0x3645de40c986f6 0x55402288310282 0x5541a6848a82ab 0x6ac5d3808082ab) (w 0x2cfc06d84ff1172 0x1ebc19183250d0e 0xd1c401831102aa 0x20624582a10cf2)) (q (w 0x51c44f86ad0745 0x144c101819d02ba 0xd1c40182fd0102 0x8ac43040818916) (w 0xc8c46b852d044e 0x1ebc040802d028f 0xd1c401831102aa 0x2ef2040c48b1036)))) (q (q (q (w 0x364245815b868e 0x2f7c00c40818102 0x1cc52d40198e66 0x20ac0d4407381fa) (w 0xc9411380db0ca2 0x5961888323167e 0x4d4211807313b1 0xb40b285130406)) (q (w 0xa5a09ac38b17be 0xd440c48019197e 0x53401640198716 0x4d418887ad0032) (w 0x200c1c583510312 0x5543d7848b068e 0x39c0ad40198102 0x5543d7801910fe))) (q (q (w 0x52444b40198916 0x18240d58bdf174e 0x22e459f8b1509fe 0x112c40d88c51296) (w 0x20c417b8019005a 0x2060aa87af008a 0x200c33c80b11035 0x7fc00c81650b9e)) (q (w 0x1ebc02288310406 0x39c01040b182aa 0x64058844a8043 0x202058c0451062) (w 0x2c440d86790b9e 0x20c437c820303fe 0x2060aa87af008a 0x64058c9250739)))))) (q (q (q (q (q (w 0x51a040c38b0102 0x5543d781358626 0x139436240818102 0x1a1c3068613054a) (w 0x200a0a3c6791172 0x313c356844b02ca 0x1ebc040881b0e3e 0x206245801902aa)) (q (w 0x80c2c884c70059 0x20400c871f0a9e 0x2ef462786be8293 0x51c1c580b0829b) (w 0x80c0a4801902fa 0xb2058c0810a9e 0x313c62f88030246 0x53406c80b11036))) (q (q (w 0x2042a785130406 0x6438f814910fe 0x5b435140198916 0x1eba040c34714ae) (w 0x122c40181411796 0x2c600c87cd1036 0x2c2040c6ad0101 0x643e6887f14d2)) (q (w 0x1ebc1048a528247 0x230c00c87cd01c2 0x24d444f41478916 0x90408181470d5a) (w 0x36407087af069a 0x122c00c87cd1186 0x2c6058881b0246 0x206c00c8a150f99)))) (q (q (q (w 0x3845de40b18162 0xcac59e83828247 0xc5c18a86130c1a 0x2ef20a3c325131a) (w 0x643e680e10102 0x227a0a4c0451062 0x3845cb8149028e 0x61a0a3c0190f9a)) (q (w 0xa345de83470102 0x2e5c1a88189057e 0x20c400c87cd01c2 0x249411d80b1008a) (w 0x2060228147005a 0x48e00c81230f99 0x2e5c44f86ad0a3d 0x11441880190f9a))) (q (q (w 0x2f040d540b18162 0x1ce418b860f0c16 0x309c058811f131a 0x1f34040889701c2) (w 0x113c44b40818032 0x643e6811f14d2 0x20c40a088030622 0x2c604087af008a)) (q (w 0x51e30983ef0639 0x225c0a4c0eb089d 0xc4419280190f9a 0x2043d781411006) (w 0xfe20a6c0451062 0x5343088381124a 0x643e680b1113e 0x1ebc0228831069a))))) (q (q (q (q (w 0x1ab444f414d8102 0x1f3444b83810162 0x2c602288310032 0x63c05881491185) (w 0xd3400c87cd005a 0x11441881411006 0x1f3435e80810f5e 0x504401814d0032)) (q (w 0x2043d780451062 0x312c03089448103 0x114418834d112e 0x115436d40b18ba6) (w 0x2c45d08229174e 0x230c0748b75112e 0x200c59e83110646 0x1f3402288310282))) (q (q (w 0x3ac43f866f0032 0x20c40a088031186 0x6602280190f9a 0x2c65a083d507e5) (w 0x11441887290245 0x6600c87af0102 0xb2022c3010059 0x8e4016408185fe)) (q (w 0x48e310802c81d7 0xb20a4c6190059 0xafc016414d858e 0x56e311802c82ab) (w 0xb2037c06f0059 0x1dc016407580ea 0x5b6161802c80ef 0xa720c3c2c10059)))) (q (q (q (w 0xbf401641898542 0x6f6148802c831f 0x18aa038c0710059 0x186c01642398542) (w 0x90615086288477 0x1f2146c2950059 0xaec016407d8542 0xa3e147802c8523)) (q (w 0xb2034c0690059 0x2484016406b80d6 0xa5e162802c852b 0xb214ec8e30059) (w 0x26f401642a592e2 0xafe511802c8577 0xb2160ca630059 0x28c401642c385ea))) (q (q (w 0x346068802c858b 0xb2163c8cf0059 0x192401642f59322 0xbf6377802c85ef) (w 0xb217fc9790059 0x237c01643018fe2 0x88615082208703 0xb21c1c9670059)) (q (w 0x2ffc01643f98e66 0x8de11b802c8847 0xb2224c86d0059 0x8fc01640918122) (w 0x112e60d802c847f 0xb2227c5210059 0x2d2c0164493997e 0xec61d8802c8967)))))))) (q (q (q (q (q (q (w 0xb225cc6250059 0x2e3401644c993c2 0x128e251802c89ab 0xb226bccdd0059) (w 0x173401641098212 0x136e292802c89b3 0xb226ec4dd0059 0xfa401644e78bc2)) (q (w 0x5a60b4802c87d3 0x9f216fc2df0059 0xa84555427d8542 0x13d644e802c89df) (w 0xb20f5c1eb0059 0x2c74016451997ba 0x147e44a802c8a3b 0xb204ac0950059))) (q (q (w 0xa84009402b8056 0x55e0ab802c8027 0xb2050c0a10059 0xc14016415182a2) (w 0xb60ba802c8543 0x1e720bac91d0a31 0x3fe00a800d01fe 0x1fbc3fc80050f2d)) (q (w 0x127401c83d2860b 0xd740b382f68073 0xd7c16385ff0896 0xc441dc870c858f) (w 0x1f143da858d0baa 0x5c07f42f78f7a 0xf8c13f85bc81ff 0x4643b186e105a2)))) (q (q (q (w 0xc5406288471092 0xcac191860f004a 0x21ac4fa8959122e 0x962ea8ba70b1a) (w 0x21a4062c1bf0b79 0x2e040548b6e8773 0xee41e9c38f0722 0xd6c38987630e06)) (q (w 0x16342ea8317108e 0xf4a1f1c229045e 0x282a1e9c5d50b1a 0x14426449d821a) (w 0xcd40c245198f3e 0xcd600d87fa830b 0x14863df8c090639 0x14961c5831100d9))) (q (q (w 0x3fa294cd1d0a41 0x14a2296c2c1123a 0x146c4024529962a 0x20fc24f451b9186) (w 0x20ca299c0d901c2 0x1c0c20183b907a6 0x11408687690e26 0x1944463835b0292)) (q (w 0x8b458a813f027a 0x245c2f88229045e 0xffc02383ab0efe 0x1042ea858d080e) (w 0x19bc44c84cd08e2 0x95c402453d9116 0x119e2338243093a 0x1dfc20485331519))))) (q (q (q (q (w 0x1334238853d08ce 0x86c13c44679116 0x8b40238045080e 0x2014195813f044a) (w 0x247440e421b9186 0x86c07087cf0fc6 0x19bc44c84cd08e2 0x1abc1a7421b88ce)) (q (w 0x90c196865d04ee 0x16ec2df82d50c5e 0x114395870307b2 0x8a4117822d06b6) (w 0x163458a827b044a 0x86c25086910baa 0x11c433788990bde 0x86e244813307ce))) (q (q (w 0x4fc1ecc3ab0a65 0xbb405680a507ee 0x176c1ca8391059e 0x2c544d88713045a) (w 0x219c4498bf285db 0x130432f81490246 0x12dc00f83fc880f 0x142c29c858503ee)) (q (w 0x552233c6af0982 0x2fcc0a481790c0a 0x1abc203846d08ce 0x8b402282ed1066) (w 0x130410d8859044a 0x2dcc1ec832a82f3 0x230c1b1880487b3 0x250c4f385a4880f)))) (q (q (q (w 0x163420385330756 0x5e402288330516 0xf64112822d05da 0x21642ed859b0982) (w 0x12c3fe41798436 0xbb6167813f1552 0x3fc24380770121 0xb0448e81f1032e)) (q (w 0x144c3f1881d0846 0xbb406c80e10f9e 0xabc2ef40918266 0xe440488ba1100a) (w 0x5e41f08859072a 0x38428d40918436 0x1f3c101838082f3 0x1abc0c9829f02f2))) (q (q (w 0x86c42c80911066 0x5e633788988123 0x11b467c40918122 0x20cc07384068437) (w 0x24444082af800a 0xfbc0a387368123 0x126a0a3c1a9169e 0x5e20d4cb4f07de)) (q (w 0x24401088810a52 0xbb60e281948123 0x140ea883f1101 0xf6633788808703) (w 0xbb404842af855e 0xfe426b826a85db 0x1f8c40e8b910846 0xe043e780051102)))))) (q (q (q (q (q (w 0x714176883303aa 0x9ae15788990122 0xac4d888c51039 0x20cc58a8b910a42) (w 0x9ac0eb87cf03c6 0xadc1ec40918122 0x246048889904d6 0xbcc0d586010db1)) (q (w 0x12a442384250ca6 0x6c412286348357 0x2241ad81010ece 0x87416d82f3087e) (w 0x10940d584170a4e 0x8642c786b88113 0x6ae1a3833e8203 0x18b43e78ba90f99))) (q (q (w 0x6c60c78209069a 0x4e40818a191801 0x6c43c980e7038a 0x840fb41d78566) (w 0x7140d8879303ae 0x107a0d8c4c70566 0x272446181d788a6 0x13dc28180af0622)) (q (w 0x17c4082421d8d02 0xc541c282e31092 0x148c33684d30d4e 0x2624522847d191e) (w 0xcfc4e681030f8a 0x1f3c0028793067a 0x1ee40578489013e 0x2724229834b0362)))) (q (q (q (w 0x13c40028793015e 0x1a0427b850309f6 0x8743da81b10f72 0x37c07681d6820b) (w 0x13dc2818313064a 0x416082835283af 0x6cc28186750061 0x2914345868515a2)) (q (w 0x4143de8c8f15d2 0x6c43dc8489013e 0x1040ac87cc8063 0x1e4c08a84a10062) (w 0x8543748a73000a 0x1bfc19280ed0462 0x1a2c281831d1362 0x199419184c71392))) (q (q (w 0x6c43dc81050d0a 0xc4046805c822b 0x295c00d8c9b03ea 0x29cc08a87b50696) (w 0x1ee40028793020a 0x1143d440318362 0x840e280d080bb 0x41612a87ce8043)) (q (w 0x6c43dc809f0bba 0xc601884890f9a 0x184131811d0c4d 0x138434a411584ba) (w 0x446088814a823b 0xac2065c0310195 0x52e38289b10496 0x290431a811d08a9))))) (q (q (q (q (w 0x4143398375131a 0x8bc1148ba70a52 0x1e4c58a89b10ec6 0xa2c02282770696) (w 0x41612b82250f9a 0x1f3412a814b0a41 0x1f3c3e4836f0452 0x230c1a480cb0286)) (q (w 0x4143da411d8f72 0x1f0c33787c9023a 0x177a082c7b90062 0x127c260811d87c2) (w 0x2dcc1f384510756 0x199401887c304f6 0xcac06c89f50f6a 0xc8c4ba84f10f9a))) (q (q (w 0x1a54569826c8297 0x1f3c04587c50c5e 0x1ef432282570ae6 0x10e40a585d30bb6) (w 0x25d43da87cd0d0a 0x2e9c19189f50cca 0xc408280cb0f92 0x19bc5c887c8820b)) (q (w 0x4140a5c0310f86 0x6c65638456820b 0x10bc62041b38606 0x53210ecaaf0d8a) (w 0x26c17f816900de 0xd7c243817702e2 0xc077417186ba 0x5de64784ae8007)))) (q (w 0x1a5c51384e110e1 0x2582118c98d0ce6 0x1b541ba8263901a 0xc5c4d8871307a6) (w 0xcac1928ba707c6 0x32c3e487b91186 0x26b820a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7896161326732772384852),(1,83418980764055177990938628),(2,5704785945),(3,9445732883617782431840),(6,128657491853445),(7,77380144844453266335596646),(8,9445881516149851037840),(9,348489191345333293483984922077091171401773),(10,128657491853459),(11,128657491853475),(12,240),(13,12282175574),(14,8892375589155761234016),(15,13423403111),(16,6493690809843156615193),(18,567510184676040740),(20,70125077059533475927064717),(21,9371815286987409047596),(22,5172593874088645205185805605986348),(23,77380144857966262360735788),(24,10469679132),(25,633902378027351097179508973669),(27,8892285521561193054304),(28,125359158239381),(29,108312969625746),(31,1144045712696524903),(32,14362927207),(33,140203907735654),(34,16174686252),(36,40134322102277),(38,7859218300091178885268),(39,130857454583910),(40,3689614551311462842372),(41,1783461189855322142),(43,1026937271796375576),(46,9445818463005348462636),(49,900803498022609028),(50,1837535724955205722),(51,162185079373900),(52,79724056453164),(53,86321394720812),(54,100059853537308),(55,112709673787436),(56,86321126219820),(57,959379431310467205),(58,112709405286444),(59,112710479093804),(61,127556637737062),(62,918820095353978925),(63,4649056944766667202585),(64,11879456812),(65,633902377252655413823825887328),(66,633891799004123791236437123168),(67,999917328266739808),(68,95043827631324189314992213101654453389828965273845764),(69,130857454321766),(72,139654150995993),(73,51682885427219),(74,544757697253809842131556794412),(76,6789226034488081571913),(77,11678236816),(79,116556756066369),(80,6789226074075198193708),(81,237703832053142425012367704084),(83,6107602964),(85,3837251568588969656337),(87,696325),(88,70122383470058209267867673),(90,42540184515161371762399048443273994337),(91,77380661380299580239257696),(92,83571407069208),(93,8449514118148076478597),(97,69823149596716),(98,727941992397229695916493422626),(99,55531847360571),(100,4685909876325365424156),(101,15369207836),(102,119989208389033215431745559),(103,819750800901554279),(104,792721501052207148),(105,12550578323),(107,887299843549888613),(117,11074052140),(125,900820541056540744),(127,1053962173263577153),(128,29924234791693103212412932),(130,105563586084892),(132,140750441676844),(135,7416419867933875011680),(136,8523358267),(138,7969961824273598283878),(139,8634058123377506631851),(140,57181383000093),(142,1085485171363733606),(143,8523653170),(144,17181450393),(145,132507057627180),(146,6789226073524972757139),(147,14831755328),(150,100065961246871),(151,4021845121112023015442),(152,122609909063777),(154,3959791641),(155,1153038065322328129),(160,12953510041),(161,4362584119),(163,436898644898234372),(164,132507057872940),(165,10469351452),(166,1062946280089681964),(167,900820541056557159),(168,8560118009299960111148),(170,1062946280492531756),(171,8892235968219182211116),(172,1085478024403689568),(173,130307497500716),(176,495452590436966473),(177,8523653175),(178,53330005303321),(180,11879563308),(182,1062946280492335148),(184,1062952327403692076),(186,8117409651884117090348),(187,60452046828801051993538582),(188,139652271947876),(189,954819201733238843),(191,1085498366510047334),(192,51130646405149),(193,55314001523069623900758089),(194,3911146642272665657389),(195,8707655929794820931628),(196,1053937981793255469),(198,35738087694361),(199,12953460780),(201,6778593325),(202,132504104468576),(203,95668317429856),(204,3837377684225365975076),(211,549474892626935839),(212,29318775636109167790538756),(213,12953510038),(214,454916343821983772),(215,28715309003609168383533079),(216,207190323884138512),(217,29015916973886008658722832),(222,102815814148140),(223,1324092928687398946),(225,53881573171255),(228,468430992672546863),(229,17282053276055626999782160999536263172),(231,100067035111527),(232,1765464384605634593),(235,549495785629851707),(237,125356808052761),(243,77380144776888824685133920),(244,8892375604549394178212),(245,9408924975955830374444),(248,88521357631584),(249,1026937271796539457),(250,95668317397088),(251,106114550341728),(254,88521223381088),(256,88521223315552),(257,106113677893728),(258,32040076422541273759055902),(259,1085478021853487244),(260,106113677860960),(261,8892199939423438504032),(262,4501446958981254103063),(263,1148550410559864928),(264,70124781907124696812552328),(265,119687751796449950673780752),(269,77380144830940816575168608),(270,2150192938532899581043749792825372),(271,1044936280432205960),(272,128654337433645),(273,100616723792035),(280,572012134499074092),(281,8892199939422968725600),(283,1058471818325942316),(284,1067481769849749549),(285,130307900350508),(287,8892362054713486647340),(288,1080994218401955885),(292,8006571527915635900440),(294,8560081979953923776648),(295,999917329072046176),(296,986380137414033510),(297,77380144785897673207316576),(298,140203906613344),(299,12282290278),(300,8892402610752518905958),(301,140203907113062),(302,15638012006),(303,2150190462048136690001355865268240),(304,70124191530227547265736723),(305,14610114065644189286417),(306,101717107941526),(307,3837386685926860963862),(308,12282175635),(309,864776892241354772),(311,2089338282685950343301798641680388),(313,5192893612737263701714228334493792),(317,468429892221468708),(318,1148550409084166189),(319,243219671262896132),(320,26642513949),(321,9445818460806594043948),(322,32038231518424479794610180),(323,6778749005),(324,3020103685),(325,16175145062),(326,129205167022124),(327,129204361715756),(328,130304007315500),(329,69825498456109),(330,8449514106052240539692),(331,102814874468396),(332,436900846270685213),(333,15369281580),(334,1085493416626815020),(335,132504104607788),(336,1153054008711512108),(337,4362559543),(338,12550791212),(339,3984965150914137309189),(340,30529029805966681960906773),(341,572010483352444953),(342,64380908375745644525223960),(344,30239120072723),(346,132504104665184),(348,19646741822333036586483716),(349,8707786537482549698604),(350,792727003912568876),(351,8117274541696272703532),(352,15772114988),(353,132503030710316),(354,842269898281418796),(355,8707705472689257029676),(357,220700573882892304),(360,1648386740300103745),(362,88859885128367218314625058),(363,8892375604548789895212),(366,131403519107230),(367,628946385781124053853373710380),(375,53331481927712),(376,257522661627091293990350372868),(378,102816619454508),(379,35560905819824556252278688831460622364),(381,2150158270166100473065945606504478),(382,106114751643692),(383,981896881503363116),(384,65893984305373307787018284),(386,954868686333870134),(387,495452590168531017),(391,38385571736290644273176597),(396,311979932621640291904712245264),(397,132507192090726),(399,132507191599206),(404,172880558234761143799166100157517980344344),(407,1648378493828644910),(408,59379332390932),(410,117658012532790),(412,118210990497894),(413,53330676473901),(416,828762947891437715),(417,828762947891486873),(420,69825834000439),(425,753749),(426,9371675658906017898622),(429,216056316706820),(433,132504104656992),(437,53330676506655),(442,8523358255),(444,32439284260889),(446,463918595274227734),(447,633898146086073738915277381728),(449,828753600633151532),(457,8449572665492921065608),(459,25993897523213369436422148),(467,108312768168068),(468,109412279795844),(472,7231790289362984411180),(473,468429893161000965),(474,1148548753373003805),(475,8523358263),(476,60818144147576305047976122420916830242),(479,1031441426146582681),(480,139646433271837),(482,77077913267935373115048032),(483,495452590638293065),(484,77379370009135779463561312),(486,954875284611965060),(487,1026932878649892996),(488,116561655931021),(489,11216084323106726330405),(492,139653345689684),(493,38551993314041414765727269618094366770),(494,1031442525658071142),(495,1148550409553231968),(496,14362935495),(497,311992930234619795431993270309),(498,53330676228116),(500,1062975419294990380),(502,140203907596481),(504,436896998114189343),(505,574464024742419781414476505113),(508,12550692908),(510,16174669926),(512,1148524019663970400),(513,8892393603553935360096),(514,579426064126848921316006887557),(517,954848893110468629),(519,130857253134438),(520,77380144776890474221011040),(522,222658218901580),(524,112710814679172),(528,53330676260889),(529,628940037776854930082711453740),(532,1148550411500175462),(534,140754603090022),(536,963886878691082305),(537,8560113499103262998630),(539,1143983581027803201),(542,3320756231580894380050),(545,128657491853511),(546,1148536116775272544),(548,574470677118448055489123098668),(549,1062946279619862572),(551,132506520682540),(552,67076988084297),(553,3800475185030400983044),(554,269902968419044799595709349892),(556,8412674653403164614756),(557,12282257561),(558,132507057823788),(559,463922444504809545),(561,32040076422542922892279836),(562,11207630870),(564,38387416599872842165133360),(566,132505178579040),(568,132505178546272),(569,114912455172192),(570,105563317854232),(571,132505178087520),(572,5192893603667847659404051519897628),(573,7895909108656132816919),(575,1085496717242605670),(576,5704810515),(578,864775246866546742),(579,102816082649132),(581,1966272),(582,140754603090155),(583,59379802611780),(585,8154420250115126222892),(588,1071984269093052518),(593,1085493417700278316),(594,218256078315538),(595,220700573614456848),(596,217710416576588),(597,106115221422238),(601,842269348592713772),(602,213858098855952),(604,39881160489835827472948981760112238636),(608,119311441764448),(611,696365),(612,9445818459157528182828),(614,119311307448416),(615,119311307055200),(617,119310501748832),(618,6789226067477725773868),(619,8117526747124300029996),(620,9445818464107208949804),(621,1085496715362746412),(622,102815276777516),(627,8560081973354974461996),(629,53332622581777),(631,1148534457574465561),(634,9445881516151259578412),(638,6510256157),(645,121510733455456),(646,121510732996704),(648,121510330736736),(649,121510330343520),(650,121509793472608),(652,954873082366459969),(654,7859218285246966439980),(655,77380144857966262831267884),(656,26575937633),(658,106115086311452),(660,6778789913),(662,7527113841525679202348),(666,463924643527991334),(667,12913288357382577635358),(668,122610245099616),(669,140202699612256),(671,140202699579488),(672,122609976205408),(673,140202699120736),(677,1004422578033639521),(679,141304291786849),(682,8449437544858575323238),(688,106115154444448),(689,132504104607902),(693,139646433140801),(695,122609573568608),(696,141302210764896),(700,55528692850693),(703,141301808111712),(704,9445732885817342951520),(705,8191345279406278180960),(706,9445732885817342558304),(707,9445732885816805687392),(708,141303351869537),(709,9445723876418527690848),(724,215507366297616),(726,1085478024068251801),(728,69825498292249),(731,1144003374653358099),(738,8892235968219987517477),(739,262472608174219037550970257440),(741,8892159406475358306406),(744,224853215133712),(750,794709),(751,132504440201318),(753,125907370434662),(754,12349530214),(755,130857454297190),(765,12282151014),(767,12550643859),(768,50583239426073),(790,8523620437),(799,224307486343244),(802,140203907276902),(805,572004985391734809),(806,32039855012065095822385156),(809,216061149134924),(824,67074169061402),(836,7248511027),(839,12953510054),(840,8892299034559366611040),(852,141304358903904),(854,141304358510688),(855,141303418986592),(857,7248551965),(858,141304291393633),(860,3689546993468761587716),(864,6510256187),(865,220459195646028),(866,32040076413534074370097180),(867,10773348929249040760866),(868,4021867644610805334060),(870,3911115109377417396240),(871,3252489),(873,70729687561298432180314140),(874,1783495275789672464),(875,38083524784860919274651664),(879,14610226646838981910546),(880,25388696716618210033680388),(881,3219733),(882,3252501),(885,6107603012),(886,8892235968219987607705),(888,1148550411030372527),(889,986391133604241540),(890,3350811),(891,16174686366),(894,3219749),(898,3252519),(900,3350823),(903,132506923229286),(904,3578961118913739759632),(906,716157013416116371),(907,140750441865376),(908,3350833),(909,118209849516176),(912,3350847),(914,5704663085),(916,12953509990),(920,32040113293503725050454064),(922,1697253593662961614852),(923,217711490449505),(924,6778290205),(927,8560320675683251912867),(928,106114550341785),(933,12349530275),(935,140754602877024),(938,1144003375592931454),(940,1026909785281298532),(942,8449581673792694313113),(943,8560320675682781962373),(946,696349),(949,729668911339962396),(950,8892235968220457369758),(953,954852191243370580),(955,1153061708513919120),(958,108312365498509),(959,1053962173867958469),(961,968374536876777616),(962,864780198695960640),(965,1153061706769219728),(968,12282175590),(974,729666712316706840),(976,101167351971984),(977,69823350923296),(980,9445818463005349118048),(992,1053962173263609884),(1003,1783461189653897245),(1005,1842025578270933025),(1009,454916342882205721),(1022,220701673461628944),(1024,8892303531561588949088),(1030,1783461189653897241),(1034,38387305887873854989656080),(1039,4685905389770114441244),(1041,3911115109376611991556),(1047,1085498365368909926),(1051,1053962173800874068),(1054,1085473624947957913),(1057,7674638256168252833925),(1059,26642636804),(1066,69823350677529),(1076,1648386740300103743),(1077,6913040429),(1080,4095668131704727093292),(1082,95668317438089),(1086,1787996129591074853),(1089,8560194570494498078865),(1101,77379443800615123703898208),(1104,140754602418272),(1105,140753663172792),(1107,633898146049189266215732322497),(1108,9445881516149381341359),(1109,12282175505),(1110,490951190168395849),(1112,58830785011785),(1114,163859),(1116,884795),(1121,450580),(1122,483364),(1123,218255339962372),(1125,53330676531229),(1130,53330676531225),(1131,483348),(1138,6778404909),(1140,53332622442525),(1142,1941725),(1143,38387305910397901178519568),(1144,7248552027),(1145,47834460299289),(1158,9445818464106941382849),(1160,8412440461270913384512),(1163,56631627382820),(1166,14698373277),(1170,11878793260),(1181,101167352111254),(1182,4161200166),(1185,125357748953229),(1188,486444290798067732),(1189,753723),(1191,8523653165),(1194,486445941139406884),(1196,59380540940324),(1207,67077457846357),(1210,753715),(1211,5192893615759615162255549444726960),(1214,9445881516150992011439),(1217,571991241496346666),(1218,5704810521),(1222,1040492),(1223,140203706245307),(1227,1153027619291398297),(1233,7181475932),(1235,8080646800015084748953),(1239,17114710111),(1240,218259836411922),(1241,884835),(1242,59380608049188),(1245,128655344099495),(1247,752158319288533062),(1251,14429905049),(1252,696339),(1254,118209849516185),(1258,35738288889881),(1259,50583374045204),(1261,53330676416541),(1265,60480052568134),(1269,463926292795432998),(1270,391847256133091353),(1274,450596),(1279,8523710556),(1281,132504104468633),(1285,3691298838),(1287,77380144853462115059105968),(1289,8188076061),(1299,8523595838),(1302,117659959255191),(1305,3984965149814424313933),(1307,1153043563283464256),(1308,753684),(1312,1040476),(1314,47834460635158),(1315,5704663069),(1318,1153054008711315609),(1323,12349530287),(1327,132504104665248),(1332,5704704029),(1338,5704663065),(1339,1053967671761666148),(1340,1053962173263904832),(1342,1062975419631042693),(1346,1053962173263822902),(1351,120960977158239),(1354,69825297129531),(1356,69827175915551),(1359,35738087579673),(1364,34636696854548),(1367,51133398310982),(1371,328780366661976081),(1374,1157550457016320096),(1379,26642587673),(1383,8523522077),(1385,572024230268117079),(1386,572024229194113079),(1390,8892402629997260832849),(1395,38387305919409498479984711),(1396,463922444504834121),(1398,72846488485888830138253452),(1401,53330676473887),(1414,51682885673030),(1416,1067461420562292834),(1418,204819),(1426,102261359853597),(1427,486445941139406916),(1438,745501),(1439,794715),(1440,391851654649405465),(1447,876589),(1449,9445818464105330712752),(1457,999917329072070854),(1458,140203907727553),(1465,57181383196708),(1466,237587),(1475,140754602909911),(1477,7969817686545936883848),(1480,827437),(1483,6509797401),(1486,64382716314359581811826824),(1488,6778445869),(1490,6980149293),(1491,876645),(1493,59379802611732),(1494,8523620381),(1495,116558433329173),(1505,1031438677367636101),(1508,1787953793560887300),(1513,53331682918429),(1514,8523726942),(1516,3837359656632179630088),(1520,436899746289295377),(1527,14698373267),(1529,1144042962843959422),(1539,8080633273820288024716),(1540,6778789965),(1546,121510263521344),(1548,69827176415279),(1551,55531042054169),(1553,1026937273474383893),(1557,59380540940333),(1561,1941631),(1565,122602056458257),(1569,55531511914569),(1574,436899744678412305),(1576,905319193217540233),(1577,65289853400915678338359429),(1584,1053962173263577112),(1591,79792941346134117385961476),(1594,7859155249146438557843),(1599,729669461565677652),(1604,12483739699),(1607,7379400247656378327068),(1613,12282175632),(1614,55531847245848),(1616,828762947354542224),(1623,549493036850831410),(1627,125357748199527),(1647,91813382119446),(1656,3691225113),(1672,12483739684),(1678,218259836313618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475420 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c00d815902ed 0xddc1ea826b0f26 0x1b9c38183d305aa 0x1f341f187130e6e) (w 0xc5c11789b106b6 0x1ed4332866b062a 0x230c192832b174e 0x1f24082858d0baa)) (q (w 0x364089c7b90196 0x127c26087c484d7 0x245c13d83ab08be 0x1384271866d0642) (w 0x1f0c33b868709e2 0x4142c685d50062 0x9b608980cb0f92 0x1d3c02e832d05ed))) (q (q (w 0xf4c35482290772 0x1c643b087cf004a 0x18fc3298a410e12 0x182430787cd0d8a) (w 0x4142c685d50062 0x32c3e487b9174e 0x1b12157c26b04da 0xabc2d2868b086a)) (q (w 0x16342ea803104da 0x1f245d3826b020a 0x5dc3e2426d8196 0x30424f83e7098a) (w 0x26c41d5864d0cc6 0x169c15385a50d0a 0x16342ea80310f86 0x1f245d38113020a)))) (q (q (q (w 0x21f413d41138196 0x44c340845102ef 0x4142ea803109e2 0x1e4c6048b3f0a42) (w 0x44e06587c90a52 0x1cc42af80ad0e21 0xf4c0e483b90fb6 0x29044ba83230452)) (q (w 0x194c38c87610226 0x2cfc60487050c7e 0x9ac5d3826d0a42 0x4142c685d50f72) (w 0x552089c0cb0f92 0x18443e441c98c12 0x412135c1130196 0x44c06587c91856))) (q (q (w 0xa240a3410584d6 0x2dc00f4113962a 0xc2c08240b7888a 0x9ac1a3820a84d7) (w 0x1334129420b820a 0x278c05b87c5191e 0x1a940fb862f0086 0x1f2401887c30de2)) (q (w 0x2de08286ab0196 0x11c445488a70105 0xf7a041c6ab099a 0x11ec2588083191e) (w 0x148c29d853f0f8a 0xc43e18401016e 0x414185820b0f6a 0x32c06387c88107))))) (q (q (q (q (w 0x17c04d40b78106 0x1dfc235897d0812 0x41202fc5ef0986 0x9f4082420b87da) (w 0x1bc138814c84a7 0x94c1cf81230506 0x443e080b70f6e 0x1aac246820b0a8a)) (q (w 0x1e2a008c1050616 0x1f0402f8097011a 0x443de848d170e 0x41435580310f86) (w 0xc65b281048023 0x19e4342887d0a41 0x2de3db805f918a 0x1c7409c80db118d))) (q (q (w 0x69436b838703c2 0x27b42bc80330136 0xc2c2d6879308f6 0xe2c1888247048a) (w 0x20c08286ab0d1a 0x90c4f18c8f0c86 0x443e2858d0b7a 0xc402185d50c5e)) (q (w 0x1ed2008c0cb0f92 0x4141a880110d1e 0x18bc2c685bd0486 0x1f2401880430baa) (w 0x1f2404180b70196 0xc4c08f40118196 0x1f2400887cf0063 0x3540d540338196)))) (q (q (q (w 0x3ac191876b0a4a 0xfe41af8105044a 0x20e01987b70296 0x1a403a86d30135) (w 0x20c0a681710ed6 0xd7c08282a5053e 0x52c1ae828d07f2 0x1a1430480330f6e)) (q (w 0x1f3400887cf0ce6 0x11dc021865c8023 0xce2e985d50032 0x1d62ea80430031) (w 0x42041c2030021 0x24400c40b781c2 0x504065c7b10123 0x43c42c40d5900a))) (q (q (w 0xf0400881ad03fa 0x1841c9875c820b 0x47e00d84a109a6 0x178c34381d707b1) (w 0x19e400d84a107c2 0x20141a581051132 0x7f452380108297 0x52c1df810f1102)) (q (w 0xd2c18981051132 0x144c0084105900a 0x19bc2b588808297 0x5040d2c83302e3) (w 0xd4c44041ab900a 0x7f421184f10a26 0x22641e08b910022 0x364082881d0356)))))) (q (q (q (q (q (w 0xb545578066820b 0x1e440a783d71162 0x19a418a86850872 0x21641928a390cca) (w 0x41608288050036 0x47e082811f1009 0xd5444084c709a9 0x7f40878b8b01f2)) (q (w 0x47c44c83c10022 0xd2c08284d300c2 0x1d52082c0cb100a 0x3e440e851d05ea) (w 0xf040088c9d1722 0x1841df8b9d1132 0x2443d8834b020a 0x125c1d8410f900a))) (q (q (w 0x7e403582bf18a6 0xbd463a82970eaa 0xd2c0638b91103a 0x414402810f10b2) (w 0x5e404887b101f2 0xbbc16785c6823f 0x276c46585010cea 0x47c0088a1303ba)) (q (w 0x1ec400d810f10b2 0x35441988050122 0x17744404091820a 0xf62048c1050122) (w 0x24206ac8990bba 0x301c16f41058676 0x8942ff875500e2 0x20744fa801907f2)))) (q (q (q (w 0x2441e08011018e 0x1b841fc85b6821f 0xa8c1178229103a 0xf0418889f5064a) (w 0x43c42c851d0122 0x44099848901f2 0x41608280d50782 0x176c40e8ba50055)) (q (w 0x7ec0268859018e 0x3e40828833069a 0xf0400885dd1102 0x310c440402b81aa) (w 0x207421184f10a26 0xf045d082a30022 0x35604888c301b2 0x20cc06a81711131))) (q (q (w 0x41642c802b149a 0x1040a9800f0071 0x2fcc37b85410382 0x162c22084e912ee) (w 0x742388801000e 0x41403085ef09a6 0x8d4126400f8056 0x226410481a4803b)) (q (w 0x3c0fe80110782 0xf6a007c0190056 0x239411280d9008a 0x17bc18883231186) (w 0x7f403084d30032 0xac04883c10022 0x1abc06a88328073 0x7f401c88590032))))) (q (q (q (q (w 0x3c01583c10022 0x19bc21b88808073 0x1abc41980391132 0x32c015800f0032) (w 0xae07e84b8801f 0x127c01cc0f90021 0xea2048c4f10a02 0x7f400840cb80aa)) (q (w 0x3e62fb828481ab 0xce408a89a70809 0x132c03085ef08fe 0x43e23883c4820b) (w 0x45640a86131319 0x5d208fc1d90d99 0x3ac25941718926 0x5e6038823e82eb))) (q (q (w 0xaf20d2c33b0ff1 0x209a0d5c16901d6 0x1a2419241c1898e 0x10c441441d781ce) (w 0x78609b882683b3 0x5620fec5191041 0x3400a80ff0752 0x8244cb400d802e)) (q (w 0x20b40f9887a8407 0x11b404284108413 0x82e132833e810b 0x4211ac4710cb9) (w 0x2154008423f923a 0x72c08380aa848f 0xf5c4f585db04de 0x72e29c889a820f)))) (q (q (q (w 0x93623b82010b15 0x1e5a129c28f0c0d 0x9963fc87fb11e6 0x1fcc135c3470e35) (w 0x9be287801084db 0x42138c67315a5 0x28b40a941a38346 0xcf4110836482a7)) (q (w 0xc2c35782028443 0x48435588968407 0x297c44b4121801e 0x225a13ec1fb069a) (w 0x9f40088bad0406 0x14fc00741218242 0x167465786c484fb 0x2e9c34386850c1e))) (q (q (w 0xa1611484548507 0x43c01982971015 0x1d424581eb0d52 0x10d42d285db0baa) (w 0x3c142868b0d8a 0xa0c33086730cee 0x141c583230af2 0x2e4458a817d0fc6)) (q (w 0xf8c27a4033974e 0x2e9c5c8868d0d52 0x18241c5848b0622 0x1b5203ac6650d0a) (w 0x3c1ba8a2704c6 0x347422a84e100ea 0x2e4458a822f0642 0x1a144ba8315174e))))))) (q (q (q (q (q (q (w 0x41c1cb40758cca 0x1754052827b027a 0x1d8c406832f072a 0x2c540028d1d0e6a) (w 0xddc1ba832b01ca 0x41e3428a270d2a 0x196c236848d01fd 0x94354804303d6)) (q (w 0x137c2708107001e 0x1d419580e10d8a 0x1a1424586090c1e 0x19a418a831112ea) (w 0x14099838b0cca 0x2da012cba71722 0x9601283250066 0x2aa416780a50ff9))) (q (q (w 0xce4ea8395027e 0x1ff2012c5290049 0x104c30a40758362 0x1aa400740b7881a) (w 0x20440f08111020f 0xa34303410f8716 0x25604a8010827f 0xc5438280c50f21)) (q (w 0x6043eb88710cd2 0x1a14196859b167a 0xe54339868706ea 0x1a1c2788095071e) (w 0x20441ca81c50ce6 0x118a04ac38f06da 0x11a440f40c58aa6 0x21320c0c6730d0e)))) (q (q (q (w 0x271c22f804102b2 0x2cfc271801b0f22 0x10e400c80c50302 0x25430683950d0e) (w 0x31633986850172 0x18340628b3d023d 0x10e41ba80b9012a 0xe5433986850d0e)) (q (w 0x4204ac38f06ee 0x46c59e893b024a 0x1d7c5138773022a 0xd2c2f588ef0e7e) (w 0x6430682eb0036 0x1a14343843906ea 0x1ff2062c2e70ce6 0x31411883771156))) (q (q (w 0x19cc1ba8687012a 0x1fe204ac0b90b36 0xa7204ac095076e 0x10403081590526) (w 0xd2c25085e5029e 0x641db87f90036 0x6ca04ac0b9012a 0xe4411889d5039a)) (q (w 0x1422062c6730d0e 0x1d6c1ca80b703aa 0x12d403a8ac70e8e 0x10e406283770daa) (w 0x2de33986850d0e 0x91c062c2bb0a59 0xe5417382eb0536 0x43c30480b703be))))) (q (q (q (q (w 0x4cc2cd86730d0a 0x312087c019012a 0x4dc22e829b008a 0x284c35a82ab0022) (w 0x1a341c58019021e 0xdd404a81330ce6 0x21ec0128056812b 0x9443d4057812a)) (q (w 0xe0c26a8772812b 0x326c1a0808d00b6 0x6202dc34b04ae 0x148412a40c58516) (w 0x15c00789f51362 0x45605f8019021f 0x230a08fc0c108c9 0x1dcc02a80eb04c2))) (q (q (w 0x114145825b021e 0x3c02d87f90032 0x2543d2887b00ae 0x21ec02d87f9022a) (w 0x4202dc0950f4a 0x20442ff810f8232 0x9a43fc41158546 0x213208ac5d5022a)) (q (w 0x9d40ab82430a6a 0x116c3b9805501d6 0x1142c6834b0036 0x112c588803c8233) (w 0x31fc02a80eb00e2 0x204408783f90ee6 0x11408c87f90546 0x17542c681150032)))) (q (q (q (w 0x21ec04a87a500b6 0xf4435887a807b 0x6402b800f0c8a 0xf45d0887a80b7) (w 0xf8201ec05b0ff2 0x6202dc429041e 0x1e943c881a504aa 0x25602b800f09de)) (q (w 0x15242ff81790ee5 0x5ec40886a707f2 0x10a41f080430022 0x15c0078019012a) (w 0x7741da4095807a 0x64021805b012a 0x16e01e8057001e 0x2044353813106bd))) (q (q (w 0x5fc21686a902f6 0x15c00780190086 0x37415c405b80b6 0x256011822706de) (w 0x43e14d81bd0445 0x1bdc29d821b106d 0x1aa424688a10d46 0x15c00780190bd6)) (q (w 0xa640084115807a 0x466264891d08c2 0x13bc0c4845b0f49 0x148c09883650232) (w 0x1a843518b870c86 0xf402b800f022a 0xd2c27787a48233 0x49602b800f0442)))))) (q (q (q (q (q (w 0x15c007869d131d 0x4de5cb87a48263 0x3a016c10f0059 0x1bca087c05709de) (w 0x1e941a5845b0ebe 0x190c0168125021e 0x20dc08c81310d4e 0x17ac02b800f00b6)) (q (w 0x2342a5402d807a 0x43c3d28c9b138e 0x18ec30386a7051a 0x45401e84270c2e) (w 0x1dca08cc057001e 0x9a41a5845b0ebe 0xb1c00841258bd6 0x43c210829b0263))) (q (q (w 0xb430e81250f4a 0xb608c803d022a 0xc3464d810f0f49 0xb600c802d008a) (w 0x1dcc1be80bb1099 0xcfc12181030236 0x1041a5833d0e96 0xf464d801b0942)) (q (w 0x2945ec40bb80b6 0x17ac16b87fd0756 0x14208cc5d90032 0xc4c19280e501b6) (w 0x146408803d0b36 0x20dc0ae8a8f09d5 0x19c42f884f10ffa 0x19e403f894b03d2)))) (q (q (q (w 0x46442685ed0b12 0xe444628369042e 0x15c028839506d6 0xe2c0f0881100b6) (w 0xf414d811503c6 0x43c05d87a5005a 0x156a016c0bb0f4a 0x140438880ad135e)) (q (w 0xb43fc8057001e 0x16f4317811503ba 0x166c35c8595048a 0x232c4ed805b007a) (w 0x27d446180e901ba 0xb43fc81150022 0x14e5e4805280a3 0xa5402bc1cf030d))) (q (q (w 0x113c04e80610efa 0x643fe884d08ba 0x89402980510bb2 0xdbc20580dd01d2) (w 0x2bcc46189f505ce 0xc4401e89db1196 0x45401687f90022 0x69408a405180b6)) (q (w 0x112c3b9405b805a 0x117402283f90bfe 0x64028803d00b6 0xf41518810807b) (w 0x742016c02d0ff2 0xb201ec333059a 0x3ac0a640518bba 0x16e046816900d2))))) (q (q (q (q (w 0x1bc22680d70299 0x3a406e882280df 0xac243887480ff 0xc62015c071057a) (w 0x63417582e90622 0x3841ca89d5064a 0xca046c85503aa 0xce04681d501c2)) (q (w 0x1c426b8175032d 0xfe422c81710eb2 0x19b40d7813c811b 0x86405284eb06b2) (w 0xd9c35c8075042e 0x19e41b58313118a 0x23541678b3f0066 0x39458a81e3072a))) (q (q (w 0xaa03ac02507ca 0x48c03981a1036e 0x5343018a77088e 0x1d640758071057a) (w 0x205c1fc85ff123a 0xb9c1f280d900ea 0x1401681e3072a 0xae01280330022)) (q (w 0x1401685130119 0x57c37a874c80e7 0x85c1ac84e50a12 0x22e407286b90872) (w 0x2a7c46b88c51296 0x1cc40b86790626 0x14012802b162a 0x12ea015c0330022)))) (q (q (q (w 0x1dda039c12b0a82 0x3c55e88a1049a 0xe540ef86d500eb 0x2b1c002802d0a26) (w 0x225c01580330022 0x1405b408d871e 0xac04682e905d6 0xb4289889700ea)) (q (w 0x1d60198011000a 0xf5c330821d0d0d 0xb4412a8cb702c2 0x221426688530066) (w 0x2d3c002802d0982 0x1d40158ac70ec6 0xbac10940758d1a 0x13841ca83910d2a))) (q (q (w 0x19cc520881f101a 0x225c03a800f06ea 0xac0198ac7169e 0x3940d44033800a) (w 0xe541c88b1507ca 0x94015803303c6 0xae29d800e804b 0x14016866f0049)) (q (w 0xce4d7800e804b 0xd8203ac1970021 0xb4413408d851a 0x27e04f802c814b) (w 0x29f205bc1f30059 0x1a41d840bb847a 0x35e02284c880d3 0x1a5a072c30b0805)))))))) (q (q (q (q (q (q (q (w 0x134c1bf40eb8ce6 0x4562c682a6821f 0x3a08cc3110d8d 0x10c007411b8d56) (w 0x49631d800e8087 0x3a095c643001d 0x150c007413d8d5a 0x5c6352800e82bf)) (q (w 0x3a0bcc6a1001d 0x1a9c007417b8d46 0xfe346803e801f 0x153a0bfc68d0d69) (w 0x5ac00841818d1a 0x6260c5801082d7 0x420b3c1670021 0x5bc008418b8322))) (q (q (w 0x63628b801082df 0x4203bc0770021 0x3c400840f581ea 0x6460fd801081e3) (w 0x420cbc1f90021 0x3f400841a183fe 0x3de07b801081fb 0x42038c0710021)) (q (w 0x7bc008406b80d6 0x6be0f68010834b 0x420d8c50d0021 0x80400841b38a2a) (w 0x7360f88010836f 0x420cec19d0021 0x67c008419b8336 0x1e60be80788023)))) (q (q (q (w 0x195203ec17d00f9 0x20820bec1070086 0x1dfa0cfc4cd0326 0x6ec01586f7141e) (w 0x11c40f385ef0b02 0x18bc1e3804283a3 0x77e095817883ab 0x2d4a0f0c1490a3d)) (q (w 0x6c42c341e38dee 0x73404d41e9836e 0x3dc078878483d7 0x9f4574882881e3) (w 0x57c04d41ed8a46 0x6dc23980bc83df 0x16403881750136 0x5ac0b483f90f0a))) (q (q (w 0x208a02cc35f02ce 0xcac19180ed062a 0x7ce0b7819c83e3 0x1e120dec1bd0f09) (w 0x52c24f41f982d6 0x73416141fb8072 0x20ba0ffc65f0b0e 0x5cc38a42018086)) (q (w 0x3fc53c4173802a 0xa2c12b827681ff 0x11c4357890c841f 0x41c0bc42138bde) (w 0x88613e824e8433 0x1e92111c27d02e1 0xb2118c7f919e2 0x2e605c8005800a))))) (q (q (q (q (w 0x68a11ec16b0339 0xedc3ff42479286 0x91e12381fa849b 0x23944c180a90595) (w 0xdb43d1838f034e 0x26a0d3c3130cfe 0x5ac1af424f854a 0x10c08d817884ab)) (q (w 0x13c11183e084b7 0x98601288288447 0x5ea131c2a30ffd 0x13ac3fe427584fa) (w 0x28cc0324285872a 0x14bc47785d10c1e 0x136c40340658a62 0xa2641680311722))) (q (q (w 0x69c1db870f0fd9 0x182418d894f027e 0x1c3c126413f931a 0x1ffa09fc289027e) (w 0x943d583110f22 0x10cc0c287fe834f 0x51c05f875900aa 0x2d3c01287ab167e)) (q (w 0x89414585e70432 0x69c19283230046 0x1ac04d41858086 0x943c887aa834f) (w 0x1ffc1a48218849b 0x129c1c74219849a 0x276c001424d927a 0x8c01287110232)))) (q (q (q (w 0x1bf437188c313ea 0xe579836f0b52 0x2f4c08cc16706bd 0x30ec007812b0136) (w 0x2740f28395015a 0xa8c40b85dd0006 0x2a41264003876e 0x2bcc001838f0722)) (q (w 0xa34038816c8007 0x5bc0b58a770eb2 0x2760d0809a801f 0xe840d282fd073d) (w 0x5b608683368153 0x26a0f2c6af112d 0x20b2144c35f02ce 0x46c44b41e583ca))) (q (q (w 0xa5e0388758851f 0x28e0518a990271 0x1de0c680770345 0xa661d1856f0cb5) (w 0x6440ce81670955 0x2544fa42a7869a 0x2561ca81431186 0xdc406e80e900a5)) (q (w 0x14e0a188c313ea 0x91a06ec1091059 0x91e0a584cf0072 0x20b4155c0830211) (w 0x1c40b381aa855f 0xbfc146875906c2 0xace0d881b314ee 0x6740d1816b052d)))))) (q (q (q (q (q (w 0x34c07b8758852f 0x34c159829681a7 0xc8a069c0d507f2 0x37c27b85030202) (w 0x19b4192868701da 0x943d5801b08fa 0xc4c33c82a30ffe 0x1eac01680d3102e)) (q (w 0xa5a016c2af004a 0x49444b40df87f2 0x2a540158a7702f2 0x148c21d80df102e) (w 0xe40fd85850b16 0x354016814b099e 0xb615780250f56 0x3f43ac40df83ca))) (q (q (w 0x1582076c29701ea 0x3640ce40f7831e 0x9406987aa83cb 0x2af401640d381be) (w 0x37c06988170222 0x121c11281c8805b 0xbf404d86011756 0x6840d287ab1846)) (q (w 0x21ec27d80dd0322 0x205a069c02d105a 0x21ec01680d30d82 0x21ec316882d051e) (w 0x59c04640d3805a 0x9bc0c682fd14ee 0x34c41683a301da 0x6840d2824e811b)))) (q (q (q (w 0x23641683f9011a 0x3e206ec1211059 0xd5c1ac82d3042e 0x36c0ce815d1172) (w 0xc9401184f101b2 0x3743d583230d0e 0x37640b86790626 0xb840bc40df811a)) (q (w 0x89445c860902aa 0x23440b83130646 0x6840d2809b05fa 0x20b4147882d01be) (w 0x5d4162875881bf 0x121c1b0816b0312 0x1ffc1a380a881f3 0xc4c1918325061e))) (q (q (w 0x37c416808d102e 0xfe40078360811b 0xa7c53b828d0292 0x3c13781f2801f) (w 0x3e069882d00ee 0x3d407e83f90eb1 0x34c0168181001e 0x26a007c08d01be)) (q (w 0xe6c0d081a501f2 0x3e046882d001e 0x32dc2de40a981ba 0x404438820f0eda) (w 0x36c45c87ff04fe 0x89427f8023061e 0xc8c3438325167e 0x1eac04d82c90302))))) (q (q (q (q (w 0xe641cd81a1034a 0x205c18980a90322 0x20b4016808d001e 0x6aa007c0df0ce6) (w 0xd843ac81670316 0x1dc53b828d05fe 0x9bc01287ab0072 0xb402883f901da)) (q (w 0x6bc127408d801e 0x1eac04680a9832e 0x98a046c00f004a 0x3c01287ab0696) (w 0x2212069c08d102e 0x22b436440dd939a 0x13410788b910a6 0x2cfc11284ff008a))) (q (q (w 0x1eac01c88c50d0e 0x225c0698679004a 0x144046881704c6 0x98c06e800f005a) (w 0x3c01287ab01a6 0x282016c08d102e 0x23141128ca1028a 0x26c046881704c6)) (q (w 0x1eac0168197035e 0x3e069800f004a 0x21ec3ff83110e4a 0x23608d8a4c805b) (w 0x54a050c191112e 0xf3c13e819b00aa 0x79c20885851286 0x52c0fd8897157a)))) (q (q (q (w 0xb401c80d5099e 0xb419d87fe805b 0xb600780a1105a 0x225c050c0830329) (w 0x34e3d58025105a 0x3c01687ab02ca 0xedc416402d8ffe 0xb43ff80dd8242)) (q (w 0x1eaa069c0d3005b 0x1ffc007802d02ca 0x131c007402d81a6 0x37e0af817a81a7) (w 0xd2c0cb81af0f41 0x20b401680250f56 0x40c121826681db 0x32dc07cc33f067a))) (q (q (w 0x614076804d10a6 0x6c1a58039112e 0x3c41680250f56 0x34e069887b005a) (w 0xa240d083090739 0x1eac09a881714ae 0x3c0698141068e 0x16c43d540d3805a)) (q (w 0x177c194809881db 0x1341f08853112e 0x6c1a580390942 0x9424487ab01aa) (w 0xcb4007882d0412 0x225a026c0d3005a 0x136016804d06c6 0x1340698293001d))))))) (q (q (q (q (q (q (w 0x20b40a080ec8133 0x3c069804d0132 0x10c10c400f805a 0x1360af810e805b) (w 0x221204cca69001d 0x9f43178043060e 0x214c0bd81790a46 0x74440040d3912e)) (q (w 0x34c02e806111da 0x26443d84cf112e 0x25204cc0250f56 0x2af4007809900a6) (w 0xd3448883a480a7 0x4f400780e10f56 0x225c18588c3105a 0x161a029c053105a))) (q (q (w 0x14c3ff409582be 0xb40a780f880a7 0x6c42988970696 0xb602980250f56) (w 0xd1c09e88a3112d 0x14c0168099905a 0x10c12c8758805b 0x56440080410786)) (q (w 0x1d9443d8b9d112e 0xd2c03084d30942 0x3c01287ab0036 0x7da016c02d00a6) (w 0x1c5c1a380d394ae 0xb404c40ed827a 0x1ffc06e802d80a6 0x14c67887aa80a7)))) (q (q (q (w 0x392029c7ff001e 0x22b42f240998c12 0x129414040dd8d92 0x263406e8b4f0952) (w 0x29045ba850709f2 0x943d5801b0696 0x214c029802d001e 0x3dc0e2804881bb)) (q (w 0xc54195843d0d72 0x2dd4192850709f2 0x5043d580e11482 0x3c42980dd105a) (w 0x172a016c053005a 0x56402082570686 0xd2c03089c7112e 0x14c41680250f56))) (q (q (w 0x34c07b4049805a 0x9ac00940d3868e 0x84c11982e3011e 0x34c44b830b0d5e) (w 0xb40248141068e 0xc44b401380a6 0xe41680130ffe 0x276c46582eb0e21)) (q (w 0x4c00787ff0006 0xfc43fe4003905a 0x3a405681a9059e 0x157c1ca88cb0cc6) (w 0x6c5ba86871472 0x940ee87ab0006 0x3c0098501105a 0x2e5c09087aa8007))))) (q (q (q (q (w 0xe0018013001e 0x46415281a70345 0x4e1528288801f 0x176c4a482a90b49) (w 0x49428f402d875e 0xac0d988ed001a 0x11c4003858b02be 0x79c1234007820e)) (q (w 0x360a580d5020e 0x3fa024c0970099 0x141c143404d8246 0x208c03f88b480a7) (w 0x8a41178b3d174e 0x123a029c0530e72 0xebc375802d0a06 0x12043758b73025e))) (q (q (w 0x20c423c85db075e 0x7a40f58586805b 0x48c0958a790056 0x11c402e865d0292) (w 0x1e6c60f88210bde 0x20c40528c15005a 0x62016c003124a 0x1d94016808f820e)) (q (w 0x95c100402d814a 0x1a42598288812f 0x1e1407e806980e2 0xeb433b8823017e) (w 0x894114822f0756 0x255459386831346 0x2b645c880707f2 0x68a069c2550f09)))) (q (q (q (w 0x1ac0db878501fa 0x4641af809b02d6 0x3761fc814b054a 0xc4c33c82831189) (w 0xc06e80f9900e 0x2082016c02d0912 0x17542ed8043046a 0xb206ec1070ba6)) (q (w 0x91a016c00300a6 0x1240f140fd81aa 0x1fba024c4710086 0x40601680031742) (w 0x23b453c81250ca9 0x4460e0802c821f 0x214288850b021d 0x11c40be82f90472))) (q (q (w 0x20c42e980dd0e1e 0x64c4da89591042 0x444080822d033e 0x23c01680030c22) (w 0x7c41148822805b 0x140c4e480af174e 0xc052835309ee 0xf8407d8096810b)) (q (w 0x1260838048811f 0x68a04bc5df0031 0x250c00980af836e 0x3760a582ad093e) (w 0x3207dcba10005 0x214001801900a6 0x5c42918092801b 0x754114822f0dc2)))))) (q (q (q (q (q (w 0x37412489f51186 0x41c04284890f3e 0xc15187990032 0x127a049c00d005a) (w 0x24c266805d03a2 0xa8c042814b055a 0xb40068019020e 0x1e6202ec00300a6)) (q (w 0x3ec02e40938546 0x4c03580ae80bb 0x2be0a58799055a 0x41c03a812b0cb9) (w 0x1c2f78471008a 0x6b43cf8019099a 0x22a003c053015e 0x174c02180af84ae))) (q (q (w 0x1c5d2886b0032 0x214006805d0f2e 0xb40128003005a 0x362888410800f) (w 0x84a016c0830745 0x4f4084405d8256 0x33c45424085800e 0xac0a4812318c2)) (q (w 0x7dc09581710532 0xc2c09e802d010a 0x96c4358007069a 0xad400180070032) (w 0x1c07680070032 0x21612d8018800f 0x2f604d8c510179 0xe4007c0a9001d)))) (q (q (q (w 0x17e02f88068153 0xc040a481250c0d 0x2a40c6826f14f2 0x87c01d40dd8032) (w 0x17bc3768b9d0122 0x17a01dc4d100c2 0x1e6c2ee80a501ba 0x249401040dd80a6)) (q (w 0x182456e40ed814a 0x3b400340fb8abe 0x5ac02d841881db 0x8fc1af801314f2) (w 0xfe405686090582 0x1a0422840ad972e 0x48c237806e8203 0xb0411f801314f2))) (q (q (w 0x2e5c05684f10202 0xb0411f80fe80df 0x2554013864d0856 0x9e4d188f1164e) (w 0x1dfc035818d15d9 0xb0411f801314f2 0x6424480270c12 0x48c57640279042)) (q (w 0x4c53c877f00d6 0x13c4056c2c1047e 0x640378821004e 0x9e5cb8133124a) (w 0x2b40c6826f01fd 0x17542ed84db1042 0x4cc5cb805f004e 0x374076801901ba))))) (q (q (q (q (w 0xf2013c0070006 0x4c43cc403d871a 0x92c0b0853680df 0xac41678869050a) (w 0x8bc0778143007a 0xc443988af31366 0x194c4da88c30452 0x1d4c25487050dca)) (q (w 0x23c420a87670d86 0xe441678388815b 0x12b42a9852b072a 0x2b407780c1066a) (w 0x12a431f86e50e42 0x8bc27f88f11172 0x19941928663136a 0x2442628ba70d0a))) (q (q (w 0x1a2c4d985a50756 0x1e72048c6b30912 0x169405f83ab00d2 0x26cc112822f1046) (w 0x26d41148ba71812 0x1e641fc82ad11e2 0x1a604886b31172 0x2bcc126836f0d99)) (q (w 0xf5c1074091967e 0x4c43f6834b0036 0x148402286cf18de 0xecc11285a30122) (w 0x1a1c4ba86610646 0x182c30480191296 0x1a40808be10c1e 0xb3c0da87fc8037)))) (q (q (q (w 0x276c46588e917c2 0x6c048c50103ba 0x1e6411281308037 0x24430480c70332) (w 0x114034801b0c1e 0x19342d2401b8032 0x13fc27986610cea 0x26d43458685045e)) (q (w 0xf462640698912 0x194c0a187310e22 0x183c3058975167e 0xd2c0ab403d80d2) (w 0x4c4048c7ed1016 0x25d41918225007a 0x1a430480451296 0x1a040bb8520807b))) (q (q (w 0x14c0348489007a 0x1ba01ec0190036 0x894290887d0cf2 0x14c244860904f6) (w 0x11400d8069007a 0x9e200dc0510032 0xac412182010196 0x1b8402185e7017e)) (q (w 0x89411782291186 0xf6244804513ea 0xc8c112800f0121 0x1a2c34284f10cca) (w 0x3e01c803d1172 0x23a01cc0a90fd9 0xe41a5803b139a 0xc8c462897509e2))))))))) (q (q (q (q (q (q (q (q (w 0x114007859f13ea 0x642ed85d50ba6 0x11407d86b2801f 0x77428080190086) (w 0x3e2ea85d3001e 0x8944d8811f04ed 0xd3c29088c313ea 0xe600c8045065a)) (q (w 0x174c01c80af0f2d 0x3c00c85d50086 0x1c00180510036 0x1e0138025004e) (w 0xa007c1030bf5 0x1e003801b9722 0xe82013c0250f2d 0x1fca01cc39f107a))) (q (q (w 0x27201dc79f19e2 0x77c1d1817b0376 0x1a6185803d8236 0x1fe2037c86b0005) (w 0x214003408f8282 0x69404e406f80de 0x63c01e80188123 0x195a003c00700de)) (q (w 0x14c001403d8256 0xa82003c00700df 0x46c01c409d8236 0x24652b80908073) (w 0x1d2054c2030031 0xb8401f40ad87fa 0x3063168006815f 0x31e00381630005)))) (q (q (q (w 0x6c00180530555 0x2d02065c0190d5e 0x13206ec4b10d26 0x1a54317865b03c2) (w 0x12dc291856f0a72 0x6c00384c100e6 0x940ed80f8809b 0x3b600384750006)) (q (w 0x121c17240ef8912 0x1d4121862f01f3 0x208402989eb02c2 0x11d400d8261004a) (w 0xc07780070b1a 0x114339804d01f7 0x136003801f0036 0x78423b82530f05))) (q (q (w 0x1a5407f862f0292 0x12f425b85230a72 0x6c260800d00e6 0x19412f4073800e) (w 0x196c23083f50096 0x8744ff86090c1e 0x58416c862f0c62 0x208402983d713d6)) (q (w 0x1340398261004a 0x12242c685d5003e 0x6c02286730006 0x3e2025c00708ea) (w 0x3b40298075063e 0x1224026c01b0006 0x12c12b801b008a 0xf22039c0190196))))) (q (q (q (q (w 0x130400680ff0a16 0x12c3878073023a 0x3ea006c0cb0032 0x7c2bf8571096e) (w 0x36403b80fe8097 0x9402980a30582 0x148c29c8c1901da 0x130425e84b70206)) (q (w 0x7c33984890036 0x12c001800708ea 0x120c08582fa8097 0xf5c513845f0962) (w 0x2ac423820c80e7 0x1cc29780650952 0x18c410e89ff0c1e 0x5841d983d70c66))) (q (q (w 0x984012882100a6 0x175402580ef06a2 0x19cc00184890b1a 0x12e196800708ea) (w 0x11243c280f50479 0x3b402984dd0296 0xc2608025009a 0x1c23a80450912)) (q (w 0x47412b801b0516 0x64022800d0096 0x2b2006c0cb0036 0x372025c7ef19e2) (w 0x1fbc1eb8161021a 0x1ea026c8211052 0x1fbc188816d0486 0x19600384750516)))) (q (q (q (w 0x194013837307e5 0xf84003847504c2 0x4b41af40658516 0x3b4039c4c1097a) (w 0x210a03bc01f0912 0x26c1d4847700d6 0xd7c1fe816b02ce 0xc025805300e6)) (q (w 0x1c23a80ed09ba 0x6c02280770912 0x40c66f808a8097 0x148c07584bb0c5e) (w 0x12c0138ad506e6 0xa2c26080070ce6 0x94026404b80ee 0x1c23a80030b1a))) (q (q (w 0x64006804b00ca 0x14e43bf400d8196 0x12e2668b6307fe 0x112409483f90751) (w 0xf542df8243068a 0xc440382c10096 0x6c02280530296 0x17bc2668471000e)) (q (w 0xc34885d50b1a 0x12e0038475004a 0x8542978067037d 0x18bc07585bd0d2a) (w 0x1824305860f0cb2 0xffc1d589170b4a 0xc2c685d50082 0x34a026c0070ce6)))))) (q (q (q (q (q (w 0x1374037814b0892 0x20a4026825701da 0x11c400d80450912 0x12c19685ef099a) (w 0x9400c80cb001a 0x12e00380cb08ea 0x14c0188059100d 0x13600180070036)) (q (w 0x45427084350c99 0x196430486830b4a 0xdcc075862f0c62 0x1634339802715aa) (w 0x19600380030baa 0x1142448691009a 0x17bc23883e70036 0x6c037805880cf))) (q (q (w 0x1c3f7864b100e 0x122403240739052 0x9c1b980b080cb 0x1cc032847504c2) (w 0x11c42f7804b00ce 0x11423a800d07ce 0x1c065801b0032 0xc02980fc801b)) (q (w 0x26fc13c4027801a 0x16342ea8917044a 0x2a541af8b248097 0x2f4035852309da) (w 0x5cc0fa809b0b06 0x4fc221850b07fa 0x12c27383a701e6 0xeac1dd83c3009a)))) (q (q (q (w 0x1840ac880107aa 0x133c01384710bde 0xc02280cb001a 0x3600c801b000e) (w 0x68c0ce807103f1 0x1abc14f802c804f 0x12e1b18018805b 0x201a013c0f1004d)) (q (w 0x34403a8031054a 0x1bc00d8003124a 0x1c00680b70196 0x20c0ca887e809b) (w 0x134006806f014a 0x1a026c0c1001b 0x31c0364053931a 0x33436f40658716))) (q (q (w 0xd1c04880f680cf 0x4040bb84a880db 0x19cc02680030c16 0x3427f84f3000e) (w 0x19400d806c809b 0x9406387ee80cb 0x4143fd406f80ca 0x18bc13889f50fe6)) (q (w 0x340bf801b09b2 0x18242ed859f000e 0x2902039c0030032 0x11d40398077809a) (w 0x14c032800700de 0x278c5738bd480df 0x6c410802f0c5e 0x182c3048007001a))))) (q (q (q (q (w 0x1a017c0030c1e 0x1bc2ea807380ee 0x1e12037c0530006 0x17ec3c1812900b6) (w 0x9c4414805f09ba 0x34003801b0006 0x1364317831f00ca 0x194006800702fe)) (q (w 0x1c40de405b8036 0xc9c112814d02aa 0x22405f831701b6 0x182400680070006) (w 0x1212038c01b00ca 0xecc03884750306 0xc402f802f009a 0x1c339817f065a))) (q (q (w 0x34022860f0c16 0x16c2ea858d0036 0x1bc30480650916 0x17543c8401b8006) (w 0x6c012847500e6 0x19403780070006 0x340038bad00a6 0xa003c59b0007)) (q (w 0x17b4001400d8cde 0x961de80028037 0xa017c5eb0005 0x16bc001403188ba) (w 0x14e1e58002809b 0xa02dc15b0005 0x17a4001405f8c3a 0x1be11d800280cb)))) (q (q (q (w 0xa038c6170005 0xa740014073852a 0x22616b800280ef 0xa045cbc30005) (w 0x15540014091846e 0x2ae22780028147 0xa056c0d70005 0x128c00140b18176)) (q (w 0x2ee1ee8002816f 0x1ae205ec75f0005 0x103c0014007800e 0x3061f48002817f) (w 0xa063c29b0005 0x86c001401d803a 0x32e59f81128007 0x62017c02f0031))) (q (q (w 0xe2066c0bf0086 0xf440a64039869a 0x1ca044c08901a7 0x8fc4dd807b07f6) (w 0x5340aa83d1175a 0x314063818f0182 0x1e92039c427001a 0x1cc03dc4c70196)) (q (w 0x79206bcc33001a 0xc44343832509e2 0x18b40c8816f0ff2 0x28a06dc673175a) (w 0x28e06280bd04a2 0x204205ec00d01b5 0x2eb431687f90192 0x2f605e80c9801a))))))) (q (q (q (q (q (q (w 0x1ca000c62d0001 0x21fa039c0d7017a 0x1824006867312de 0x28a05ec0730062) (w 0x3245f7834d0616 0x35c03980bd0482 0x52039c41b084e 0x55401283a7051a)) (q (w 0x31c0c780c10162 0x34c060401587f2 0x28e00680c7031e 0x45a00ac073002a) (w 0x3040aa80250c0a 0x2ec17180c7031e 0x54039825d0932 0x13ec41b40158146))) (q (q (w 0x182402d806f13fe 0x4039800d002a 0x3403d4001801a 0x36415340158002) (w 0x2eb4520832509e2 0x3431687f90622 0x600080c9002a 0x56006862d0149)) (q (w 0x2dc00c40018002 0x6000808480df 0x842012c0250099 0x20406881970166) (w 0x1d944a588070026 0x1c9427d80c5018e 0x1443f78311014a 0x2c32000c001001a)))) (q (q (q (w 0x10c02783d50066 0x20c0ca80188067 0x162027c001009b 0x2e418283110e4a) (w 0x9a039c00d014a 0x1cc06a81c109ba 0x9e006809f182a 0x201c1bd81c10185)) (q (w 0x13c04f87ef004e 0x214013c00d0002 0x9f419c808680e7 0x16600280588103) (w 0x1643d380330031 0x340528081018a 0xce00680a5098e 0xcc024c0490031))) (q (q (w 0x29d4049879a8067 0x34182800d014a 0x1cc01980491912 0x1c92013c001004e) (w 0xa4406040338a4a 0x5a40b3801107a2 0x1c92008c00d01a2 0x27c024c7ef0622)) (q (w 0x3402780a500de 0x41c111404f804e 0x9c02780190086 0x197a013c001018a) (w 0x1abc238829f0062 0x2ebc46140438032 0x2b3c3fc80a9009f 0x60138001001a))))) (q (q (q (q (w 0x40528a690fdd 0x6006809f004e 0x29202cc0310111 0x1be534800d010a) (w 0x1bc00687650ff1 0x1ca4000c001004e 0x291200ac015004f 0x2ec1ea8261001e)) (q (w 0x29423a8257012e 0x12ca007c001001a 0x73403a82dd0052 0x2fc0628011018e) (w 0x235c403800f04ae 0x305423a80e7098e 0x2e40008027014a 0x292007c015001a))) (q (q (w 0x340078027159e 0x4627e8136801f 0x1e4400780cd0001 0x33c44140018002) (w 0x31c152801307f2 0x3e000801b031e 0x31c00d805b0049 0x1e94065800e8027)) (q (w 0x282c0338358802b 0x114c12282170386 0x2c5401184ff000e 0x235c4a58379167e) (w 0x544088d110cf2 0x1e9406587f90622 0x32c03640078002 0x1e00680070f4a)))) (q (q (q (w 0x1ea007c06d001d 0x3e00780070912 0x13ec4a580210f31 0x3c003818f0716) (w 0x26a003c007098e 0x280a007c563007a 0x1c00ac0190322 0x6e00d8042800f)) (q (w 0xaa011c03101c9 0x17c2c38837131a 0x1abc30488ed00e2 0x9600680e508e2) (w 0x6c01980830032 0x42003c0070096 0x1712008c007001a 0x23c00c89f50616))) (q (q (w 0x6200dc34d0c5a 0x44006801b0072 0x4404c898c8023 0x4f413a401b8032) (w 0x7dc01240278022 0x96008887f00ba 0x1f42c3820703dd 0x39404581f700be)) (q (w 0x8c09e800700ba 0xe2c093801108e2 0x401280270082 0x1e00c801b001a) (w 0x1ac0e7806304f1 0x31c0a6805302aa 0xc2c00380310156 0xbc02c40118002)))))) (q (q (q (q (q (w 0x63c00dc0c70032 0x5403d4023800e 0x560068bad0046 0x15a012c4890045) (w 0x2ac018827707a2 0x64017830b018e 0x9e0008007069a 0x6401780110045)) (q (w 0x4400681368023 0x641a3809c8023 0x4601280150022 0x8e00c801500d1) (w 0x2dd451c80e9028d 0x440118501167e 0x2d409587408023 0xd34017830b011a))) (q (q (w 0x64000811b000e 0x440a08011002a 0x50400680268023 0x64008802c802b) (w 0x230c23b826c8047 0x1c3cf80e1015a 0x2c03c40258d5e 0x73c17180cf030e)) (q (w 0x11c03b8279068e 0xeac230847707ee 0x2b406386570006 0xc4357802f0156) (w 0x2e2ec8001053e 0x8c0088019004a 0x2c42740258002 0x640088007004a)))) (q (q (q (w 0x2e00a80010046 0x1a5c27081b50409 0x182432b862f0d2a 0x1a1c4c68b4f0872) (w 0xc2c00886af0ce6 0x2e0058019005e 0x99200ac1d3156d 0x441b1800d009e)) (q (w 0x2c25080190046 0x58433483248047 0x43cb87f301c2 0x89c03f86c4804b) (w 0xc444fa88c30e4a 0x26343098b4f1482 0x9426386c4804f 0x18bc34a852f004e))) (q (q (w 0x2d3c30486130cae 0x1c339898d1482 0xbc18583630d5e 0x8c00580190022) (w 0x3a005c0110152 0xbc056847701be 0x440058031027a 0xec050400f8032)) (q (w 0x1e92011c011000e 0x963b28cf1001a 0x19a418a822b05e1 0x3841eb83250656) (w 0x943cb87fb162a 0x8c2012c0010bb2 0x1343b280250442 0x3c003801f0046))))) (q (q (q (q (w 0x400c80110016 0x2a400c801106c6 0x11401040078022 0x121c03a400b8196) (w 0x31c02280d102aa 0x131c46b88070062 0x2e4073800b159e 0x1c23a800d014a)) (q (w 0xeac4c2400b8032 0x3405288310156 0xb0a007c0070f36 0x11c43d481ff02be) (w 0x46083803100ca 0xbe437b80750129 0x1e6c065800e8043 0x41c0104023800e))) (q (q (w 0x72c03a82728043 0x1c407f812b0056 0x8432f80030cba 0x1c005810708e2) (w 0x7f40f68a368007 0x41c0528c150006 0xbc00080070016 0x1c4188023001a)) (q (w 0x33c410587ee8007 0x1bdc0af85870372 0x11c400581070f36 0x75a010c007182a) (w 0x1e6c010865f0c12 0x294282800b020e 0x86003847100ca 0x16ec2df82d90b51)))) (q (q (q (w 0x4ec09c83eb038e 0x199c32984bf0206 0x29c24886130c1a 0xcc413e8015092a) (w 0x7c2ec89d703b2 0x38c282802103fa 0x3405280230006 0x20c43cd800b001e)) (q (w 0x3182001c0070002 0x19540d881b3024a 0xc4238801100ca 0x6a005c00b020e) (w 0x131c245800b008a 0x340288005014a 0x2943b280070006 0x292001c007001a))) (q (q (w 0x1774002c00d000e 0xd402b82788017 0xc00080c700aa 0xfc030801c801f) (w 0xc20d8427079a 0x2ba008c00d0002 0xf441e68187083a 0x5a000c00d0002)) (q (w 0x4400080130122 0xdc0568659020e 0x2ac005800f074e 0xc401780c7008a) (w 0xe9a000c00d0032 0x2ac1a5845b02a2 0x4001802f008a 0x131c00240018032)))))))) (q (q (w 0x352000c001001f 0xc02280d10eca 0x1400c8049000a 0x40058269000e) (w 0x3404f40038006 0x2ac01b80ac800b 0x640028107001a 0xc02880010012)) (w 0xf001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h94 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475420 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,Z799,Z1866,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z306 7),Z4139,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,(R u57 Z2074 57),(R u62 Z3166 62)⟩,⟨(R Z490 u90 90),(R u84 Z1221 84),(R u62 Z2345 62),Z3495⟩,⟨Z665,Z1571,Z2482,Z3919⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),(R u101 Z1896 101),Z2795⟩,⟨(R u7 Z337 7),Z1076,Z2170,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z526,(R u26 Z1296 26),(R Z2381 u126 126),Z3612⟩,⟨(R Z703 u94 94),(R (R Z1655 u94 94) u95 95),Z2557,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z915 u90 90),(R u101 Z1936 101),Z2839⟩,⟨(R u1 Z389 1),Z1125,Z2250,Z3322⟩,⟨Z573,(R (R Z1391 u89 89) u123 123),Z2415,Z3697⟩,⟨(R u71 Z749 71),Z1752,(R (R Z2619 u59 59) u179 179),Z3970⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4117,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z999 84),Z2011,(R u57 Z2923 57)⟩,⟨(R u26 Z452 26),(R u71 Z1171 71),(R u37 Z2278 37),Z3412⟩,⟨(R Z623 u5 5),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2462,Z3820⟩,⟨Z776,Z1813,(R u84 Z2677 84),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,Z803,Z1870,Z2753⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4143 u56 56),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1049 u5 5),Z2117,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z499,(R u84 Z1225 84),Z2351,Z3506⟩,⟨Z679,Z1579,Z2486,Z3926⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z873 26),(R u101 (R Z1904 u69 69) 101),(R Z2803 u126 126)⟩,⟨(R u7 Z342 7),Z1089,Z2188,Z3298⟩,⟨Z535,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2388,Z3641⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨Z156,Z4103,Z156,Z156⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1940 101),Z2890⟩,⟨(R u1 Z398 1),Z1129,Z2256,Z3328⟩,⟨Z580,Z1426,Z2427,Z3745⟩,⟨Z761,Z1757,(R (R Z2641 u113 113) u123 123),Z3974⟩⟩,⟨⟨⟨Z285,Z4121,Z285,Z285⟩,(R u84 Z1004 84),(R Z2034 u56 56),(R u57 Z2927 57)⟩,⟨(R u26 Z457 26),Z1184,(R u101 Z2304 101),Z3425⟩,⟨Z629,Z1555,Z2467,Z3825⟩,⟨Z780,Z1819,Z2685,(R Z4013 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z809,(R u37 Z1880 37),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z322 71),(R Z4149 u56 56),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3227⟩,⟨Z512,(R u57 (R u26 Z1239 26) 57),Z2366,Z3545⟩,⟨Z687,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4075 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z887 u20 20),(R u37 Z1908 37),Z2817⟩,⟨(R u71 Z362 71),Z1105,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3311 u124 124) u126 126)⟩,⟨Z545,Z1358,Z2401,Z3661⟩,⟨(R u7 Z722 7),Z1727,Z2594,Z3959⟩⟩,⟨⟨⟨Z178,Z4107,Z178,Z178⟩,(R u84 Z947 84),(R u37 (R u7 Z1962 7) 37),Z2903⟩,⟨(R u65 Z415 65),(R u7 Z1139 7),Z2264,Z3359⟩,⟨Z593,Z1447,Z2437,Z3753⟩,⟨Z768,Z1762,(R (R Z2646 u113 113) u123 123),Z4000⟩⟩,⟨⟨⟨Z290,(R Z4125 u56 56),Z290,Z290⟩,(R u84 Z1011 84),Z2054,(R (R (R u122 (R Z2998 u90 90) 122) u124 124) u126 126)⟩,⟨Z467,(R u84 Z1209 84),Z2329,Z3445⟩,⟨Z637,Z1559,Z2471,Z3896⟩,⟨Z788,(R (R Z1839 u44 44) u164 164),Z2700,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z821 1),(R u101 Z1890 101),Z2783⟩,⟨⟨(R u71 Z331 71),Z4157,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u122 Z2157 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z520,(R u57 Z1248 57),(R Z2376 u126 126),Z3551⟩,⟨(R Z699 u94 94),Z1651,(R Z2511 u33 33),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z902 84),(R u37 Z1913 37),Z2833⟩,⟨(R u71 Z369 71),Z1112,(R Z2218 u105 105),Z3317⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3668⟩,⟨(R u71 Z736 71),(R Z1737 u33 33),Z2613,Z3965⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4113,(R u84 Z183 84),(R u84 Z183 84)⟩,Z958,(R u101 (R u71 Z1988 71) 101),Z2908⟩,⟨Z440,(R u7 Z1148 7),(R Z2273 u124 124),Z3385⟩,⟨Z597,(R (R Z1472 u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩,⟨Z772,(R (R Z1787 u3 3) u33 33),(R u60 Z2655 60),Z4005⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4133,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1019 84),Z2059,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z479,(R u84 Z1215 84),(R u62 Z2339 62),Z3472⟩,⟨(R Z647 u69 69),Z1565,Z2477,Z3908⟩,⟨Z795,Z1846,(R u37 Z2712 37),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,Z800,Z1867,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z314 7),Z4140,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1028,(R u57 Z2076 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z493,Z1222,(R u62 Z2346 62),Z3500⟩,⟨(R (R Z673 u30 30) u142 142),Z1572,Z2483,Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z859 u89 89) u113 113),(R u101 Z1898 101),Z2798⟩,⟨(R u7 Z339 7),Z1080,Z2181,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z529,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2382,Z3613⟩,⟨(R Z704 u94 94),(R (R Z1656 u94 94) u95 95),Z2560,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R u101 Z1937 101),Z2841⟩,⟨(R u1 Z392 1),(R Z1126 u94 94),Z2251,Z3324⟩,⟨Z576,(R (R Z1392 u95 95) u123 123),Z2418,Z3701⟩,⟨(R Z754 u95 95),Z1753,(R (R Z2620 u59 59) u179 179),Z3971⟩⟩,⟨⟨⟨Z189,Z4118,Z189,Z189⟩,(R u84 Z1000 84),Z2022,(R u57 Z2924 57)⟩,⟨Z453,(R u71 Z1174 71),(R u37 Z2281 37),Z3413⟩,⟨(R Z625 u5 5),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2463,Z3821⟩,⟨Z777,Z1814,Z2679,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,Z804,(R u37 Z1873 37),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z319 71),Z4146,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,Z2124,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z500,(R u84 Z1226 84),Z2356,Z3519⟩,⟨Z680,Z1606,Z2487,Z3928⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z881 26),Z1905,(R Z2804 u126 126)⟩,⟨(R u7 Z343 7),(R (R Z1097 u30 30) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3299⟩,⟨Z538,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2389,Z3644⟩,⟨(R u7 Z713 7),Z1712,(R (R Z2567 u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1941 101),Z2893⟩,⟨(R u1 Z401 1),(R u7 Z1132 7),Z2258,Z3351⟩,⟨Z581,(R u84 Z1428 84),Z2430,Z3746⟩,⟨Z762,Z1758,(R (R Z2642 u113 113) u123 123),Z3975⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,(R u84 Z1005 84),Z2049,(R u57 Z2928 57)⟩,⟨(R u26 Z459 26),Z1196,(R u101 Z2311 101),Z3427⟩,⟨Z631,Z1556,Z2468,Z3854⟩,⟨Z782,Z1822,(R u84 Z2686 84),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,(R u37 Z1885 37),(R u62 Z2773 62)⟩,⟨⟨(R u71 Z327 71),Z4152,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3231⟩,⟨(R Z514 u3 3),(R u57 (R u26 Z1242 26) 57),Z2368,Z3547⟩,⟨Z691,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z891 84),(R u37 Z1909 37),Z2824⟩,⟨(R u71 Z365 71),Z1106,Z2201,(R (R Z3312 u124 124) u126 126)⟩,⟨Z546,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2404,Z3663⟩,⟨(R u7 Z723 7),Z1728,Z2600,Z3961⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4108,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z948 84),(R u37 (R u7 Z1971 7) 37),Z2904⟩,⟨(R u65 Z418 65),(R u7 Z1143 7),Z2267,Z3372⟩,⟨Z594,(R (R Z1468 u30 30) u157 157),Z2439,Z3754⟩,⟨Z769,Z1763,Z2647,Z4001⟩⟩,⟨⟨⟨Z291,Z4130,Z291,Z291⟩,(R u84 Z1016 84),Z2055,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z470,Z1210,(R u62 Z2332 62),Z3446⟩,⟨Z638,Z1560,Z2473,Z3898⟩,⟨Z790,(R (R Z1842 u44 44) u164 164),(R u37 Z2703 37),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4061 u56 56),Z35,Z35⟩,(R u1 Z823 1),(R u101 Z1891 101),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4158 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1067,(R u122 Z2159 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z522,(R u57 Z1250 57),(R Z2378 u126 126),Z3608⟩,⟨Z700,Z1652,Z2541,Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z903 84),(R u101 Z1932 101),Z2834⟩,⟨(R u71 Z370 71),Z1118,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1388 u89 89) u95 95),Z2411,Z3670⟩,⟨(R u71 Z740 71),Z1749,(R (R Z2615 u59 59) u179 179),Z3967⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4114,(R u84 Z184 84),(R u84 Z184 84)⟩,Z961,(R u101 (R u71 Z1997 71) 101),Z2909⟩,⟨(R u26 Z443 26),(R u7 Z1149 7),(R Z2274 u124 124),Z3386⟩,⟨Z598,(R (R (R Z1494 u89 89) u94 94) u95 95),(R (R Z2459 u64 64) u176 176),Z3810⟩,⟨Z773,(R (R Z1788 u3 3) u33 33),(R u60 Z2661 60),Z4006⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1020 84),Z2061,(R u57 Z3116 57)⟩,⟨Z481,Z1217,(R u62 Z2341 62),Z3488⟩,⟨(R Z651 u69 69),Z1566,Z2478,Z3910⟩,⟨Z796,Z1848,(R u37 Z2714 37),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4049,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z801,Z1868,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z315 7),Z4141,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R u57 Z2080 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z496,Z1223,(R u62 Z2348 62),Z3501⟩,⟨(R (R Z675 u30 30) u142 142),Z1574,Z2484,Z3922⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4069,(R u1 Z44 1),(R u1 Z44 1)⟩,Z864,(R u101 Z1899 101),(R Z2800 u126 126)⟩,⟨(R u7 Z340 7),Z1083,Z2183,(R (R Z3262 u95 95) u123 123)⟩,⟨Z531,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2383,Z3632⟩,⟨Z705,(R Z1657 u95 95),(R (R Z2562 u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4096 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u101 Z1938 101),Z2855⟩,⟨(R u1 Z395 1),(R Z1127 u94 94),Z2253,Z3325⟩,⟨Z577,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2420,Z3703⟩,⟨Z758,Z1754,Z2626,Z3972⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1001 84),Z2026,(R u57 Z2925 57)⟩,⟨(R u26 Z454 26),(R Z1177 u95 95),(R u37 Z2285 37),Z3415⟩,⟨Z626,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2465,Z3823⟩,⟨Z778,Z1817,(R u84 Z2680 84),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,Z806,(R u37 Z1875 37),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z320 71),Z4147,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,Z2126,Z3211⟩,⟨Z503,(R u84 Z1227 84),Z2359,Z3524⟩,⟨Z682,Z1614,(R u57 Z2490 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z882 26),(R u37 Z1906 37),(R Z2805 u126 126)⟩,⟨(R u7 Z344 7),(R (R Z1102 u30 30) u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨Z540,Z1341,Z2392,Z3645⟩,⟨(R u7 Z714 7),Z1724,Z2586,Z3955⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4105,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z944 84),Z1957,Z2897⟩,⟨(R u1 Z402 1),(R u7 Z1135 7),Z2260,Z3352⟩,⟨Z588,(R u84 Z1437 84),Z2432,Z3749⟩,⟨Z764,Z1760,(R Z2643 u113 113),(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,(R u84 Z1006 84),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u26 Z460 26),(R (R Z1205 u20 20) u56 56),(R u101 Z2317 101),Z3430⟩,⟨Z632,Z1557,Z2469,Z3866⟩,⟨Z785,Z1830,(R u84 Z2689 84),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z814 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z515 u3 3),(R u57 (R u26 Z1244 26) 57),Z2370,Z3548⟩,⟨Z693,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z894 84),(R u37 Z1910 37),(R Z2829 u56 56)⟩,⟨(R u71 Z367 71),Z1108,Z2214,(R (R Z3313 u124 124) u126 126)⟩,⟨Z547,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2406,Z3665⟩,⟨(R u7 Z725 7),(R Z1734 u33 33),Z2606,Z3963⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4109,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z950 84),(R u37 (R u7 Z1973 7) 37),Z2906⟩,⟨(R u65 Z424 65),(R u7 Z1145 7),(R Z2270 u124 124),Z3382⟩,⟨Z595,(R (R Z1469 u30 30) u157 157),Z2450,Z3756⟩,⟨Z770,Z1765,(R u60 Z2649 60),Z4002⟩⟩,⟨⟨⟨Z292,Z4131,Z292,Z292⟩,(R u84 Z1017 84),Z2056,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z473,Z1212,Z2333,Z3449⟩,⟨Z641,Z1562,Z2475,Z3902⟩,⟨Z791,(R (R Z1843 u44 44) u164 164),(R u37 Z2706 37),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z833 u145 145),(R u101 Z1892 101),Z2791⟩,⟨⟨Z334,Z4161,Z334,Z334⟩,(R Z1072 u69 69),Z2161,Z3245⟩,⟨Z523,(R u57 Z1251 57),(R Z2379 u126 126),Z3609⟩,⟨(R Z701 u94 94),(R (R Z1653 u94 94) u95 95),Z2548,Z3947⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R u84 Z906 84),(R u101 Z1933 101),Z2836⟩,⟨Z386,(R Z1123 u94 94),(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1389 u89 89) u95 95) u123 123),Z2412,Z3689⟩,⟨(R u71 Z742 71),Z1750,(R (R Z2616 u59 59) u179 179),Z3968⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,Z969,(R u101 (R u71 Z1999 71) 101),Z2910⟩,⟨(R u26 Z446 26),(R u71 Z1165 71),(R Z2275 u124 124),Z3388⟩,⟨Z599,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩,⟨Z774,(R (R Z1791 u3 3) u33 33),Z2674,Z4007⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1021 84),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z484,(R u84 Z1219 84),Z2342,Z3489⟩,⟨Z652,Z1568,Z2479,Z3914⟩,⟨Z797,Z1852,(R u37 Z2716 37),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,Z802,Z1869,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z316 7),Z4142,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1047 u5 5),(R Z2086 u33 33),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z497,Z1224,(R u62 Z2349 62),Z3505⟩,⟨(R (R Z676 u30 30) u142 142),Z1577,Z2485,Z3924⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z869 26),(R u101 Z1901 101),(R Z2801 u126 126)⟩,⟨(R u7 Z341 7),Z1088,Z2185,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z532,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2385,Z3635⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,Z935,(R u101 Z1939 101),Z2858⟩,⟨(R u1 Z396 1),(R Z1128 u94 94),Z2254,Z3327⟩,⟨Z579,(R u84 Z1425 84),Z2424,Z3742⟩,⟨Z759,Z1756,Z2639,Z3973⟩⟩,⟨⟨⟨Z284,Z4120,Z284,Z284⟩,(R u84 Z1002 84),Z2029,(R u57 Z2926 57)⟩,⟨(R u26 Z456 26),Z1182,(R u37 Z2291 37),Z3424⟩,⟨Z628,Z1554,Z2466,Z3824⟩,⟨Z779,Z1818,(R u84 Z2683 84),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R u37 Z1879 37),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1053,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3226⟩,⟨Z509,Z1228,Z2362,Z3525⟩,⟨Z683,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z884 26),(R u37 Z1907 37),Z2806⟩,⟨(R u71 Z361 71),Z1103,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3310⟩,⟨Z541,Z1353,Z2394,Z3651⟩,⟨(R u7 Z716 7),Z1726,(R Z2590 u113 113),(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4106,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z945 84),Z1958,Z2900⟩,⟨(R Z410 u137 137),(R u7 Z1137 7),Z2262,Z3353⟩,⟨Z592,(R (R Z1443 u90 90) u124 124),Z2435,Z3752⟩,⟨Z765,Z1761,(R (R Z2644 u113 113) u123 123),Z3979⟩⟩,⟨⟨⟨Z289,(R Z4124 u56 56),Z289,Z289⟩,(R u84 Z1008 84),Z2053,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z462,(R Z1206 u56 56),(R (R Z2325 u105 105) u125 125),Z3443⟩,⟨Z635,Z1558,Z2470,Z3868⟩,⟨Z787,Z1831,(R u84 Z2692 84),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z817 1),(R u101 Z1889 101),Z2780⟩,⟨⟨(R u71 Z330 71),(R Z4154 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,Z2154,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z519 u3 3),(R u57 (R u26 Z1245 26) 57),Z2373,Z3550⟩,⟨Z696,Z1650,(R u57 Z2506 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,Z897,(R u37 Z1911 37),(R Z2830 u56 56)⟩,⟨(R u71 Z368 71),Z1109,(R (R Z2217 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨Z557,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2408,Z3666⟩,⟨(R u71 Z733 71),(R Z1735 u33 33),Z2607,Z3964⟩⟩,⟨⟨⟨Z182,(R Z4110 u56 56),Z182,Z182⟩,(R u84 Z952 84),(R u37 (R u7 Z1974 7) 37),Z2907⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1146 7),(R Z2272 u124 124),Z3384⟩,⟨Z596,(R (R Z1470 u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z771,Z1773,Z2650,Z4004⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,(R u84 Z1018 84),Z2057,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z477,(R u84 Z1213 84),(R u62 Z2335 62),Z3469⟩,⟨Z644,Z1563,Z2476,Z3906⟩,⟨Z794,(R (R Z1844 u44 44) u164 164),(R u37 Z2710 37),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),(R u101 Z1895 101),Z2792⟩,⟨⟨(R u7 Z336 7),(R Z4164 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),(R Z2165 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨Z525,(R u57 Z1253 57),(R Z2380 u126 126),Z3610⟩,⟨(R Z702 u94 94),(R (R Z1654 u94 94) u95 95),Z2554,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z909,(R u101 Z1934 101),Z2837⟩,⟨Z387,(R Z1124 u94 94),(R (R Z2222 u105 105) u123 123),Z3321⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2414,Z3696⟩,⟨(R u71 Z746 71),Z1751,(R (R Z2618 u59 59) u179 179),Z3969⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4116,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z997 84),(R u101 (R u71 Z2000 71) 101),Z2911⟩,⟨(R u26 Z450 26),(R u71 Z1167 71),Z2276,Z3390⟩,⟨(R Z621 u5 5),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨Z775,Z1799,Z2676,Z4008⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4136 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1022 84),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R Z487 u90 90),(R u84 Z1220 84),(R u62 Z2343 62),Z3491⟩,⟨Z653,Z1569,Z2480,Z3916⟩,⟨Z798,Z1865,(R u37 Z2719 37),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
