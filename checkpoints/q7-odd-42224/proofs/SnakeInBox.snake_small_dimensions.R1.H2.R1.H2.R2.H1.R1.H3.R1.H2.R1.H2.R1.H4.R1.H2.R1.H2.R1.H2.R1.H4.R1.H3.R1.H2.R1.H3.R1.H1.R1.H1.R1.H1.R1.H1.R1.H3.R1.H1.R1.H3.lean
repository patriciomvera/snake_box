import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 14362001487) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288702993) (lf 68725718556749) (lf 1148555359906676926)) (node (lf 47830433718291) (lf 106115691405471) (lf 7181492323) (lf 3457325)) (node (lf 1318945) (lf 1794253) (lf 68726792478821) (lf 3539301)) (node (lf 89462576903014139050622984) (lf 119311307415701) (lf 7986798679) (lf 126454038577176))) (node (node (node (lf 2751602697) (lf 126458065109076) (lf 2751602697) (lf 2751602697)) (lf 3959840787) (lf 1826911) (lf 3227907)) (node (lf 31338296188949) (lf 35737953509409) (lf 130307766132901) (lf 3547567)) (node (lf 53330676293649) (lf 100344827939109294114897932) (lf 139104127590605) (lf 3457393)) (node (lf 1044931881915941000) (lf 119311441748119) (lf 17114833147) (lf 138549740404776))) (node (node (node (lf 1433745) (lf 16644866148) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 140202833862815) (lf 3244303)) (node (lf 972865490711117960) (lf 1153027620096835744) (lf 131407277777063) (lf 3260747)) (node (lf 3422871587) (lf 663629) (lf 69826438291503) (lf 3359103)) (node (lf 11068532859376786292748) (lf 136903762026649) (lf 141304224768237) (lf 12482797626))) (node (node (lf 14026940553) (lf 16980123837) (lf 141302345490653) (lf 3326235)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 7449976939) (lf 3211615)) (node (lf 15369347237) (lf 14698586323) (lf 974947) (lf 15301640199)) (node (lf 12819243183) (lf 14967070931) (lf 69826975096895) (lf 123158187999296)))) (node (node (node (node (lf 1220749) (lf 15301640271) (lf 1220749) (lf 1220749)) (lf 4362477585) (lf 123709890978005) (lf 141304358969569)) (node (lf 10671562903) (lf 17114341567) (lf 15772475619) (lf 3277113)) (node (lf 35736342749209) (lf 1925339) (lf 7315693645) (lf 3457383)) (node (lf 10920724719606218145800) (lf 972894631594852500) (lf 17181909208) (lf 94569274638376))) (node (node (node (lf 11342651529) (lf 123159664394326) (lf 11342651529) (lf 11342651529)) (lf 1540244) (lf 69825498701911) (lf 3326211)) (node (lf 10330428900450345598996) (lf 1441187619047604256) (lf 1044961022799544484) (lf 3211591)) (node (lf 106113677861009) (lf 15906611405) (lf 1135037413930598572) (lf 3359091)) (node (lf 58827831877675) (lf 999917878962176198) (lf 17114816747) (lf 11543273516))) (node (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 138001528627387) (lf 9371950412022486253726) (lf 3391763)) (node (lf 6107389979) (lf 811075) (lf 1071984270166999206) (lf 3391829)) (node (lf 24741763391523) (lf 663569) (lf 1076488969238724782) (lf 3473791)) (node (lf 130304812884109) (lf 1117015867454554264) (lf 141304224653533) (lf 117660227125306))) (node (node (lf 1812127763) (lf 1564735) (lf 141302345490593) (lf 3359011)) (node (lf 6375596055) (lf 4765294601) (lf 16040960235) (lf 3375457)) (node (lf 56628003282983) (lf 51132995624981) (lf 1007699) (lf 17046683655)) (node (lf 12819226791) (lf 53332555817045) (lf 14093884496544902398014) (lf 138551351017536)))) (node (node (node (node (lf 1613989) (lf 2031823) (lf 1613989) (lf 1613989)) (lf 97318390276241) (lf 139103322218709) (lf 141304224751809)) (node (lf 117658348617879) (lf 17114325179) (lf 1603340847750594628) (lf 3326271)) (node (lf 4362346521) (lf 6241787981) (lf 7315497005) (lf 3457387)) (node (lf 128104447402149) (lf 52232641372183) (lf 8523849851) (lf 11274936360))) (node (node (node (lf 5167751181) (lf 138552827412566) (lf 5167751181) (lf 5167751181)) (lf 12819161239) (lf 52232909938719) (lf 3482023)) (node (lf 119307280507029) (lf 141300197744829) (lf 61029808136231) (lf 3408201)) (node (lf 864779649745617040) (lf 778319) (lf 1957999) (lf 3219847)) (node (lf 102816082665643) (lf 123709622509781) (lf 16846119099) (lf 117659287601196))) (node (node (node (lf 5435957261) (lf 139654889193596) (lf 5435957261) (lf 5435957261)) (lf 1126003273486385306) (lf 53332555735073) (lf 3326231)) (node (lf 2214764557) (lf 6778691653) (lf 136904835916005) (lf 3539285)) (node (lf 1315075283132653602) (lf 114912791199888) (lf 7449747505) (lf 11274616839)) (node (lf 4228259887) (lf 8255152219) (lf 1153060609606910172) (lf 16644522042))) (node (node (lf 46730922074131) (lf 69823350956079) (lf 8302034753247350751392) (lf 3375401)) (node (lf 12819112095) (lf 180324605132808) (lf 16040943843) (lf 3490145)) (node (lf 11745435815) (lf 1531274456545771540) (lf 679987) (lf 105563317338136)) (node (lf 3288719405) (lf 6241869909) (lf 141304358887647) (lf 14362001475)))) (node (node (node (node (lf 581639) (lf 17047347326) (lf 581639) (lf 581639)) (lf 797232803100295312) (lf 1135030266232520916) (lf 1157564759124213952)) (node (lf 31337759301653) (lf 1581121) (lf 1603340847750348836) (lf 3440961)) (node (lf 6510092321) (lf 7315497029) (lf 68726792233005) (lf 3342703)) (node (lf 792726454291169416) (lf 12618104419007622332438) (lf 8523833451) (lf 123156577386536))) (node (node (node (lf 647199) (lf 16644833376) (lf 647199) (lf 647199)) (lf 1360022) (lf 105785658223678075989245982) (lf 3178765)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 13208400242012120989734) (lf 3539273)) (node (lf 1008911880453030032) (lf 1827023) (lf 8523735143) (lf 3441021)) (node (lf 1417261) (lf 123709622509721) (lf 208915598884956) (lf 16644407340))) (node (node (lf 5436219409) (lf 12685107373) (lf 12986944728738600452128) (lf 3473689)) (node (lf 1279072873855795220) (lf 15369609413) (lf 136355080093924) (lf 3473751)) (node (lf 1384613) (lf 5704933395) (lf 1657385143260282928) (lf 1695751)) (node (lf 4228243495) (lf 14967087323) (lf 1153060608667254972) (lf 12885549120))) (node (node (lf 14295441557) (lf 11732696719620923834398) (lf 1859683) (lf 3506473)) (node (lf 14966579355) (lf 745551) (lf 1941613) (lf 3391845)) (node (lf 1384489) (lf 121510599237843) (lf 1859795) (lf 116558433779736)) (node (lf 35737416605737) (lf 6510321749) (lf 1153061709118554334) (lf 16912449603))))) (node (node (node (node (node (lf 1220745) (lf 14362992726) (lf 1220745) (lf 1220745)) (lf 35737416572945) (lf 6241820749) (lf 141304359002361)) (node (lf 47830836387863) (lf 140200686117051) (lf 6913024035) (lf 3522861)) (node (lf 2214846489) (lf 1925325) (lf 59930565189677) (lf 3359079)) (node (lf 10920724719606218145828) (lf 121510330671253) (lf 141303956185305) (lf 16644243480))) (node (node (node (lf 2751668233) (lf 16644735060) (lf 2751668233) (lf 2751668233)) (lf 12684927125) (lf 53332690034775) (lf 3252619)) (node (lf 31338296188937) (lf 11806208975238511067168) (lf 128108474179749) (lf 3178821)) (node (lf 106113677910169) (lf 14027432133) (lf 139104127590573) (lf 3482023)) (node (lf 1400875) (lf 122610110881943) (lf 16980599019) (lf 139649252048936))) (node (node (node (lf 1695889) (lf 138553766936676) (lf 1695889) (lf 1695889)) (lf 11585104751532957909034) (lf 140202699612375) (lf 3260687)) (node (lf 1269787) (lf 565315) (lf 128108608413863) (lf 3342667)) (node (lf 3422904355) (lf 6510223437) (lf 110621361574202983892762670) (lf 3383707)) (node (lf 11068532859376786243596) (lf 136904298930329) (lf 141304224768221) (lf 12482895930))) (node (node (lf 11879587985) (lf 139101174472877) (lf 123710025212065) (lf 3391773)) (node (lf 4228112411) (lf 14362984647) (lf 7315742763) (lf 3277151)) (node (lf 1876133) (lf 14698602707) (lf 974931) (lf 15435874311)) (node (lf 16040468655) (lf 16846151899) (lf 69826438225983) (lf 125357211287616)))) (node (node (node (node (lf 1351821) (lf 15302516836) (lf 1351821) (lf 1351821)) (lf 106114751783085) (lf 139103322218715) (lf 141304358969537)) (node (lf 118208171548823) (lf 140200686117039) (lf 128658297356515) (lf 3359035)) (node (lf 53328528793625) (lf 128657491869900) (lf 7315693613) (lf 3506535)) (node (lf 10920724719606218129416) (lf 990909030104334484) (lf 16712007896) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 125358687682646) (lf 92919001391241) (lf 92919001391241)) (lf 1343636) (lf 53332690001951) (lf 3350935)) (node (lf 10330428896601853558792) (lf 11806208975238511067168) (lf 1062975421309026468) (lf 3227975)) (node (lf 123705863905425) (lf 1695823) (lf 1067481769849749676) (lf 3473779)) (node (lf 58827831861283) (lf 972895731106496662) (lf 17114816731) (lf 11543371820))) (node (node (node (lf 113261375897744) (lf 139653412798566) (lf 113261375897744) (lf 113261375897744)) (lf 855787295844155546) (lf 1843297) (lf 3211543)) (node (lf 10404369013426501148690) (lf 1613893) (lf 1044962122311188646) (lf 3424597)) (node (lf 55528088969251) (lf 6510223377) (lf 1144045712696787118) (lf 3506559)) (node (lf 8707655931444491223180) (lf 1794139) (lf 141304224653501) (lf 123157785346106))) (node (node (lf 82814444134824463330082835) (lf 35738356244527) (lf 141302345474265) (lf 3309861)) (node (lf 6375858207) (lf 5436399625) (lf 15906726115) (lf 3408225)) (node (lf 56628003266595) (lf 46734814781461) (lf 1007667) (lf 92369177608216)) (node (lf 16040452263) (lf 68725987057755) (lf 14093884496544365527102) (lf 139650862661696)))) (node (node (node (node (lf 73735) (lf 16912449615) (lf 73735) (lf 73735)) (lf 106114751766673) (lf 139103322218701) (lf 141304224555201)) (node (lf 1253401) (lf 17114325167) (lf 1603340847750594596) (lf 3350935)) (node (lf 6509830169) (lf 7315529805) (lf 68726792429645) (lf 3211631)) (node (lf 97318121824393) (lf 65427317907479) (lf 8389615723) (lf 13892911144))) (node (node (node (lf 1207006484530069517) (lf 139652339056726) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12752044182) (lf 69825364418591) (lf 3514795)) (node (lf 88520954929289) (lf 141300197744817) (lf 13208400242012121219142) (lf 3424585)) (node (lf 1008894837821472912) (lf 909391) (lf 7449960551) (lf 3375485)) (node (lf 102266259734699) (lf 136903762043093) (lf 2072701) (lf 123156845821996))) (node (node (lf 2214731785) (lf 1126004372998013082) (lf 1585320401457348688) (lf 3375385)) (node (lf 6241394709) (lf 55531042086981) (lf 128108608659625) (lf 3359063)) (node (lf 11611218085) (lf 1728595) (lf 7315529777) (lf 11543085063)) (node (lf 7449485359) (lf 6376087579) (lf 1153060609606910140) (lf 138550948364346))) (node (node (lf 5704425491) (lf 69823350956063) (lf 9445746397716005126304) (lf 3408169)) (node (lf 14966595743) (lf 180325276237832) (lf 16846282987) (lf 3514795)) (node (lf 15503532199) (lf 1531270608053633044) (lf 13651140118577370775602) (lf 10201096216)) (node (lf 35737416622121) (lf 8389369947) (lf 141304358887615) (lf 15033172035)))) (node (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 864788446912544912) (lf 1135030266232520908) (lf 1157563659344150720)) (node (lf 18143619768329) (lf 35738356228145) (lf 130307766132963) (lf 3473729)) (node (lf 35736342700049) (lf 5167947789) (lf 139104127639781) (lf 3375473)) (node (lf 1044931881915957412) (lf 12618104422856248573974) (lf 8523833435) (lf 125355600674856))) (node (node (node (lf 647215) (lf 138553498501216) (lf 647215) (lf 647215)) (lf 12752044182) (lf 140202833862875) (lf 3195149)) (node (lf 972865490711134356) (lf 1153027620231151792) (lf 131407277777123) (lf 3162443)) (node (lf 2617548835) (lf 1958095) (lf 7449927727) (lf 3473789)) (node (lf 59926403915789) (lf 136903762043033) (lf 1711436586065690716) (lf 138550008840236))) (node (node (lf 82209907429036952849055752) (lf 16980091067) (lf 1585320401457250336) (lf 3490073)) (node (lf 1279072873855746060) (lf 15369674949) (lf 128108541542568) (lf 3490135)) (node (lf 15369314469) (lf 6107619411) (lf 202317522141232) (lf 14227767303)) (node (lf 7449600047) (lf 14832853203) (lf 2089087) (lf 13893107776))) (node (node (lf 14295441557) (lf 11732696719070832476190) (lf 6913040483) (lf 3522857)) (node (lf 12819095703) (lf 876623) (lf 7315742821) (lf 3424613)) (node (lf 22542605918217) (lf 119311307530437) (lf 16779067602) (lf 117657945423896)) (node (lf 26941055115281) (lf 68725987057741) (lf 1153061709118554302) (lf 17046683715))))) (node (node (node (node (node (lf 1351817) (lf 15033172047) (lf 1351817) (lf 1351817)) (lf 4362477609) (lf 8389369941) (lf 141304359002337)) (node (lf 10256524826167014998022) (lf 12953575599) (lf 15504023779) (lf 3457327)) (node (lf 4362346527) (lf 1794255) (lf 68726792478765) (lf 3408231)) (node (lf 10920688686960707141640) (lf 990910679573217476) (lf 140754200363224) (lf 138548666662936))) (node (node (node (lf 10268844169) (lf 138552693194836) (lf 10268844169) (lf 10268844169)) (lf 12617810068) (lf 69825498701915) (lf 3285391)) (node (lf 84626873552489231146975240) (lf 1441187619047669808) (lf 1062977070778040516) (lf 3227973)) (node (lf 123705863954585) (lf 15906513101) (lf 130307497500845) (lf 3506545)) (node (lf 32438747504683) (lf 119311441649815) (lf 16980599003) (lf 102266124582956))) (node (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 11585104751532957909018) (lf 8265145767599913156766) (lf 3326223)) (node (lf 3959676955) (lf 581699) (lf 131407143526599) (lf 3457357)) (node (lf 87650737709102135901454371) (lf 794705) (lf 140203773485287) (lf 3408255)) (node (lf 97318390292645) (lf 1117015867454570708) (lf 141304224768189) (lf 13893058618))) (node (node (lf 7674638256168252833928) (lf 16980091053) (lf 123710025179345) (lf 3440925)) (node (lf 6375596059) (lf 15436726471) (lf 7449960491) (lf 3318163)) (node (lf 1368103) (lf 119861130461395) (lf 974899) (lf 2031623)) (node (lf 11745452199) (lf 14967070875) (lf 14093884496544902529118) (lf 126456722931776)))) (node (node (node (node (lf 1351829) (lf 15436734566) (lf 1351829) (lf 1351829)) (lf 106114751783081) (lf 139103053766869) (lf 141304358772929)) (node (lf 14429659287) (lf 140200686117023) (lf 1876069) (lf 3522875)) (node (lf 53330676293663) (lf 1679437) (lf 8389501005) (lf 3539303)) (node (lf 97318121824421) (lf 990910679573102740) (lf 140754200363224) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (lf 12617810068) (lf 69825498701855) (lf 3416479)) (node (lf 10330428900450345598984) (lf 1441187618644951072) (lf 1062977070777794724) (lf 3342663)) (node (lf 123708011454617) (lf 663631) (lf 1135037413930401964) (lf 3252619)) (node (lf 10994520702001000833058) (lf 999917878962077846) (lf 17114816699) (lf 13892943916))) (node (node (node (lf 1187857) (lf 16913465468) (lf 1187857) (lf 1187857)) (lf 1126004373065261226) (lf 53332690051153) (lf 3227927)) (node (lf 14631026843) (lf 5704884293) (lf 1071984270166769830) (lf 3473749)) (node (lf 55528357404707) (lf 123709085556881) (lf 7449976913) (lf 3539327)) (node (lf 8707709976289488486540) (lf 6376104027) (lf 141304224522429) (lf 125356808634426))) (node (node (lf 1220629) (lf 35738356244511) (lf 141302345474209) (lf 3227943)) (node (lf 10805829787) (lf 5436383241) (lf 16846266603) (lf 3440993)) (node (lf 10846892702916925472774) (lf 51132995510293) (lf 811091) (lf 94568200896536)) (node (lf 16040583343) (lf 6510321755) (lf 14093884494345342271550) (lf 1695811)))) (node (node (node (node (lf 188423) (lf 16913129596) (lf 188423) (lf 188423)) (lf 106114751733905) (lf 139103053717709) (lf 141303956119745)) (node (lf 18143619768341) (lf 17114325151) (lf 1603336999258325028) (lf 3375425)) (node (lf 4362346513) (lf 5436448781) (lf 68726792429613) (lf 3244399)) (node (lf 128104984289447) (lf 12618104422856248672326) (lf 8389615707) (lf 116559507521576))) (node (node (node (lf 112711552868493) (lf 125359358771296) (lf 112711552868493) (lf 112711552868493)) (lf 1556646) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 119307817394327) (lf 141300197728433) (lf 13208400242012121219110) (lf 3457353)) (node (lf 1008911880453079192) (lf 1712335) (lf 8523735147) (lf 3391869)) (node (lf 128654538801323) (lf 119311441764505) (lf 1711436586065690716) (lf 125355869110316))) (node (node (lf 3288473609) (lf 12953559227) (lf 12986944728738600452128) (lf 3408153)) (node (lf 6241394701) (lf 11953940565911115702338) (lf 136904835915945) (lf 3408215)) (node (lf 11611218085) (lf 5839167571) (lf 202317522370640) (lf 12482723847)) (node (lf 4228243499) (lf 6107586587) (lf 1153060609606779068) (lf 139650460008506))) (node (node (lf 5704458261) (lf 69823216705583) (lf 9445746397715736690848) (lf 3424553)) (node (lf 10671579287) (lf 180325276221448) (lf 16040943787) (lf 3539297)) (node (lf 15503581351) (lf 12544200348022960848916) (lf 2056419) (lf 10201194520)) (node (lf 3288719401) (lf 53332555767885) (lf 141304358756543) (lf 15301640259)))) (node (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (lf 864788446778294416) (lf 1135028616763703500) (lf 3187075)) (node (lf 31338296188951) (lf 35738356228129) (lf 128108474425541) (lf 3506497)) (node (lf 53328528744465) (lf 7315628109) (lf 130307900350637) (lf 3408241)) (node (lf 1044928033423917192) (lf 122610110882003) (lf 8523833403) (lf 126455112319016))) (node (node (node (lf 9961593105864873607174) (lf 139653010145376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953443865) (lf 140202833862871) (lf 3244301)) (node (lf 972861642219094152) (lf 1153027620231151776) (lf 128108608643271) (lf 3195211)) (node (lf 6644080675) (lf 1712209) (lf 8523735087) (lf 3506557)) (node (lf 11068262641749675245580) (lf 136904298930389) (lf 1711436586065690716) (lf 139649520484396))) (node (node (lf 10805715081) (lf 139100906021037) (lf 1585320401323032608) (lf 3522841)) (node (lf 4228128799) (lf 1630279) (lf 136355080077480) (lf 3539287)) (node (lf 15369314469) (lf 5839151123) (lf 202317387923504) (lf 14362001415)) (node (lf 91277957943850287122169894) (lf 16846135515) (lf 69827243532351) (lf 116561118134336))) (node (node (lf 1745045) (lf 12953575611) (lf 7181475939) (lf 3195179)) (node (lf 14966579351) (lf 12175328519692063703106) (lf 8389501035) (lf 3457381)) (node (lf 26940786663433) (lf 121510599237829) (lf 8523800679) (lf 123155503644696)) (node (lf 3288703017) (lf 6510321741) (lf 1153061709118423230) (lf 14227767375))))) (node (node (node (node (node (lf 1613961) (lf 15034081376) (lf 1613961) (lf 1613961)) (lf 3288670225) (lf 8389369933) (lf 141304359002305)) (node (lf 10256777031044682629126) (lf 12953575583) (lf 15772459235) (lf 3211577)) (node (lf 6509830175) (lf 1925327) (lf 8389501029) (lf 3424615)) (node (lf 10920724715757726105608) (lf 990910679573217428) (lf 17181909224) (lf 139648178307096))) (node (node (node (lf 11342585993) (lf 139652204838996) (lf 11342585993) (lf 11342585993)) (lf 1540260) (lf 53332690034719) (lf 3293443)) (node (lf 10330320810210796666888) (lf 1441187619047669792) (lf 1062977070778040484) (lf 3342661)) (node (lf 123708011454623) (lf 15906480325) (lf 139104127393965) (lf 3539313)) (node (lf 32438613270563) (lf 122609976631495) (lf 16980598971) (lf 105564659515436))) (node (node (node (lf 1695903) (lf 16644882534) (lf 1695903) (lf 1695903)) (lf 11585104751532957843482) (lf 9371954918371161129118) (lf 3490065)) (node (lf 3959644179) (lf 680003) (lf 1071984270166999238) (lf 3375445)) (node (lf 1351717) (lf 6510223377) (lf 140203773452463) (lf 3441023)) (node (lf 130304007577765) (lf 1008925627905638552) (lf 139105067180221) (lf 116560715481146))) (node (node (lf 1543675923) (lf 1135012671898730668) (lf 123710025179297) (lf 3522845)) (node (lf 4228112407) (lf 5436399685) (lf 109412288176133265261609002) (lf 3342687)) (node (lf 56627600613411) (lf 1744981) (lf 1007715) (lf 16912449543)) (node (lf 16040452267) (lf 1810525) (lf 14093884496544902529086) (lf 16644571200)))) (node (node (node (node (lf 1613973) (lf 2031695) (lf 1613973) (lf 1613973)) (lf 106114751766697) (lf 123709890928845) (lf 141304224751841)) (node (lf 14429708439) (lf 12819325103) (lf 59930162274341) (lf 3277119)) (node (lf 2214797329) (lf 5436448837) (lf 8389500973) (lf 3359083)) (node (lf 92919941079177) (lf 1761367) (lf 2056315) (lf 11274838056))) (node (node (node (lf 3020038157) (lf 16644751446) (lf 3020038157) (lf 3020038157)) (lf 12617810068) (lf 69825364451415) (lf 3449251)) (node (lf 10330428900450345582600) (lf 106115691421873) (lf 1892455) (lf 3375433)) (node (lf 123708011454609) (lf 647239) (lf 1135037413527748780) (lf 3449251)) (node (lf 10994736881380318601250) (lf 999917328870719638) (lf 16846250171) (lf 116559775957036))) (node (node (node (lf 1140957193) (lf 17047683198) (lf 1140957193) (lf 1140957193)) (lf 1126004373065261210) (lf 53332690051105) (lf 3277079)) (node (lf 6241345557) (lf 6778626117) (lf 1071983720075411622) (lf 3490133)) (node (lf 55528357437477) (lf 123159329751244) (lf 7449976881) (lf 10200743943)) (node (lf 3288719399) (lf 6241869907) (lf 139104127525053) (lf 126456320278586))) (node (node (lf 1677893651) (lf 69823350956091) (lf 9445746397716005191888) (lf 3309863)) (node (lf 10805829783) (lf 180325276237892) (lf 15906726059) (lf 3473761)) (node (lf 10847144907794593103878) (lf 1531274456545771588) (lf 811059) (lf 102264782405656)) (node (lf 1450033) (lf 68725718605909) (lf 141304358985967) (lf 14227767363)))) (node (node (node (node (lf 319495) (lf 17046683727) (lf 319495) (lf 319495)) (lf 864788446912544936) (lf 1008927827197329612) (lf 1157564759124410592)) (node (lf 13745439023113) (lf 9371810785588751483038) (lf 13134568224772871192612) (lf 3408193)) (node (lf 6509830161) (lf 6241755205) (lf 59930162339885) (lf 3285391)) (node (lf 128104447402121) (lf 12618104422856248672278) (lf 8389615675) (lf 117659019165736))) (node (node (node (lf 647185) (lf 126458870415456) (lf 647185) (lf 647185)) (lf 1556630) (lf 105785658228184424664121374) (lf 3383707)) (node (lf 119307280507017) (lf 141300197728417) (lf 13208400238163494748198) (lf 3490121)) (node (lf 1008911880453079184) (lf 1695943) (lf 7449960495) (lf 3416479)) (node (lf 128655344124075) (lf 136904298930391) (lf 208915598884972) (lf 126455380754476))) (node (node (lf 5435957257) (lf 139101174472891) (lf 1585320401457348640) (lf 3424537)) (node (lf 6241296397) (lf 125908377247941) (lf 136904835899561) (lf 3424599)) (node (lf 125905692598437) (lf 6107603027) (lf 202317522370608) (lf 12885426183)) (node (lf 7449468971) (lf 104576584825608357357961242) (lf 1139548160517701820) (lf 12885450816))) (node (node (lf 1253525) (lf 69823216705567) (lf 9445746396616225063072) (lf 3457321)) (node (lf 12819095707) (lf 647245) (lf 15772442795) (lf 3375461)) (node (lf 126455515512999) (lf 1531274456545656852) (lf 2056403) (lf 13892780056)) (node (lf 4362477615) (lf 68725987057749) (lf 140203773386943) (lf 2031683)))) (node (node (node (node (lf 1677860873) (lf 125358553464916) (lf 1677860873) (lf 1677860873)) (lf 3959840803) (lf 1135030266232471756) (lf 3195139)) (node (lf 31337759301641) (lf 35738356162593) (lf 130307766132933) (lf 3522881)) (node (lf 53330676293657) (lf 7315496973) (lf 139104127639725) (lf 3441009)) (node (lf 1044931881915957384) (lf 119311441748167) (lf 8255135803) (lf 16644374568))) (node (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 171527639466008) (lf 123710025162911) (lf 3211535)) (node (lf 972865490711134344) (lf 1153027620231053472) (lf 128108608643239) (lf 3244363)) (node (lf 2886000675) (lf 6510223437) (lf 69826438324327) (lf 3539325)) (node (lf 11068532859376786292772) (lf 123709622493337) (lf 208915598770268) (lf 105565599039546))) (node (node (lf 11879456905) (lf 12953559213) (lf 123710025212121) (lf 3195163)) (node (lf 6375612447) (lf 6912925767) (lf 1925227) (lf 3359067)) (node (lf 1417381) (lf 14430150867) (lf 1007735) (lf 15033171975)) (node (lf 11879702695) (lf 14832853147) (lf 69826975227967) (lf 117660629778496))) (node (node (lf 1237015) (lf 106115691405487) (lf 6778806307) (lf 3391789)) (node (lf 14966841503) (lf 1695949) (lf 7315742765) (lf 3506533)) (node (lf 31338833174537) (lf 121510599237781) (lf 8523800663) (lf 125354526933016)) (node (lf 4362477613) (lf 8389402717) (lf 1153061708313116862) (lf 14228774996))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd415589bf90ea1aca48ec02303151b261a2845c8c5b1684427893b05a2161c2e085c50c1e089c41e8147068a1b2431686b1137e212c23d84950dfa18c4366891c93eb279c3f549f392720dca4f8c06d045527be0ac889c9277168449d884e8df3051c11546bf8d7e0bf2364c6c90df2275a49dc5a113ce1fac49d85c50c1e08a441e806d068a04641fc89ed9236273a4f1c6770e461962450c8a10d91274e4948672927716842c4893b0b8e08a4113806d028e278a49dc58905a2168449d86fd0c621b344e980750f0e0f0c1dd883d10660fe44f5c35506dd274e1bb89d307f220f249dc2d10b4224ec0a3894d0f7a053c3d184d51096142c4f4c47b092124ee2d089e70fd60b4440c84990a161ef41328229135a1764036883d07ce275c1a286c9023224ea4f3c26111852796006822693c70b4427c84990df21bf431686310d621b341b989d306aa20f4419834507760bd43c3885700461e8a4f0c5271389277e168849893bb006c0c549db823e02a24ecc3f9139d275e24a856d06e5275610282ac93a70edc41989d185a2247a4e7c2d106ed27361dd85889397044c4e4c023015d271e1e18588938b098c30885d89387023411b49bf8b4220642d18575137e0bbc16e84cb098e07ac2a549bf8aea0b2c16889be9383134c25340b3816606624dfc4a510891b0616b84aa8c4b0bf431286c0937b07940db49bb8de6196a431c575090e218c2e849b9847208d403f826901520a8c4dbc8750cad26d62de8567092526ce0ae819d000e12a244cc125113126c61a282f2935f023411c49ad8bb2174c2d18862935715fc2c8842907ee17a44ae85b88e6b1be439a89a98926159c2db49a58af6094c1b089a4934f093412585b1134b03d406649a3823e23c42db49a18b0214e4214855b072a1c6c4cfc7430da5267613e824e933704a410a82be933309541134997807a09ec32187170d1d2656079899380c6012a4b6c26112d926460ae82db0951263e044804a931b0d841c2498b84c2175235dc06303c6012a30ec61d0d760bf24c4c539085217aa4c3c47b092526161048983869615724c0c24f07ca18024bfc5910b6d04e6274854b03da079c1264135826a00fc09c497d86aa0e5a4bdc2f100ae0bba2f6c47b0afa12d22f5c5ed0abe17aa4bcc59d048515962b2856b0bd125de44282a892eb1ce4365c72f0d9525ce1ab83ef06e925c629c855492df15d42eb496d8c0e23d24b5c5150d011af635e82fc92d3096412749678c0617524b2c15b04551946302862b887a17f2140c65105fa18ac361427f84fe0a024b1c4290bd125861488236927718b449d495f8b461694185495d91921cca146c28b051a012a4adc3f708b923fe47f870292b309f411b495782e2012a4aac4850949198e39b866292a713e41f385d092a30a5411b494f82e606724a6c265044d16361e1858c929716842e849498b5a094a4a3c5910a2a16da4a2c5970b71250e2b485b88d03070c34085b692831c8c39d493f82a6068249ec2890bf524ee375845c85030a0402549398dfa1c8c366493382e224ca49bc6f30e7924d6078804a92670a1411946678c6a199a340c73b0e461a02498c26110ad24be106804a925b157424c892b8e3a24a639b86f8924f0a0c127492584c2089a491c62f0dd924862e985d90b4621aa48fc35506e524761fc83768cbf1cc432f467f8e6e19fa48dc45d11cb2394364488991121be248cc5230ba519f6398867c922f2224331458d8c1e163248ac7ff00951bee39786fa922720744138609104522a628d88a8922313442c2490f8e820aa2486c091046d242e2f2890991921ba2483c4a1044d241607c80cc920701ec11449018766162247fc7430e3523f629d853311f700f417e863f11f31cc435e48f7846a08e407d809086f715e41bd84a891eb16842e948f389a2161a478c885055923be34e88ed8de61bc2475c3c10b1523a622b88e78e6a239639b86ea91c70d7c1d548e180fa08aa46fc8830e3923762f288db91921c6a46cc261119522960b082268e8322943a047078e5e1c1a46bc07b11ab098411448d3811a0eaa468c3f90232115a467c07b119b058c11548cb82c6089a464c7430e81231e11e82aa918b1c1c39787469187089c460c00d045122fe13488bd80fe08da45dc48509a6132245cc42908ad22de08882ac916b01f411648b38b96089a458c173046a132c266848903da152a457c397115b1d1c455c72f0dad22a6290830a914f13e42e948a58e861a52451c35f0751228639b86548e5315cc2dc87290e861cca44fc15b113b01dc115489b880a16e244cc12b0095225e39485728d5b1ab4322c03d0c56191244ac3ff08ad224e16583729123219c1b8488f82320a9a446c6330d9d07360db81cc910f047c443488b910a0a9a444c7370d2d221e15385b9110b1a5c441c7370e6922061e0858890ff0444153487d80f621ee0af822a90f31bdc43bc7430e0521d6397869890e7036406380c510e3000401e861f0e6218fa31ec0db01b2188e01980c70c7a188600086230c4121be39186fc90db1b44151869f8c6a1a7a435c40d082a0c2a434c2950095219e34b88658e6e1b22431c40b08260c2a430c15d094d217e00082fd0c421cb435f485d8b2e16da42dc153044d21663e687c705a20dba42bc159044d21561a183fd08b9214e1f6842308ad) (ReplayFast.packedGroup 6 0x26dc0574711807e086202dc02f068e016a387c14f03151c261ff811901b11bce3c8878f10e11b960fb84fd11f51b7e32286e68db7121c2bd46c585222522193c329064e0e2a35ec5ad04991ade01380648d6b16b449346938a0e1e6a171c33705c50b9619b82e485c30cbc16282e08c531a4c31446918d261a42330c6930cc1000637280008cdb1cb4336464d8e5a1932355c72d0d551a8639886bc8c3f1cc430f463b8e6218ea33dc6a10cf51a0e35086828d671cbc359406b8e6e01aa02dc6f300b51a1637986da8cd31bcc35b46278e46189a190c7230641077639181dc8c931c8c39046478e461c22320c7230d69139e3a184e687af1d0c1eb41458e8605122b9c72b0ae5139e38784e68c4f1c4427343d78dbe0f5a190c6c50641077634281dc828b19a40a2406b8c9201aa02dc64700b500f6320803c8003189c00046298c520002530c58114c128d61648a3482730cec09c49818b6226020b7c01702dd05b600b816c810b005404245438666150a21cc331087110d61988434886f0cc421b42d585860b52170c01905c1021e00a808691f30a4447c46bb86761aea4cac33913290d4619a8350869f0cd41a7454986761522223c339088d152e19d854a88930ce4224444586721112535c1e714d52aae19c833515552ad629c8ab388f612d2558c1570f992abe51885b88c87190c01e48f98b5a180217ec2fd11f21b8230fc61f00012ab60138198955711c44034aa985a20bc2553c5550aba14d410388fa8d1b1a84346468b8e861a2a44bc743112d2a9621083a89547023c11b43dd87ba0f642fe4aa1887a180254fca2b0b712a7604683ac93bb27740604a9b8b5e13bc1264a99886610bc47d4a9785a2124254aca7f06dd2a4e16e89b09523114c1738394951f14c42674a8d82ae12b2545c5310ab5022e045843f07592a2619c833508e92a1e29c84b88e2f16442dc441d85fe0c1420e46438e2e190a542c3dd07be093a541c7cb0faa10a43e44a81859612b253fc56d06d6125253ec35506e129ee19d83370999255e11b82350112255a53cc171046929de1ed83d9075129d61438285009524be10a892e926f17fc2fe833b09e608d40b9854890d30a4c43446cf8d9e24dc2df4a738b7215a41b74a7186aa0e62537c005017129b61a2855c883f12142634419883e0c0420c4a6b89ea06d2534c35b08460e52533c5910bd11a9639686a494cb01fc1cc4a63852217ea530c2df14bf0bbc1ca8a5d933e1aba491c4570daf248c36b4a5b87560eb41b1844694b321dc3994a578b2e29561ff85b88d871b0c17e4a5384b208b2528c6190b11293e0778236949b02b44db82ac8e6b1cdc39a4a4b8c1e1622117c261045d29261a382f2926b08e411b81e91269291e0018a45800a08aa0c7c233031e08aa521ca3312ea16e2520c07f046528fe376845c947b15ac2b785bd1477196c2494a3986aa0b441b98939092128de299885e946b1204241885e94670fdc1b84a318ad20dc2517c165047127a616889e8945b16f4515c97506e128a630a8a27876e1622512c345143d257e26b895e943f16dc50cc8df0ab9257e283884492830b7c25b49218426082c02547038cb6124237ec11308b919762da865b92821bf232bc9370cb518de28385b68c6b1cbc32b42d7864617042d088190b4618b4413886b12be15dc2ba82d7095600341c546318c6a1972191c5a1064620f43168827109e18be1de858886470c8c2d0862d104e213c31787a31432135c26a884510960d1423d890110ae20cc13082650b020b7c3f587bd0a1607fc2ae871b0e4218dc31887030d3612dc50a82a88c7f18fc01e462f8b4220642d1862d104e21ac4af85770c5e0c9c1c586778b4218b433ac07d104d18be2d08a1f0f0e0c8c31688271032257c4908a2505ae2114011826104ca1fac3de81f9047a053c0c586750cee18bc31886990cb20a8c45f80ac944b168440c862d104e248450f87870b4621ac2bb8575071601b45138a251089289e011826104ca1fac3de81f9047a272c0a789e30315289611184aa94470b7c510c47b0965287e2d088190b4618b4413886b0aee01ec1c383c1109d287603d847782b208aa191c5a11032168c316882710d6257c08083230f0e11dc41e811911ae1faa191c5a1064604443f543238b4220643168827022620f4191826112410c8e2d0881912be18b441385a310d6040419183b10b4a171c19282bd08e603fc22443238aee0c8a23bc577077e0c8e23b83230709286e0af87bc943316842c3884e942f18c433b4a1584d2059411a4a138da2284634f82a8941f05cc11a4a0d84ca216a505c6110b0d280e036837091b321d40c546f18e5e19d2319c15b044d18b631985c50c5918ce2d08633109d18b62d0862d11962112369c075139518ce2d0862d108a18cc46c87ea8c67168431688450b0e1624268884b09ae1e8c1028a03047a1e1c1e183bb107a20cc1a283550b020b7c08c83f908ba1ba437886370c661b4c34e8399117e0aa2501c5a10c5a21142c384d70f4608142c48a030f0e0f0c41e8a09868a04641fc8a07855a2816477845c9407168431688450b0e135c500c7a313ff081449dc023022201d44dc80af02ca196c0c486330cf118b649d862c93fb183c41e493b8b42213c49d806d13f127ee155887590ea19d24fcc5870b8a08a24fbc345023e)) (q (ReplayFast.packedGroup 6 0x2d5443f41cd9276279c3f34035806a073249dc2050f0608f449d882296ab1a6431a89c896a715fc4174b5191b6155a596c11116592d3e2d1851b0bad2af634c86f11239071e0e38abc969b09bc43f4b4b8aae09a429885fa968b279c3ee4abd8f8e1de45a58abd0f5e230c13081fd168a1f7255ec7ff04ca2af25a5c6110c1e180c3ee881d104e08f408f826f040a2cdc15546398c3a18e25a4c2c1057a0a1c4904b47874a08e2520c16514812cfe3ed830a96331f841db87de95a32b442f249db96320eaa483c2dd0a62131a39bc27104e600f2140c9290d61071e4ed8b3f120e071c2c488c304c21e9c0fe873705021efa39bc26100ea071c3d381fd0b121f7c1aa83c700462d1c39b87e3029e0b444f9c9f313bd2d1e13087df0b0e23cc3f2858105be0d442e8858f064614e4584cb471612156a5a3c2df0b021c6c38f899f0d662be61ca8af905e5171e29c82df0b020d5435c86dd0e1a0bcc1ca839909660d04217808114690f8633d863116650d462e38521093615ec47b836507c211cc0bb804106a10a0603a87d90fae0e3c1db87e102260fe4011834508ba1bd437786670c62192406c80db014e15742ad8069018a032418f808709c20a025a2c23d16712d0e11e8b41840a22da59fcb3b120d2cf62ce826f12c52cee11e8205167322dc59bc6990c6a1bc40118b32966b053c2494b33831606240a38165045608e4036807f01552cc62748548965f08f44ff4b2d80ea272255dc23d040a047c55d82aa962f05944dc49db920e276c58b4b2b87f223b422b4b29933e194a58bc6110c1e2c5a55cc3450ab61c9c38f87250c622ae258bc7bf0f9627e608f823d040a2aec15649db920e276c564859d13f22c5a593c07f164b08dc58d8238962f2b2430887e50a722c5c3f1847b118609943d381fd029e142c2498b239256155a58cc08f088e0ea258bcac90c221f9429c8927068a058c4a687a703fa044c1fc8b1395fe156a587c8ed0e4927e64938ac90c2227e43ef83550afe10a4589896304d208dc03f8397161e1b52589c92706aa1d14587c86515c301d41fc837093f32b8401189f895c318440a38227129a172c3d384a7029e1f8a4fcc9270c220d144fc87e305a224b417a87a70d6209944328929045201b44eb49f9924e18441a2848509a22b9c2c583a5073e2b8411c857b0d7205942e2867b044e06140b081fd0f4d276e4838b17040a27e411e86030c1e2c3c0a38227129a08ac2e5806d094e2c4c08f8b150d2a1a64464863513b601fc11b826916322c84422814f0f792c862ce8962963320ac0a787b0894f121426884a6961f08144fc823d0c06183c58c8205047a2c3c34c86f103062c7e0b288f693f327e458b4b1d80fe08dc58dc1e902ed2c66134826f046a20f40b2811f0306285c34d82ac962f08f4301860f162e09bc369883c962f180c3078b0f0d2a2aec464883d106e2c462ce8adc93f3081430789f916222c4c08f8abb162b08f41564b13828e20d40a7894d0f652aee34e88ed0d321acc31a823d15752c4611e82050c06183c011818b0cf2285c4dd866911da1a6c587826f157620f2587c23d10fd2c360b0894c9617131c26581eb0a952c2619e847308422c1e2f288ad072924b60fe850b068a24b20f1c1e30a912c0e1f483f50d852bee2ce826f15ef0a94575c74115b9241e3b78aeb120e2bdc4f3877095ef2c0c3be877b06aa161c57d8af70efe23cc3c082df160e1e1c31685d1093615ec47b8365087605dc2fc81ed0bf92c1e2c0859d04de14e456e874b0e921a1432483950ab62be6210833d08e52bde1688af715f2277c38086ff0d0622341b9836f00da08a4132876d160b035c0e14b038b122c0622583c695fb0d1c19f8acc95e3046422e49078b120edc3be8587068a2bec57e877f15e21dc413089070bb12bc62c483b70efa0d1457e877f11e61e04578862d0ba213e42ae83f902322bfe39288ed08b92bc614c85db0b3a09bc5784afd95ee2be42ae892b13bd2bee0fe8205038e1db257cc147029e25343b64af789f2142c2ec8af584ca1db2575c76f0c22180c3b8878704de2baa579c4af02ed2bc63b882050f0e1df429c8add0e922bbe3248aed868a156a575c6110ee20814307877d140b0d141fc8119140a0aa2574c2d1068a19a444682ef139e275c1b982e107d20fd437b85630d5223242f385350d4127e624284d10b162b9c1cf857b0b8a27944fc4ae789a21214572c6030996131c0ba854b09d22b8e0b184a695c30b741cf82ef0af60b2c2e084a495bf121432086490aba156c27c8531094a131c16582dd05dd258e2bf896295bb15f429c85e695b7057c4a64ad98d661c7a56bc47b096d2b5616889d695a70fd45664ad193622b3e3598746958b098c5624acd884a10b447d4145834e120c0a241fb83f600bc0e14acb86b20dc2564c6110c061faa0e3c2650bb22b1c16081c712992b1e3ed8abc958b1f1455e4ac38a16277a560c6410cb12afe1a188fa957b17542ec85a30b4a149c1854ab98d6623b455c4abb823e2ae6011834513920db617a836d08b92ade0fc82a48e6323242f346d382260fe439886d2947f008c4d8494984d210842fe49278c22183c3f04743834a21c239bc4f90a16176413087e28e630d1431a8a3e8e5f07f42ae472d8aba1bc438f46ad865e1ab4170472b83fe1572391c2ad0e43) (ReplayFast.packedGroup 6 0x2cb25eec35707de2f065e085b897b7143c0fe8a1e977b097c5de490b9216114a5ecc32d065e0c4456c82f297af2e8c5eac8e717a5040e062810301b12f4e1a2811312b523f62ae855706960d0c47e4bcf8a0e008c1688bce812b0fdc1aa857f085228cc1cb809508ad2cae1a285b50e721cec39e86b30c9223b44d8855d0aaa114c0fa82070a722caa5e8c60b0b0d2f361fb85b50e721b2c37d8bcc979f0fdc1a285b505ea1acc39c49a3847a268a5e6c2270452051c03684930ada28ca5e5c2890c160af25e4c06d06e52e26011850705a216dc39c873b0d661b2c37d864905e20bd45b88bb709222e4c00c82c5068215b41b7837307de2e22443c3f7110d2f1e47885b89347165c10289a2978b1ce43658376978701b448f4bc18e721b2c1b74bad82362eb25dfc47d16692ef615e82c104260a325ddc88310b92ee60b084aa976f11f42484bb58ada12da5d9c6bf08fe18825d8c50f0f4a097c283850f0f9a22943d24baf823e0ab25d6cbab11f6042413982a6975707cc13882a4975319f431f4ba7884211c25d2c8831747165c44d411b8406046c1564ba184be232a5cfc88311352e7601182f2973710045ccc50d0b692e5e196833108a52e5616382c306dd2e4e19683330aa92dc623f8b70972320243fa876111f52d3e5a785a50a4217125c7c3630af52e3614485fe948329040564b8b831604ec0c4416f82de0622520ca4103110b4e5ad82d30a121a825c4c07110bd2e1e3898542970b05945c1c28904692e06144823696ff142427d848f0d8618a41ac807106e52df640a830a96f7047c1534b4d8d3e2d325bcc5a50b461ddc1854b7782ca12d2563cac70f4d2dd621085f896e707f410287a696e3052c24945378c3e188431f85370d7d0fa61f4845696df005400980ac86230cb4199855a861f0c44187837696cb0cb4198845a96c7087c30f4b5786860fd4229431786e20c5c1b94b4b86ae03241f88ae707ad10d65738434961b0b1c16183729613042413682a695ff07cc13582a495d3148c2eb4ae786ae0f341b840df81ba037c2f44ad386660cc42f24a7f8b3a10b45ab4897829611fc53f889692df167413a853d0bcd0b4e5ad849905a61a820e6c96f0955007600e87a1039a1e7a2e2c7930615138e3a4864709650e7e0af822486a30dcc1bb83550f2e0edc1fc8798839b1e2c3ca876b073e2b4c08885890b0e1dac3ca8075039a1e641db879706aa138c3d1862d0baa174413284f90f1207fc573837305a21e6c479835089c70d542ce826f0afe138c3cd82d106e61b1c36886cd11921a7c43785e70552153c0ff84990f12051c4a641cd8f2a1dac225811f068a0f1c1c785c50c5a1754132878903fe0fe457f81cc8b8b047c03a87510b892b9e36886cd0d3e19245a582a895a7279c3c6439f8f1618443c6860f0f32180c3d1811f161201d43a8839f0b161716271879b15a62d8a271c26f09a21e7457c874d0d3e0aa40ff8b0d0f110e7e308878d0c1e1e641a286030f46047c584826f0f1e1d443c8839f06a615c4569879b0b8a1e7457c85390e9a1d2c3a4869f0d1a23b432482a912f2116c22e84e30aa91716242857b0b8a232a569c56d0ae20d14137811f0f1e1d443c882d115ce2be43a687450e961a7c3468865125223b41548979139e124422d84e3841207dc2718ad295cf0b442b6834504de167408f878f0ea21e4457382a903fe1e244a68147092a2ba437f4ae78ac615c42ce86950d321a2c46486b312f209142f485e705ea0bbc0eb80e5003e1ab21cfc5830c1e1e641a286110f1a180c3d18b090f2e09bc3a88b630f360e7c3ce8af90a721d343a287490d3e219432482a906e615540ff82cb09f21e240b084ac873f160c308878d15ce12141cf857b0b8a170411384a502c20b2c3c4837303fe284a5b1c34504de0b441b986c70da21b3443288c90d3e19043758af905520bbc22d820903ee2cae21686ac96132cf42148b2b0e952be61378b10839b15742ad84f90a1617443cd832311e614e43ce41c784c62d2200ec1c7109a1f4c3c2882516ca16240e687e9047a081401183e10d721b4436e801d108623cc42489f910760edc418835505be160457c401d803a0b4441d83b710620d544e9c07506e507364128b650f0a0734584885105120afc11a82bd03be059412f87bb0046274c42188f302ed274e5af850b13be274c0c241cd83de07f40e682c09613167403a858916c6210c47988490a7215f40118b1310760edc418835505be2c22589c11307f20d145894b6d961e156a5b1c59d16be2d8c41d83b71062008c16883550afe0dcc36386d10d9a232433d864110de061417a89df02ca153411a82690bcd2d963c28b6510a2182c30487e913f220ea311c06d119900763f48075040a08f408f82ad0d321bc431a8b33003a1a7447686970cc61fe43b389b902ca060c0a7814b07f2036442a862301b52d965b281fd040a1eec3f48b6b84be2da60af822696cb1e145b287e9047a09bc59bcb3705492d9e0af87ba96cb1e1403a861510762d94421811307f20d1422e86ef0c92156c29c884909a22b7a5b2c7850c2a20ec5af8b6380460b441a282f50d6221944948ad496c309a411b4b5f828e053c11381cd84be1eea0e3c1c703992d7629c857d0bc92d6e27d847d09252d661ab83e906e12d5e13b85e8927708f4137811100ea))) (q (q (ReplayFast.packedGroup 6 0x1c2c38386850e8e0e542b48be890c30d541b883950d83219436a44a38c1e161c30784a3178621843d28c370f9a289c3e489d30f8e1b044bd87cf09aa1e2c0a789df0dfe262c44683e713591b0630784a309f2098436048618f8a2b141318413081621842e94c378946183c1308c3697871f142d285a30616183c2098c3b0bb230dc3e684f909462b143d289d30f8e282c51387c905a225ec3e784d50f16053c4ef86ff045222345e14c3b84c2128e2518c38962f07b42a444a38946230a4bdc47b06aa2c5c16883e70922218e49c836e8947183c4e987c70f7e128c3e784d109aa16243e6878b07860b443b782650f4a053c43144a38946173c4e987c70c1e289c3e484f90f7e2c5c3e684d70f1630ec3aa87c10f8625ea58bc2df0b020d5423d82d11472124437b86ff133e19a41cc839505de0bc4210833d012e11bc1e1876e93a7183c317497b962e2cb2430c51f0615128e30784a30c5e1f1a251c4a30f7e274c61c860f0f9a1f1451387c906aa16241e1876f05a2311c2e885a50c5a168c185830d10c227c41b9486185a2183c51387c906aa1d543e087c30da218c44bd88610f9d25ee366886f0c821b1c43b899f0afe11ec16f8491072a12cc4bd84e10a822a62623c60f144e1f243e683e7135a1b4403a863110c2100c3e74b2f82220dc4450c8a10151274e30784a30f7e161c0a387cd0c1e16241e1876f05a2218e51387c906aa218c4e949ad86aa0d9c42c48638da21b34318886f10c21f3c23d82d10929218626a85890f160f0c596876e8d831f144d644a38c1e1f1443184a30f8e2cbc3c5858589ae2182251c60f0f8a218c1de84110ba215dc360838509461612622c01109492cbe3078c3b165e1efa1edc3db0af5310e11e8c4298670fe41a28119186521ae2e985d90b4621aa621c11f040a008c1a280af0cb218d432486990dda156c15585e308b52ca61cb8b29015131061af857a8d831f142d285a3184e1b04185486b8f8a21aa61fc00f09592aee342870a9573081411e811f15762ae413485310a721f543168c3d8c0617ea61dc9c70edd30e63078586986f1f1461b85a50b46309c18584130bb130de2ea85d30816309a61ac0230316278c0564c3388ba2c3c2ae4c31845217342c44c2f8c061622616c6410ddd30ae11e8205123930a660d82ac97df2fbc2fc4c278f8a22a2612c8750311308e24284ca91b323641564c2180460bd260fc1ff0a1e3076154855d1837192434d4a2b80ea10145158ba2983307fc28782a9182f22142db4c1587ee047c609855f0ace0d1422e86e90dea1bac43b869f110612d4154854f0b7d304e08f83f70b72303e39e8c0d91da1b22603c3b3114530060f481eb0bf52fc616889cf12721262543c1e503691a362be82df085212cc22d88ed0e150f3e03a8c01150e1e8426a84d71092210c1e78c0d08070b4423d858105be28e448f86c70d9a21dc32084b30a9a0bba1e7ca870f42135c42182d109aa212423d8c0100ea185430487e910a2044429c83cf0f76142c0ff8b2309210f3e23d88130ff21d9c5af87d304de2be42ce874d0e8a1a7c346886512520aa41b98377092207dc1048571079e100c27d8245018a23ea5afc15304b2089a543cc01150e185459787e8950f05e46008b5f108613444248a8713761a1459687e9144e20c42c082df14e201fc6034b178caa2194329899f0c6201d42c0835505be29f418b8a7107e2020451a8bf0950f19e40118075150e1fa411e8111040a2c5c0c44a878e162d7c42184d11092300451388310b020b7c6078653133e29c403f8a86981f1c2c5af884309a2212441882df06aa16040118c0100ea2a1c03f80a70732040436c864105e60cf42c0835500fe0e6436a886500ea024c53e83e708e6301607e8090946f28d451b4a87846e08e41448165150e21425afcc010126204c3fc876700460b4460786790dfe301436886cd0c62190459682f50fd2289c5af89df0aa6304658f8184980b0b4403a837706e62b541f8856d1809303e03a888d123e30365138830981712bc26d4c0981b2036c071863b806618ec31f4c058922052c5bf4c038a7207f458949ed87f2044c03a89ec946f12dc2598167146d300641d83f9022601d460287a1180630043644c07846e08e41428176980b135c42189ed868a27b2601c3f9022601d411e87e900460d1422e86e90dea1bac464863110ca029c4e7807f108608dc2688269051209f4424885116221f4a600c6f50c6227225ffc385177f003c1c3498f94ea08d411b8175131d140e2818bbe97fb0d6c1ae885e97f70e641cd835d0c4210c25fcc08d11c510c635f8431007921c6041808110e123c647885be979f0d140118507179e0b442b3849105020bd25fbc5e511b7236c2aa4bf592fe2fce46f855697e30b7c01186b90dba1c3417882f314e212dc25982cd0692020404181670a6d2e9e393874d0ab6179419e8ba697df14c42594bed97c614545f5c86f0e7616da549c3450b6e2f9c39c85310d662a4c2634be98afe10a42f24be78b6e2f9646f85549347141c4d149078afe267c4648395120e17925f0c0ad015e01fc44bc06d047208ac0b28147030114061fb85b90e721bec365873305a2273c5f08bdd06de144c28085710ac60d6436188970c512f1603a8405178a2e8a5f1c51516692f861688bdf892215b41b74b2d847a) (ReplayFast.packedGroup 6 0xd541ca419f88b61bd434f89f70dde192437686b30dd2232443b829f0bd6156c13981ef040a07fc3c587a5033e006c2ad82050f1615543aa87c10f860bd4165831906d20b4c3e387cd076613ec3e488fb0b362fa20cfc19f034205940b981570f9e17b43e643698ab608143c582cb05a20b4c3e6414190d606b42c184a30c062a0c1dd83b30ede1f1c0a082cb05a21f341b487cf090a129461385c1171d0da616887cd059a0b2c3e187c10eaa128c3e5886b0c061f544f387bf023e113c35583450afa2ae43c582d30e361c9c1b688770d3e0ba44fb84b309022b32169c55b0aaa07fc27c8a8d0f4905063e187c10eaa128c3e5886b0c061f540d68a8307661f1c4f387bf07761dbc08f8583089e1aac1a28425085a26c455c878b02821904437864905ea156c00d81ef03fe07dc0d087a50c7e051c0ab82d30f9905063c5857d068a047c3aa87c10f861a6c377874913ee117401e863f07ea19b43508c6b0b3212041348b6d05ea006c0a084b510ee1c6c2ad855503de07fc27d8ab10341050632c816502da08ec0a0807f0ae60da40544b6d89021abc35988770e3e12d42ad855502ca07bc0ff84fb03362ac655887a496af0bbc25988770d5d26c63e187c10eaa1aac1a2842d08521f3c4d8869b0dde11741fa89f70d5a2b3417786b30e3e156c2aa820503fe13e427d878b0f4a1f340ab84a693ef09c40fb82aa9363190432482ef0ab607dc35646ab868a10b421485390a7a14d43568acd07ea0b3422e85dd985a0bba227c345023e082400f836d0ab614e42f187cf055627dc34d82d115be1f321b6c7270e3e1c9431886b311da0db4057429f86961aaa0d6c9e70f7e21ac30187d5089e128c3e5858b053e1f3c26887cd09aa1e2c0d68205068a31c422d8c4f0de906b6102827104e61d543e087c30bba178c576871b0e4e1c7438f869f12521acc0d68121055906b61a2863f18da19f423e850309f6139c5b881ac853f21ac30187d513ce1efc227827104d2128c2c587cb0f8a1d543e087c3095e14e42be82e5053e10845418c07075a1f1c046808f0ede08d455c81650f16135c0b887cd009626c423d82d1009a2b3425a84fb0e0a24a45db429f895e0b942be8539068a09c413987550f821f0c14f85e50b32166c355856711f626c43e684d70f1608145768c570e4a0b7c47687c908b62d5c08f8bf88d5704841048b6d08b50a7e3a5874911da192422d829f0ab5113e43586030946279c3df858b0faa1f2c3aa87c10f861aac3c584d509ae1f3c17287cd0a7215f423d83451312113c10481f7136231ac3a5874911da191c32484b50aaa059427d8c69159a0b2c16884530f8e0f9c639c35f070931ae29c8add0bd6166456649b1868a11ec28482cf12e224ac248444f868a14e42ad871b0e4e1c74464869f10ca2b742f582ab0ad210842278c0710b11aae43586030946279c3df858b0faa1f2c10286ab0f9a13443e782e50a7215f44c48aed0e361c9c464869f0bd6231c2108a9d0edd1aae4f387bf10d6081430184a30faa1f2c3aa87c10f8626c463585390a7a14d41a28c7105561a6434d869d0d661924476855d08ba116c28483cd085210b43558c6c98e3128c3e589e702321efa637c59b11f531b62148acd0d5a0b3c1774c6b840a1f543e585eb08422a0c1a28aed0e4e1c7c34f86b3118e0aac3b78101011a0eb405f82dd00360bca4d8c2050e9a1a7c08c82aa8d571afc01086ab05c226c2634c7450e961d2449486690c92125417a855b18cf051c00d81ef033126263ea85390f961f24541898905be1d2c3a486850c8e0e54632c56d0965318e244857a80f301e41c48007017931862cd85e497f31dbc5fc87c6957f0d2c55f4c5f84d20a8a62dc56d092d05ee23d817a90d721ac3c589e70f7e316c62ec1ff141a1e9262dc86b0f16316425187cb068a279c3df8c5b0ede047c62e855b0e4a23b422d845d08420f9c62f85db1506240458987c698bf1f5419185f90bfa174458bc4e9162d31764f387bf09461f2c62d876f023e21ac3c58c590f9e0d1429885390faa0c8c2fc85fb084209a422d8a1194221bd262dc86b0f1631643e7858709ae1f3423d858909461f2c1a2888107761f1c3e482d10b020b7c1aa8c5714be2684298842115060c8c2fc4c5989aa161a62bcc3b0ab531562fc85fb084209a422d8c5391de0aaa625c50b0aad21ae4f387bf040a128c3e587550f821f0c62584f910d61dbc2c3858911020eec3e387c9068a0d5462982650f4a142c27f851107f204643e6845d09a21ba437a86ed0dde1f3c4cf869f0d6619242c082df0552156c4d8839914d20e540ed802101d223ea629c3550bb2314c11483e70dd601b4432837098a717642e983e70c5a10a4229486b93ce1efc10284a30f96047c11e8c2913ce1efc11e84a30f96047c625820510d60ab434c86f10d66314c3e68587096313443e783450046156c0c484b11361314e2858c5184ca1e92435c9e70f7e08f425187cb189613e443586d30f8d313e34f82ac989b08f408f8205068a008c2ae87270c6219ec5f04c4b93ce1efc10284a30f960d142ae87270d3e312c3b7811f1629312e25187cb13ce1efc1028881189330cc3e348c7823e231a623c53912e230ee47f84b2986f0a2c2a44bc380ee08920bdc6d50db224a43208647092a0bc40bd84b6958b18442c4497b8966)) (q (ReplayFast.packedGroup 6 0x10fe0a087d30b22008c11e8b89040a06243e686730cf219ec268888313761f3c2dc80ad0a7215f41f38101174d0da614c843e85d30ba430a86090786162c62282e90c2a1efc1e1858b02821f4c30487d50b221d543e087c30afe0da43e782df0a7211643e684d70f1608145fa84fd120e14344858a99160e17942b684e2921700841a4898915b2156a483c53904e205a4252cadd118a12e222cc507144629644bf436985d218243ea857f0c2a1efc1e1858b02821f4c2c887550f821f0c26884d50f9a1e2c283820512fe2fd450f87330e7214f429a83490682267c46486fb1532299c13988fb06b60e541738bdd093223f43e342e982821f4c3e584590776160c1e087c90f8e0fdc1aa82e90f7e182c3ea8a830b2215fc1a2845312161ba4375853910ca1f3c4d68485120d0ba60a087d30f9611641e087c707ee0eec3e482e30b06024c3aa87c10f860d14174855f0ace164c2ca83690e721bb438f85bf08a61174283850d085604843e686c30c8a1b9425287cf090a131c2988aec894b0b7c29d8c5686d30d141aa83f70f821f0c36588ab135a28cc1b782cb059a1afc32683690f9e0b7c1ca839908560216033808486d3121426584a502e613e43c585bf040a2b7c39d42e9868a0d541fb85b90e661ce439d873d133e1acc365864911da26b4519836f08ba01b416581011526006c17480b906d201fc2988a710b02107c3e74a93868a26243e78485094a13e4549498985be0bca22cc7cb0b1611644c487bf1572050430c82e5011a0eb42fa8236957305043e984d109aa1f343c583450a0e081455c8a1e931302343e2860b115e309c4c444598b161f2c0a087d308b21f3c26884d50f9a1e2c1a2850715722fe2627c3ff189316d4473845297f31f2c1a287c902821f4c3aa87c10f8616dc5f38a1f0e661cec39e81d3040a232432488ed0f7e182c3ea8a8312c61a3422980dd07f60fac5534ab982821f4c28385910faa182c3df820515632ae42ae44598f921f2c0a087d31562159c2b485910b26165422c4ab98e3a220c4d8c3ff0b7d11663ea860b0f7e16042c581410fa61d543e087c3068a0b7c55c87c713620fdc17782f305a20b343e684d70f1608140108c570a7623ec086842b08b22bc636b839495730b7c1a2858102821f4c57883ff157216fa578c14117f21f4a558c58b0f9605043e9834515621efc1ff85b90e7a23b45784ab98e661ce439e899f0d6623b41cc82f308ba01fc00d8ab8944315f429c8a20988b1f24046843f988a0eb421f8237047207a414b4c4585ca309e261823897f3141c28787cd0f4a2ede03d81610455288e2bf8539144501e61af808d00f12e3e451835f08c311845ff4b15823e081458a4b6d8456051c2498ae58cb616fa567c4290856265a55cc101017d2ac6225860b13421f542be853900fe02343e48a8305be2fa4456839a89631a6c32486990d661bc426b878b040a08f42584a5b8d36192434b88830d2a23243df820502821f4c3aa87c10f8616444bf85b909f20c7427e85070f9a129c3e7857d0a722b742ad85e504e209cc1e6834911f528de25387cc93ef1bc434c8673110605043e98a370f960ffc2dc85910faa182c4fb4a37877a162430a89f796821efa47ec14711c1114629c8bf4889b1d543e18be30926051c115806d02320ffc2df873f0d3e199c60482a887a315742c087550f821f0c34c87390b7e16dc22683d108a215a41cb88fd01ce0aa24eac60b0b1126863e289a1025224d24d0c4af13121f2416f858102821f4c4d083c307821f2c3e3834507ee26c4179801b017201b44308b81150526c60a087d30f8e0fdc1aa82df0b021d543e087c30d5e1ac44cf887710ca29c4534885914660dbc26b8067059a28dc3c549a185be05043e98589017e1854305801b0f961f541a285390b220bcc5678be893130eec3e285891452182c17288ae90d72aec1cd468d868a116a2f6cadd0ace12ca251c551157e16642f343f591de116a0a0c4a313ce1efc435860302820fd43e7868d0bda1f2c1a282e50b061f5429c87c5115e02343b7811f047a1e2c0ac894d0f4a07fc2ad8b130e4a1f1c4768c070842116a457c3ad14b603fc55145ed8faa15f44c4829d0bd91a361fa87cf10d6180c25189e70b161f542be81410f7e1a3411a823904d203ec4c48297077607843b7823d0f161aae0ac819a8d1b21ac30187d50afa14e40a089e70f7e128c3e581650d1a1e2c102823d15da1dbc38d83bb10ee1f2416f84b88d1b21ac30187d50a7205044f387bf09461f2c08c85ed07760ecc3b787c718ba2c4a2f6c7cb068a1f542be85390f92262416f868d053615b44d0444f846a08e4134807f115e17aa1fac9e70f7e05041fa85ed0d561f342278adb0f491aae242886b0b062b922f6c2e3074a0eec3b7823d0f1617060b982388ae73114253444f90d6279c3df81ff09461f2c1a286030a16157439288ed18921f2c1e083b30ede2a0c08f845a87eb05044f387bf09461f2c2c584d109aa1f343c5823d0ede2b6c3d2814f125a0b2c16887c700f630c41c641ad86be2ffa0cfc3a50995050643581ad0b06128c4f387bf0c061f543e581410232067a1b6c8e506dd067e1a2819e85a71664637419f88b61bd4376869f0d66067c29885390f9e0b4c0b989d50f150b4e26484cd090a0b743e682e305de0ecc16887c6853f) (ReplayFast.packedGroup 6 0x5043e980330b120f0c3e588810f8e0eec3e483550eaa1f341a283f705d21e2c11581610f4a16160fe87c085d300cc62c87cf10b21f340a087d30a0e16143e389e90dfe2234168858911ba0ba22c2c03310b21f342c3858902821f4c4408901077a1dbc3e487cb068a16143ea807d045606440a982350f4a09a450c82890f7d286608f8c1e93ef17fc2d5844490b3135c2c347c1943216fa3aac2d10a0e12341b383f710b21b34365886f0e7212441b4c5670b690ba60a087d3123e0ddc3e483f7076e1f2a04ac3a3046d00ce1b480950f9618243ea81410fa600cc3c58ad1071e0b8c4fb87c70afe16443e288b1175a1f3c0b2853905be12e45cf8704806727dc3e381410fa602543e586150f7e18243ea803305d21dbc3aa87c10f8608140118a5b04d20f8411a873f02ca309454049f7812a1f2c1de86090faa18543df803306d20ba43b7858b15a21e2c102802314b609a411a816513ee0622568c1410fa6135426b87cf08b21f32567c20500460f8251bc35b085e15fc29c82df160d02561b48a370f7e182c3ea81410fa61644225838f05d21dbc04a878b00462b443e78bf909f2141c3e684d1090a15ca541c53b0ab528de0a087d307fe0ba43b7811f02821f4c541803306d21d543e087c3184e16e42df855f0ad2165451b86e90dea267c34f82ad04121b945678083072d28de0a087d3184e16e42b3855f0b7e0ba43b7811f175a059401983690eaa1f0c22e8457069615342a98acf0d2a1a6434d88770de2192425a87cf02e628dc3c54c2785d21dbc08f80330e7e1cf434f88ed055a08246134a8388960da41c782e90ede05043e983fb0a1a0d0c634873d11da114c22e8a83023e3172634c1410b7e1f4a62ec60b0f7d311627e8c44988f07dc37288fb188b164c2db4acf854e2b3c1564095812a2eb2613c03306d20ba43b787550f86047c15382ad08ae2b3e0fb8ace946f05043e98557030613e42838147146d305629e853511f52f361aa8a4387ee290a474c8e90b712b4630587d50afe0e3c16f844b02821f4c30587d51506164429c8ad097630a9c4db80ac91cf239c2dc4ba7800600340ce458582821f4c283857f09aa1f3c23d834505be311a27bc34512e100ce0a087d300661efc30587d50b220da41c7861515061f2c174876f07a213dc1ff85b489ef1cf447683d3822622521e8c14117621f4a04ac1410fa6182c3ea85910c2a1f2c1b482e90ede05cc3e7853917d21d143a5886511061a1447680950f8e01f4114825f0b6e143c3d2403386d20ba43b781410fa60a6411e878b0b0a00cc11c823702e20f441348227045601b403e87c704ce10140888a7d0da21b2c34f86670e720aa406d85b90b7e07bc016858f09f215ec0e584f7036d00ce174876f047a1e2c0a087d305320da43e087c300fe2eb40b987cf0b020f44113822b00da01f43e38267080a04440dc8a7d0d8e1b44365899f0c62199c39c897d014e036406d85b90b7e0f4c01943d185d21dbc11e878b02e61f3c0a087d306d2051c0a9815b0f4a1f3428a847b179a18245d387cb0536124c37b86fb133e1c7c1e84bcd88f605043e987d5147625fa5d6c2e906d20e3c47b4ba788f605043e985150c121f2c0ff811f09262e6e44482a89527135426646398be607b414b458585d21dbc11e878b0b0a0d4c0a087d305320da41c782e90ede1f043e1807f02b2089c1158b2b00da1f1c1b282670796101408881b906e21b4436586310cce1ce405380db0b7216fc019c04f063e00cc2c986388b0b15e4174876f047a1e2c0a087d3047208dc0b982690f9e2a4c3e586090faa164456e8745110625fc27c85070b0a1f32549c2e90ede08f43c58b2b15261f1a595c07d08ed2a4e174876f047205cc3e7823704d205940a08c150fa523760ac89f086d30da454987c686d305043e987c906d21efc30587d50b2218543e583b30b160d1459584d709aa1f343e782e50a0e14e42be88a312e2108446e4b2b8f920da43df86150f96182c3ea83b30b160d141af81410fa61644174876f0f16008c59584d10f9e0b9429c857d1146276c21083d90bca0e143a582cb0cd20bd2595c78b0fa61f542c887550f9a141c1ff8b2a971f141c5e64ab98a0e287a549c2e90ede1f241b487bf02821f4c30a87cb07ee182c3ea859117aa16e2258c2cd05dd0da61b484b1089a1f2a540c59112fe16e45cd84fd07de2eb2258c4b10f9a0da4174876f0b16047c0a087d307661f1c1a283f713f2256c3c586eb10ca220c2df85b909f2143c2b487a506de055c54044b186d205043e982e90ede141c25887cb023e162c1d987c7068a0fdc4ad898591ce16fa258c369089b0edc2c5436982821f4c174876f0b060da43ea86090f96047c55c87cf15261e2c11e8205055a1a5c34d84b1125219243e6850708f6155c47889850a760fec2264a938f9e05043e984d705ca1f34283847b15261f1c451835f08421a343758929110612442df82cb07ce0e12549c507068a27a44ad88ed0dfd0da60a087d30b220da41348a5b0f16135426b87cf0f9a2b74283843e94b70a64174876f047a0814152869914b61bc452cc14718550da61b482e5098608d21b4c369046910fe4ae897e86d30ba43b785830bb6050414c861906d201fc0b2843f171e1f1a21fc1410fa610fc3c584d509ae1f3c3e689ad8a0e25fc271c65b13d1)))) (q (q (q (ReplayFast.packedGroup 6 0x1f042df82a10e7a23b44ad4cd98a0e23dc0b2858108f6339425b807f0e0a08dc441829119b216da48ac91502b208ac26a84d70c0633cc03e8cf5879e2092679c22b0c1233d467c850719e615a403e8cef0d9e207267cc8350f6a33de1a2850f19d533d63048b5f0066165c679883517ae01f440f4cf38c12141c6798cef106d33ce28385b70e721bec30489e919de01f440e4cf18a0e33be1a28cea99db047c4ad89430dd533ae08983ff130b261422e491582b22452674c0f50d89289651288350f6a32e41a2850f143d28962838beb106e32ec512491584560e9403e858b0c120f1c4a889148437066c02f821a99c705c41498234922b162c30483c70456089c5d3817112292546148809519c52456304860b0c0600cc133802712a2023c48a8ce9009525463048603046e2544434891519d320545eb880696ab0b7c1a287050e16220c33485b7188a2d54177850d0d4a0b52673c5810ace15a425b8abb073133962c0850708f612dc382870b11061a142db856907312fae2838beb092d338e2d6829111f208d411b81710742152449fc4f10af5009e1088027127d33862bc838a976b2ed41cc48ff91fe155a66fc50f12fd18e60b984c9046a08e407d863899bb15f429c85071356155c134871b046a21dc0b28ab291bf237c2da45418afa09c42a085e696c3046466649ab8b22141c5f7454d885215fc2a688ab12fa01fc5b089aa8a9b0fdc21485910e721bb43a385b508a615345f44cdb8b7e16e428785970eda2d7c0194cd98b2e00ca66bc355199d02862bf8429014133562838bf499a7199c60446cf80ea1014367837099a3051c0ad89871069333e03a8cc495d7096c01983a502221674137883715d60aa2666c25b00662cf4137890e9997169c12d824e9987056411240a186aa330c050809d0d8228ca664c59d04de32c2659ccb30455330e1fb8cc2998f0d54662c405153d330e22b86e90dd6267c432897d013229f2660c7df03fe1ec265fc7bb0c061ef265ec7dd03fe1eba65dc7e503fe1eda65cc7e303fe1ed2636c50718da125a360c6c112f932de3ee861110491ca63018586892f141c4c3436b8b6a1ce437d849706d61ca265ac57d156932ce0368bcc99630fe462646e58afa1b92657ca2b006532b619d83390bf132ae32b80a68dcb14e43998877156516ee10480d90b7603243724ca984b609843e8826f0fcd329e08f823d139103d607a8090994b02ec00180be8987130c17247318b2215f429c897f17ea1ccc14d87309947101453e405f8336017c0ce4b4798b205cc5a34ca18b22327e1ff88e8993b164452a4b47891208d42f9854a93af05cc5a38a92929f219449489d6874b13542c58c5902e629ec11c8235129e0e9454985f31161253e0b9823909aa162c47b80b702b2253a64dc36d08a515ce24284d11616131c2748572993316442bf850716a214d429e85b715721ccc1a0834911922a642f44b0789aa162a383c7070e8e1c2c342857f072a15a42f2497b85be15fc214897b0ace15b45834993876210445ff48a9902222a2076c0ed1325325e51885b4992b0a2415d4c9386e615b42484c9182ca0662647c34508a52ece23e8bb2991b14e425a4c8b842a083453a804b0477022411d4a3b9476251a5c4c3f317110fb61f6842508a5108e2118a908a8f151c145c28b0bf532260e8845d08ae0164075803c990f19b401e4c8583a6073c25a4c8385120af415d8a4f0d7530de1ec83dd186e17e2640cbb5072931fe2b485bc98fb000c1154c7b8766162a63cc35f07660e1a63bc5930a0a16da63ac609144d31c626a82e48dc71894371843898df0854106860b051a0af44ca85fd0bfe16a462c854898db196c4bf4943910621941fb894314651b9628686e498d31b8421b4c5d87ee115a626c5e91212115a613c2df14e12d465a885e6984b01c430f4c1f87de23ea5fcc55d15b20bd25f7cadd0a722d42140c49105020bba3e4c59514d21f242dc4bcf8c12271a5d6c4d70b152e262ca85b896ab16e42db831d07d61afa5a0c70515e321941b749718b6a237c4b84ad189a2162a252c53909492b3e1688a5e94bb182c44048dd94ba0e6a3e4c8830da91e2e57884528eab10ac21188fa8e4712dc1e8c6470d990ba62108bee828301b437c403385d200cc2c381410fa61c8c3e684db11ba1efc3e488dd0f7e1d543b782e90f1605043e983d10f960d145e787c717b61e94558c25f14b701f411447c98b1e16443ea8289127a130411a43d191ba1efc1e887550ede0ba43c580330b1205043e98a29077a1f243e380751712159c51c48dd87a21d543b782e90f1600cc2c481410fa6313411e87cb159e0ef4380873f0f8e16dc168856709211c8e0b182e90f161d543b780230456089c03687230f4a07f446e87bf07a200cc2c481410fa6296c3e383bd0f962a061a28ab094b70f440a087d3080a16fc3e08739068a1b2c3e58a7d14521f2246ec1410532099a391c22b00da1d543b782e90f162e843df8111047a081439143d18eaa1dbc174878b02821f4c287850707a21e943e687bf02c208f41158b41022201b45aa4755806616240a087d311020eec1e187c70f921f2c1aa87550f9a237428787a51343058444e48dd806605043e9858907861f2c44087c707761f241aa87550f9a23cc3e782e90f16161c46e80b113421efc1028c3291bb) (ReplayFast.packedGroup 6 0x2c8e4ef86fb0e3e278e1a2855488d72c8c4c340a5936e029222fc45f08d617e2055c0230312278c0554d35935e34aa238c3c308e12a9643b88c914422d7416e8aa49a672104283884c9a630d1455c4d2f840a1e62696c59112c534ae17184ce9a531f843f5897b0fc92b2e3cc879715961e72693c507093134961dd82e29a47180c2d08d218ba60ca42ea4d1f8f7218243de4d1d8abe16da68dc7690c121d7a68cc7eb0c121f8268bc02114912b2e4bd87a280e301c456546bd85061af2591c53916453456168892c9a2709a45334c978a2a053c3404af58a2a0b4457a4c8990ca220c64b464f8c86193c0434c6587f616fa623c3ff023210a46264aab883a2aaa60ac6150c5d2bc601580b88b77165c2dd44a3865a128a4ebc07515e1242e103890a925b053c496411d803e0472150c581054114be2d58c148a5313544eb421d8a520c0c2974217842e010410e4b938412311a553cb93154d113e2bf844e8a6f0ccc29b442386b6108a61bcb651911241e2be8906958316045604a198586286257ec33115f925462bf8950982b0c2461b4b4b8666305255fc32d157d1d56198875490e300544384431866210c254cc3311531167e2cf8b4a959b0cc45664bfd8b0231925eec57917fd28de2cd8a36977b182c5de4117858e2ff202dc11700b51bce3a886f2950707d4541421f8b2a2f7208dc23d0235051610f814482ab08440aa46ad80321ab2688c7c506152cbe408830a8fa300cc3e84af1880a2cba1e8c3d106e52b0616f835508f60b4424a86f70dfe267c334888d07320bc41b9807f003601b405e434795e21ac208ec347023a0bcc56080ac9a1f2b242ea4d0d8a3e174a685c34505dd3426411835f105d31964cf887718ca0e62611c17318452ab613e823482ab05545564c2389a6308a5a7c5d9169e1752683c51b0ba534162878842912711e42b688930951095e13e85a704ad06de0db81ca9a0729d4551804a933b05c4147823484af095c4ce80f5046d25ee29c897a9a03044c1fc891b19ff01d44ec4cfd87f211724aec95d162133ee49c89de99f3220c2de4cf582b208ac66cc0030341275e4eb858a995f0d1c090845c944b1b5c1cd494188f6250250cc2cf10bd254621489630ad20e52150c2df05a211ec150419d98fa0672150c2a1096d245611c80fb04690a86382870b10ca1a1448f809914e106562c885e4812b0a8448a88590b0e162462c8195012a28943f18951077a289c50c881e98df064447b4a1990b220ac1aa8c6f052232ba4a8c835068a047c4a883c700fa08ac0c88153046a1ed41348a1892a30ecc4a8881f00660fdc4ad859711cd28960ca89150b1231641508a25076e0ecc4a880330b2e141c6788837103a27a432d889a94c716b45314a25832a025448a8cd90b120ef462c858710b201f411581470322054c11a82910066165c5124cd98542245462c8195162e206c41082df19b1307e14a8090962f0b442838b16873b0d5420280751459065648a8859183e210c62c8589032a0edc1d9839d19e5307e67a8c1e99e716842fe85f903da33ca67ac5a1122a31642c4819519c60edc1d9839d0bf233ce2a48303061213a4679439d8b120ecc1db85a118b22164221839d0af6122c18184eb19e7105c2e84c9599c608dc1d18936832b11dc67185a1195a31642c4858718de0a540488239032e0654434807d00120f1c23285f90a920c24278836586ca15ea232c46708ca0192637cce3046e319e6028936983f025448a858718b2162415088490fd2338c60f8237046a24dc0c883a30456319c4184c1f84d2307c41883b319e9307e633822b0322054c11c87bb00fe307a633c06d080601f44124c1f85be16040ff850b17be20ec1de8825183b27a453886850dfd2f7e08f83451839025648a8094842b01d420140958512338c49b83390b0e025410a8195009603f41194095851224dc2c482bf149e02544864b17880a1b3c2b48af58b7a1ce436586fb17bd0a8648a8c590f02162442c877f183e1e142d08c6f0ee22bd42ea85d309f20a843be845f0bfa2c5c2fc42a18b4211ec2258345054227a43bc8901081a1dec2c082df187614c46334af58efe3254679850b15e933ce3be83450ee216843bf847b054227a43bc89010ef6160416f8c3b0a6217ec2fc80ff088a0c04184840d0ba209942954c3b98761552150c3450dfe1bec476871f0aba1554150853116ea1a3264ac589077a289c3bc877b05be16041aa82d108f61dcc3a7877504ca1db428589e905021bdc37f83410692267c43b888d14e20e54259836f01d214cc29d83f111f531be3bb826118de3252633c5fb0bf203fc2224c1f922a21643bf850718b21e0423d8589183e1df41a28cdb0ef224043bd858105be319c2db858f0ad2165c01982910bfa17ec2108531072a2aec2594c678a0e11ec39987390e7621dc35986fb0c9212dc17984970aba0594633405385be16041a287c10b7e1ccc39c873d10ee1acc47684b3190a0bcc22e84530a66014c3aa4cdb87ee2b9657289e8983f141c23d87730e9e1dd41de8a270ef21dec16889e906aa160416f86f70dfe1bec140899f10ee223439c834106920e641ca84b306de3114074853b183d2456301860b0c1224543c287710efa0d141ff811908ba1bac4418cda930b0ffc08c898499cb0d146724a7390ca220c5394ce587ee)) (q (ReplayFast.packedGroup 6 0x12e021804a8fb7158c2af83f719c91dde0218a8506150ce626983388b1b21bc248434b8a0e2f9a0cfc1730a5213544ce8b47033d0ce624289b2866f1354268879a866b1e745d6883e833f067c11c42ff8ac2142c59a4049909a20ec1db8830808720440218815066a0ce417f88070c1e01243ff83bd1aa50126021881505fe201c307804918b2203419b82ff100e0d2c0218c3910290d2e1a587770092135c10a880a8697010c40a860f1032012419a83390786163462c846f09ae20341f3841105be202c3ff8a2105a20d545a042ff85fe20644bd833790060d2c19b47ad93d224ac2aa47938c1e289a19bc043102a200c4c8860f100e1ddc19b8339180e1ffc40c87930fb6012417f8539141a1eb40ff8b129413359c15549918eee289c4038345066e0ce460387ff00922164680880a8a130b341b744fb841207dc27d85091599206602188151032168469e49718cda1cda453c2cb113f0b7c68541218242082415647c5914e155a3c9cd570087010c408475982b62382335c48509a6264222cca2310f227a2182c34507ee16444b842ff8eb22032021c04302b20122021c3051016141c02480430fb626643e2859705fe1354406866b103214e422c8be710060d1451488068cd7010c3ed860b17190bfe02187db00920bfc2c3433b856a3362182c04909ae056c1828858860f13e461f43058092010c3ed82ff844e0ad467a41518a0e336a098c0010cd60542024c0490f25010e0218a891019010e0248793060e0c1417f80431a222d7c3d6850f03fe0cec19c88f908a22062023c1ff0a1e2fd2021c5b305322824405889f0eee01243c9815b045601b46a48047008604c403e87ff198e2f5c401880715560edc408489f8092227c3c94a099a92141c2db87390df62824544880d08f6124403e82d10ffd2a263ac88109413352428385b70e721bec5448a0910192a266a48a7b8df22faa504c0490f260cdc19d8173099e11e437c8492940f0b7c1ca475980921e4c0b984d514f5107e28685be883b143c2db4049809220421a5c33706720eec54e4049883a28243ed82051186107c4068049102a183c301825b100e20643e28119065709bc4878b108093107c40688c314121f6c102841d06720cec195880b009209643d6850f06962d0c3bb88cf0ffe10142df873b0c92155c29c8d4686971a5c34d88830c9216fc2ab83ff0a72201c304881880931f14195880b0b66107c4068a090fb6081420e81790092011c1a588070c12206414b853904de2bec5888bf5047a1d342878d4f0eee1a7c3d6858305522edc0808aaa8697165c50385970656202c50487db040a058408c8a570e7e1a7c1158b4305521ddc134807b046e1ffc0468cb310050cae20f880d14121f6c102841d0eb20cac23d850719ba2064304880715121f142cb8bed17d616dc50f81470e7e1cec1a583430d3e199c324855707fe046429d82a913e23022544c339067623e220fc8c314121f6c20f880b15121eb41328259102a1f1428385970b6e1cfc34f8b430eee300e03b887a9513107c40588c314121f6c102841d066e0ce454488150c1e180c4038819023233344018c071a2a1ffa544c41f1016053c2858a090fb6081419b833b1a9216dc5f68bdb0e7e1ce423c867b0df6133c24c816505da0612504cb6b083a182c40c8611102a164430a8807140f1eb4239c34517b5107620e87db08e608145038b390eed281e4e38881100e28243ff47ed868a281a369c14711b1107620e87771512300c403441d883a201c0898b8d103210744038473066e0ce401186d30ffe301c4018b6b08521eb434681fd07c21bd220ecb8d103205e45138c151006008c20e4473995a1ddc11e87db1aaa1fb44038a27100632b43bb823d0fb630540118179083b11cc20f880b083a04046b5441d82f20124021841d16d608626b5cc150ffe0b442bf8075123e1b1c36886cd119218c432080a705e201fc1c8823712b209a43e2859d0bd111ce60a87ff0b0e289c401875906560124021880d09b6171c5d08631043210740808d6a883b0cd419c84730582098420e4d6b982a1ffc0248075014e01fc0bb8238995b1fb44e388069807300c44087fe98070d144e6880306aa300c40c8cad0b1e168440a83f719ca202c5d08bdb0f593396168850706de25d42da4c0386aa0d14214897b101a107c6b5880a8fdb0cdc19c85890fda200c60383bb0ffe1ddc11e87db171a2064601880b1a2a2dac3d64c03883e2e844068c030f591fb63f68759065635b440c8b8d195a1f6c2c785a1047a20543bb88810ffe339465985010a1e202c0b087ac9adb10a44bd880d083e202c6b683450eee08f43ed8b6b0f5a2c3e0fe850b02261574587868c9adb25ec406841f10160d1421488810ffe0d546b5c2d11ad30fe464d4d679836156a20fc4d1083d2a261e18a8896d309645b44d6580ee08a26b1c25b045135860b08a529abf01f443d4d5d9106295a6adc1210c893566008838a9aaf279c40a4d5590322e3619c833b1719354e208846e951304b45444d5182320ab26a7c41f009205dc11a4d4d925227a26a5c20305513526182830706720bfc19d85970b2234446a3c8f9103135160018198883f0cdc19d841e9a87096c42b4d418782030269fc165135d34f619d83391032180c2fc4d3b98f60b8a69cc915133a012a69bc3b705c5) (ReplayFast.packedGroup 6 0x36d440d80771159243e137859d05ca36bc565890f1b6b10a44b1874b11da0464346490f84de20b457c82050232243a694c2e51a5236bc3ef486b92820b7c4354d31840a34c26d9c20519b936c61028afa9b5f02344574dad92f61ec253ac40d14e936ae03b805c9b5300441c64da7871a00441154d9784b21eea403c8071071333612c8228900f1f9c6668d970f3e01ec3e8889500ba20bc59e8745110608a44038a571099365e666807b112a01744178d631b59365623d8be2999b01dc6664d9184b6089a666c895199a0174411884d0a9a20ba666c8950f3e0174114882f100f04646ca405d811a02f405d805d100d0fa621283e8996304ec25b43d186aa0b441e88a2292ef32a4426489593de25dc44a883d109632c41e0882707f20f0441383bb10660d5403b822b028e25440b188449963213c44ac977112a1f9c1dd8d290fbd248e0368cc6912b2254666883b0b22248c4bb83bb10520f0440e8405106e0b7c2dc8733133e32c26c3c0771199333644a89231b321f444bb83bb10520f0440e883705be2be43a5868519632c9c538495188f60b444318494924720e444ac977112a1e743cf83bb07821e5c3ca842906aa0b7c1ca88ab0e8e2cf43e88d991b0d22564bb8da707760f0444a8da31aca10a44918d911049248e13287af023207e4666489599622254214854d10920b7c08c83f91246254244accb1077620c43ae87f1105a16441fb87170e661cf443b88c911da150408c889508ba2bf4240853f1b2e285425a4cb19b321f442ce826f1b5210a408c8cb09b5336643e8826f0b3a0eec3ae87f1105a04641fc8c4d1aca09943d881f905521a5434e88c911da15042f3845d0a7e2bf26d3cda71b5636a46d6c4291b2221326d4cda71b5136ae6d4882300f604646ca82289b5320bc1da88229b4f36a46d3854d1099369e4bb8da69b5325dc08c8da71b2a35926d3c82f1b4b0234592417b85a205ea6b6c5a71ad9368e41783c1103536860f282349b3f005400c839a83cb07940bb4d9d816223326cdc1f90f65327e08c8c9e94df29bc1154d9984b635926c3cd870f41365e2f385eb0b2210a44184cc9820a045401e495188520a7a20ac8c9133e0b144a887f086f3103420a837918c60c2a54ac831167a1f4a4e7c2d11252219454a89ce92ef25dc0b98239016211da650cd63109925de66488390fce0464427879f12ee208c1da807b045220bc2148d95194221326cacca904ca096c3dc87d103f2243c59e497790721f9c08c884f0f3e0d9c1fc83c5011a08e411b817504d201dc114822b14de0a5c12d8259109a1ee42c885b903f225da6c9c4291b2304646504c478b22311a664c3c11a4a0eec2b98cc90fd61f7c3f087dd0fc610a41aa83f905a20d1464d4cc99a4a0f042b983bb199220f4414881d106a34bc1aa8077045608a40a38d8d107616446c7c40519c93636168825b04ca00cc3d9826f01a3142c56187010dfe1a7c341888d0552070c0688372999334941e08573077633244198827108a362e1aa811907f20db6168836d0d91332669283c10ae60eec664881b0f2a207c2148205068a046434686ef0c92157428585070f5e362656d8824999334942b983bb00ee08a44568cc90eba20043f88797106220ac2c88500999310a46c482590066046466448ad8452099412d803304de362c03f88ad0f2e1ec468a882a915b10a459088ad12f9362e114825b045608e411b8175052e29be0788a6e9b1315343d087bb1a2a210a265c1731a4a13542654d878f2e15343ca474184de223c3a08b3c910f047c2af83f7110e17844744c638b46318a6c2c8270afe206a6c1c7df047a1e5a5a9cb53109d360628e84aa9aff01b454f492182e624826bec50f0f812ee616d8bb89af7006c03680b89af304a4091804a9aef149c5bc4d7590a215f44244d73907a15fc4144d7190a215fc4184d6f8d620bba6b6c25d0ba535ae3d9851f061530f62d08c3c9acf103c5974c8b809620345514b47968e322a521c06d1485355e3bd85810f01355601280c09aa7203411a823702ea353e044804a88d32fcc2db4197840a2bb205fc3c31a9e02342c5858905ca0eb423489af032e02fa6a7c173135d2d1e16887028997132c266823503da2d1a6a4c7870afe1dea6a3c7eb0afe1f7a5a4cb490afa15fc4164d3d8f0e15f43c04d398b4218142fc4d198a8a12242674d118c0e168461f4d038a3612aa67ac82f0b02211a66dc415061533661d882db18e532ce209840b165d32b6318807f0159322e2af863693672d2404a89b2990730040bb4bcb85122f2c15d8063046a077c4584c3f990624f261cc83513d220da5decbb71a3128a61658a2896932d244254bb78c2a182c41e4b8d80fe059413482329693160441949fd969227f44284b498c06182441d4b41904e180c4124aab83fe2eba544c8210b02206a53ac415167d29563ef85810fc928a61f3838c93671e742c0879693231604414498f9056160441f43f5823e0fd415349578f6216043db4935884223a2497c55f14a9010e0218d389257010c49740ed808603b2490c043191522c60218d02915f010c457489980862d22434c04317792066021898e838f010c0e3430b80860c2a40ac043124120460218a74901b010c434428d80860a32405c04312ad201e02189349007010c44c427f808609fa3ffc0431161))) (q (q (ReplayFast.packedGroup 6 0x1e7a138c36b0b222bac14d827304e209a4050880b04460f5434081470f3e08fc3b2880f02b61a244208643005e25aa340c147078608fc39b86890ea21e440b186430d2600bc34043d58446164414d827304e209bc13480a1175210142dc873f0e721a0c33d86fb101e08d40b281631082325c28a802f07a92ea611a889b0786162c0b28179028e1cfc33d818500360304401817502c6136a405c89d06d51cde405802b0256030232fc73110590f560a7850316e206140df81af00262ea21b5c3d5028e164457584050b721ce437d829b053a0dac3b5815b15861dfa1b5c1470b2210142dc87390d961cfc34186670eea1dcc3a7827304e209bc0b1877f192e145401781bf0e6e18fc32f8c5100e6188423f814306d5314606c80cb05a20dd21eac59115d610142dc87390d961cfc33389f10eea1d3c14e827304e209bc06d80d9005e18fc32f837101970f541ac80ca95d709bc57588c3178e31443e94bc784b6365a575c26f11861f2c13787d1053609a405082590f72164420285b90e7e19ec1e1823502ca01dc115814707d2061400d816301821ed44018cdd02ea1eda3e5c76f04b21db21f4c15902be1e22050c5db05320284461880707d21e643be85db053220e43e581ff178e2bac41d4bc78bb616cc287861912fe316442c87390df630e23e5c7b304ca096441d8619006621645e282d110690fa62ed829906ce0284403877d047a1f2c1f48dc910751f2e14c85db100e02843be823d04de1f2c461825b04b220ec3d981110b2207e42028bc698b71e7c50687b8989b24243464c0d909a36443e84a9b847a1e0a445c6990c6a1bc45f040a18bb60a641b383e90142222c4038785053218644cec3cf0b0d245e08c86c8914b0964452464f802a193a445c3f70b2216e4251c73d02323032050c3e9100e222c251826904de0a743c1823d101e1fdc3b2884d0fa21e7c2c883f7014223a438b882f0bc61ccc39c8aa3046a267443b86cb009605940b98071009a211c39b8621090612d2251ca9b023e1fdc3b2884d0b220fdc6268425085a1c5c399873f0e7a232434f88ed0bce128c154488b900e0fa448b888b18b61e0c42683f70e2e1cfc34f8aaa98b709bc3dc8b5f0fa1245e40383e90f061e7c03a884d12861a5c5a148b385a2316c2da488b9166047c1fc888b109922ce6c6878487d3201c45983e91a52044409a8dcf122e08f43cc8a0d074a1ecc41b81ff05521a544648b111a8600ca48bc111122e28341d287b3106e07fc57d82a300661a5c12d8929044e056c668850b1069245e03a8c9b1186096c3e5859d02221e640fc82a30d2e198c34a88c90ebe1fcc2d9801d0bce0f9c48b810301b603240178031169534a641c83e99166047c461826504b63714019859d04de0fe41f4823d1a521e241d287b70d92242456e43e987f201d413783e89b8b230c13288b3195234a43dc4daf917a02a21f4c11f07d134a608f83f91b690fa64478d290d3a23b408f83e89a531a6434e863511da34a40574cc390ca28c21f4c45d07d21a5434b86991192219431a8b6f06ee28c418782c31b892eae42b879e922f0ab448b80d893cb23bc153411b80ea08f432a86350cc6219434c80db06ee0ab41538bab02360c6c0fc8c089167201c3be8783198601b44f2876b02320fe436486eb10ca0ddc4ec82cb0efe056c26b8859116612b24f2c8070f06373c3be8daf13c937561fc86c893cb201c3c189e51987373c3be8dd50ed6330c132811907f236d43b64dd59b9e1df41148daf84ca1db408c83f903f236ba6e9cc0d0d39374634b888e9b9f09bc0198dcd84b627946b14a9b900e1e0a1efc26904de1dbc2d3825b1996174c2ea8d2107be2a6c18541d983b212d26e5c4850c7137162f38dc50bd1372608884051115371e3238658950b17546908a85082d37162168b4a9b8718a43734dc1828e12622f6c53910ee23242f64d03890e340a6dfc4d3095136f630c89009b7336e41af8c0711c603f4223840d177f2efc6394dbb8776294262dc7390df61b2c62d836e9b7331c42c54db78a161cae1a2872a894711740e984a29b6b07fc6d7ca110d91369e27c89de991f22541154c8185be3202128c429191d03de12680f704a1363608c83ff111512c635684b0868f0b441a382ee85a72d2c16985e69b171b1c1b740f781ee03321cfc077073d356e2ce87d09a53015c22e4cdb881a336a629c20518a61a325f7c0cf06dd04360868d5a9117222c38b4bc9828e1252523c4a10ba5163636685670b1913362988165099922b616887b4912b00441c44807817a201c44a884f121e294205eca47112a201c41e87eb104e22b405e8ad1108a36ac6c58832817b201c4138077100e20f41fc87eb0232225442580bd00ba01fc41982df14e2267c37486c8915b213c403c9ef112a201c52888ad0fc21e644038895121e20746cc87cb17de2b446d5883510520d545e48c9b95b61eca5e4c2d1040a053c5618d8d0dfe08a44468bc897df09bc2ce8205106e14e457c8bef0e9a1d2c3a4869f0d0a191c32482a90ab6045418988370a721d7c3f982e51b5e20a41aa82df072a241c2598481153122b640388950b1222b430c4acb88f62fb2456c807112a243c45687dd07f234a41a28ad11b561f8c3ef82d108520d5464d490f80f630c46d348ad900e22546cc803304de16744878ad11b56) (ReplayFast.packedGroup 6 0x247a068c09d109a164406887310a1e1ee4452895d0fa1034604e884d163a210204ec29901420274307830710b231645068587144e153c1158d63028e0644019823904de01fc24a883f105a1edc65d82d106aa034224ac26f16221d2c3a486850c92309c24a454f8532021404980a1013a183c513830710b23164506858700da23dc0b281911b2200cc137854f107e20b465d89d10222284a2a7c26f0b3a2c44252874905be192424a4307810a08f40508299013a183c5138d8300ea161c0498307066e2744366886f0da21a7c36388c91b9a00cc2ce826f0bce197c0a389df0a9e166232fc94d0f1207fc2ccc11105510c1e3ce8975163623da04ec08501422d9c32f815b09ae08ac5d3816500da2eb42ed89f308960c1c3b387f91092012429c835505be25d413485ed0d2a1b1c44984b312d61294383809d0b320aa418b820903ee2a624bac237046a01fc0b2896a860f056c115806d01422eb41db85db13e616441838cc710590c1e0ad822b09ae0c1c398465f8bb602840428b67053227cc32f822b028e054c4ba884910861eec0ff846a92eb16442f5883f19720dac3da465f80da02142ed80a116ce27cc32f83b70b160f3c2c8891f107e1cc428787b516be2b5248fc50705a216dc39c86cb0df6324a32fc06d0cbe20c442484031085197e03685910cbe331c415465f8b22141c16885b70cbe25d448f4b67847a176c3d0859116ce2f065d28bb38ae634dc5684ba58f361a4c5cfc2d10bd616dc0a3873904561b2c37d806d19252d9e11e879d0e622b5e2c886930a1e1e244528ad58066257644d826f12b92b060ba8803120d11fe06b836e8263141c168889b080a1ce42f586cb0df612442b6847f06ea01cc09886211992306255dc491192615bc2b68bef048910fe2c8843f0bcd2a762cf885e89c7251c28a84e2946f26ac2858d4d0e39125629c882b1356125450687b0945f00ac06049ab83fe312a24ac831163a20aa219c877145e2b5a1f8c4db0b1509c61e18ad081bf183c4e3408584e2037c04280d393de034a11fc3c31759034e6c3823f0142248c3cf8841109a166c56d87b9029e07e4168880f0eca1fdc417835501a6125428184990ade159c28b80771ac61f441f886c70da21a2c464869f12f2179c2f4843303ae2a621f8c2d1092a2b541b7807307e22eca491c3c31496210c4918dab1061248e1e18a4b113a051c3d0820505a20d540698ac316cd034e38086ff0d3e2234154837301a60dba11fc0a1135608fc2cd8591124620ba11fc59101420f0c56882e5146e20b454e8421047e299a51bc5911247248c46649ab8b220284284884105a226ac2cd882e93570d544d5450981420f0c6d580a10786162c26d889d028e164446985eb0a120cda4d5c405178114262c885eb0ec21fd42844907800a0302284c591080a226c399873f0e72232434f86cb14ce179c21985350a7a1422469c82b0bd70b4444d865b1a4d021606f8085157621344f78d870bd51a1e0b18d908bd72b6c3dc879f03f21a04420459b877236aa219c1151a950f461dc8a9c847f2e7c3a2408581be09c405083c3149602140bc80bf175a08fc3438433108620c4560814713e20f42219cb1d0fea20244d540858142037c1e18a4b095e09c455d87a10a72081417288d30ace02142f5874b0e921a143238c51174a12d2042c59b0b3215a42b3853910261fe405083c308422a7441882df086617b42598c570d2a1b1c385833d06820aa434286a102020e643258471010a0f9c51848d3840a14e405083c31496204c3fc876715ba1d143a5874910ca1a1432386490ab6241c418805d135e234c036816506a612e41738372920f081416f8c510866241c51b4abb84e22aea628c355140d2ea6257848d09b52e9669f8830963b141c39840df81be1e0a22cc173160e0edc47b40df84e202842ed80df02f208fc34389f30f022c743c2860f141a289c42c876d0ef61dfc2858458963b1dd43b989aa93e713545838d370ffd26ae2c88add0e621d1428684fd11061a844b9c3ef0b71037e13880a105321dac06f87850c1e289c1698781040a113e47b876b0f0a183c513877b06aa23cc3bf844f0b0e176c1b3816502ea12fc6e68973046e0a5c078801d0826102c5bc836492e7051c03f800d045209943b6850b15861bdc38086fb133e19ec38f8a71030a0bac2ae444f85a22534115876d00da142c0a789f285a702843078a270ef60b7c1aa876b0eea1dcc3a782050a7217b438d82d30472113c03f843312d629c40b486d90c8e28da169c539095e059458e868881bf1dd43b9874f04e202842c889ab0f0208145d283b715a21dfc28382d1157233544bf8349068214f4399873f0e72232434f86cb0df60aa44ef80df028e0b4c115806d12e52e963ba87730e9e176c3bd82e3193215cc3bf450986aa142454c49ab8b2209c456e89ab0e8a2e943b749ab840a26ac3bf873115d72294287876c9577164455d873311352aee4648adc946f0b7c29c8a370ab6155c25983130692120447d496b8a721a2239bc50713d10dae287845084e309c4137826901420dac39b880b0fa20034650480b878608d42c5819100ee058c00280c1100605d426d47378ede1e140068d6286d709c4137889d06d51a2616f8a71157612e2340c14f08d7142c235436b8ede36443c2427186d609c46b243d582b2)) (q (ReplayFast.packedGroup 6 0x2d244e189af077607a42c482970c320b9404547db8abe248c4268b531b560ee441c80770fb60d144208d6117b61ee24e3c3bb1b55248e1028179138e234e14c88d310620eec5288ad11245234e2af889b0e7e1a7c154810111a602341dd8ca491a7157c1718573113a051c46949c782f236945a449b393e6186462c48b7874a1dac102889b0e7e1ce434f86fb055204643be8bb30efe141c54b48679b9e1e0a3e5c785008e1f2c46140d390ce27bc069448b87d22532069c0250f3e021445b87d10b3a122c24a80d310cd1a060fe868081f703ec53747c987d61f22252c57d094926b62c08c8092ef134c6e549758afe311a344c5810d1117b62be85ec92e30ecc6dc486b8b0221aa4aec9b319e901e61dd8078928312146df49198b023142488c581128123160948af081170ee404548b790ce36640c848a195b61ee2433c0250f051d361028188811f023c025448b832200942458782822b0454156448b995235920c8c1910915197e03f8527822201d40544191810a149c6e48527032209bc2c88025010a1f44088889b0e7e1a7c15681ff16be1ee2293c191004a27bc3c1448b804a21320c8c025109a00943cf865f032200946c38782832300941838840826314e466a820504110096012813101420f842458191004a04c405084e38126135c22c844d109220b42c88cd68917176c05080250262064411f8bb30f0106460128131014206441f0c60f10b10646012813109ae02842268190833b135c0ad819c83230214012819107c2122c16f85ed0d2a021443f44338b22333a1f0c8310a72011c3d88b5f07c10646012813109ae028422680250262028411f87850ef6164424582df163e1292098c191026210cc41f4131814204c43078c590049122e13489748867064405081310c1e00940428a2701be0a642c38a0d091632e457d8032832304c4219819088d7044403a88a113a10646050802508d60b4404980a10c1e00940428a2718b20a642c38a0d032232ec3db850b091600cc2ce82a50d2a1a5c345886512522aea245cc6f1b2111ae3078c59138e1e02219c1310142183c5138432889f13ac2454433804a113c1aa82d108f610cc169806d0dee2f24115419184d209bc11a803303223642227c539141a28dc3d8443386aa274436382d385be267c5328432841314e4283859112fe31b466e8be70e6608240fb832d10ee232455a85e7002e04ec23541318262009404280a105a6009404280a10bb6138c227803304de2572271c03315f22d343a642d385322d7c16988430f6a32e466f873f0d3e22da169c2d30bb60c1c227c9f310910c1e2c880f685a72d7c1834131804a02841698033004a028422781310efe20fc1e18b06826300944f7826f0b3a00940bc87850e9e1dcc3ba83510e6623244b78130889f16740128af90e8a220c22789ef06a1113e5d1884286a318dc3c242d396be27bc16943078a720c1c42180470f690c1e29c8a37135a1eea169c5db0f0a1dfc3b684e313e61e0207bc307028e17aa012c0f705a6009404280a10c1e149c01985db089e0d443ce45278b4e096c5a785d31a42102c28d85c486a32bec0ff878904ca244207bc0a1004a0b4c29380851496183c07b803304de1e6c168807510fe219c1a8425d95ba231451140f78b4e097412d85d30baa348420580f68a4f0b4c05080250c1e271c3b5425d8b4e09746b685270a3e175420585c481ef14ac27780f687bf169c1ef49118a4e24642ecc5a30b4a0c2a169c2d3004a021448845278826149c2ec496b82220aaa488cdcf123d1426205830a889f142448843df9b22096c52342d38142009430785b30532271c10283df144e0b4c227878092bb02146e445c790161a620b7c11100ea171c44d4049971605ba012c049004a1e8404289fe929f0b44615894f0ce5247e1028b36901718d43788b32815701d40554049804a1e140508025009209c4491873184d2202c44e411b8222101408d8b2c804b012401280a10b22176c5e042c985860b2424840258cbe0092284cd370ae5009602487310ed6028401282710a1100961e18269046e08d404481750096200c012807701811cc639882050b2202142a782a48e6309bc134859100920214050823502ca1cc41e1889d1186088c5604731840a226c39f867b0306051c115822700da1f2c663814f0ef61dfc1db8ad08e0f008c0c4465787d2089a068c2591ac9012602487a101a21e722e3c6570151034629c859115ae16dc399887711922be456e803304d208d40b28ab30f362294023878880930344024865f10910f86019826f1b91012606880850142081432f88130ece112c01183e10b8e01241e7858a8cbf16442cccb430a9f221444d446b92e205b2068c46b0456058c06880a0892b081457b446b8142034423580770ed511ae04280770f0a1e041028db10a721dbc5758bf481a30fc41e1876b013b1e143c08db30efd0216042809d01a208f43cf8a0d0f7216cc0ff846b045208ac4bb814702b621040888b9b158511ae11e879f0bb60a640f0823d0f3e28343dc81ff0b6605cc4238111065630340a3815b08d621020f0c235122a05646c8829703c2351221fcb5f178a1f42068c085013a08f43cf80d1108e05cc19c8085013a0344423823d0f3e05cc11a8269109a164440787650fee2104699843f0a7a04c2183c22b00da) (q (ReplayFast.packedGroup 6 0x4c4224879b08e2364c41a4477933e281a238c3bd160e20fc6af814b0f69112659d806084e7081451f89bf118d078622d8c2d05e5011e14b813100c2011c2ed829903c236f42c8809304e6116423882690892044460c447192020ecc2c5835f046a130c230c461180d09ce595879c83c312bc1728c070766176c1f8835f08c22402023c297026201840f0804704e60e943cc8d930f2d09ce4168d93106d011e088809304e611643a887970afe011c224cd5f0f1109ce2ed8b490ec620b40238d5f0f6d011e283897f0e721bec1648733133e16440ff804718322ae413482730bc60d041a48237169601fc1ad8396852f0a5c03043f187660e161af8351980e276c1ec8bbe82630d442ed8299026215f402189b3104104c6098835086e7145451d4131804a207c01288250bb60a644d9813110410d460308043104a207c3ca82978b22141c60b8b42851f176c0218d84840710246b341158406045211fc385093a15ea0c5c57705b60e1205ec50b029e1a5c34c869b12521bc4324849903160bb42ae409d82ca0b7c25240618086018404e80bd104628743cf40bd813a01840218299047e02f41e08a1d121e1e8205ec5db0f2a209426580df104215f405e423f8086027403085db053216cc2c8823f00f622041e0822b00ba233c50e81470f361a4c30c85b703c21ce43ce86fb0926057c17184790f122b045478046847f176c14c8795099620842be8807047e078440f409d80c2010c2ed87790f061dac04e878513a60e943be89710f0208264bd877a813b1dac04e8bad0efe0784583878083c315f4104409d877a0ecc14b877c80c3010c2ed829900c202740f08823109a01ec115828f1b562d4c40384111b510a3e2ed83b5077e2d4c40341e1813a010c2ed829903c2037c403828f062b0f04487428f938e36120f0c04300c202740f085db05322094424807b11020f0446780790456186442182051ae20b8c0af88950e621eec56085790a16133c29889ab16a21c742b38929166907862ed82990afa201c06f882500f6233c115884302be1a043dd409d808601843bc87830f0a081404e83b300fa30c463c409d93a61df43bd807d16c208a2030c1e10b66010c2ed829900c2201c30c857f013a208c5a983b51b5502762c483bb1b4501860f0809d0b66010c2ed829900c20a3c4678822851f27cc467882080c3078404e85910086176c03087f710461d94423887d1082081403d83bf0f7208ac02e8bed128e325c0238bdb158220bc5a9847d0e660c54028853d046a232454c8d1280c316441e1835100f608ac02e8061107e20ac102857f112a057c17185790f6a2b042878235099e09a42988b5080c30f0c03d805d045608a42c885b30bb60a641b9889502be0b8c2bc83611582099c11a8915099e09a4147804b089214c440180c100c211c41f385b90e661ce446486fb0bce15fc17f87b086e70f0c0bc83f086a3164440f8821040a33542838531143e16dc44e873f0e72051c33d86fb1a4e124c1768479030a059469a41e1813a010c3bc878303c21e0214bcd930ef507862c885b30bb60a640f0877d0c3223cc698877e83c308143b9874f0b2216cc2ed83bd15a21dfc66a8ab906a214d429e834106921ccc39c899f0df601f41158895028e0d4c1af8d270ef635241738a990729027604e8077119a027403b814b0a72081466a887b0f6902760218779095e16cc04e814b0eda0584470414b8a72011a00bc019002e12da070c513092102ae418808d0f0901a607080690c9d022e45f8526808702ac02185db0532052c3cf808b032315f40f088468117022c0a5804301561e7c0888191141a1ee40ff85db05320214155869511920a5c0f0c17303c211da14bc847162237343e8419184de350c3e8414b8156010c04585db004a158c2be857f1b9e052c0888191074a1e641a28ae107f2246a0c8c1110f3a20dc50683f91b6a1eda0a5c60f0f26161c3cb84d51691034e007822c80bf01d41688b2d129e19540a5886512520dcc649835716fd010e0c8857d0ac615842af85db0532034c426884709161e7c0b98235122a0564021829703da22ec4208d33168d010e0b9804300be134c6c7884089170644069884d0abe166404540d38322157c2ed82990156034c4d987a1174a23cc5d9861881a702ac0c8857d0abe022c2ed82991aea1e7407b883f10b2138c30c40ab811602ac05fc23d123d02ae0458269046e01fc11a8165047a0814055408b8116166c06985db017e2d4c6d588a113860ee40ff8269140a20e205fc0d30b36022c2bf857d1b321f44137848b040a234a045c59b01a615fc2be85db017e2d4c423808d0472270c0b9826901161e7a05fc59b01a615fc2be85db053202fc2cd80d30afe176c14c87cb13e6248c102857f04d2177c4e1883119aa20aa3e5cb49138609a4491459b81a6176c69e87830fb6034c3c185db1a921f2c3c9877d10ce166a3e5c7cb01a61e0c3c285db1a7a15842af87d104de22da3e5c0d30f061e142ed8d3d0ac2157c12088b70bbe1f2a245c8d303fe122c3db84cb0f11234e06f89c7140a20a23edc3a50ed5166e1028a048997132c58340bf817e0e943cb859b1b7502fe5a4879d017e36ea045c7db040a0a640458b53108e270c046823902ea01dc07d829681170a64045817911a5284e1dd805c93e723cc13886188117) (ReplayFast.packedGroup 6 0x184011823d05c620bc26e820504ba211c4b586950d32232437885e7099a062209cc0470b4e176c012813f082221043cf82e3105e096c2eb813909ba13e410281c1108e131c03e85791ab208b20e0ca230a7223fa09fc0250086208a069c34507e9033e12d8d63017f0dfc2ea4025817e2cac05f804700c200941f0885902b636443e88043103a033c4108941094e172c06940cf823e0a641958a0d1979009605f80cf00c2176c14c8025027e07043e8859d0086207c3ad87ef103a047c101882118b2135429487ff098a18e2101c3450a722b743a5874911da192434684f709f6156a0e0c29916be010c40f881d0f5e32f42858bde827f02fc0308093078e2c1c021881b104225ec40e4025817e033c02385db0c1e289c62c8b49004a206c40f88211a861f442ce825c817f04fc05f80470382010c1018794838304fc05f80470382080e2ed879307660e1456882e483830184023813f017e1e4c11e80cf0bb637343e8893b103a08141a28273023e282416e85390ae6208205fc0bf008e04fc3c985db00861e541af83b318f624041f881c109b502fe03080cf017d070625e857b0b862ffa09fc0cf008e01846e687d1027e02fc3cb879908522cf408f8c4c830308f42e382aa827f274c09f414383f227ec387413f851e009405f879482371b5c34640cf9b9e011a04ec7591045011e14b80470f3e02743e8811b019e09bc030823d10fe1a5c441835f008e21346c6871710720f9c1a840cf808e213404e87d10f3e176c4178b5300c209bc011823d0b22203c3b287f7022221fc5d886950d2e1a64040868b1192220c31a8a670bce02bc217859112fe1c5c18e84e1019e1b0c1238245028618a204ec0470f3e060408d8061047a027402381c1040620e409f8b7b0f721a646b0863500da329a09fc061022208f4023884d156e1a6437886350d2e220c33f81f90046203c3b287f7176202bc033813e8383011c0308023047a02740e087b91ac204440368721054d07060238061105e176c5a98023047a21342c8880f0eca1fdc0fc8ab70d2a1a5c34c88c90cfe220c31a86f114ce179c2178b8b03f208f40888a4d015e020431481bd0b7e101c06b86c309ca07020dec5190a0a1b0a0c0c0470f3e046c04e8269008e0184011823d037a1ee40fc81811072047c5d786990c6a1bc45204181808e02740de87b90302080e1af8cd9040616bc36d41bd80fa35820c0c1f9008e01844178023047a213440787650fee044452682ad01021a5c34c867f110618d437880af027f25fc38b8c771712146406b86c30c5205240c0813f0379046e0238061104621343cf880f0eca046a1f7c3ef06ae2a7a219c26711850f4e0a988e086a30ec45ff409d813a0a5e0238043033f2cac41140a5829e11c204ec0470f3e011c42682971081011e0308047013a0f4c41d80a5033e0d442ed829910b236f44bb88251aea00921a8c11f10622a542148c4c833f10cc26b858b033e0d42219c5db1ae200943ac882486a3176c6ba8025104a0ecc1a843d3813a011c0218825077a2eb4052c09d08921e8204ec047013a1d6405283d30bb60a64528435186be0b941a843d3814a0274023806107660f4c3e8826f08661e644ba8796886709bc171847d09a212142638531086511f6011823d04de04445938bb0882b120425943d387660b8c20a84d1090a131c29883d3086716442ed8111093a0a9c34a86971192220c2f3892f1ae50f4e1d98269092a0f4c3cb88a5046e1ec403f847c87a716442148be912120f4a20ac4330766044424e82a70d2a1a5c34c869d110618d437888ed16de10542718798882b16442ed8b491192179c53383ff082a34b42df845d105a13842a08afc89c7008c4528d9b17c1127614c823d1b0625d43cc4433876604441348433092a364c64e87970e7e008c6568236892b1e6411b88a500fe1ecc23ec1f9029510ce2ed8b49053208f46c182370f321e7421482df00fe28941e9414b847a10ca052c09d077a011c5d6814b013a0ef404e804715a211f46af80a488fb1f4423e80608917008c3a6447d847a09bc48f443380460444526414b813a011c03083bd02962b4445280a50866059411a8269123d11862108c0688670184011820503121bc4230414b847a2b4445280a58f3a052c3c4409d813a011c2ed8299014a186442c40a5813a011c03080a50fa209bc219881d0f2a047c11e82a70d3218d43118ca6886700942b185911b9208f44668a430f3102960528433103a1e54011811f047a22943d781f911162ada219c0250ac610ca052c269014a20743ca8023046e047c11e88a500fe1ebc0fc8a4c814b164401285e1014a0094443875f100a046c3cc40a5847a0a743cc83f711d102760238061014a1f441378093013a11f2052c093014a122c04ec4d70b22176c22c844d1692009440d8821013a0672245c0a508fb11f46e487951b9216442ed849517662082052c2690126176c05284d708b211345a4802510422d7c0a587ae814b11f405280430f290296088848b028e008c11b822b168601fc03680a48917081455e8b4288fb08f45b38794826301fc0b2886a8033006400982f2808f04c4030804708fa2cac3d0447d8046081411e811111fa2362238c1f911b1118634c8b42808f04c42ed8299008e11c41d9835f08921e6c6de8c7b120231c423044719056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5641158345001e34041e784a9108505be09a84190039009e00480c310620904134829902de009c4fc87a0804f21344618ce31916099c1e7802682df20c441d82471099030e3e8826f0222002407c82ab04d2096c0b78603107209a466580c3013a2ebc34b866300ea06da155c00904d220ec08f88c3178e2aac34c80750c6a36ba137c00901f209a413782470c561814426426f9062181412d8d210ba6175412684ef0a1106de1fc80d882df09342fd8d210baa13d43bb40f98b4216b43e940e781f20f942224057866205ba009c80100ad002600080130012163c0db87d504d609b400080e70fa90756671821e836f00242c781b703aa1664609879883ab06dc00480130fa2163c0ea859901ef03dc3cb41d5836e00242c78c750b321e7a0dbc00904d206dc11b807f19c6163c04982ab0b660a6430d8839126e047c1fb8934836f09a411b80130fa206dc63a880f03a906de6718093036e087e30489370423110404841d584d2002411b8ce302f2004c3e8826b0b5216ac2d9829918ea023c3b28b2f009a0f54461830d045601b41338111174610140dc8cd30e7d06de07b882e82df0cbc14f88008013004c3e8826b04da002400087d10b2e039e073883d023e0fdc2dc88e90e721cf436588ed02de20f41fb88170ed20e3c65786450dce10e45ac821f00da0b44466884481cf000442787d10b2e039c0b7c83301ef0d5451540e7889a166400087a309ae03dc422400980261f44136826b04d208dc03f8009047a05ba004c0e7046e01fc3e881d50b2e09bc00481b70f2e1e6403a8bcc836f024c1554009837208dc14c809307d208ac09a8009036e2f5c3cc41b799c6023c10886b7069e0c9418181b6855702540b7426f8b660a642194203846e17f41d1858883ab024c12386090bfa072e220890c81cf1f442cb80010eca203c08880751746101439f87390e7a1a7c33386cb11da036c06c8a7d005a0324073883904ba117421c80510dbd039e417844b01ce0aac5a1879f02a6283c6718c8b0a92084427484f50395039e3dc844b071e0aac298850f03fe11a2009c26900260cc440780e7100a047c03a825c81cf000440b85ad06620cbc123880106aa01d42028cc50abe2182071c3e51209004e0888012819723e44c0890480af1fc43ae88fa805f16b42fd8a6b049900562878bf280270904134800101260054073823d00ea1014017894304ba195437580eb08ba08dc03f80a70026015c4cb81db03aa032c3fb878f012a1fea065c40500ea250c375845d0caa029c36a825d01962f342af82eb14e1032e03a800101c6146428280cb03221b8a065c73f0e72199c365870914662d6458680cb0cc206f2071c40500ea16fc36787390e7615a4163856d06ae1b2c3138439061e0bf2017c001002a039c14d840500ea09a4017835514fa333c36786c70da2157c2c985950a32267c33380d901c608dc03f82c512f9074653585fa805f101403a824104d2080c28785bf0e7e199c06c80db01c600bc4cb84050b7e1cec32481d0845b13d454341d183b6155a073c40500ea09bc120800103a205bc073822c858b10dc53886e1058a1a82155c839154220ba14bc62b105d00560008093002a08f45b4827a851f101403a889b0b1e25a406180d90cca1b2c518427b8f7a1ee404a8788802b09a413d8697002a0744156427b880a01d40008865128629f4139c4050cc6220c06c889b0186163c4b487bd0f661ec468f862a802b101403a801504df0ab434b805590ca220c557401582de0054202807504de1cfc39c86310cce1b2c05780db06ee015418d8c0884df05bc00a840500ea226c2df8a310da218c433380af01b6015418f8c0882df05bc2b489d6845b101403a827b0d1e08b432a8b6f015e0154321425d92861bac62e42478c1218aa101c7650ed21d7c68d82030eb908b6441819110ca16e42df8a73172a164c18c8624840716b431541cd8a0e12420e0c401083d06462ca8972827f2b4c2c88812814306a429f8626813b08140ff8c5a80c3143c2df405b80fa3332024c8f702ee23dc02281e91219011e2c88636804b06e413340019186018401280491072011c000838f101e1d943fb825b195209943e887b9013a028409c888f0d2a1a2c46481430d3218d434e859d023e008c0fc89c900b62934037813e82871674062842d0aca091209fc64f010e06943258b630485028611e8138813b0094023825b0fa2012403082991046028404e893b0f3d04e6595879e813b176c0c840858046050a024c04700020e3c0128043104634244c94001810a04fc3e88025105e00043a088388003011c09c80250092010c411841100021ee4291816115d208b40e6838103150006012804900022eaa024c061004a011c08882650f72021409f87d10b3a09bc09c82e3054e1a5446480010f3e308c0e04001827e1f4413785db004a2d4c0308111010a0a9c34a88c90d321bc441787650fee008c0fc8b8b17620204000866f0b3a2b744b78048810b04e42ed802516a6018411e8085013a1e7a0e0cadd108d04fe0238687027304e4595813f0fa209bc012884100c220bc2ed8b531046021403a89d10da21a7c43f413f808e350c09cc025027220e4417842900c2047c012879f047a011c621868d18a601b437a8ca9045a19ec52c413982721f442ce826f0bb600945a988410f3e) (ReplayFast.packedGroup 6 0x8c41a9835503ce20ba034c405047a1e7c3fb880f0eca01d408880090002024c11b81450ae2158c2b4856d06ae0d5444d8c19105e1ccc39f827b011e1a2c43b869f0cce2d7c21f804d055201a406d87d1190a031418d824311f606ac31e4145880a08f403a81110002024c1b88a2b0d9e1b2c3e8850f0e720a3c13d402d82220024153869d11da00b46ea8838805b01d40048111054e1a5c44188650002112c302884d080a2e8c2df8a7d0fa2143c1488272804f00b411e879f0012024c0a28839004e05cc5078291101a1f440b580f9013a2812013c02d028a20e41fc823d0f3e0444004800106ce024c0138a0d04f633cc0ff84211422115a013c02d108e051441c83f9047a1e7c67180750222002404980f9004e097434b87050dd61084154845d126e15442a98291101a1b3c3e885630ada2ddc0b54145805a08f43cf80010532024c0a28173141e0a4440687d102d603e431688f70f3e05cc0db8cb312962834507880d0b82338c21e8d3907aa0ce410d852b09760d342bd83a108dd06de2a2848918c634642fc83a71a5505ae11e879f0222002400080930b2e30640aa827a828b00b411e879f19c600041b3809302d603e43168145166217e421e843b1152113c1b24145805a024c11e879f089605ac07c80010c5a06dc406804d05221f44506827b013a211c3fb880f0eca01d42e883e70826102c59784df037601d408880090da21b34333806901b6040c06380c9006223ec42f853b028906ee2058413165e0f9c53e8371105e0d4c21e857b09e234e20dbc203046d05ae407876500ea0444004840502d60a4440687d1009a165c5d18bc518321cfc34f86670552036c08181f7063618ea0b5cce3046e24dc03f8421087a20bc67a86c114f904860888009054d00b614c8093024204d403a8111001200041b3883907f205ac31682a70d2e1a6434d869d0cc618d432488ed01b6149c05788d108ba00b404e81b700fe006c210833d101a17e467980650a62170410b82650f8905ae41c80750012009c6e84121801204441088121013a0a8c34c86350a4e01fc2e08b2d0f3d05160d2816b03b904861088075022200240a2882f02420f9c04e81ba824304841498145105e211c00082110c5a252c10f8b310bf1087e03a843b1152100c4204121828a20bc1aa8cf5000208443168075022204820a2c001042218b403a8111001210f432885f90526152418484e909e2087c2e883e704ca1ee40ff82a3028a15ea108c075022200244268405054e070434b858f0b2e21943e88a7d05220a5a0ddc2a303761a5a0f3c2e5075d07062a782a681170a4404540d38842034a0c8c23704720a4c0bb416f852208d2084c9e50d91030e0f58234809f0a9c1528109038206445c94027909a250c41c4009809e0e3c0008009004e214413483670126030c0b7823d0f460e9411a884b02ca0a8442283e1078e2eb20b7c16f0002030c027802704d208dc11a807f02ca149c32c846b142e211442c848b0f4505be06180010012009c428826913fa230c13287bd02de2aaa0ddc86514f9013e0008009004e214402781bb0b92172c1b382990126030c30781351b9a215c00e41bb809e009c000800910a20a6406189fd0c1e06ec2e688c2837721446e68367012604d400e815904560d140078d01108a135c256414586a62242061c0270002213a034c11100ea0362027c027000201a441e804f047a1e8c427885913da2112027c001004e0024428862d04d220cc42785890b0e08dc1d082350af612fc027849b089d013e013800100122144316836704d201a40f387d504d620f408f88170ba20f9c02786f50d91013e03a8631009e02ba034c027000220cc513884e809f01d408886310cce149c06c80db009e01a2045c6030bfa30144b040278002024c0048027047a03e4316829b053a09a4045825b04ca1f4413d826b04da05140618246828b08dc03f80010c5a024c3fb87650f3e283c6718847040605142c081bb0dd2267c61341bb87f22344429845d08422afc30084df0a9105161fc879f141e211c11a8ce300ea1d943fb880f02ca20bc645804d1baa1ba437a866701b621cc0a281bb1865080e10188390c0a08442fe408b844e022c1ea40f9909a02543d0408b8c0609ba013c027011603e2155c3c7185d09be2fd85d507ba34842e984e90615079e12d8a84839713d40f3854881170004316838f04d2024c123809d0396181441c8baf0d3218d404541cb812609a41c780010c5a091c04e85fd04de072c41c426f800218b45d788ef036d087e69085d309d22cba090c5fd084222f459440f98012204c3b38027071e09a4426823700fe087c2d585a901f22df4135830d04de047c03a852707f2195431a86630d322aac0908c0884df002400089fd133907560ea8236843f024c004884d04d208dc07a807f0002204c3b3821f023e0aac3e9826b04dd0aae004826912d21eec29389b71555087e11a8237107627f42fd85871802130410f817684df01d429383f90caa18d433186990dda2aac09088551811080e32880c31071009e13480010126009c3168203105e091e3018237180a17f2101c02704d2000431680c30ca220e404e8baf02df1a6431a816e836f17f421088d082df197c11b40c38c06080a013c0c3048200244188027109a15d400483670532024c63a883b02de)) (q (ReplayFast.packedGroup 6 0x249c2e941e790ee232465a8a1515b9077600087b90c221e9a013c11907f2009c36441d58a2a26a20e8c7e30f4e053c3c641c981de02420bbc34502ee07243ae87f117ce16e45ed850d09fa1cec39e87b10c9223b45418aed08a611744178207159a20cc0e881970fbd0746080886883930d142c082df0b721ccc39c873b10ee1acc32484b9131205f45764177895e0fac1fb83fb0ffa1d6c3f7881b1512242c16f834517ce141c27e8b550c3a12e425986a302d215b43aa82d514bd05ae479817702d601140f589f6836f0a4413e885100021fa20b5c8f31905054e3008609088903de1e6839681b716b40e886c4815306d4362404f8012013c06d80a901ee1e5413286030b42348c2e985d50a3e10342e240bf8c0616840a98265185e02fc11240f781ee02a60b587a1036e1f4405480db00d21e6408883ff181e295a0dbc04f0372096432b416b81520f4c02740f987fe1b22054c04f00121e54054806d02a608aa054c009104a1e5406d804f00121fbc3ad87fd0bb6024c5af87d1022206dc07c891307fe02a44478d5d0d2d02a6088826904da08dc03f80a90caa18d433188830d3205aa07cc85901f20706283881e836f044400487ef0eb61ff463a881d07fe1b2437a86eb0d3e199c4418b0902d716ec15640f7941a013a06dc79f009e00241e9882281a701f4529404f828a034c301860902d61e243d0804f0f31034e0a280db01ee05ac0db87a10b42024c4e985870f3206ec47b84c101a506ee64188f6836f05ac3c4814501b6013c317879882d72cac06d40d38b42034a07bc1451202036e0a285db00121ebc06d8913009e2d0206dc009028a1e541d280db1512206c41081110f5e024c42c881f08f603dc2d082ab03fe0b7c123826905461a544cf8877122212cc0b28531047234e403f8421073503de00481450f2a216406d81110f5e024c41280f701f316241e380f903a9036e00487af028a1e540b5860301b505ae00487af0bb620940b58913009f0ffc027416b801205143ca80db0f5d05160048139104504f61a28a8b18a9036e0048859144e207c06d881c82430ca4296404f8a1e013c5554109903a0ecc41440d3987a17e413480d281f309a414882a70fa22eec34b40f7904a145440f40db9556023e60d8db680d31824317405f83fe26ac6828556805f0a44017402d91ca0dda013c9cf0dd500260048001004e00b411e87a3109e017c2d98a0d0f7a0e940ff8075109601a4422850b080630cc419883d13fa289a034c3e1140a20f202fc001004e00b44278093047a1e8c14c885113662c5c4228859175a017c30c83b712b9017e4d9884b10a221640ce815b175a18640b2822b076e01b44198cc701160b7c2b38722805b0004013802d02d620f2016c02700022804013800100be20cc225884f005a21444fe83e118b2211410a884a805b009c000884f00be20cc3fd88170ed2024c016845910962d2416f80690e6e2112034c0270002213c0ce815b09ae0594115806d02421a5434b887710ca224c25b405f804e000442783b708961fec40b87690012024c513858b13fa00b402f891f0f45017e22c8bad12be21144f4884a809f22142df402d80121c0437d869f0e72013a013c00900020d9c0498075004e00b411e805f00d2023c07c82ab0c5a091c406804d012a1e5c3048587066e274436386cd0d1621bc6e687d101b609ec2858ac3147204f42b78567048a090c06280c7034a1bca06dc265129a174c0a38da680d3009c016805f00d1023e0138093005a025411e805f0f2e0d5407b8145052200ca034c093000202540c8807f047a1e744ae879705be29c436a8865011601a407c405f804e00b40498095047a01d463a879900be0d146768d0101f20cdc394405f804e024c0168095047a31d43cc83670322017c07c860319e60e8c617405f80ea0d14676402d804e023c02f836701260aac004811100ea00b41b38093079e0f1c2c5408f80be009c04783a502d6036a047c0090222023c1fc8108811f017c04780da8357141c478408f80be20dc013800100ea04440048367005a20ec4fe862d19e62164221808e82d70fe408880090211036e4ff8798811f20d406d81ff011d036e3d982650ba634846b5408b80ea328a02fc0270c1216240458c590b0e134463a805f0002036c3168093048e203403a8111001227fc3cd846b13a201fc36882390d3e18c426082a3015e34e422f81ef03fe006c232894b0baa07243c440db80ea0444004802d079d022e00080270c12161c63a809301b605ac1e7862d048e022c14a87d1035602440c841ab87c2283403a811100120a640d5840313a232ec43641ab86aa01d4088800905321d843fa8cb9131e20fc40482a313720b7c34a869702ca267c43b8865096e29c4241848101020c5c54e416b80ea0444004802c81b7009c3048c750b0e000403a81110012024c416802d079e18b412380db03221e5c11882051371036e14c83e1141a20ac3d88cc1011f142c151888913d101a63168c1f048d017e3ae88010fe21e5c02f882a805b101415381c119861a5a013c027022200240008093005a08f43cf806910720fe40478a0d1b6a09ea047c2990c3501a60498027005a08f430280f90f3e01a40b98a0f052220340b587d080d3024c013802d047a181407c879f19c6211c03482910bea20343e8816b1456) (ReplayFast.packedGroup 6 0x12bc2a44385899e010a1c1c4c900850e06263804286fb1224021436d890a010a1b2c4af09b10b9625782e486af23cc021435185a20fdc672834f8b1a0dba1a6c2550d690ce60b084871b010cd62838554865704f460d8bae8653196c31b43258b2e107218fc5a10512181c2fe431d86fa0e0c060431b84c63432187c3f712890c061628c4512fe16fc1fd86a1170d03e608c80f8816b35e405a893284ff0b0415e821304fd0bf62ca83ee85d7181c49e42c786be0ed41c342c58b2a0fac2da42ab8a1e1cba099c041008a04ca101c20315850a9667d8cfe8543136c2c3429b87f21bf213bc1591331093612a88c11331091e2d3824d1a8636820ddc2c1057a0a1c49541a384c2296a034c2611ac9010e42388c3034620dc0218821182a01a41504043834620dc02181bb0b11010e30486151096010c3f241bb834620dc1e183b70f0220b4004807506aa1f9412a826104be1f3c42487b70b2e10142878a2c8347068c41082a504aa098412f87cf10921edc2cb83f90376091c5eb8781077620b41aa8bcd19ca01b44b2883e848f05e457a83348377165c0dd414384ee050a0ddc4730f39068e0d182610fca000442585a10c06091c480829b02f206ea0d1c849034628743c0875919e220fa150c84b00021f920d1c84903461f9412f87b719ee1e0447588cf09b5068e3ce884903461e0411e82050541068e424800110960ffc08c82990f3a01ec467822b107e051c59282050a0e0a5c2df8b6d0d2e057c39f847905521edc133868304d206fc2d681a313490a963f282a5109200243c082ab13de1e7441f83f7040a141c1a287c0855700246c38780854b1f940048781089600044258603185e09941dd87b7054a21640ff8a0504d205ae0b58234854b1f9400487810002212c61783bb105a0d541fc811906da20fa150c3ff02320ab447886970a0e143c441883f0f6e295c45287ce853b182c2fe429b8f3a1e04027c095009d07564418929029e075214bc929110626d214ac48513810a3e0a4885e84f70a244e1427387fe018208bc1171b2903162ce824512f203140638742822f145432e40e186ba0d6c08b8a1901c109c64888879130d097614482be844316844b3421f8b5224fc2fd41e58a2e070c18d84988317023414889610b5a05bc044816503ca12d4129853111f20f940a941838a7605a425c41778aae157429c8345177905462c581510822183c0c585d1043e14840bb4151985e05420bbc51b093e173c4c68b3e82a3162c26887e10fd61f94172897b070a1f7a046c08d12c103fe20285b50e7a01d4446837681bf01fc1a983aa81a3371c488406b80fa233202ec7030b69014e0688bcf0fd601ac3f480530fba0f0403d87570fb21f5c02e822b143a233c3ef81470f1a1f8c63687e510f62b045b9823504d23262068c06b0fd2014c3ee83c100f61d5c3ec87d70fc2233c3f1850703061ccc39c873d133e1bec476805d045628743ef81470f1a0ffc693849316b615842b6834508462a4416787c1085609ca035c0530fba01ec12380df0441014e0a8805300d61fa2029c40502a2014c13882e5179e1fac3f2853907862eb43c685910afa1c5c39988771192179421083d10fbe0b7c07f84b880a705443f083f700a60eec12e8ad10f1a0b941a2817701a205843df859717461cf4476845308420ea41a982759afe08aa0bbc7a716e635f2029c7e107ee05443ab87d90fae1f7c1aa817709ae13443c687e514aa0d1416f87c90f1609ec21582cd00a6143c4d087a680a70d143e08053090209ca0bbc7df0a9a1fac17181510b0e162c0bb87e5090a131c2f98d9d046d05de1a287df07ee1d5c3ec87d705be09ec16582cd02ee1e340ad84a9095a11e427c805282ef0fdc1a287df05be09ec2c083550f1610ac3e4836704ea164c299817684f729cc6b742758eae1f643eb82cb059a09cc3e084f90a1e12b40b087a684e7081c0fa88fa82a31f8c03b815104e6037c3f442738fc601dc0a88bcf0fd6164437c85ea82a30b443f082730fd20fdc0a887e504ea0eec3ef835506de1b2c39c8507030509d616887570fb21f5c583878d125a14043d3859701a21efa139c221185e0eec3ef83550c061f84114822b04ca051c1fc895104e61f92110c8071426351a0c1c97f13621fac5e787e080ab01d4202805502261bac20286c8827b047c09e417f99b61752072c277048a03942f4417d8a6610520bdcce10955041e26b8a8c80d7037c3f0817b020e0d9c0be860311e62164035417d85c6201c2b98b4882f7037c1dd89af011a30bc2c584c3115d041e06f83f90fc103fe07f87e480d701ac67940ff85be16040b2823900fe29c40bd87e30daa21941aa862306e101ae3c683450fca1084301844b0b121ca41dd84db0fbe29541ef835512320b7c53087d10dba1b5436c899f059a19ec32086470dd2262468b845501fe05fc0be806a81ff1f7c21085a10eae1f643eb84b9096e14c429984830bf6218407f8445079601cc42f406b90ca0d543ab87d90fae041c13a818302ca059c0b482390c7e01fc30f8073018e08840354275828e280c11542738f4e316447987e303a20b444318ac284df000441380090f0d09761dd8bac848f0f04617424384ea090c0eb85e6843f17542e98d21081a146c59f421b8cee343a10ac301061214aa108c3b318e5080e49c89d083ef))) (q (q (ReplayFast.packedGroup 6 0xfc608f88170c161f621e3c271001616cc00483f70fb22e5c30586e9102e232409f433b86620cbc19683bb07860cea1d0c22310110dd6198832f065a0f041dd83c30ffa0cee400800b07ee0d543c54311840a30a418842b186660cbc19684d710120aae283847b187509c640786090c2a097640b80010fb1088e199832f065a11ec1688b56843f0cc4197832d00460bcc3578217933e21dc1ca856d0321071600487fc83230cbc19984b2831f0cfc1fd845c8317182c12e40b39af205c4059893282531b342b3886f0399045e27c82cb020d03b616883750ada0732073c20f04be0aea06ac1b904be195a068c129145d002e0058838815f24cc4628d791022063c05c40a985be339a046c3dd1a4a10fa032c299177a216202fcae5088500fe16884990dfe1bec446873918fe0dd2005c0af0efa3594057877d113a02bc3be80d102c620d4111814707e2001400580010b221f842f583d30252350440e400b81a202bc3be883d086611340b1883507e2057c00580050f6600fc52e8bb702d6042440e403f8f321ecc0fe803f008220d41f885b30fc2085c0ea86970e3a017c1558531067a019408082a904ce09a404685ad11f2298c0a980e7061202a2068c163106a0fc42838147015e1df42d9847b18da125c41e86f70df621dc39c8159052a2edc68e815f0316099a057c3f1015e207400487e101da20d406888c304aa00cc5e282cb02c60faa068c8c3015e20741f880090fc2101412a80330b2e097c3d9811701a205e4049850f03fa16f439c86cb011620a42c48451107a0a2406a8190822f0344057881d00121f841f88bbd0a72230c12f87b30a1e07f45fa40ed815e207400487e101a203b41f881c50b22230c08b83f0838b03b406880af103a00243f083f1107a2edc0b588c3022f097c3d98405022d04ce11382830d7a16b4099416b8b1e165c3e88255044e0a0c35e8133857617ec0e28a6a81db02bc40e80090fc20fc4099858f0b22165c41e8bb70fa20fd412a82830d6a0aec07682bc82670fc428380af103a2e7c1f840d1815e207400487e10f32034441a84d702b618cc42c833b12c9034606880af107a207422f83f081a31e64057881d00121f8404989d50c1603441e34109880a2bd206ac3a3074217fc10f81e3071e04cc15f40d185123252057c3f102d620d406a80af0f3211dc42b87e104aa00cc2cb807d14f502be1b382b10212035416f816b106a0ecc4c8809307e216cc0118a5b04e21f84000823d107a044422a829104ce057c115806d11ee02bc0b280d084e3296c1f8825f0f6614540a78b1f04e10ac606a816b106a0ac441e80010fc210743408ab10f6510761f8850700021f842c8875f100a1e6442b825f19ba25fc5f587b3040207c4399814d10ee232465a8add16ba05b40758c86856305ac06a809313aa1f8402780d79816162a06ac0d7088601f4115889506be035441440d781ae0f7c23b88570fc20ac420f40d787660d9c08480d58f3205ac41a807d045208ac0a3802307e2141c3f9880502be1ecc0fe841d0fc20954019847d0ce619e433f8929052e26ec0fd81bf03862dc406b80d5034a21c4053447d8046024c608441d98560754339416b883a0ecc171816b075e0db41c0835708fa12262bd837b82c60dea23ec5ef09e60d420b5c75902d511de0498001009e20f20b5c367083a042416f83b313221e64011816b0fc208f4088845504d208140c0416b8f320fc45d087b30a1e07f423b82890c1605aa23bc3f108a220f220ec41d107a00043f083dd0b162e843d9883d07e2135c3cc847183fa0daa20ec9d50fc2024c0278799047a34bc59c43f1907211c43f0800113fa162423887e1000220e44fe841d0efa002440e883d07e2013c3cc80231a5e044411e83b302120d5c405899105be115434c8c5e883b361c1f8c835107211c43f0800113fa20f423e87b303fe0fc4440877d009e1e640a7823d0222021445f8c34809f05e402743f1906a11f43d9850b107211c43f0800113fa20f441d881d00121df44e6882906aa12243cc83df13220fc420e842108ee1bda244c83908e21f84004877d000227f416889cd10520d5423e87b303fe142c242c14f0902080c38086ff0d062234582836e8903053c561447d95b620ea238c9e7107511be15c85cd057d04161368105054d11ae40882be88cb0acc11d892a88bf164428382d101fd116616f85811839007e00f8a4888af0ecc63d8c7111c5115611b823500fe0594056865301df267c43b8bb480c70af40ef80ef00c6012a10ec1b904390fae1b683af09510d462c183ea854315ac2b88a2c80bb0fdc168850706a215a42b6805c83c712bc0f14295895e0a82123c4af048d072e25781ca80870a540214049895e01220c5c4af0315113e2578b30832312bc0c8444d8996010a224c5c10085110e583804286f30de4021443f8ae6010a21ccc63008510de49080428867354c021442f895e2952211c4af19e9107e5078042883b12bc61c4419895e355a20ac4af12ad101e2578b48880319ac0214337866e010a1fac54700850fc62578cf2874b0e9402143ef895e14ba1f5cb0b00850f964aa804287c32a4c02143df98b2010a1eecad100850f4e40c804287a32b7c021417582ea010a1e5c4c100850ed62a2804282e705cc02143af89a2010a1d3c4d300850e5e26a8042871f) (ReplayFast.packedGroup 6 0xcce37d848083371a940cd433197ba3102196c00106590cbe3398205123a00043bc832d9046244c219431185be1a141cc839b06ba10ac180c62100790bee308841308662de2009c0130601038600980e0818b004c062428f80260a3a0dec01303790be6009885e85ef004c327410d80260432179c01316050b660098c98858f004c63542b180262fea14fc01310e1097600988fa8447004c350421f8026191210bc0130c7d066e00986be807b004c01e4197802628d20c8c163032106563088858808b011438841918bb215d429082d9095504fe27c84f6817f1db400487a680af14ec0f8855a80770984303896d05760af41068995089e17fa009c013101d00e6458881114f100de1d3815b0c66107c0b982af0335004e0c887fd017e204c199825d058e004c11183f705622e5c3c886e90dde2324324813f102e182c0cb87d880270b1c0c887fd017e204c197832d042e1e4400983f7172e1ba4376899f0d660a7c02b4013858e085c3c882fb05f20bdc01d8039006e087c25782c705f60be417b803b007200dc2c48195076e004a10fc2fb05f20bdc01d8039006e087c0f08012858f0bec17c82f7007600e401b82c7044616241db88010b02087c25742c78abe02fc40981910ffa0fdc4738b9684bb02fc40981910ffa161c11183f7172e1bac441825d0abe16e212ec58703221ff405f8813078e1dd41ba858a843f02fc40981910ffa0cbc196831105a215842838280842f06443fe83df10b20e820cac1910ffa02fc409821f0eea0cec2c4419186620cbc12e8191058e200440780bf068e1dd419a858707ea0e6c4098195065a0bcc011809b0f222d9420e82170dd10cd61a38775058e200412e880f017e204c199832f065a0ac43c88023043e0bcc1d786b310121c7c19a434783220b1c400825d101e0cc4197832d078201ec1a3835314be28a43c5434780f60f0464742c7901e0ecc1af8191065e0cb41a3807b058e0e241f382cb0bba2e5a1a3c80f0766097405f88130eea0d1c3c882b10b150d1e12e8023101e02fc409832f065a0bcc0ca890084bb203c17d82f905ee00ec01c803704ba2e441a3836d075e0d2c40082e30afe0e0440b858b0b0e0dec2f7857a869731ec40743478abe203c0c880bf10260bec17c82f7007600e401b83310b0215f400988170766275464f87d884bb157c05f881306660cb41a541918322088e407845f07e209720c8c4b3101d02fe0c880bf101e07162268588817f088c3ec8191017e0ee41d881c485af104c2534223832209c405f880f03c30edc2c4419183c21f641308857032107860c880bf101e000440b8603009e27343ba41918f22064405f832f101e088c3ec8611139a1dd451f86af0d66232438f81e106620ccc1968b5d0aaa205c27c896c8447203c199832d0002081440b855b15b20b5a0c8c80f03c2159c2af81910e1619a438288650446205c16bc603017e0cbc196829f939a2e743ba4223817e15a42c780010b3a1f643e186111316358c48083e700da0dc43fe40bf868e20040f0858104460b5c404847b03221c2c342829f0ffa21dc38d880f12f6205c2d08603017e1eac6db87d904c230fa1a3c1e105ae302c1a342d7868e203c111880103c20ccc26b879112f6205c16b82170c061c6c0cb87d904c225b44c58d210a360fbc1854347901e1ca440b800114161f6214fc331065e0a7a111c80f10020d1c3ec827104461dd4219c3c30b11088e3ec827103c2160417d82f905ee00ec01c803708660ef43fe821f04461e4442c8b9088671f641388588868f203c226858907860ef40e242178b020cc4197821686230cc4197832d08650786188877503c2205c197832d101e180c440858906ae27343fe83c3101220041fc8355068d0c4646182610fb204440f08817101e013c3c8823d062112ce1de8588895f0d5c5c841e183c2000449287d883c312bc198832f065a051c40780010fb2098430883df0b121e4425984bb0ffa22043ba802317b207840f78101058112ee199832f065a34541688b230f560bbc27c89c50d620f9c4e744b386620cbc19683bd076e1ff4400835505a215fc52f44af85f600dc01d82f705f200e45c880010fb2203c254c61106ad129e205830a893f10442ea42d38b020b4a1a8c60b06a1090e2ce824281cb16740724085847a0212065c29101950ac615883968267182c099449d8c060d5a24ac581140d036e14880da8917182c5e540f181e2293a027c093009d11f62be884e8897112c30c44758896185a1e2c44b07890f2622583c8826f112c09b441b8896106a20bc44b082d04d62258134888f112c223444588961112005c475001504ae095800a825f04bc0054125824a002a093c1270015102e205800a88db11b400544098812002a096c12d0015119e233800a87630ec400543b98772002a231c46300151106220800a887710ec005443d887a002a207c40f0015104e209800a877f0efc00544118822002a1e1c3c3001511de302800a88bf185400544558c1a002a1dbc3b700150ef61de800a889b183c00543f18c12002a138c6130015055e0ab8042838b07143ba419584e2002c19883330d5e1acc46486ed032a0fc45b24449879608d2219c355159d10762d9841d078e1ff220ec39706620cbc63d880107ea0e6c03f844887eb09c4005899f11561ba43a38b65027e)) (q (ReplayFast.packedGroup 6 0x1ef41cf8259080a1f445d187390d961bec693814101d902e66c3807b110208ac00d8a1a8113022411b807701f502de18b8ae7044631a205ac47b0a0e165c194849081670f0c058c3f10b1102be0e5804b8c0223e42d489bc80530564014402b92f631b44184029805202bc02580b0805302cc05780290056064c235404b816605c4014804a816700a405781bb02ba24ac157823a80970224118899b009502be10680b2805300a40b880af00ee35e40688d4f017500a62328028816301dc05c40af815e2044159802b033208c403b88c4815f02bc05a817b13860a7c0b28171046e01fc04480b7016224ac0d082b90b060f14071884d0b9604ac1b240e3925606842c18423105e0b7c077873319ce16cc2db84f9025634ca057c17b07860ee422a83bf04e2101c417884f1046213416f85910a72038c3638297053e0594344807f056201b405742b19946208a14fc465046602dc0cc429782f609a440882b3094a00ac648412b877e04ac18e84ab052e11bc2ba848708ea0e3c300429787b211120bdc173086e0564014c029033105760cc80b3005611aa095c15d05b605ea092c12b024a012a142c0010c5908361068d788497096c13087be83bf057c45a41a590a227f40d28ac903be0a143de824b073e09ba125c2850f7a092c102834512061e1c011823d051a157414b86b90dea28fc17a86c908b60b2c24783e7042230d41c88832852f18c433d8ca7028230aa146c23d040a30a2142cd151b6e053c4138727120619ec615878683bf2b2424682650f7a077c00d878684ff01d4101424f82e62ab2125cc0302221e1a117c3af06da0e0a0efc11f01aa1e8c0fc823d00463544526869900fe18d43788897194d06963d180d582b227bc3c380d50012238441340d58fd627d442882770faa1fac4f787870b2e03544278bbd03c2161c0d2802f1066257c1ce40d582f2077c06a87bc83bf27bc67b8786836314542df41a58b120694428832313160dfc0ac822e834b21644228589077a27bc678878683170fe42df418185be1ccc39c899f0d661b2c538898914fa01fc6bd40f788221742071c53910ee2ff42f68b8d097100be411802f01ee1f746c3802f0b0e038c3d788590f2a07f41d785890ef2232c13088250a1e33bc2288827051208d4579828903be07ac0c584670bfd03de411802f0b0e038c3d788590f2a07f42c483af01ee1de411e802310161a643ca8779047a2aac0b5c3b7009104ce43a870681ef361c01740e182e60e0a063c4130ba102160b282dd070900be0428825005e2d12062c53911b62c42042c823103e038c3d7850b0eb61fbc04288270b2203843e383250e661cfc39c88770d061bec028879507be11ec29c8a2109220b9c5f3405191921a2c2c8850b029e07f45ed8bed192e0bfc2818b7103ca2fd42b7856d00a203945a580c5018e0fcc2f183d681c300bc12687dc810b00bc3ee8823010a1f1c12a8132810b038c3d78823005e1f740b5881f0a161d6c3f78085068a0c945f38a1f17b61ccc39c81d304021e544cf86fb07be125c23d8533029a124416780e110362734678877881c311ec07087550929021607187af104600bc3ee808503fa1e540f089d5078603da042c02f0fba208c0f0881b13aa0f0c3bc8bd101c61ebc042879501ef338c5c0828918cd02162ed881f0eb61fbc0bc814f0046302c0428b85030902160a7850b0ce219cc378899f0cfe24a414b871f037e070c0f282ff09322f8c2818b71034a15b404285590a861c5438986210446020407b408580a20b9c14f82b0805f208c40f80e30f5e0004413802f0f8e06043bc804f0f2a053c11e8085104a268c0ea832e810b06043bc8001104e208c0278795103e038c3d781b1022202120d8c8230002209c0c08779009e09a461e85871816112205ec23d03fe02f45d74181903e00bc3e388230002209c07187af0b120f0c6db83450e4e1c74392869f110623b419288250646060411085d31a420f9c295845309d22dd20c0c0e30f5e209c0ff814b8532046413382a90d1a0c8c4a4402f81c61ebc285802f04b620940a581b10ef1052e00088271046013c3ca80f99686075434b402f8002209c071802e818f031c06482f881e30aec15e81271255038e41180e309f203c441380f3104a07040b08ba10fba21643ca82050b1208ac07c8269046e01fc058814b0ef103e6102882503021de41968119142203e20c0c11100460602078c00101e104be093812f102a0a3415d41b1865a0d144c240f384ca23d201ac30305760a1401a881081c7362407180f196d61f72071c0f301c61f1c2cb85b70e7a23b439f869f104603e41968779009e2d0c3ca40e381c61f7413e825904fe0aec078881481c703cc07185ad052217f2071c347104e038c00087dc81e7000441340e381c609641a6827d049e16c40d8844701e609fa0d8c0e304b209f412581b106960d4e093812f00950d2e12c827e868f298c2fb82590b5a038c127433b876e0b8a19aca450181036603d8c8e80bf031c03780d88037211414c850b0036112c6db871d1252017c413890300f60f042e6838d05963704115401b908a07fc4fe83c30b16017c413807b045628740a388950f46302c2bc835f03aa0b8c339871d135614c41c28165030a004400d838d08da030202fc1ff0a1630cc4fe83c3080a018402f87390f46) (q (ReplayFast.packedGroup 6 0x2f4422f897b10a1001e02e877f02b6135c42c822704be0ad400981a10a1e0c1400383ea853b31c463d42978a1e1612146c0530ee1005600a8060850f0fec5cc424f8906059c646424787ee33e2121c58105be267c43b82e9123108ee07e8b8084632894346420d8b020b7c0be8c850eaa076a0f9c50714d905a607e8444826707cc0b4813315fd04a61aa82d106de04a467241f5824603f4652416d984a085a01ec03d02d9077627c850b0ba6098c00941cb84fa072c127419b8586066c16a41db85be12541cd835b010609720ecc3b11145072e12d8246837706ec22e41bd884a31820ddc3cd08b506ce0ed81d8833f213422187a0832f2cac3c641938402260a0c6c5a31a0d05c61a4855c82b315d41be85d31a4214aa0a2c3ff0df904e603d838c807b19b401e40bf83221752031c063057502be1af889480a30c6418982f4808f05e41f44013815e1eec05f83ff00261e9c05f804700a21e2404ecb150d3a23b408f86c880271ee409c87af015e1eec05f804707fe044c1a28cf10d9233bc3da86e90dda13e446486b300260e941d783e50f120b2c6104013815e1eec00987b90c161ef42c880bf013a0b942308b5c827302bc3dd80130f72182c3de8591017e0fdc2dc873d11da02bc3dd80bf17a6011a009c0130f6a011c05f80af19e21eea009c7b9002621643c4401382721e9c05787bb017e011c009814504aa2f5c3d241458f72056400988ad06ae0b340a28047017e0d1414d80bf015e1eec1fb81390f4e011c3dc87a90ea61ba4375887710ca32240388a7d16b20dc427e87b1032e158c17c8167096a14e424587bc80271ee40238023017e0d1405787bb0f52004a0a2c7b9008e008c05f8345015e1eec3d4807500271ebc0a289010dd61bb437787b111061acc324898906ae1ed42838a6d0aaa07d40094159808e008c05f834505ea1acc3768145815e1eec05f83ff017e011c08986c8827b0ebc1f24139817e011c000800900a21ef43d78789040a008c09c87b5028a008c102823d023e29b409e84f90aea0b6c36984aa828b011c0288789047a202c38f4139808e01443c48205017e047c05787bb0a0e0a3453640af93ce1e9c02380510f1208f42d980af00020c8c3de80bf16e60caa086c58701cf06441308a47124902fe07387bb13ce02fa073c0e70f7202fc07dc45f0b11039e3dc80bf008e0edc1de87b10f5e039c04588cb0d96095439c8ba30f49039e3da85070f720ef43d783b70f62011c045840500ea1b2c51c873906d102fe3dc87a700021ef41f88047012602fc25987ae8197164c2998468808f1ee4073804701ce02bc06587af00ba03ea073c1390f72039c06587af0eda27bc3c489cd0f620d540868357115a0d140a284291ad1051606587af0eda1ee44f7878901ce04e40868357115a27343d883550f7a05641b786cb0dda245c0a287a682b3032c3d783f9027104364e687b1082a36b43de862d021a2464210831f0bfa1e9c5b9815584d22812086c34505be1ea43a986d9133e190432386e91a16345c0c1817d059a1d540a287a708a6116c08682f2828b098468841398f7210cc3b640e78eda1ee421980e701f703ec3da40c385120a742ff85a901860e3a07dcd870ed9039e3dd80cb00ba1eba065c76d0f7222043b680cb119e1ed2065c0e70f7202bc06587bd07e201ec283822b028e261c37d87391361039e3dc80af01961ef452e89ef0f122dcc1f883c107ba1ed42838a80819702bc3dc83c1000216443d3845f07fe233c3da86370e7a23b406c825106be1ec205cc5910c6e1cec324850709ed02be3dc87bb03ba32fa050cc3b0a661d5204ec60b1b5a1ef2023c3f108be011a028c7b90002013c3de40478f7a00043d34039808e1ccc39f87390d061bec02840378f3e056407d879f027202744278165006e02e43c18925109a02bc3e880390c6605144204039924a2134065882f00720134427859111c2208c23e87650fee097c3dc8075080a2e8c399873f0e761a2c46486670206333c5e282fd0ae215b41668243043e09740de80a08197213c492884d0b22238466b8822815f1e7c13b80fa813b1e7c09c817101f6027401b80b90f060a2401d8155109a02bc1ea88e11046039c2f88bd70fa20954065834c81cf0a2401d81551702039c15d825503660632057c0fb006e1e7c144803b013a04e40b88155170202e43c180af07aa063642688e110462f5418787d104aa269a0bdcce912c1055622a815482bb0a2449e85ff0b5611120aac353057d05163728046828329f40388dc3086904e61ea879f013a31f40cc412b822632ac64e40fb8f3e02e43c187e70012067a04ec0b90f0602740a287e6813b1e7c4958287041e1ee405c8783154620bc48a818d013a2494411884d0a1e26643e880d18b2e0e7204ec18d11c100de05c879f006e1f9c42b8001109e107c406817302de02740aa8266813b1e0c3f380091046107c1348001109e283404e85a10f721004420850b17be104405d83b1066102ee0b988f6806f1e7c01b8841027202e43c188230f3e02ec3dc841f0512213c03a80d10df61ce402380e393ce2132068c2d10a162b0c64981470d96249439c8047109902ee0b980bb102208d205dc17302a902e64f7879e804f0efc2088da88037361c42280b9104e006c2c483c3113a051c013401b9b0e2114168801b034a) (ReplayFast.packedGroup 6 0x13c0178009006a1e12001c003034a013c094802e809f06940018143009e09bc05f82d5012a06e205fc143034a013c13780030ef202fc14687850f0e05541078591171e1dfa027c143034a000c3058603009e03c408b87790f0a04a60a083f709460c3a08bc1a500060024412879507fe0272078c1a500060a343ee8095825203c2027c1a50006095c04a804f02521f7204ac0950ef21e1408b805d0efd050e03b82148037000400d40ed81da207a08bc1170f0904a60ab80f380aa1fa2058c15703bd004e10281aa8007000c1f884b300060fc42c4801301620a3400183f1005e03c403a81610fa2055c3f48597076e331c3ef40b180060fc4017843301e205843e881570026002409487850b1e101405883b70ef60d5407981430efe0b7413a414386aa0b441b782d30d8d04a61f8802f00121e142028589076e1dec079812902861dfa094c35508f60b441218d8a81e700bc004878506ae04a407640f182be089a076c1a10fc5004e00183f102aa004c1094003800603c407681f70fd60a340f287e90b2216241db83bd0fbe090401740f181da07dc001829f05ba08ac0298589076e0ef407887de8007055411480ed03c2000c21980f281e303b4017821903ee0d54078828d03ca1fa42c88405145633943e88233053d03c61db80ed01e6000e0aa804701e2071c1608353000607a40cc42418a0e0e72079c15501da03ca10cc0ed03ee03543f5858903c205541e180f38432012407988f683ef12cc2c483c304dd07960ab8ac705ae168c0f281f681db03b40a0c2410fa103b610a80ed000219d4076800106ce006c13740ed842a01b422f844d0fd6014c14687d70eae1fa42c8825f17461014399873f0e7221dc46486670d961bec081808b0fbe0edc076829f07ba2eb42be8b5d0f1a093c0a0425f88be01f40dc421582be08aa0dcc26f0fb905660dc8214829706e40ac412f8372052a009c12f0025077e0ef801284b32ee4009404583720112090c1b90241041e083801283a306e40e840db8372036a12bc85b002509065b48012845b06e41164233914a004a110c1b9150d086644c8012842721a4009420f9742004a105c1b916e5079628f801283bb147400941cb837214aa0e3c20f002506d60dc8218832b06e40da417f8a4a004a0b0c2590025057e0af801282ab097c00941438482165c1338cc702c227c2091c27d155a256412a806281e705d41a940cf83da0e3a047c5a10c0e098415e82bb1af2048c35d828a8077262c690841680430d1468b82070042157201ac2e10f0600ec3b580bf011e033c562858709521dfc17a80f302fe163c2d185a716f21dbc0a18779160234540aa801309f2098c01a820b042622c20a1c30d0f0e02fc170874f0ee6240466d877b1a9210a40a189e10025050e1a2850b05e62fdc38d87270e4a14d429e868b11921a0c476814303f60bba0bfc2e10f0602fc04780cf0b0e03cc3c38345007612a417a877f0ed61d3c3b981dd02aa1de4480877b04ae3524214876f0b3a2fdc29a853d02fe004c0fe82f30e361c9c38e87250d162324341892911da050c0fd81e505dd05fe131831b02fd05561708345017e277c68a86ff002623b40e3810119f903ce2d0828908920baa067c7710f0602fc0478587075e1dfc2c4803b0ed6081400083230f0e0b840798779019e0de411085d104ca13e453687270e4a1a7c476814a81e7081468a8c33002613e407940bf8c061844173408f80761dac3c182e1011e1dfc05f82610ee2081415a806b0ef206540aa8c3c832b1e0c2c482e100d62c043bc803b0ed606440e582690bfa0e8c0ca82328397081450282e0832b07ac57940bf8f06161c0c880bf031a34842e9830b09360f6a047c7830b0e2ea401dc2e10f0606543c380950c060f7c42c877f00761dc45068013011e0ac201dc289007506563c182e100021dc43088ac5032a072c1ef877f0a720d144bd877b07661de43d684f90a1607740098b7904c6083c01a42fb83fa312a17ac14712490bce285872e85df0d141f6825c85c30b843c142e78f0e00043b842e185c2004c173877100021e1c22680f304ca088428f82d685c3113417084b30ef10b8622682e110b211341ab82e982d61622170c2e70ee207fc000844d06461e1c3bf82d10a160ba43bd835505c20f7c242876a85c311ec17042e9889a0782173c44d05d21dfc13082e685d3113417482ef0026098c4e28d770ba90bbe0e283bd0ef20edc3bd826111aa089c036814704050ba60e283bd0ef20b441db877b06aa11341f382d705f60dbc18d81dd0d9a004c437848113d20f7c3b542e7817e063416b42e193d2090c37b42dd82c2004a16acb6b0025016e02d8012858701f419342b98672004a069c0d300250ad6000878682af0994009411782ae1dc41ff877905721dac15a8917068a07fc37589850026045c53941578ee20ae43b582b503fe004c1ff8119068a2eb41d9845d130a1dec37684f90d66041c453815685731dc410282b582320ab41ff8dd2856307fc6a841d38aba074c2aa42af82ce0612028c2d505dd008617086ad0d5200840288222853f211400087e2834b357c00941a180121dfa098c77b0012206a061c3a50342135c42180c308be182c4bd81a48187068426b884300521e141e78825074a12cc4bd8851018610841448b81026208d20d0c3a50b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x82c23880e10b120edc3ef842f06aa0b7c24a839902fa03a404c80b681c3008c049818902ca038411783570a622fd45de40e182ca11445de8915047216241db8090810b13a427587710fc608740c080e10f1a0744105802309021c0437f867b0cd206140428aa881c30e5c070421d843a13a427584ed09f208841cb8d3b070108863c681d1013a086e3b8802304160d1410d838502ca1cb40c2421b98820b8a10cc50b08b1085e2ed844a842b176c22342138bb6152a01dc5f90075083e2fe803a83f717ec01d41f78bfe00ea0fac441007507be22a803a83d30fc401d41e5876a00ea0efc29300750776141803a83b70a2401d41c78be600ea0e2c60700750706301803a8373182c01d41ab8b5600ea0d4c5a90075069e2d6803a834b168401d419f9b3e076a05bcb0d016d04ce11e8132819713f4065402b8b0200aa00dc49d00350436243810c81e3102c078419982a632da0caca5d003506060a987dc82730efc09c417b887600ea0b7c4770075018e11a8063046d03c613880f082af06541294153904600040a98913005d054e001800101b62d0401741418a1636dc39a871c811f0a4401d406780462724056806705ed01de21e803a802b00ec1448b8304f6023c42183ff028201dc29881eb1af20afc0f780148283182c420412f86c20efc2048386821b077412c40fb890632c204ac0950fd103d612a82bc81df069c0d482f8816704c43ef4069817e1fa2025c8c3004300843ca879f000601a43c6800103fe00ec02587a104b6180c259807d045602cc6db81630f3502ce01d87270e4a1a7c476812e80971e7c034878d0002012c01d80b30006036e28781ff1501012e07785b30f3e01a43c680010076000c01285ad12c20a440b7817b01ea0884116804b01b60c2407e815281df01a43c6800100761e7c01087950006143c0ff890103320fc2034c79f000609843d0850f00421e5403485db00361dac677808d877a03ea034c03b14ba182c2598cef0ed500ae16f80ee804f01ec013822a80431e7c00180210f42143c01580690f1a09540af87d10f2e10142cb85bd0e721b2c045876b00f302cc00d40698f3e0004004803b01661daa015c79f00421e84001850f07ee16fc39e88ed0e76192402e834512b60404015878d19d61dac00d89d517a20eec19b87970b020602015c79f0006143c39540218f3e000c130878d00020a1400481ff00761dac301843302320fe41a28a050d9209a437785fb0c922a2a00dc03b0036000404980690519006e00d802b00760004049828d034a017401080030a1620c41dd83451a2a067c039c5390f5900860498001051a000c2a68d1501861e8200dc02b007600841dd83c30006006c055808d0a7201cc06c807917d2143c1238744815720ac4218345085216441fb850f1891006e034801a80e700ec4bd807280f320c428783048043008407d801a804300ac03c803b0156023422187610fea1e6c086853d0a6a06ac1a283f70b2216d462487390e7610b421484250d6619245538021096104361a283f70b2206ac5f285b4815700ac03c803b03560c1203cc079158a006a03cc03b00021fa442180fb007600043f4808d05ca024c4bd88310156055a015c03b0002024c03c81b903820a34481810d04c200ac467884281b325ec418402b8006053c0498001051a240c13083c1028203641af802a838301e401d8001038106e603c803b000206e40e0ccb7005d06e603c803b0002024c146890304c200a43d0407980f20f0c01d859107820eec6d1897b011a10a41a281c1189d01e601d800100a601e4086c45f110200ba03cc079110200bc03cc5b3089601e405cc24d0fa101e601d80790fde1d6c2d9844b000600a43ca81fd0072207c1ee810d04e501e603c85b3089600ec05c814180f6050203cc079007606e41ff81ab0b7e00ec39e88ed04a106e641583dd0a7206ac1ff85bf0e7619244f141ab8a1e000a086c53915de1cea07cc29d180d03562868c64817f07f42878a6c80df0d1414b403b909e01bc3c3803b0037006c029406f909e01bc05f884501f2000c06a87a3047a07f459c40f98fd62ef40af8587096620cc41383550246039c0198a2b10a102fe037884f000603543d1814f017e1fac5de815f096620cc13f8826817f213c06a87a3000601bc049826f013a03e4428409d877a0712037c0bf0fd6047c06a87a3047a213c00181fd0ff61da46a886990d361a7431a86f10c9223b41a2809d14da272c61581bb07fa13fc03740bf909e04340d5884519e202fa0d5c299035621441308ac914160c8c5238224835733dc001410d909e000c0d58845021a18440dc410d800604340dcccf710a106ae4278299000603543d1814f0a1606e42c48cf110a2098410d81ab06fe00ba0dcc61119e221420d5c06d0532086c1f38bf0807700ec0d2c45f086500ee0018299034a21441308ac91416240c19185d3007605642508bc2834b000c06a87a3034307f4287819984e6058639d864914d9057e22f81e0827704ec17c415d87e20cec21f415787560eb41b181f5088d05062c4822907a60adc6aa406f80de0a3a094c1fb038606fc136826b042e00c40d48222822f055c24f40f18b4a262a05fc9e710a102563c28009104901de144815d047617fa039c8310b2220ca027c35900e60dc2001c2d501e2085403b8003034a) (ReplayFast.packedGroup 6 0x1e408c80b784e6210c18a8dd502a5027614c809c81470a64050809d8efe03b411e809c8143210404381ff000201e408c82a904d227bc05080db1085028611a81a50382161c0fd82950795027e03d822b002204e204ecb2b0f35026e047823681330ef40f48588812f08b411a408780062102042c0870c420b7c0b380fb030d00b619f802c80db01dc107406983b607bc15f405582022772029c00902a5014603b81d8807701dc01d403183b6083a016c51707fa00c41678320803f05ec067400f811e07ea006c00f0302065c00f8003041600b43f4850f051a0034677858908a22ef200fc003041605e401687e90a1e0a34006800f03021f5c3ab83dd0b121f8c0e888c300460754339871d030a29b40b28bbd046a0dcc01c826908f21efc16c824918821f7a006c01f001e06041de802d07660b8c028802d0fd200343f1800f03020ef4001806903aa1c72006c01f001e060416d8053001a0faa029c01f001e060401682db00a50146028878c80a7000c1d982e3075e0db41bd813d07020e2c274812080a30f7c0b9841f042e071c1f0401f801e06041de8345005a1fa41e0877107661f7c21782df00a2007c29d809917fa0212028c055001e06041de834507821dc41d987df013e02dc4c4401f801e06041de83c10ee200b43f48345013a025c0078181077a0ecc3ef83c10ee200b43f4842f05be01b41a287d70eae007c10f80530d4e1a1418880510736120c28380a080db020c036409780aa003c0c083b30fbe0b7c21783bd068a0f043b880b71312025c04f806c812f0154007818107661f7c16f83bd068a00b43f483c10ee2007c4c4809f0146014c476818e80ab003c0c083b30fbe0b7c21783bd005a1fa41e087710fae1d5c02a809701361f8c05b8a3f0eb21e3205bc00f03020ef41a283c10ee200b43f4809d8d661bb40a2409b81020b7c1a2847b0a0e0a0461d82cf0a66026c35786b1133e21dc4948a69096e04ec24b409b85be0d1400f89890eaa026c08d819e812f003c0c083b30fbe0b7c21783bd068a00b43f4853b01320aac04b40998a761abc35988770e3e12e40e7855a812f1f8c007818107661f7c16f842f077a0d1401687e907821dc444f8989147e0b2c04d878d012e1c6c392899f10ee23b4534817d031e066a04bc05703a613e40834055801e06041d987df05be10bc1de8345005a1fa41e0877100da015429d8bfd0d5e021638d889f147e015c0e982cb0f1a13e428381070fc501b6085842b046101560078181077a0f043b883b30fbe0b7c08e842f068a00b43f487d70eae087c35380530cd21a1444f8a3f07320e6c3c6856900aa1c1443b88830e360a1c02887550a0e14cc2aa4055801e06041d987df05be10bc1de87d70eae05f43aa82cf0eb21f8a029c757043e1a9c0078181077a0ecc3ef82df085e0d1401687e907821dc43eb870b0e7a1c9437f817d00a60354028875511b9014e23d850703e6073416282cf041a1d5412e899f02161ba4346402d80aa003c0c0802d02a206441d983bd0fbe25ec1d7836d091100b602a800f03020214226805312f61f7c1d9802d01ad014e029809700da02ec3c6406d812e1f7c03687e2812f0a34042844d068a1f8c001850b001e06041af83b308861e34105802317f20b2c108843914e902163f18055001e060404289010fbe25ec2594085801e060404289010fbd02161ef878d00db0a340018055001e060404e834508522c3a02ac00f03022b240d280550f1a0c5400185870b120274480806d0fc60744605850b06f217440428159167e0b0c47b85790796086a036c00f030224043ef83450ee2008c1ab82df085e2624357899f10ee23dc0b284b9135a14c4210803a80ab003c021cb2b030100b6007818112f61f7c07c845701fa085420681ac803b0eac07e8214801f01b4007802d11860a340298367026a01543f4801d07be056c2e58042803b0ebc02987e904b6161c2e6801c80db00b40078098805b003c14680030fc6142c01683df03a201d4152820303c21f7a016c7e311860a3401689ed04962ef418387e8805b0b444f68bc5089a1fa2007c02d016e003c5de80e110b21e32007c0b7005a000c1b380e900da025c0bc816b01e6058c11585890322003c68180cf074608dc11c81df15e5033e01d80cf041d05ae56480f38fd201a428783f719121c72074c0530fbe2c040748bad0f1903a616f828d000628fc35985890e3e2b2403440e1805a2ef40bc805305d101b605b802d051a1e3442c806d159203ca05bc02d051a000c3f1850b13d2016437f87df111a025c4ec806c812f01d4146406d977a078202cc50b13d21bfc33482d105be100c10c809705e100b605b828d0006038407487e309ae21640ad89650c6601b402c8345042e172c25683f905360b2c0164059800611343f4850f00b225fa074c50b13d21bdc37d88770e3e288c27b8b1881c314e40018589175a1f8c28589e90f5a1bdc1a2844d0fd216440f340b7816e1e34029816b0006082c29c8b13051902de3c68003041614e41468589016e2c4c22640b786d61fa204cc3af06ae05742c54059851a000c39d86490e721b2c39988c910ee1f5c3ab8099177a164429c84710afa2b745ae878d01d6135c0ad819d02ee05942aa84b500b207c4449848302d9026614680030e721b2c39f867b0e6621dc4cf88590f1a)) (q (ReplayFast.packedGroup 6 0xacc3554039800a164400a850b0a722f9a018c0050002033c009803108be12cc00a80130096001400080cf0062117c1ef807901aa057c005805913ce20c2018c04b0026001400080cf0062065401c803f88860ecc05d4039800a00040678013009600c400a850b09ee00e438d835f07662a9413b8d5a807324c406c40318026002c002804b002600040678015068a00c41ef84430c22030c41883bb13da1e12018c0150a1601cc0024013800a000406780150fee1d940098037007202e2009c84d0026001400081a3019d004e00280151046004c2c88037029e17aa014c005007e07b42d182128027001400080e3019d003e00a80050a161ccc4bf400b833200ba002c00505aa00a40fe80150a16053c00980050532002c00783ff04e6075451e87c10e661cfc39c871d06861a2c34186fb05f606fc164849316b62dc40eb85670ada150c38987190cfa088c34881af019209141eb842704f1003e0098005001601040078031109a161c48081db046e08d41e581fb03ee06ac0b4403181160012007c005008200c4017800f109a26743c2400f800a002c0d28261001d01060dc81c5109900c600a850b0052053c002800b008207140d282610062003a020c84d037227340ca8831005e277c1fc82d10dfe22344f5402d811a2132014c04b000a004c0ed841e802700a400980050016005401680410372011a020c015001600140098029005a05e40218295109900b6020804b005a00dc2c38cf1079e2cac412402d8a161e0c3b9874f0f0a09cc1ff873b0e7a1924476834500ba00b40c9855503a6114c01785330eaa24043bd4041837200da009c015001600a400981790082011e42680439b2a1bec38f80be808300140dc82948027004c025403191ae0012014c08d0009004e0148005819e004c0058005002a142c0ff8c33008500960c080090069004e01380cf000a011c00488e1030100460bc8003006d00160258011019e002c00a80bd00220014067800901620602008c0cf004e002c0028015006a00c418a807b1ac61f443b287f70a1604640a78db7068a1c9c392801111da06ea008c1f90d3e1a0c09482a8801f34842e980a10ba9001602580050016005400787e9017a003c001884c801f0014067800b047a0ffc08f8013002900160438005001e1daa002c0970f0a021c03d800b004e213448183c1011208ac01281a7036e00440028389071a03041b0841b026e0334181804102ad025e067800b002a009c0a78140810f012c018c1810016005468a8026801700c400582610062002c0ed81a503de0af404381f708c6175201fc5d31a4213a40e54031801607bc01f81db016e01a449581f503ee02ac0184087857a0aec09386ba804300840434093835207940fd403f801607bc00a803f012e1e7c426809f0146024c09187d10b2e2b2c00581db046e08d40f7817500fa0d4c11582bf014a011404840a5876202ba051c097007e002c3c1812d077e01ec19a409b881e10245974097807e023c005403f802a025c3cf884d1046101404d8075013e053c28a803e813f002c0f78155010d026e202800b03de00540138783029e1454096809b0fa2165c459409b83ba03d204bc00b03de0054001802f00f2161c02a83cf01a9023e0f784b2804f000c0a187828017023c06781810016005401380090f0607a42c483b70262002406a8179006e141c1ef82d113d202d437b809b0fa1023e595800a80ab1014084856901c1009e4f7800a801f0084481400b8096033c013800f01aa04440058055002a023c001884d034a05bc08b408f8046029202ac0991535003e067800b002a009c007403b80462902007c507001e07a43c18b430d2e24a444181d5135221740a380d30fa1003e28384b3040a1e0c5a186970d36220c324885d0aae1f44298800e804f00ec00580270146213201dc5b300160efc01d80d700f604bc1158055013e11b4483403b8016033c01d801480ab01ec0448229004a0334047403b877e081403d8143029e075434b867300aa0ab2005c0cf002a0604005800901aa00ec068400b819e01e40a181f90302005401d884d034a05bc005403b880a06c419987388017142c0a784810e021bfc37d8683111a1c7c0e18097105e01dc1dc803b041e14c40f68559024a0cf4005409785a20d5423f8202811f069c007808f012e094a070c51505a20d3c57a40d7819e050c0018a9a81ab0b843c240d1819e00240018782819f00343f3400f834e003a05bc1db14f20d4a04dc08f013608d403f8165005502ae0d481e3083d028e0f48880813b05ec018408d84c20714043408b84c2021a00ac0151081021e0ed8062802b230c04387e3002a117c04e88430006143c03c877f0966207c0af882b04aa03443e64015813a210c001801503421e6a00ac003013a210c04387e310ae00540ca877f19ee023200ac09d1086021c3f182550f9a165c001850f103e10142de87390e761b2c324808b19de1dfc05180ab0029028e1dd89cd088613dc0dc408b813a210c04387e302be01e4415808b0efd02860ac8416813b021c4f387e2810f210404381ff00020a6404e80a10efe03b408882ad0d2e1a6c441864901320444043884103fe00041398843034a070453689530fd90286420808700f2028408c86970d3a220c47680b6813b210404380a30d2e1a7444188ed013a) (ReplayFast.packedGroup 5 0x14e40de834509ee00642ad80570a2213fc10082c704ba2b3406e868c804b00f413080f1010e0c2a00dc2d5001211c401b400f8012215c024400d8372161a002c38b0af20d8404b8005007e0c2a004c01d0012003c00d8041004a0032020c00900e6003e004801d001e0034001804100f2036c04a4041801200040f4808a801f0024031806b0b0e162c007800900c6162c2c381b9013a0074001804d07f2001c3c2807502260d1436486eb0dde21941bb82cb00ba00a402581fd0081001e1fc80030b22143c6778007013e012a026c82519ee1de2007cd2507020d44274805880130074411800f13ce0022007c01d10460024037884d006e05e400e88230fee1d9416a824d0fa2028c0ed800f03de08d4049816502ea2cbc1a9830d00d206d402680a100e3165c202850f0b7a1ce4365873f0cf6199c39981fd00ea008c0818a2d00e2167c0c280ef0ada0524147853709cd028e03c884d0b2209343e882d5003a208c20280370fee1d943c180750a1e07f44bf86cf01fe32241508bdb08d20bf43998563059a1d141a48b4b0d160392037c01d1046213403780098fce0024050c0790f0501be16a806f006d00f603d803d018d01be00e882307ee01ba04fc0bf0a1e237a002c10d000902760ae8004812f0964002408d85720012045c357000902260738004810f0634002407b8322001200dc01b00090196032800480f3361c002407389520012035c36d0009018e1d7800480bb0fac002405995c6001202ac23f0009011e454800480872164002404187a2001201fc17f000900f6290800480730b6c0024031895a0012014c15b000900760358004801f07bc0d5809c800b003c00282d50001005e103817080030004067401594ee004e00e83a8801f00540028001019e004c00b800f08be12cc02a802e801f005c002859108e6003a00bc015001e07f40a78013000a0004067801708be057c03c858901aa0ef4005802309021c0433d8c10802f005400781fd029e004c0028001019e142c00b8195068a0bcc38d87270e3a1c7c464867b12521acc17f80290f0a008c51f818502ca08d4556826910221f44590804d018a29fc4b786ac805300540078005068a0bcc393867b00260004067819503fa053c0bc861104c224041718049029600d4011818502ca0e140148062802f004c00780151a2a002a007c013000a00040678015009600c42c8803908be0f7c23d857d001e21dc4648017196a2b745ae81b301d62fac66e814d040200f201cc0050062005402580130002033c2858039032a09cc39d864909ee00fa01cc0310096004c0028001019e00541a2805d005e00e41cb841f02e6))) (q (q (ReplayFast.packedGroup 4 0x92006c00702be002c138884c801701e4004800705aa002c0ed81ef046e08d4091807f02ca004c0068065011e00cc010802f0b2e143c20285bd0e661cfc39c86310d962e54015877b0eba008c03a80a706ee043c1668070801b0024003800b03b607bc11a801302ca08dc03f82d5001a00bc2878783105e02a41ce4013801201dc03681f7035207ac1c7400d80162cac004800705ca01440ed823705aa02440e4804500d1002e004800705aa006c22f804308e2012a003c0790012001c0ed823700fe08d40b2800b0372003402180890042004c3c28345079e008c01789011062262401586ae8027001c00581b9008600840d082d48017001c01682d519ee1e0a003c079002a001c005858701121e1401e8901079e00ba005c009000e005416a82e50c221e143fc803d0a720d1400c801310ca002c1e783f9162601d414d81fd06ee1bbc02582cb0c9200a409f8030800f002400a82e5000e004c1048cf705a9001e00a85b305aa001c026401581c600243c181130afa16441ff803f105e22e400a86e8807f00241ff85910f0600dc01182e5003a208c1e48075153e037c095401f80120c2400f403d81b2002200ac00905be10a44cf8877119226b41cd8b8d12c5004e603835f076631ec009801507c6015200cc6b10dd61c743a280090afa) (ReplayFast.packedGroup 3 0x36003801d0022003404a4011801600740298034801b001c0058003003a07fc0c0850f02c2062a002c00b047a00da001c00d0016009c029800300fa0044046809b00090046013800b0072014a006c00b004e000c3b287f700a602c4426801100962a6c02d87d1001204cc011859707fe044452b8c9f0e661cfc39e88770d3e18c4333867b11da045415682a7020a02b4033805f186e0e4c0068008801f1a7c318867b054609a401d400d8c9a0212005c007019d0006000800780f2002c00380d5003a0034009802f002a098400740158026002c4ce884c8027002c003827108be2132006c00b000e057c006884d000e)) (q (ReplayFast.packedGroup 2 0x18840a482ae801f0034005800500a61e0c00081e903c100160068001013200340028001109a01ec0b780f7003e011a002c00d0002001404c8782800b003400080990012000c287800b03fe000400682e500a220bc16f8423000a1fdc3b28037004604440078a4d11b21c343938083010205240c180170601) (q (ReplayFast.packedGroup 1 0x3c05982df03020d5420c80d5000607fc02180cb0ed61d3c3b9840500c20a5c399873f0e720d041a4899f10ee19ec36583950306013c1b7843105da) (ReplayFast.packedGroup 0 0x79000e0024002800d0016014c3c1800103d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h30 h36 h44 h52 h56 h58 h60 h64 h66 h90 h91 h92 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4116,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u56 Z1198 56),Z2346,(R Z3263 u123 123)⟩,⟨Z497,Z1582,(R u57 Z2499 57),Z3531⟩,⟨Z758,(R u101 Z1891 101),Z2758,Z3783⟩,⟨Z991,Z2158,(R u57 Z3013 57),Z3955⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4135,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1254 57),Z2382,Z3321⟩,⟨Z558,Z1623,Z2580,Z3620⟩,⟨Z778,Z1931,Z2796,Z3829⟩,⟨(R Z1022 u92 92),Z2200,(R u121 Z3132 121),Z3997⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4155 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,Z2418,Z3385⟩,⟨(R Z598 u92 92),(R Z1658 u92 92),Z2627,Z3666⟩,⟨(R u1 Z825 1),(R u56 (R u36 Z2023 36) 56),Z2824,Z3880⟩,⟨(R Z1100 u30 30),Z2265,Z3186,Z4051⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1539 90),Z2464,Z3449⟩,⟨(R u7 Z716 7),Z1791,(R u37 Z2703 37),Z3752⟩,⟨(R u90 Z908 90),(R u121 Z2096 121),(R u57 Z2920 57),Z3927⟩,⟨(R u71 Z1163 71),(R u101 Z2313 101),Z3230,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4120,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u56 Z1202 56),Z2356,Z3296⟩,⟨(R u91 Z525 91),(R u91 Z1586 91),(R u121 Z2525 121),Z3585⟩,⟨Z764,(R u101 Z1901 101),(R u56 Z2765 56),Z3789⟩,⟨(R Z995 u52 52),(R Z2167 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4140,(R u66 Z181 66),(R u66 Z181 66)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2388,Z3327⟩,⟨(R Z569 u44 44),(R (R Z1630 u30 30) u64 64),(R Z2591 u122 122),Z3644⟩,⟨Z801,(R u101 Z1939 101),(R Z2801 u120 120),Z3833⟩,⟨Z1032,(R Z2217 u123 123),(R u121 Z3142 121),Z4003⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4160,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1477,Z2434,Z3403⟩,⟨(R u14 Z609 14),(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z3708⟩,⟨Z865,(R u56 (R u36 Z2030 36) 56),(R Z2855 u120 120),Z3884⟩,⟨Z1122,(R Z2275 u100 100),Z3198,Z4057⟩⟩,⟨⟨(R u1 Z398 1),Z1553,Z2471,Z3477⟩,⟨(R u7 Z723 7),(R u36 Z1822 36),(R u101 Z2729 101),Z3758⟩,⟨Z924,Z2124,(R u57 Z2924 57),Z3937⟩,⟨(R u71 Z1172 71),Z2330,(R Z3234 u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4127 u60 60),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1220,Z2367,Z3303⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 Z1592 91),(R (R Z2562 u52 52) u58 58),Z3612⟩,⟨(R u14 Z770 14),(R u37 Z1907 37),(R u56 Z2769 56),Z3806⟩,⟨Z1000,Z2188,(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4145,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u91 Z1384 91),Z2395,Z3335⟩,⟨Z576,Z1636,Z2613,Z3653⟩,⟨(R Z805 u78 78),(R u37 (R u7 Z1973 7) 37),Z2806,Z3868⟩,⟨Z1051,Z2250,(R u121 Z3150 121),Z4009⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4167,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1498 u89 89),Z2450,Z3430⟩,⟨(R u14 Z663 14),(R u36 Z1726 36),Z2675,Z3715⟩,⟨(R (R Z885 u2 2) u26 26),(R (R Z2060 u100 100) u120 120),(R u56 Z2869 56),Z3899⟩,⟨(R u7 Z1137 7),(R u37 Z2284 37),(R Z3205 u122 122),(R Z4062 u60 60)⟩⟩,⟨⟨Z444,Z1562,Z2483,Z3508⟩,⟨(R u71 Z739 71),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u101 Z2738 101),Z3762⟩,⟨(R u91 Z948 91),(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57),Z3945⟩,⟨(R u56 Z1186 56),(R u14 Z2336 14),Z3245,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4131,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1231 u120 120),(R Z2378 u78 78),(R Z3314 u120 120)⟩,⟨Z549,Z1606,(R (R Z2567 u52 52) u58 58),Z3616⟩,⟨(R u14 Z774 14),(R u37 Z1911 37),Z2773,Z3825⟩,⟨(R Z1017 u92 92),(R Z2194 u44 44),(R u57 Z3116 57),Z3992⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4150 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2408,Z3372⟩,⟨(R Z593 u92 92),(R Z1653 u92 92),(R Z2619 u52 52),Z3660⟩,⟨(R Z810 u78 78),(R u101 (R u71 Z1999 71) 101),(R u56 Z2811 56),Z3876⟩,⟨Z1076,Z2256,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1531 90),(R Z2459 u64 64),Z3436⟩,⟨(R (R u14 Z675 14) u30 30),(R u66 Z1757 66),(R (R Z2694 u100 100) u120 120),Z3721⟩,⟨(R u90 (R u66 Z904 66) 90),(R u57 Z2074 57),(R u56 (R Z2882 u52 52) 56),Z3918⟩,⟨(R u7 Z1146 7),(R u101 Z2304 101),(R Z3210 u122 122),Z4068⟩⟩,⟨⟨(R u66 Z481 66),(R Z1578 u27 27),Z2488,Z3514⟩,⟨(R u71 Z746 71),(R u37 Z1879 37),Z2753,Z3776⟩,⟨Z970,Z2144,(R u121 Z2942 121),Z3951⟩,⟨Z1193,(R u14 Z2342 14),(R Z3258 u123 123),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4117,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1199,(R u14 Z2347 14),Z3291⟩,⟨Z500,Z1583,(R u57 Z2503 57),Z3534⟩,⟨(R u14 Z759 14),(R u101 Z1892 101),Z2760,Z3784⟩,⟨(R Z992 u52 52),Z2161,Z3095,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4137 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u90 Z1331 90),Z2383,Z3322⟩,⟨Z563,(R Z1627 u30 30),Z2583,Z3632⟩,⟨Z790,(R u101 Z1932 101),Z2797,Z3830⟩,⟨Z1023,Z2203,(R u121 Z3136 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4156,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1469 u30 30),Z2420,Z3386⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),Z2630,Z3670⟩,⟨(R u1 Z828 1),(R u56 Z2025 56),Z2832,Z3881⟩,⟨(R Z1102 u30 30),Z2268,Z3187,Z4054⟩⟩,⟨⟨(R u71 Z368 71),Z1541,Z2465,Z3452⟩,⟨(R u7 Z719 7),(R (R (R Z1813 u67 67) u97 97) u100 100),(R u37 Z2710 37),Z3754⟩,⟨(R u90 (R u66 Z910 66) 90),(R u121 Z2102 121),(R u57 Z2921 57),Z3929⟩,⟨(R u71 Z1165 71),(R u101 Z2316 101),Z3231,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4121,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1210,Z2358,Z3297⟩,⟨Z526,Z1588,(R (R Z2537 u81 81) u97 97),Z3589⟩,⟨Z765,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u56 Z2766 56),Z3791⟩,⟨(R Z996 u52 52),(R Z2168 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z184,Z4141,Z184,Z184⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2389,Z3328⟩,⟨(R Z570 u44 44),(R Z1631 u64 64),(R Z2592 u122 122),Z3645⟩,⟨Z802,Z1958,(R Z2802 u120 120),Z3839⟩,⟨Z1041,(R Z2220 u123 123),(R u121 Z3143 121),Z4006⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4161,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1494 u89 89),Z2435,Z3424⟩,⟨(R Z625 u5 5),Z1712,(R Z2644 u123 123),Z3710⟩,⟨Z868,(R u56 Z2031 56),(R Z2856 u120 120),Z3885⟩,⟨Z1125,Z2276,Z3199,Z4058⟩⟩,⟨⟨Z410,Z1555,Z2473,Z3495⟩,⟨(R u7 Z725 7),(R u36 Z1825 36),(R u101 Z2732 101),Z3759⟩,⟨Z930,Z2126,(R u57 Z2925 57),Z3940⟩,⟨(R u71 Z1174 71),Z2332,(R Z3235 u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1222,Z2369,Z3306⟩,⟨Z546,(R u91 Z1597 91),(R (R Z2563 u52 52) u58 58),Z3613⟩,⟨(R u14 Z771 14),(R u37 Z1908 37),Z2770,Z3820⟩,⟨Z1002,Z2189,(R u57 Z3110 57),Z3989⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4146,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2401,Z3337⟩,⟨Z577,Z1641,(R Z2615 u52 52),Z3654⟩,⟨(R Z806 u78 78),(R u37 (R u7 Z1974 7) 37),(R u56 Z2807 56),Z3873⟩,⟨(R (R Z1070 u69 69) u81 81),Z2252,Z3158,Z4010⟩⟩,⟨⟨(R u7 Z339 7),(R Z1499 u89 89),(R (R Z2456 u44 44) u64 64),Z3432⟩,⟨(R u14 Z665 14),Z1729,Z2677,Z3716⟩,⟨(R u90 Z901 90),Z2064,(R u56 Z2875 56),Z3901⟩,⟨(R u7 Z1139 7),(R u37 Z2291 37),(R Z3206 u122 122),Z4063⟩⟩,⟨⟨(R u14 Z447 14),Z1563,Z2485,Z3509⟩,⟨(R u71 Z740 71),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u101 Z2740 101),Z3763⟩,⟨(R u91 Z952 91),(R (R Z2141 u44 44) u58 58),(R (R u57 Z2929 57) u58 58),Z3946⟩,⟨Z1187,(R u14 Z2339 14),Z3246,Z4089⟩⟩⟩,⟨⟨⟨⟨Z141,Z4132,Z141,Z141⟩,(R Z1232 u120 120),(R Z2379 u78 78),(R Z3316 u120 120)⟩,⟨Z551,Z1611,Z2568,Z3617⟩,⟨Z775,(R u37 Z1912 37),Z2784,Z3826⟩,⟨(R Z1018 u92 92),(R Z2195 u44 44),(R u57 Z3117 57),Z3993⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4151,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2411,Z3373⟩,⟨(R Z595 u92 92),(R Z1654 u92 92),Z2621,Z3661⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z2000 71) 101),(R u56 Z2813 56),Z3877⟩,⟨Z1095,Z2259,(R (R Z3182 u30 30) u64 64),Z4015⟩⟩,⟨⟨Z360,(R u90 Z1533 90),(R (R Z2460 u44 44) u64 64),Z3437⟩,⟨(R (R u14 Z678 14) u30 30),(R u66 Z1758 66),(R (R Z2696 u100 100) u120 120),Z3722⟩,⟨(R u90 Z905 90),(R u57 Z2076 57),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3921⟩,⟨(R u7 Z1149 7),(R u101 Z2307 101),Z3211,Z4069⟩⟩,⟨⟨(R u90 Z482 90),(R Z1579 u27 27),(R u57 Z2490 57),Z3515⟩,⟨(R u71 Z748 71),(R u37 Z1880 37),(R u56 Z2754 56),Z3778⟩,⟨Z973,Z2145,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3952⟩,⟨Z1194,Z2343,(R Z3259 u123 123),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4118,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u56 Z1200 56),(R u14 Z2348 14),Z3293⟩,⟨(R Z514 u27 27),(R u91 Z1584 91),(R u121 Z2516 121),Z3540⟩,⟨(R u14 Z761 14),(R u101 Z1895 101),Z2762,Z3786⟩,⟨(R Z993 u52 52),(R Z2164 u122 122),(R (R Z3099 u122 122) u123 123),Z3958⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4138,(R u66 Z178 66),(R u66 Z178 66)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2385,Z3324⟩,⟨Z567,(R (R Z1628 u30 30) u64 64),(R Z2588 u122 122),Z3635⟩,⟨Z791,(R u101 Z1934 101),Z2798,Z3831⟩,⟨Z1025,Z2205,(R u121 Z3137 121),Z4001⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4157,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1470 u30 30),Z2430,Z3390⟩,⟨(R u14 Z602 14),(R u37 (R u1 Z1672 1) 37),Z2632,Z3675⟩,⟨Z833,(R u56 (R u36 Z2028 36) 56),Z2843,Z3882⟩,⟨Z1103,(R Z2270 u100 100),Z3188,Z4055⟩⟩,⟨⟨Z386,(R u90 Z1544 90),Z2466,Z3454⟩,⟨(R u7 Z720 7),(R (R (R Z1814 u67 67) u97 97) u100 100),(R u37 Z2716 37),Z3756⟩,⟨Z917,(R (R Z2112 u73 73) u97 97),(R u57 Z2922 57),(R Z3933 u60 60)⟩,⟨(R u71 Z1167 71),(R u101 Z2317 101),(R Z3232 u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4123,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1213,Z2361,Z3300⟩,⟨(R u91 Z529 91),Z1589,Z2541,Z3596⟩,⟨Z768,Z1905,(R u56 Z2767 56),Z3792⟩,⟨Z997,(R Z2169 u122 122),(R (R Z3104 u92 92) u122 122),Z3984⟩⟩,⟨⟨⟨Z247,Z4142,Z247,Z247⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2392,Z3331⟩,⟨(R Z571 u44 44),(R (R Z1632 u30 30) u64 64),(R Z2593 u122 122),Z3651⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),(R Z2803 u120 120),Z3854⟩,⟨(R Z1044 u5 5),(R Z2221 u123 123),(R u121 Z3144 121),Z4007⟩⟩,⟨⟨⟨Z334,(R Z4165 u60 60),Z334,Z334⟩,(R Z1495 u89 89),Z2437,Z3425⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R u36 Z1723 36),(R Z2645 u123 123),Z3712⟩,⟨Z871,Z2052,(R u56 Z2862 56),Z3886⟩,⟨Z1126,(R u37 Z2278 37),Z3200,Z4059⟩⟩,⟨⟨Z440,Z1556,Z2477,Z3501⟩,⟨(R u71 Z733 71),(R u36 Z1831 36),(R u101 Z2734 101),Z3760⟩,⟨(R Z938 u27 27),Z2135,(R u57 Z2926 57),Z3941⟩,⟨(R u71 Z1175 71),(R u14 Z2333 14),(R Z3236 u64 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4129,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1225,Z2372,Z3309⟩,⟨Z547,(R u91 Z1598 91),(R (R Z2565 u52 52) u58 58),Z3614⟩,⟨(R u14 Z772 14),(R u37 Z1909 37),Z2771,Z3821⟩,⟨Z1003,(R Z2191 u44 44),(R u57 Z3111 57),Z3990⟩⟩,⟨⟨⟨Z289,Z4147,Z289,Z289⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2404,Z3339⟩,⟨Z579,Z1647,(R Z2616 u52 52),Z3656⟩,⟨(R Z807 u78 78),(R u101 (R u71 Z1988 71) 101),(R u56 Z2808 56),Z3874⟩,⟨(R (R Z1072 u69 69) u81 81),Z2253,(R (R Z3179 u58 58) u64 64),Z4011⟩⟩,⟨⟨(R u7 Z340 7),(R u90 Z1527 90),(R Z2457 u44 44),Z3433⟩,⟨(R u14 Z667 14),(R Z1737 u2 2),Z2682,Z3718⟩,⟨(R u66 Z902 66),(R u57 Z2067 57),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3907⟩,⟨(R u7 Z1143 7),(R u37 Z2294 37),(R Z3207 u122 122),Z4064⟩⟩,⟨⟨(R u14 Z453 14),Z1568,Z2486,Z3510⟩,⟨(R u71 Z742 71),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u101 Z2742 101),Z3764⟩,⟨(R u91 Z961 91),(R Z2142 u58 58),(R u121 Z2939 121),Z3949⟩,⟨(R u56 Z1189 56),Z2340,Z3247,Z4091⟩⟩⟩,⟨⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R Z1234 u120 120),(R Z2380 u78 78),Z3318⟩,⟨Z552,Z1612,Z2570,Z3618⟩,⟨Z776,(R u37 Z1913 37),Z2786,Z3827⟩,⟨(R Z1020 u92 92),Z2197,(R u57 Z3118 57),Z3994⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4152,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1411,Z2414,Z3375⟩,⟨(R Z596 u92 92),(R Z1655 u92 92),Z2623,Z3663⟩,⟨(R u1 Z821 1),Z2011,(R u56 Z2815 56),Z3878⟩,⟨(R Z1097 u30 30),Z2261,(R (R Z3183 u30 30) u58 58),Z4016⟩⟩,⟨⟨(R u71 Z365 71),Z1535,(R (R Z2461 u44 44) u64 64),Z3439⟩,⟨(R u7 Z713 7),Z1765,(R (R Z2699 u100 100) u120 120),Z3724⟩,⟨(R u66 Z906 66),(R u57 Z2080 57),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3923⟩,⟨Z1151,(R u101 Z2310 101),Z3227,Z4070⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),(R u91 Z1580 91),(R u57 Z2493 57),Z3519⟩,⟨(R u71 Z749 71),(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56),Z3780⟩,⟨Z976,Z2154,(R u57 Z3010 57),Z3953⟩,⟨(R u56 Z1195 56),(R u14 Z2344 14),(R Z3260 u123 123),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4119,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u56 Z1201 56),(R u14 Z2349 14),Z3294⟩,⟨(R Z519 u27 27),(R u91 Z1585 91),(R u121 Z2519 121),Z3582⟩,⟨(R u14 Z762 14),(R u101 Z1896 101),(R u56 Z2764 56),Z3787⟩,⟨(R Z994 u52 52),(R Z2166 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4139,(R u66 Z179 66),(R u66 Z179 66)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2386,Z3325⟩,⟨(R Z568 u44 44),(R (R Z1629 u30 30) u64 64),(R Z2589 u122 122),Z3641⟩,⟨Z794,(R u101 Z1937 101),Z2799,Z3832⟩,⟨Z1028,Z2207,(R u121 Z3138 121),Z4002⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4159 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1471 u30 30),Z2432,Z3397⟩,⟨(R u14 Z605 14),(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z3707⟩,⟨Z864,(R u36 Z2029 36),Z2850,Z3883⟩,⟨Z1115,(R Z2271 u100 100),Z3193,Z4056⟩⟩,⟨⟨(R u1 Z389 1),(R Z1550 u78 78),Z2468,Z3458⟩,⟨(R u7 Z722 7),(R u36 Z1819 36),Z2722,Z3757⟩,⟨Z921,Z2117,(R u57 Z2923 57),Z3935⟩,⟨(R u71 Z1171 71),Z2329,(R Z3233 u64 64),(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4126 u60 60),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1219,Z2366,Z3302⟩,⟨(R u91 Z538 91),(R u91 Z1590 91),Z2560,Z3610⟩,⟨(R u14 Z769 14),(R u37 Z1906 37),(R u56 Z2768 56),Z3801⟩,⟨Z999,Z2170,Z3105,Z3985⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4144 u60 60),(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2394,Z3333⟩,⟨(R Z572 u44 44),Z1634,Z2594,Z3652⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),(R Z2805 u120 120),Z3861⟩,⟨(R Z1049 u5 5),(R Z2222 u123 123),(R u121 Z3149 121),Z4008⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4166 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1496 u89 89),Z2439,Z3427⟩,⟨(R u14 Z659 14),(R u36 Z1724 36),(R Z2646 u123 123),Z3713⟩,⟨Z877,(R (R Z2058 u100 100) u120 120),(R u56 Z2863 56),Z3895⟩,⟨(R u7 Z1135 7),(R u37 Z2281 37),Z3204,Z4060⟩⟩,⟨⟨(R u14 Z441 14),Z1557,Z2482,Z3505⟩,⟨(R u71 Z736 71),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u101 Z2736 101),Z3761⟩,⟨(R Z943 u27 27),(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57),Z3944⟩,⟨Z1182,Z2335,Z3239,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4130,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1230 u120 120),(R Z2377 u78 78),(R Z3311 u120 120)⟩,⟨Z548,Z1603,(R Z2566 u58 58),Z3615⟩,⟨(R u14 Z773 14),(R u37 Z1910 37),Z2772,Z3823⟩,⟨Z1006,(R Z2193 u44 44),(R u57 Z3112 57),Z3991⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4148,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2406,Z3341⟩,⟨Z581,Z1648,(R Z2618 u52 52),Z3658⟩,⟨(R Z808 u78 78),(R u101 (R u71 Z1997 71) 101),(R u56 Z2810 56),Z3875⟩,⟨(R (R Z1075 u69 69) u81 81),Z2255,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4012⟩⟩,⟨⟨(R u7 Z341 7),Z1530,(R (R Z2458 u44 44) u64 64),Z3434⟩,⟨(R u14 Z670 14),Z1755,Z2688,Z3719⟩,⟨Z903,(R u57 Z2070 57),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3909⟩,⟨(R u7 Z1145 7),Z2299,(R Z3209 u122 122),Z4065⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z1569,Z2487,Z3512⟩,⟨(R u71 Z745 71),(R u37 Z1873 37),(R u101 Z2745 101),Z3775⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2143 u44 44) u58 58),(R u121 Z2940 121),Z3950⟩,⟨(R u56 Z1191 56),Z2341,Z3257,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z4134,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u57 Z1253 57),(R Z2381 u78 78),Z3319⟩,⟨Z554,Z1614,Z2579,Z3619⟩,⟨Z777,(R u37 Z1915 37),Z2788,Z3828⟩,⟨(R Z1021 u92 92),Z2198,(R u57 Z3124 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),Z2415,Z3384⟩,⟨(R Z597 u92 92),(R Z1657 u92 92),Z2624,Z3665⟩,⟨(R u1 Z823 1),(R u36 Z2022 36),Z2817,Z3879⟩,⟨(R Z1098 u30 30),Z2262,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4050⟩⟩,⟨⟨(R u71 Z366 71),(R u90 Z1537 90),Z2462,Z3443⟩,⟨(R u7 Z714 7),(R u36 Z1773 36),Z2700,Z3733⟩,⟨(R u90 (R u66 Z907 66) 90),(R u121 Z2093 121),(R u57 Z2919 57),Z3925⟩,⟨(R u71 Z1161 71),(R u101 Z2311 101),Z3229,Z4071⟩⟩,⟨⟨Z493,Z1581,(R u57 Z2497 57),Z3528⟩,⟨(R u71 Z751 71),(R u101 Z1889 101),(R u56 Z2757 56),Z3782⟩,⟨Z978,Z2156,(R u57 Z3011 57),Z3954⟩,⟨(R u56 Z1197 56),(R u14 Z2345 14),(R Z3262 u123 123),Z4115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
