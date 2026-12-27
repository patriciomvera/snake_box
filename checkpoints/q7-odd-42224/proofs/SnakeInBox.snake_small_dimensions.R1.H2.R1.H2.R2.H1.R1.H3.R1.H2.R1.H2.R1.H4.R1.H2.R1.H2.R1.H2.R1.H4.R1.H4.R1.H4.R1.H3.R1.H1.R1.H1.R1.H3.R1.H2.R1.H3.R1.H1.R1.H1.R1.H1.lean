import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2482507 : Store4 := (node (node (node (node (node (lf 286739) (lf 130304812916909) (lf 51132995510293) (lf 69827176415294)) (node (lf 7674638256168252833928) (lf 12550824099) (lf 141302345490653) (lf 3244363)) (node (lf 121508719763613) (lf 1564735) (lf 62129722662989) (lf 11543273516)) (node (lf 29140078338053) (lf 55531042086981) (lf 9445818464107210014928) (lf 14362001475))) (node (node (lf 4630814725) (lf 7449600047) (lf 794697) (lf 141304224686305)) (node (lf 29139004465157) (lf 34088551759894) (lf 15772459235) (lf 3342703)) (node (lf 4228112407) (lf 106115691405471) (lf 132507057823949) (lf 13893009460)) (node (lf 15369281669) (lf 1679555) (lf 2056403) (lf 16107044936))) (node (node (lf 1368199) (lf 62126769446929) (lf 68725718556749) (lf 3326211)) (node (lf 12282159251) (lf 105015911211163) (lf 1062977070777794724) (lf 589831)) (node (lf 10625756950164884652048) (lf 9371810785588483047582) (lf 69826572574827) (lf 117659958689846)) (node (lf 15503646887) (lf 14832771277) (lf 8389615675) (lf 17046683732))) (node (node (lf 1302673) (lf 132504104607889) (lf 1826911) (lf 3227941)) (node (lf 10738647176) (lf 103916399599773) (lf 131957033582820) (lf 102265050841116)) (node (lf 123708011454609) (lf 1153027620231151776) (lf 9372026984762365821102) (lf 131953878499386)) (node (lf 10994736874783114616866) (lf 1712209) (lf 8389607516) (lf 10994736874783114616866)))) (node (node (node (lf 1335429) (lf 8707709976289488486564) (lf 122609976533143) (lf 9445881521099734106334)) (node (lf 3422724115) (lf 3557179428) (lf 141302345474209) (lf 3244369)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 68726792429645) (lf 11543412780)) (node (lf 10773348923200854310916) (lf 112163408068740) (lf 9445818464106941382832) (lf 15435874371))) (node (node (lf 10000375941) (lf 16040468655) (lf 14967087323) (lf 1157564759124345056)) (node (lf 10537312403) (lf 105015642742935) (lf 15772442787) (lf 10469212167)) (node (lf 12819112095) (lf 140200686117047) (lf 132507057627309) (lf 126455917625396)) (node (lf 125906229436549) (lf 1925327) (lf 1728691) (lf 1695828))) (node (node (lf 1187977) (lf 132503030849709) (lf 105181121517887267174711324) (lf 3244303)) (node (lf 14429905047) (lf 9224227824150620029098) (lf 56631426072614) (lf 1106004)) (node (lf 12953329823) (lf 4362584112) (lf 69826438291503) (lf 131953610063926)) (node (lf 15637733541) (lf 13758931085) (lf 17114833147) (lf 138553498501216))) (node (node (lf 1433759) (lf 3557187619) (lf 123710025195735) (lf 3326247)) (node (lf 102814874558611) (lf 106115557138589) (lf 16040960235) (lf 10469572636)) (node (lf 6644080675) (lf 565315) (lf 62129856716849) (lf 12885491776)) (node (lf 102816082649251) (lf 132506252353681) (lf 139105067180253) (lf 102816082649251)))) (node (node (node (lf 1335443) (lf 8707709976289488437388) (lf 1108003719927611542) (lf 9445881518900173848766)) (node (lf 10403094675) (lf 103366241173668) (lf 9445746397716005126304) (lf 3211615)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 110016382146554406048989228) (lf 131952938975276)) (node (lf 99517413499043) (lf 98531217821735768159698950) (lf 811059) (lf 16913031292))) (node (node (lf 13221666949) (lf 12819226791) (lf 14698569883) (lf 1157563658807279808)) (node (lf 12147990677) (lf 1107986125593821334) (lf 55531914428452) (lf 12080021511)) (node (lf 12819095703) (lf 105015911309471) (lf 139104127393965) (lf 102266795671606)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 17114783927) (lf 16912449615))) (node (node (lf 95118293049477) (lf 12953460909) (lf 139103322218701) (lf 3178773)) (node (lf 10805764245) (lf 9224227823600260169882) (lf 8781695141208057757862) (lf 15435874311)) (node (lf 12953329821) (lf 4362469408) (lf 132507192090799) (lf 13087752250)) (node (lf 15637815433) (lf 663631) (lf 17114816747) (lf 138554572243056))) (node (node (lf 3288604689) (lf 3691405331) (lf 140202833862815) (lf 3260721)) (node (lf 981871590655615122) (lf 139101174472861) (lf 9224444023324234498218) (lf 117658213859356)) (node (lf 12013838499) (lf 1614019) (lf 62129789599792) (lf 125357211287616)) (node (lf 1053944579064422562) (lf 5839167571) (lf 1153060609606910140) (lf 1053944579064422562)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 794711) (lf 141304359002305)) (node (lf 7748434236364146507923) (lf 1499191) (lf 7181475939) (lf 3309933)) (node (lf 2214846487) (lf 69823216705567) (lf 139104127639781) (lf 105565196386356)) (node (lf 11611185285) (lf 360328107062231048) (lf 2023651) (lf 14362001480))) (node (node (lf 319495) (lf 35737416622125) (lf 68725718605909) (lf 3227907)) (node (lf 1237015) (lf 549473243359494186) (lf 1062977070778040484) (lf 12482723847)) (node (lf 53330676293663) (lf 140200551833775) (lf 9298240007368015970476) (lf 12214403126)) (node (lf 12282290339) (lf 6241755205) (lf 2056315) (lf 15301640276))) (node (node (lf 918828892453707908) (lf 132504104607917) (lf 1008927827197264028) (lf 3211553)) (node (lf 87970997764232) (lf 139101174472891) (lf 132506789404901) (lf 16912539772)) (node (lf 123708011454621) (lf 141300197728433) (lf 140203773485287) (lf 12482936890)) (node (lf 127554490237064) (lf 1712335) (lf 16846119099) (lf 127554490237064))) (node (node (lf 11879456905) (lf 12148170899) (lf 9371950412022486253726) (lf 3227973)) (node (lf 51129505521691) (lf 139100905906333) (lf 62129722712109) (lf 98967589650476)) (node (lf 1351717) (lf 1613893) (lf 132507192107185) (lf 589891)) (node (lf 59926672416805) (lf 981902380672499858) (lf 2089087) (lf 59926672416805))))) (node (node (node (node (lf 9518817198302440767492) (lf 103915460010125) (lf 414377900465750036) (lf 69826371108926)) (node (lf 1204243) (lf 12550824083) (lf 123710025212065) (lf 3260747)) (node (lf 121506572181645) (lf 35738356244535) (lf 62129722662957) (lf 13087637548)) (node (lf 55528894341157) (lf 55531042021381) (lf 9445818464107210014896) (lf 14362894422))) (node (node (lf 10000343173) (lf 11879702699) (lf 6376104027) (lf 141304224686273)) (node (lf 46732801187861) (lf 105015642841255) (lf 15369789603) (lf 3252619)) (node (lf 6375596055) (lf 140200686117051) (lf 132507057823917) (lf 12080283700)) (node (lf 99517413499013) (lf 1794253) (lf 2056371) (lf 16912449608))) (node (node (lf 1630343) (lf 11216124826914795126800) (lf 68725718556701) (lf 3350935)) (node (lf 14429642899) (lf 138001528610971) (lf 1892455) (lf 1105992)) (node (lf 10805829789) (lf 9371806279240076607646) (lf 69826572574823) (lf 123157516910646)) (node (lf 127005875364007) (lf 15906513101) (lf 8523833451) (lf 123159664394326))) (node (node (lf 1433745) (lf 1466419) (lf 69825364451415) (lf 3309861)) (node (lf 10738630792) (lf 139100906021037) (lf 7449976939) (lf 105563585773596)) (node (lf 8265006124671624773776) (lf 9445602264933595480224) (lf 9372022478413690945710) (lf 138550948364346)) (node (lf 102816082665643) (lf 62128917192777) (lf 8389492828) (lf 102816082665643)))) (node (node (node (lf 1597573) (lf 8707655931444491223180) (lf 1108007568553951430) (lf 9445881521099734106302)) (node (lf 5570207763) (lf 3557179412) (lf 1153045214564942032) (lf 3260753)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 68726792429613) (lf 117659287601196)) (node (lf 11611185315) (lf 1630279) (lf 9445818463007429755056) (lf 15436636262))) (node (node (lf 11074117765) (lf 11745452199) (lf 14832853203) (lf 1157564759124345024)) (node (lf 12147925139) (lf 855784546461073558) (lf 1876069) (lf 10470088732)) (node (lf 10671579287) (lf 140200686117039) (lf 139104127590605) (lf 131953475846196)) (node (lf 8412526040113556504708) (lf 1794243) (lf 1126035161941164210) (lf 15034081376))) (node (node (lf 95117487743109) (lf 12953460911) (lf 139103322218715) (lf 3260687)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 128108608413863) (lf 14362001415)) (node (lf 15100813471) (lf 4362584096) (lf 110620845065368920025317422) (lf 138550679928886)) (node (lf 11879637129) (lf 15906611405) (lf 16980599019) (lf 131956697071716))) (node (node (lf 1695903) (lf 3557187603) (lf 140202833862875) (lf 3162411)) (node (lf 120409073885339) (lf 139101174472885) (lf 16040943843) (lf 10469629980)) (node (lf 2886000675) (lf 581699) (lf 62129789829200) (lf 13893107776)) (node (lf 129205167055019) (lf 1080987069898670284) (lf 139105067180221) (lf 129205167055019)))) (node (node (node (lf 1597587) (lf 1433647) (lf 1108007568553853078) (lf 9408965512754617893054)) (node (lf 10403111059) (lf 103366241173652) (lf 1153045214564843680) (lf 3277151)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 132507057873125) (lf 138550008840236)) (node (lf 125905692565667) (lf 963883583311200390) (lf 679987) (lf 647240))) (node (node (lf 13221798021) (lf 16040452263) (lf 9224371956933029675162) (lf 3162371)) (node (lf 12147925125) (lf 1107989974220062870) (lf 59380406452260) (lf 12080701492)) (node (lf 14966841503) (lf 140200551866551) (lf 9298240007368016167116) (lf 105565330604086)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 16577781975) (lf 16913129596))) (node (node (lf 112710479093893) (lf 11879686289) (lf 123709890863261) (lf 3227927)) (node (lf 10134659209) (lf 106115557187765) (lf 9076843046387410583718) (lf 15436144742)) (node (lf 15100813469) (lf 106115691421873) (lf 140203907735783) (lf 12482838586)) (node (lf 96768164659336) (lf 647239) (lf 17114816731) (lf 96768164659336))) (node (node (lf 5436088337) (lf 12282405043) (lf 140202699612375) (lf 3277119)) (node (lf 981886983952621714) (lf 103915996946589) (lf 1941613) (lf 125354795368476)) (node (lf 11476983971) (lf 1630403) (lf 62129655382064) (lf 126456722931776)) (node (lf 1417261) (lf 14698602707) (lf 1153060609606779068) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 7449468971) (lf 712777) (lf 141304358904033)) (node (lf 1220629) (lf 34088551858214) (lf 6778806307) (lf 3211631)) (node (lf 4228128799) (lf 96114251522628260181950494) (lf 130307900350637) (lf 12080144436)) (node (lf 15369347237) (lf 876635) (lf 2023635) (lf 15033172040))) (node (node (lf 581639) (lf 62126769446959) (lf 68725718605853) (lf 3252619)) (node (lf 47832446984211) (lf 549473243359494170) (lf 8707908163813707907236) (lf 12483354682)) (node (lf 35736342732817) (lf 140200551833759) (lf 9298226494919463764140) (lf 12214460470)) (node (lf 15503515811) (lf 7315497029) (lf 8523849851) (lf 15435874388))) (node (node (lf 385041) (lf 12953460881) (lf 1135030266232520860) (lf 3277089)) (node (lf 87970997764232) (lf 103916399665325) (lf 15638257893) (lf 94568469331996)) (node (lf 12953329809) (lf 141300197630113) (lf 140203773485231) (lf 117660227125306)) (node (lf 127555161342088) (lf 1695943) (lf 2072701) (lf 127555161342088))) (node (node (lf 11879587985) (lf 12550856883) (lf 1843297) (lf 3211591)) (node (lf 51129505521685) (lf 7084401006900703232156) (lf 68726792478821) (lf 100067101294636)) (node (lf 29140078338083) (lf 55530505183301) (lf 141303419363561) (lf 1597512)) (node (lf 97318390292645) (lf 51132995624981) (lf 69827243663455) (lf 97318390292645))))) (node (node (node (node (lf 1106053) (lf 130303739076749) (lf 1761367) (lf 141304358985967)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 141302345474257) (lf 3293515)) (node (lf 121508719730837) (lf 35738356244527) (lf 68727060930637) (lf 11543314476)) (node (lf 55528357404677) (lf 97926090784102505085681668) (lf 8892402629997261095088) (lf 15301640259))) (node (node (lf 11074084997) (lf 11879702695) (lf 6241869907) (lf 141304224555201)) (node (lf 46732801122309) (lf 105015642841239) (lf 15772475619) (lf 3187075)) (node (lf 10805829787) (lf 106115691372719) (lf 139104396091597) (lf 117659824472116)) (node (lf 125906229502117) (lf 1925325) (lf 1859795) (lf 17046683720))) (node (node (lf 9731907717) (lf 11879702701) (lf 68725718491165) (lf 3162383)) (node (lf 12282224791) (lf 102816351084699) (lf 60480052543558) (lf 1695879)) (node (lf 106113677910173) (lf 1581121) (lf 62129856897071) (lf 125356540198966)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 8523833435) (lf 126458199326806))) (node (node (lf 1302663) (lf 3691421747) (lf 69825364418591) (lf 3227943)) (node (lf 1269787) (lf 139100906021021) (lf 7449960547) (lf 10469531676)) (node (lf 2617548835) (lf 1153027620231053472) (lf 1974385) (lf 139650460008506)) (node (lf 102815948431523) (lf 101553310987325458780586000) (lf 141304224768237) (lf 102815948431523)))) (node (node (node (lf 1204359) (lf 8707709976289488486540) (lf 999917328870719638) (lf 9445881521099733975230)) (node (lf 1812127763) (lf 29140413874196) (lf 1013431976714698912) (lf 3244381)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 59930162339885) (lf 125355869110316)) (node (lf 12148056227) (lf 56630687899719) (lf 1007715) (lf 16107724912))) (node (node (lf 13221601413) (lf 12819226795) (lf 14832853147) (lf 1157564759124213952)) (node (lf 99516339626131) (lf 1107989974220161190) (lf 59380406698052) (lf 11543085063)) (node (lf 12819095707) (lf 140200686117023) (lf 139104127590573) (lf 138550545711156)) (node (lf 1368103) (lf 1925315) (lf 17114783975) (lf 15302516836))) (node (node (lf 95118293082253) (lf 16174686383) (lf 123709890977949) (lf 3293455)) (node (lf 118209782210711) (lf 9224227824150619963546) (lf 9076870068535266394310) (lf 14362402902)) (node (lf 123708011454623) (lf 35738289045536) (lf 132507192090855) (lf 105565599039546)) (node (lf 11879620745) (lf 14832738445) (lf 16980599003) (lf 138553766936676))) (node (node (lf 927837191354318982) (lf 3959873587) (lf 140202833862871) (lf 3309867)) (node (lf 102815008776339) (lf 106115557073053) (lf 16846282987) (lf 13892812828)) (node (lf 11208532131) (lf 680003) (lf 62129789829168) (lf 12885590080)) (node (lf 1053937981860438178) (lf 1080978823360118928) (lf 139104127525053) (lf 1053937981860438178)))) (node (node (node (lf 1597603) (lf 3288719403) (lf 5839167561) (lf 141304359002353)) (node (lf 12013756563) (lf 99517749035156) (lf 1153045214430625952) (lf 3318163)) (node (lf 1302559) (lf 69823216705591) (lf 139104396091627) (lf 100067638165556)) (node (lf 125906229436579) (lf 1035941177349128326) (lf 67076786634802) (lf 1695816))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 1810525) (lf 3195139)) (node (lf 99516339626117) (lf 1531963) (lf 130307766132901) (lf 12214255623)) (node (lf 1318945) (lf 140200551866543) (lf 9298240007368016167084) (lf 12214362166)) (node (lf 10847144907794593103878) (lf 6241787981) (lf 16577781943) (lf 14362001492))) (node (node (lf 112711552966797) (lf 16174686381) (lf 139103322218653) (lf 3277079)) (node (lf 10805764233) (lf 106115557187757) (lf 9076870068535266164902) (lf 16107233392)) (node (lf 106113677893777) (lf 106115691421857) (lf 132507192058031) (lf 12482895930)) (node (lf 127555161342116) (lf 778319) (lf 17114816699) (lf 127555161342116))) (node (node (lf 10805715085) (lf 12550840499) (lf 140202699579551) (lf 3350935)) (node (lf 1286173) (lf 139100905971885) (lf 62129722712165) (lf 126454307012636)) (node (lf 15235113123) (lf 1728707) (lf 132507192107241) (lf 131954281152576)) (node (lf 26941055131685) (lf 14430134419) (lf 1139548160517701820) (lf 26941055131685)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 794709) (lf 141304358904001)) (node (lf 29139004465171) (lf 34088551858198) (lf 6913024035) (lf 3285391)) (node (lf 6375612447) (lf 106115691405495) (lf 139104127639725) (lf 13087703092)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 2023603) (lf 15301640264))) (node (node (lf 1122439) (lf 35737416605713) (lf 68725987057749) (lf 3285391)) (node (lf 47832447049751) (lf 549471593488007194) (lf 1044961022799544484) (lf 12886007872)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 9298240007367613317292) (lf 13893025846)) (node (lf 12282355879) (lf 7315628109) (lf 8389615723) (lf 16107044948))) (node (node (lf 385055) (lf 16174817457) (lf 1135028616763637916) (lf 3326241)) (node (lf 10738647188) (lf 103916399665309) (lf 16175145191) (lf 98966515908636)) (node (lf 15100813457) (lf 869299194305052832) (lf 140203773452463) (lf 125356808634426)) (node (lf 127555161325704) (lf 1827023) (lf 68727664902236) (lf 127555161325704))) (node (node (lf 14027071633) (lf 12282388643) (lf 53332555735073) (lf 3342663)) (node (lf 121506840682651) (lf 9298023808194401632412) (lf 68726792478765) (lf 102266124582956)) (node (lf 55528357404707) (lf 55531042054213) (lf 141303419347177) (lf 688195)) (node (lf 97318390292621) (lf 6241820693) (lf 69827176546398) (lf 97318390292621))))) (node (node (node (node (lf 1204357) (lf 6936768500368374268044) (lf 52232641372183) (lf 140203773386943)) (node (lf 1812111379) (lf 1482805) (lf 123709890896033) (lf 3342667)) (node (lf 121508719730829) (lf 35738356244511) (lf 68727060930605) (lf 13892943916)) (node (lf 55528894275589) (lf 125907840311429) (lf 9445818464107209818288) (lf 15302418532))) (node (node (lf 13221568645) (lf 12819243183) (lf 6241869851) (lf 141303419248833)) (node (lf 10182981046450943836164) (lf 100617327796375) (lf 15504007331) (lf 3219847)) (node (lf 10805829783) (lf 106115691372703) (lf 139104396091565) (lf 125356405981236)) (node (lf 125905692565637) (lf 1794255) (lf 1859763) (lf 688207))) (node (node (lf 1122437) (lf 106114751783085) (lf 105180088500219139439820828) (lf 3211535)) (node (lf 14429708439) (lf 7010609527555859234970) (lf 60480052543526) (lf 688135)) (node (lf 123705863954589) (lf 35738356162593) (lf 69826572574767) (lf 126456051843126)) (node (lf 11208532105) (lf 15906480325) (lf 8523833403) (lf 138552827412566))) (node (node (lf 1433735) (lf 3959857203) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 102815008792731) (lf 106115557138605) (lf 7449960491) (lf 13087506460)) (node (lf 2885984291) (lf 1153027620096835744) (lf 62129856946225) (lf 13087801408)) (node (lf 129205167038635) (lf 132506252353741) (lf 141304224768189) (lf 129205167038635)))) (node (node (node (lf 1335431) (lf 8707709974640019669132) (lf 1108007568553951382) (lf 9445881521099197104318)) (node (lf 10134659219) (lf 3557064724) (lf 1153045214564941984) (lf 3277149)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 68726792233005) (lf 126455380754476)) (node (lf 15369281699) (lf 98530627489893313900199942) (lf 1007667) (lf 16912449603))) (node (node (lf 11074183301) (lf 16040452267) (lf 14967070875) (lf 1157564758318907584)) (node (lf 10537312389) (lf 1107989974220161174) (lf 59380406698020) (lf 11543830572)) (node (lf 14966579355) (lf 105015911309487) (lf 130307497500845) (lf 139650057355316)) (node (lf 56628540137507) (lf 1925339) (lf 17114783959) (lf 16107823216))) (node (node (lf 112711552868493) (lf 132504104607919) (lf 139103053766813) (lf 3326223)) (node (lf 7896026205551422750854) (lf 9224218816401005428890) (lf 9076870068535266394278) (lf 15301927012)) (node (lf 10805813393) (lf 35738289045536) (lf 140203907735787) (lf 12482797626)) (node (lf 15637717129) (lf 15906480269) (lf 16980598971) (lf 139653278580836))) (node (node (lf 1187857) (lf 3691405347) (lf 123710025162911) (lf 3178801)) (node (lf 120409073868947) (lf 139101174472877) (lf 16040943787) (lf 10469670940)) (node (lf 11476967587) (lf 811075) (lf 508967238280806448) (lf 117660629778496)) (node (lf 1053944579064430763) (lf 1728595) (lf 1153060609606910172) (lf 1053944579064430763)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 712789) (lf 141304359002337)) (node (lf 14161240211) (lf 103366241058964) (lf 6913040483) (lf 3342687)) (node (lf 2214846491) (lf 69823216705583) (lf 132507057873069) (lf 102266661453876)) (node (lf 12148121765) (lf 44535120453701) (lf 2056439) (lf 688200))) (node (node (lf 188423) (lf 1450033) (lf 68725987057755) (lf 3219847)) (node (lf 810733704834072708) (lf 279255615845777434) (lf 1062977070778040516) (lf 12214919222)) (node (lf 35736342749213) (lf 140200551866527) (lf 8855504637150434525356) (lf 13087719478)) (node (lf 11745419427) (lf 7315529805) (lf 16577650871) (lf 15033172052))) (node (node (lf 918820095555379332) (lf 106114751766673) (lf 139103053652125) (lf 3178785)) (node (lf 10805747849) (lf 106115557187741) (lf 9076870067985174806694) (lf 16912449543)) (node (lf 123705863938193) (lf 141300197744801) (lf 140203907735727) (lf 13893058618)) (node (lf 1044931881714614408) (lf 909391) (lf 16846250171) (lf 1044931881714614408))) (node (node (lf 10805715081) (lf 12148170915) (lf 8265145767599913156766) (lf 3178821)) (node (lf 18143888236565) (lf 139100905971869) (lf 68727060930667) (lf 138548935098396)) (node (lf 8338730055520019054755) (lf 1859779) (lf 132507192107217) (lf 138551351017536)) (node (lf 59926672416811) (lf 14698569875) (lf 1153060608667254972) (lf 59926672416811)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 696393) (lf 141304358772929)) (node (lf 46732801122323) (lf 30239925518358) (lf 15504023779) (lf 3309935)) (node (lf 6375596059) (lf 106115691405487) (lf 139104396091621) (lf 12080185396)) (node (lf 15369412773) (lf 1695949) (lf 2056419) (lf 15435874376))) (node (node (lf 1237127) (lf 62126769446957) (lf 68725987057741) (lf 3293443)) (node (lf 10256777031044682629126) (lf 105016045559979) (lf 1062975421309026468) (lf 1597575)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 1957999) (lf 12214501430)) (node (lf 15503581351) (lf 14027432133) (lf 8389615707) (lf 16912449620))) (node (node (lf 9961593105864873607174) (lf 16174686353) (lf 1135030266232406172) (lf 3178789)) (node (lf 10067542152) (lf 139100906021045) (lf 16175145189) (lf 100066027552796)) (node (lf 15101075617) (lf 1153027620231151792) (lf 8855513644349823500462) (lf 126456320278586)) (node (lf 1400875) (lf 1958095) (lf 8389607532) (lf 1400875))) (node (node (lf 14027202705) (lf 12282388627) (lf 123710025212113) (lf 3195211)) (node (lf 121506572230797) (lf 9298010295745849426076) (lf 68727060930661) (lf 105564659515436)) (node (lf 55528894275619) (lf 55530236715013) (lf 141303419347153) (lf 1597524)) (node (lf 130303739125901) (lf 5704818709) (lf 69827176546366) (lf 130303739125901))))))
set_option maxRecDepth 524288 in
private def p2482507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a06340839c915f125c25648ad81921042095c093025522ae0a881129153032415748a78b921a3e20f87a481ab03540e9468383720ab231ec68f073a18f434148a580aa0842451c22b02e607c2095c12b01e51fc62cf84a10fe217ba450c1a103b212e425e83c7004e0e2244fc0c9056203740708023071d227606482b09137141c3f24899806e00e414f48618b6a16dc3dd84170f89217e257858d0bbd201642f85f1078a2182339c15b04b60d92328c2d310090c6e02f831b0c961a7433940a78006029c31986a50ca1064e0d38193002d225e23483f308152256062806c9127093403648918b3e182a41dc5c91075223e130824f00d9223620f86e8911701ec114806c9113099c1444887892e12ba442c5bb0bbd217e2fb85f30a2a149442f44e589c6139425648838b8e0ae2440c58f0c0121fe3de86210f6d21a6128886890fb0c5414e480d8c42203243dc58f0bc121e6436806d10ef039c19882ca90db078c43648758462076a439c67f073921c61368303057521be16d82ca90db0cbc164486b866a0cdc036438f84fa0e3a434c18b03a5209e0f282ce8d0f054c06d46438c861a1a18fc31f104d1eae20e87aa90a3049416582cf02522142433c24500d9219617285f290c70ccc15740ad815a0a4a430c5cb10bf17341d8485d86560cb4036485b83b605b40ee4859837a01b242bc1e50411215612a819b03b9214e1418281002d2146116806c909f127c25b484d8a5a12e2425c191107d212628f84b8908f065c12a81dc908b16c419d82ae90870f1c1e285ee908307040ec483f85ea0a4241ec5c90bdd20ee2a9860a907317541684837882e1c9241ac5bb0a16177a419c5c10bc120c62cc84b8905f0abc2cb82ca905b0b9c148482b837209f4158428d84ca0a32414c4970961209e190806c903b06f440e8325104b16741594823802e06e413e82aa9043089c40fc12900d9207619282aa9037092c0de81da9033092c0364817883a1c8a40ac18d0521204e19182ca902309dc148480f883a1ee2406c5270be1202e13c880981560a4a403c52d0be1201613a82908eff1dfc00b47518ea21aec00b4803833e0a5a400c25d0b0519ee33d879c8fd704bc07847e9862a18023f0c05f073a191c353867e8f870c3c1a4467b89be1e82327c0c1055d15d624f84db099d0e3e13f80168553114c22683b0835f105c3cc41158d861dec05980ab002e128c25e8115097105f622185e0822b0f1c1c440f987de165205dc1150aea1e8c3f580f90e721fa42a986c30f2a155c18080bb0ed20cb4191806d0ea60984136829b035a01243cf81d3032e0aa438240bb8aae154c3cf8301017606bc14d81ad0aca1e4c360834902fa08dc0ea82a982f2067c3ce84970f8506c621a85e2835f1b0c3ca81ae817714fc2a9879f0aae1594361879509be1e7424b84c5098e06c405d81af8b1e09b43a9833700da1784154879681770c043c987790d820a740d780bb06960d241c7811900e219f431bc05f0c86193a0d7c3010f261b040bec29d069604643f041158aea1e8c3f585530f3e03e42ab853f0e3e05f43f4873904ca0a24180873904ca1b0c3ca81150ea60cdc036806f051600740d7411586021ce413285650d861e5408a828b065a0074036806f035f1e4c3bc86c1053a0a6c04281b1035e000c31a84df0c6e1e74323867b092e017c26280bd071d1fa63f4860c8fff06b40e943fb83060a220bec71f01f21ce43f5855702fa1d4c3ff83fb0c191ffe13286c30f2a0c0419b806d05360a240d6825f02f201240eb43fb81f215d43d187eb0aa60fec3cf47f782e607121fdc7390e3e099414481790b3214fc1fd858d098e06b40ea81790b3209542bc870509721fda1fdc7390e3e0994145828902f2177c2f084f309721e7424b859507f61e5a0bec7e902f91fe612e81d482fb15d43d180f90fd6154c3cf85570aca183408a87950d8605f208ac3010b820ad439c82650f261b043b4833d022a1f8415c85df03ee0d220bec32d04ba01b4024817c8fbb148c0d284b881f315d43d187eb0aa61b0c3ca877b072a155c2d880f90c191f0e28584ae887b099c145416f842208340b781f0855310d43618795087a110c3cd86e90fba1f0a07cc3290ed20ccc3a985c10f2a1b0c19d806d060216c4154871f04ce0aec15c82890bbe17841a5834901f2077c0fa81790ff11f6e0cf82948f870fa424842a98d861dec12f80490fb60aa4070841302ba1f0a3edc27305621f6c0e947f989e608dc38286e9009a082a2bac7eb0aa61e7c2a7853f0ff213cc28f879d0af215d43ff47f98f2a1dec3fc85ee8fff125c26384af035a05e40ea47db81821f6a3fec0c90f311fee001805f0c6a1a9c323463b84ce09943a983330e7118e6001863b0c711fe63f887f30f351fde0c1879c8feb099414547f3883a1e5a3f8c44b08a20ec23f7c06100c60cf23f6c003073a18e435186808fd718243f4c5af0f321f9e20b87968c830bac2f8417d83b607740b681c48177142c24b84af095a177c2f1818502fa163c2de85bf07720a741ce80bb0d0e000c32186408fcb17042ef47e384aa160a3f0c29b06920d2c0d880710cdf017c12186450d4a19ba3efc2e1058208323eec157028e01b23edc18d033a005a3ecc4dd0382076a3ebc3ad002d1f0e3ea87c308361e6a3eac41908421e623e9c23f0691) (ReplayFast.packedGroup 6 0x105c160844310661d5c3ad889104c6099439885b701920abc070804911e50b06370883307fa10f20b7c0ff02de23bc16a83ad11de107c39c82d504ca0d74180831f05360a7402481ad0172074c16080d88803192c02f43ed8b62175430943ad863a0d721d1c6350005083602281d28327026c08640f381fe03cc0b7c3dd07b212343d540f391de0bb407f85db041a0d9c1ae831d064a0c9c479804d11aa043c05480af01e60e8c1d783ab02de005c1d686270a66064c1038173009221a21d6c8ef041a0bb41ae88f3009a0c9418e80ff021e0c9c46a80a901e60ebc0b7832906ce176c314857f0c21083647782ed041a0d72160c09b02f20a32109c53f098d083647780ff075a2174160830105da0d9c3cd86270426083404d810d01ca04b41a1822d041205e40cd86330eca1d843ae84ff121a1004259420d85da0b041d6885d06ce1e6c31382130bb6083402a83ed045a08240bc843d051a1cc2109c5db041a015418084f30426026c08680e5095e18ce13385c1057512be44287648427084c1f6c06d02660fb424642138602084c21e87310eca1d3c35c87550ec20994146829b0b7617fc48681650a82150c21c8441036a0e743218668841b043c089820d025a02441a180f3045a0e8c1d783ab040e064c299420d821e0834096822d06850eb616082ed00c6018402688d50686043c05480f307460ebc0b7861106ce15fc30f83ea85830bb42ed831f009a2354160810f015202bc3ef861111b6066c1b3857f0786005c1d6853280f701ec410448984a6219a242c4a302ed116e2c884ae8827000c0c486330d4a197a1cfc1e505910e3e2eb82c886b70e742a5867f0d4e1a6a160c2e1021e0b0410341078ce21a7432d40ff8bb6041c07f839f0dfe1c0c357870706b6104c47d825b0496116c036838f018a120602380e088b71bfc38386af04b6120442c44138e0e1abc12d88f286b70d6c2ed845b0e0e1abc1438413090a122424083cd11e621641ae827b05fd12062db8906879b012430880e3079a00a402c441386b6176c14388fb06ca23f41b3435b8d76227c1ad843508261c1c357870304b6092c240806d015202bc0628822913f10d420985db11f60d7408280dd0192241a35dc4350826176c47d836506c2041438186af0e0e176c47d848184b6092c03680c501b2011c0e5838f0555104e18e88330df90e7e07f86bb11de09441cf43a9913e18340de85a305590e7e2ed839f08b623ec48c836509020a1c01e841f082e1dec3cc85b7075203241ca841292330a1c2ed88fb007a0e7c47985db11f6012420f84170ffb1ff407049178aae161a35dc0ff0f3623bc12886ba920703241d346bb85da05641ae82ed02b210d41b3848510660c743ab86bb120623ca48ac2e11221244e13d89118bae079c164490f8a9e182a486c5bb0bb903fe08380ff083e1c12232c04901b10aa626f858a848f107c3a940ff81fe07f620f873881ff23bc3cd8435083e03fc419875281ff107c13285db11f603fc44886e881ff0b5420f877b0d861e5407f824704ae0c7c0fe40ff883e1e543bd82a90bae1b0c0f380ff121a081c279851b02f21e7414683ff0965118e23284630fc1243615481e70bae083407fc2e101fd19761ce86430cb9242e30e85530b05195e02f86450d4a195a467c52303361302463c5590c152246051828a881b14fc2b843a7881a166c209403d801a00fc002803d016e036a1cfc39f074e11720fec06d01ce0b1c0f281fd118e0422325c69d0c950b362a98891119d0b1e16685a3058d24260268108920f105c385485381ea117207fc05101fe214c16749058186103a481c04d0c2112ee0cd849f0975041e083868f120310d447fc5bb0bc1216615782ad018a216247ec31d05fd23ee0a8815f08b523e620f87a091ef141c2f143a98b660ea247ac53f0bfd23ce193832500d923c616b86de9033096c40c489f8b62183c30683df0b4613b415681c10abd0ce619c833b00d9121e06480e08753070444f41078f36041c30f88ee820f041c3cd83a9083e07cc2ed82870ed2121c476825b009219cc1b380e30646041417f48ed878223a61ec83ec820f1e6c0f988ef02be041c12d824b082e124c1ee846d08e21b3403641078bb60a1c0af836506ce0c8c17f81070c2223b41ee849287531e6c0f985db050e186c477825d11e2057c1b2836706460bfc22981070c2223b41ef83a90b0e23a429d461180920202307c6110b2e183a478c25d0c36176c14383d907d2121c476c36506ce0c8c195832d05fe01b408288ec91df107c3b4479b883a1e6a474c61d04ba0d9c08288e911db00fc01e80d891d3187412e84df11d20d94196832b00da23ae02480e291d30f7c1ec858891cf009c0e948e587c615ca22fc1bf0aba133a22dc45f0746116a3cdc41f0f35238e24f88ce91c309741b248df89de07b246ec1a10971236e0c581e5040d23660f2817691af16ec30048d5809a053c08948d38d4a18cc00146798d4619e2468c2170535233e2d685530999233627985f49197099414f481f85620abc118881e91930aac0e38294918f02bc0548016918b099414448af86fa22ba461c4ff0bbd191e323805e91830efc2c548bf871a22f624b84c49177026c14548a78b92229c3e048b9825e03ca45bc22303dd22d60cf829091670f2425f48b189b212e2065c0cb0561)) (q (ReplayFast.packedGroup 6 0xa14433497b8b7a13ec2ef449b8932126a4abc543098d0ace12d824b11e601b406282b2887710ec4ab494b851e0a2404e80a10b1e09a443d86390bbe10ec222894a91a7060c28582890b1e177a44ac5b5112919de4698677070925e61808977882e1d6c4bac5b7115125ce06280e092e307040ed80e301be049c449496f8432085c263496d8eb6105c3ac4399838216d415643918732106c1c8483b8c2a16b441d496b8ea6107c3ac496982fe061c35b83a312cf0274145496585121644258496382fe18e24b0c4d9109d257e22b85250be907c610882070a2e07c24aec155028a01b2471c4d911c525464a885de92b7154c2d686090266182a27ec5bd09fa177a4acc4ff11091b9e12085050dcd10de21b89578b7e17824aac5050bc5254e2f085df077a10dc34049518b1a12b24a7c45b05112536256858d0bb9252e27d86809293026c071494589ee25124a3c23b0dce1f844a2c5bd0bbd250e011802f03b12506013803303b124fe0cf84b8917b150c45e48bf8a8622fa49ec4a3097a12e4295838892771e1c2c684c490131bf40cb83eb05ea202414b827901661d4249cc197107d24b649684b6901320fc0d183eb05ea20243a849358b8624d249bc31104760d3a49ac5c50fc124ce05882929263162c2c08229072924be25c8843125b00cc1c4492b82aa24a612d8366924f060c147492585d622d2491c7570a3214ac39b4921893e134a48fc0b908c21afa424c4df109108ae39885c10e9505ce1158172873f0a041cf491d850603a4165417382e607b2449c25f1125246e132830f053924660cb827505b60a42488c58f0bfd225647982ad055e070c44a490784e60ac2137c26f04e20e8a47ec2e90dc123ee2ad860a84b3096417383668fbb128c3ee48df84e60a52450c3f704f216aa08bc3070696045c15d489f84320d6a416c54f0ba2182224dc681093618e234cc051022518f60d2882c8a230c542ff439d8a220e7434c44478c7a111a448c4410a0a1772445c2790d1521f644c86b490f30fcc2d5481386ce204c1b045018a0219123d9c7b3002a002c00986948d3b1ea434e47af8a3e17ba3c1c7ad0f05005e2938531002d1eb628f852b002f1ebc00a800b0026005a3c1c7cb0f5a149400a800b0f0521ce09e834a90db09cc149486987a20f5c2b8486786ea0ddc2d548558a5a17d2428c69108cd20162e381231009212e08d811d0c0120e61eb83d50bf90db61b6836f0b2920be2e383170a8e17fa411c53f099d20860d182968f570c243d54813864e223a2a0c5430bf913d62a084f50ad9201618c86008fef039423084328fe3172c28c85f48d3b002c34e477b8ada0c0429f860a8ed71dac3bd471d80161c723bfc311062618d2390c7210efd1f7e274848c8e7b1cf400a800b00261a2a3d5c5c70f0d1e4613982908f1b1334269823308f11e2e18483488f0f150c2ff4761892e132239bc00b0e6d1c4629385f68e0f1c1c388852500161d823c1c0130cc91dfe00a8013001619fa3bdc0150026002c342419381ca064a3b3c27703220a42056c27901591d9605c854a8cdb11841c583a68007000c33681e08ec3004c00a84ae8e6f005400987508e3b005400986688d3b005434e4703897a12e41e383888dff16b42ac84cc8dcf08ec27b87e08dab16ec46b834b0692178408e842308ce01c431b86968d9f09ec0f2818b037205dc2cc82b1055a0314197806d0092094c0e946cd84a20d721c7c1e5071e0052364c2831222004a362c5d908651afe1d3840f0b660b0235ec27b066620e235dc28305020eaa35bc26904d618e2357c5d510251aae2f185df087611142de86808d4f0a0416746a584ca0a7226ac26505351346268859909a91a8e07783aa8d3b004c33a4057805a015a34dc8d30c72197c3408509031118a6170862880d7019403540178daa005a34ac6d90d351a2e35b86948d0b1af4345467f8d661a1233ac6c90efd19c6366867e8cd71b4c33a46698d5619c2332c6cf0cd512be357866887b71b0c33243b18d8a0ec21b9c04306e50f4e02084ae87270f6c1c942c187b60b021c8c3d306d60e421d8c6bf0761005600a83b08017002c1d8401380260ec200bc78d002d1a6e3c880168d2b1cdc00b468b8ece005a342c71d002d19fe3c180168ceb1e2c00b46718dce005a335c787002d19a638180168ccb1dec00b43ab8756005a1b9c373002d0dd61ba801687430e8400b437186e2005a1bbc377002d198633a8668873b1a541ce405f8d2a017a001c6950005194e34e868a8c9b1a8c332464b8d461982324c6a30ca51916353887287471a9c1d1463f8d4a18fa321c6a50cd50e76342839c80bf193402f463f8c8a017a31ac64900bd000e31f80028c67002c450462984f621e21adc3d706b515fe1b8880480d701ac428456386ee1fc22b0c27b105d117e2d6845e8977136c25d455f84f621b22a5c26d10f914ce26f8854836700e40d941b5807206d2259c3d70a95119e1ea8466870b0da41c2439180760e421f2c3d107c902fe01b80be87db0ccc1f643df87be222a1f5c27710950e261b8838887b30f641f540cf807e033a257c22b0fed12361ef855e838b01040e243f986ea0fe223cc3df0ac10f761ee847888ef0f7423b439386e60e4a1cac3df0ac50b061b9839482df08bc46f40f391de03cc0b782c0875b0ca430e83648583) (ReplayFast.packedGroup 6 0x16d413d89990c5201b416181c3055928c605480af0ce128be05480af0ce928b61c380349307070413984a7031a260a515c41f0e7d28a620f87b4944f1074506c4210f2d280e2d381c1141a280a09cc0870271289638982ed0ded288e01884bc9243115c00540db829e036a03dc1c100f624844bf82b0908b03144224a2183820aca505c5d31415287e23a860c918f17444634a1d808e038a50dc5d308e6184a50cc5d51239285e0e082aa942b056c0a4806c8fc713743f1484d83362132063c0dd01c6031c024806c94271b043bc87930f3a258c31a4a11861608ec1a44a0f829e01b24a1c2e30be116062ae8a0880ff160403f85828cbb19740a0413f93320ce442c4139827204fa03dc04703820aac15884d3128601ec06c4a0d89b618ca44fc0470902037c03d802f03a5138e271889e941711cc3064a098726135a336c0b90cd9281e28c84be89a7169c0e084d3132e25fa502c6150be5280e0e0897f124128060de806c93ff0b94165497f84fe25fa4fec00b00260054338486384f6218a4fcc5d513f127ee00a83da93f309ec2d549f785f221524fac3390c1a182c23a855700d927ce01f8041055527c63db84550ddd27be2f9851d089e1a72219c27f0ce9025604a843293db154c26745d98f7e1c2437785c905f2201a244c5d909110e3e2ec838e840b176410248198bb22062130c5d904c10b062ec82c08567176415942858bb20a1249ec5d9127922562ec88949127176444948138bb2204a005c5d90015004e2ec80128d931764364453d8bb214f200ac5d9002923ce2ec88f280f7176403d43398bb20ce2435c5d910d521762ec885c90b3176442c481f8bb2207a447c5d9111d15fe2ec857e8ac717642b146298bb218a218fc5d9063d01b62ec806c8fe314bc0d3838709811e3624f87f10f190d5e1ab82ae8d8b0fcc36249eb8e1221543dc49e986120d2a4f3c27b0561279611f88d893ab0bdc4ea48a98b6e09ec45443e387c615c24f1c19d13a1278612880f293bf0aec1a481170bc2109c4a349dd84ea1f6a4edc595093a06223fdc1650ff52766028811093af141422285e2904f209c14749d5816221b24e9c051015e044a4e8c0b3052d273e0cf8848939b030415849c988aa0b942fb49c1860621ca4d5c2df052525760cc89c09257065c14b48db847a1f8246cc30306911fe6132830f05351ea626f819f0ff11e5616f82908d4f0c041a445d98f52107c3ca44a984da2722244c2d712560c7c4ae438f934626ac0364205871e0b8400781e5040a12a446d807b0316122410780e711b112a617081e5040a12a4163438f85c2003c00485d903ca081400a84a90d4d0b06170820511b60b8400781e5040a0e3c140848901ce0b1c167807b058223661e5810e871f0b840f282050316083a102c00f001217641708055040a0e3a459c1bb11b112a60738489801e122446d420583ca003c00485d905c20a0402a804d002a0c7c43584a90d4e175c0968629068222cc11a820509e11ca639587870e51272e2f883cb0be5272618a829a938f21ec145482781421ada2ecc2e101d6176435d88268e8705443a148b18b4622c21e1c5890786160a3a1c9bb0c4e26f43a149c584ba0d8a4e1c5150bed27060288210911709dc44549bf8c0208842fe426186ce0d84130885c921f174448749bd88421ce24ddc25d06cd1a9e2eb86a69373144c25c49b783c6081a4dac5d901d60b2a482c3f512091f3e3e7830f0e8910fe284843f0bc5260e4d182ad02ee08b419f497d8a42144c3d946578cae050246cc281094e062c46c497185c20b2a4b0c5570b05208e0d688228d8b03ac36246cf8b4a12da29ec00f0d9d14d629a83a50a79251e1208946927b13744b8437b86d20dea231c3d508c519de1b48676904b002449e438f85020e3a40fc999103d15e626d8824859b16b4166420d84a6083229cc5790a7122c630e8982915b16dc4564707893e22c200bc0170e0d01ae030806a819716dc06547ad8a3e258200bc51d002d1d5e28c87ac8dff129437f47378eae1cda265c04109950b062eb897c80af0f2402b404380860b024d9c5970b3208b411a84f0844b077411281c4936302cc0ce82948963079c16740cf80c2012406780e086ff0dfc0c384b08adf01cc038856e935f07042da8920841b0664106492189b624824d6c2d906c10e4e0218392935709ec0de832f055926a617884570bed269e2d4840a934b140c443404584b601140ee495d86be0d84125895c8a73080427485388047002401189430062077425e8225093e07124a9c97b12a50dee1bd837f0fd9268e1588131055926860188388933f1754199860a933b140c4cdc183110d266601f80410561265e0ea802503b526561298045132706640ee468384fa1a0a4c8c5071109152618885490bfd263e0d081dc931719c440ac277102902d605a898a931b173c13a82df0595262e0ce82968edf1dbc11f870a93131db411f87088ee71dcc11f870e930f1dc411f870c930b0c741af4983865626062ab860a868f0bcc14b413f827e0d1c15c8167042a1fea265c4cb058125fe13e837290df075403c81d8819709fc0654825893e06840c7837309a51c7613a886e8ddb1bb438e42ab904a0aaa4bec5cf0bb21eca459c22d046205da43cc5d30b5e21e21e7c3cf116506560ca8810850b0054009800b0762))) (q (q (ReplayFast.packedGroup 6 0x1a6437d46f1923a0e7c345c9d30d151a6611f8351128623342b9453d819a150429e83090dc2275438b8a6d02a61154189831108f61bc437e82f90ebe098c13e827f05161d4404d86988ebf0c244bc46f18d721d5411f8351128615c42b9853f0a86140c3af87fb0eb914f60668541060219ac29e46cb84f60e6445487c50b9e1bd43788789147222f2335c8a90d9514f6180827b0b9e0c4c1888a6d115227cc1cc891310d208fc3e287cf123a255c2e7853d10aa18a446a80af146219ac33288bf07b5255e1a2876f882e1dba434c27b08f60e642e7886906a2250c2b885730a8613cc37a84550be9244e17287cf882e1bc23e2c45508a2112c36d89130dd91e2637988550db5027e04f877f84d60a2a066c30f06121504066873113561c5454c80a30516164c18783090e62173c35a87350e760c4c18885f90efe25a453488270f9e1adc2018181086a26fc37d40cd86120c0406680a30f120a2c13189768f130334180827b11521b2c54c87888d97105c365478986020e64051828b0b1e20e41348311061e1dfc32681b301460a2c2c8841712ae1f12066c3090a8217e41a280cd0e2e22b420b875a819b0c04454883704f60e642ed82df151e1e544d888150f12202c3328179134a19aa01fc03f019a01b254cc241152f04ec1a84a8181820382534c82715320a2a48dc91b06961fd454b88c494a729b423d85430bfe180c1a4834b0b1e0474120823b14d20a2a2a0c54111f3107c3d144078c0624ec2c785c5053a101c233478994a62a0236ac5bb0bfe29b423d84170692086436a454191f22a74189830f0bf21e2444289910a8213cc27f86fb0e8e1f3c0cd889189b6127c25c478986260c24180888509fe15043c4875f0eba16d450183988f130c4c180854115551a461cc87888a8323fc21c89450b762244536847b0a860dac41c85410c8a1a4420b8466953b16ec2ff8a9d0bbd2aae20b827b10c222a415681c10f8911761e0845c8bbb110428485dc913b16dc44e4aa98a5a158c4264aa7882a1c92552c52f0a361c82551c4b90e0614bc28d800a94df0d241a58241047629ba4fdc013001627ea550c45505f217da54fc11d0cad070e17081c2953b159c1a4416b857205ac0da436986d20dbc2564a9b840a044c086805101d219fa085c05102152a6601086b6952f04640424a87833e25063108a86844b08944a04a95883e1c7a497c5970b32188426f851f125e2a4e31084df0a3e158c25b4a91882a1f1a0e1c8d50386043251ac0a914692a3620f8a8c951f067c3ca4a8d8bf20d1445681ae95171d4c16f880b14ab20541ed48ad84e616dc0648077115a20ac52a434d82760d32456c2730b6e032403b88ad008220ac05980ab06e90d3611e834c9513010c4818798868f065c1a3436b86d60dbc2624a878a3e158c4244a8588721782541c8a9082e1f1a529c2df14a52a06139829114ff202c53ec197031a067425748238952208c2ff479584ea1e5253dc02d071129d6291858a88af115c53a4a79902a0a5c149819d032e09e4257493984e624e253bc22f07291b1622786c4843b08742634a758a5617d2432c5cf10c9236e27e88da94bb173c1728a5c841314740f382088a63115c29885f48ff716d40e08574868f02c41a34085803a1a9404287fa94e702cc0d482968ff70d241a584d500e2085c3fd4a71869601c410c884b0cad29be09b89689277150c49d4a6d944e0e32535c27901560a5246ec8dd0711281e2508a0694d3028c32b4a6789b612f24b4c6470c6a25a441349d981d6113c4ec49d1902a202c33a8a4313a10f5e40a880b13c61a12160c5db0582015433f43d587ae0f543014a638342298a532c047136207740e984cb134d222e38a8939032e0bd44e8888a936f09144db49ab85be09d440a89ab136202ac3454a63831e1a2a530c649017d247e48f860094bf1e3c2dd836c825b0b2409682ce8e230be4388412d825a03c2410c0b3104129762f989cb0be2113c1a0c5150d3901562e782e501520a0c074891d059e079c0f183410212043402a844f0025244610b821912220a6a42bc19110ad276605789d8934f16744d34a5b81461fd252cc03700720a820d1c1a30ce9279e13a89aa868304a41a0494380e6195a420c52d128520a6386837d0e091ede1be88288f3702ac06080de871b1e6c3db433f883a1db2033c1c10b6a136c2bc884080cb0e343cb4041807e0104032806713e6279c19f4a3d894a28f252bc2e30df1295605580b306e510c621883f8827310f409c888894a70b6c3894a3b81ce28ea03bc5b70192037c06e8077103d29461dd8676949f16a44bfc97f115929360b284c89497062c0e9824504a601b2524c4630a81291e0de81d2948b0d2c1a480710472195a521c18d033a19d2520c18d033a19c251fc0b3052927a602380af147d04e600e82670612171c15d89e902720d2206dc04901b528fe06c8a0f8286283a500c9f314020aaa2fdc58d0bf6131a4a1c5cf128528f60f384f09477050c0844921889e248251cc6f5071a1ba2484c00d01d2242403649078a4a1c82436c5b50382241c06080c904e6268c156899910da0a5416f818d033a0cfc1bb8235141128de05580b30d0928d6057867e946704dc09d8634937f0b8c42a4827904e0a223d6c0510ce90d6e3d6851f071200cc38342c3937e0d6c2fe41c381ce) (ReplayFast.packedGroup 6 0x10c43ad44af906a1efa218c27312e90dae454834f8f6a0b0620d8796816b21ec14e40ad816a02b440a867485271e5c00087a0836b146434e4193910a23fc1de842309c505ce0bf818703060a2c442897b087609ac34d416b8b8e247c2a54123894226e208ec5cf137d00ce0198370819b149c55040bd8b6a070449e8049071d025e05981a9052900ee01d80390991024613684a9110617fc10f84e702d612cc33086a080bb173c16f82750592263402e8291052620544f9802f01221f5a02ec93902e60aaa02dc09708610156005801510cd006e5118702800315942a080cd14da11ec1b58055023a1f4c09180bd003611541ea8193000206d442a82c100b6017411d882f126e151c0a0874f0eba17fc2b6865909ea1402160ca6d0aca033400d847b06d60f5452c8349069609042038656836b09941ea8a590b720db448d40018aca033402a854114da11ec1b5811d0fa6006c09180bd07aa296422a87170b8e12a42a5882f0c0217fc39481ad01722014230853f000209041a785c309e617d42cf85a10b2e103c504419387aa2964380891b0df102f649980b104f229f414b401b8aca0334536847b00360dac02a86b50e7602f4398412385f20d2411d855e823b1bac35486e1017b171c300882f12f101562b28541023a0b945368455095e17e4066801b06d6173c23d834514b20f540c9853d048208ec16086a50ff202e405e8055040a21540da86650002048c30086030b1a159c256837d07b502f60d686a50b8a048c05e86010c061c2c2c6853f0a86159c38785b30aea20a425689868b8b1a941ea8a5900010b061728153058209d4499453d8aca0334536847b06d612bc08e834f080e14f402d8547028215b42b8865b076e194c20f83e48a7b15940668a6d08f60dac2a084af14b20b9422a85cf119a170a0dac047015e1a1a0c9ca59047e0d3c46685c30a8e15b208ec4af14da15942a080cd06d61f4c378853d0dba1fe435286db0b9e11ec08e8237048208ec0c987890de61144225819b04121bb20c9c6a90dd6000409186010c0616342b384ad06fa1ba208ec4af14da15942a080cd06d61f4c37886db0dca1bac23d834f080e047437a80410de613d42e2847b023a1bd420386a90b9e170c1e884f30ae214fc2fa8451089628f4376400180be18dc20086670d2e19540c981b50002105c05f45c580b6151c0a085ff0ada1964280c5c50a01170e203856987a215ca257c5f914da15942a080cd00360dac1a286df02a6115417287d30df60154102868a85831b7437c8455058202bc4bb44078232212c2c7829c86d712bc1b58565019a15041a4834b142208fc2b487551012101c38b4569895e15940668a5907aa28cc32687ab02d709b42e3816b095112be00d8565019a150439d8349047e1bec203888a86d71594066836b0fa6159406683d5080f028c00d8565019a150443687f50df61cd435a874714de01043a2436b8aca03341a485650a8208fc3a841938a86101c3c3404189b615a200dc565019a29b423d801b008212bc1a4823b069604d43e985410abe0dac22a82f9048e171c133843d03260aea1b5c3d50d520dac370455f87aa1bf4356836a895f010400d8a6d08f615940668541069208fc11d83d5095e24e438b86b106d7171c4bc8600823b0f542a187870ae215b41b586030b8617141db8073023a1972020c5650a82006c06686b30fa61bc41438a6d0b9e09ec23d85f9068a0d241a5823b026a21b4334845510c61b2c102855f0da216d40e081c300820ac41c7820d015203241ed83ab07421f5c20a89fc8da30f5436886d312f201b444088bb11a91b2e1a483450e1e16d40e082b101921dba334c6f10b9e09ec36d86cb007a1bd4459855f066201b42da81c1041a0ac4060866890db159406683d50a861e1c5298603007217ea378c2e505c61b6a359ca6d0aca1504066801b0fa6173c48986f90de21b7435982050c5211543b988d48037159400d80cd069221b40518957887a25aa436c23f0aca15042578939152912be2fc83450dfa1be43d582730e1e26c44ab886d015612ba4bcc34b069201c454f48db8472236a03dc5b500f50e3e13d838e827f16c409f4943833a29921e8c3d1128525de1708a9a89370dbc24d490985c224224abc5b51305227e002889e925716c44fa407b89b601ea1c7c999071d008e0d0802292270b7c29e48c785c2276245fc00513d122f60078a4a90ef16d451044d38b3a134a130c61d04c114c617c853084130b8c1044869893e299a431c27b10ed215e16d8856909b172450247fb8b9e27fa3e7c59d14051e162d889f888cb056c2324773816228d23afc5af14351c362d888628d3316b4463467d85d62052335c2e71255198e28f897c8ad3127c426401b8a82033407a85cf068a0f541a4834b046e08fc120823b026a04dc3a88287014600f4147828b02f2163c3c385ff0a7e159c2b4870d05c6157c00d866b0da20cc40e0806d072301240e9401b81460a2c1348593051e0d2c09b83490476090411f805f0c6e28cc331867d0ebe062400d839100421a621c8c78514d20e443ce475f86d229ba386c6ad0e021dcc4b481c10b6a15d438647518de214f454a46f185be295a34cc855086a100a29eca7f0f2903362a08a6d08f60c04184830f06220c4c066853d0e621cec35a86df0b9e11540a982e50de2)) (q (ReplayFast.packedGroup 6 0x48405f40038436007444182bb0bfe139c0b380870005160650889d70afe0c3427a457f928a10ec4eb87e1128e2a5a2b1c3830511157e2e888fa8a8f05b4504416b862a05aa288c5c70a2114f616e86e28a1b19e434443198baa0b2417b860a832716ec46b85ff069222142b38192855b16c4156411f86320aec08f86008a0315b42b9854507a113d621d8349069604dc4a344ef84ce0fea275c13d06a10c5e13987da84370c5c15c821b0bfd13962d689ec89c7173c2f944b3837222f2258c4df14e908960138224895f142c42f4499837e1602233c5c113bd07de2e085df0572045c1a4821503ee19ba230c15d14d905d6008817503f20b42185c30b04720d22220c5210b1510e617c853113de17c2218c4ff0f71101e0cd8a068803059c31c43ff831e07521dac3b5088d0fc60c188c487ab059420943c9830e258a1d8c06d10d626021cdc5b100da0ce42ae860a87070994133873087031d5c3c185150f950dae094833c855b0ccc156434d908614ac42742fb86061d2a17bc4ef045e123202ac3b100a909be17a880680ab004c02a42478dee114c3e4424388e61b1202dc4ef09d61af402d8784843306443f64217833a237a0fcc42f0fd507d620b86708387110428785e2835f11044aa41918b7e2a120b9c1b702ed04ee2eb84b0820f0f2453d40f1925a12e202fc0f1020e03d402f801714da0d1409d86210a3e2a1c54984df15520bec2bf410780be005c5368417083e1e6414986e9150e250449781530e3e05e40838141918a1ce209dc6210a3e158c2e787af08a22a4c26f88dc80bf23e402f841f0d821e4c36a4107819220ac06e848101520f6a07dc417019b107c3cc405f861e0c241808417083e1d4c29e873880bb00f40528181051d00f631c86b702f60a2200bc05d007a1bbc536805f08aa11ec0668709002e1ef443f8710802f01740668709007a1bbc02f80bd0e4629b422a81530efa1b1c3d3801708f6246c39f8349047625e430088810c06171c14585430eb2026c0e187ba819b017401e86ef00be02f439187b90d8e1e9c00b8a6d08f6060c12340bd85ee274202fc05d0f7e16ec01e801714da11ec02f8a9d0281017e02e80cc807b017400b80fb0f721df436387a700be1c240488723007a246c39f403d8f4e1b1c3be872314de1ef407a8349069604d409d8137007a19bc10b82190bfe180c2c785c70bf60a2c4b587bb013602f2048c2f513a1017e3dc877d0d8e1e9c02f872303060d241a58827047228ca02fc7b901f6274416f875900be1cfc13685c70fa60244441834903ea07dc443405f8bf20d1402f40fb8f721df436387a70f7e033408387230696252c47f80fb02e5041e54e85f9068a064402f873e819b12bc3dc405f915a0d3a02ec05d00be033400b8a6d08f606bc0008a5907aa0d241a58071020e101c2c788d10cad06be02f80cd002e29b423d8a5907aa0d2c2038a4480bf033400b80010322017c0668017083e06bc12181f914b61c7a121c0010b8e02420fcca8b0ea602cc4f341af87fe0d241a5834d046e08e409b83d514b2130c38f8779008607e430081af08c2250c1d387651515017e066801714da017c23d824306961bdc36b878f0f62246c3968407148a0d1c389424388f6090a083c0710bfe212c10c8106848716ec52c83d511ae17fc1b5834880bf000402f819187aa29641a4834b027604dc488866e80bf10e43c783d514b200041a68349069608e409b840100be191c349869f03f206442ff41f98b1a24d41c0850d095906463c7847b0c020644259839b09321394233838307e209bc2ca419183f21e8a066c1fd00ba090c00b8a6d01e206441ff841f019a0d241ea847b030608e414488810d8225e21ffc0a3065e0a2c1a4834b013e107c0c3858f027604dc2ff82191425033631086e9019a1c12197c0a3051d084e1098582848f29141a582890b1e212a0fcc8af03f21eda121c05d048e005c536847b065e0f541a482430dae1d8c2e38a710bfd0dae10c8978865f091c00b8a6d08f6090c37b8349046e054c36c854115060cbc198806d07d2184402684e30e25090e00085bb106a05062ff834906960864038884b020f090c0838140848f107c21c87a283232a3454a4017802e0c04187873f06120daa00bc30f03fa0c24123801700bb107c3ce401786020c240c8805d04f600041808a6d086213d413d800114da03c431083ff03061bc43e2801687ff0a3c1ff8964802f1bc44e185f70a4e005c4da86da89eb1cac36e862108aa0b944e489b51386241a218c5cf14da03c421880a3083e0a3c0c1870505c62032218c71f060222a455340f1883e0a4a02ec05d082e10c202ec9f313aa0b7c4f3898d1016205405986a300ba0314078419189ea1efc5368901032113d618781fd0612091c5368191086a0c0447f8a82887316ec0be419183220dfe3ce841f0f71064618781a306120c040c8836b86d61d62161c41b0f6906460c884f50612091c47c830100020c4c2dd897b110a23fc0be85dd0872140404f84170b7620e413d847b06fe1a4441c864510a20b0a1bfc49700760dfc29ec8a90f310dfe24b87b706fe05fc34d88a90f01140637c86dd02a608143b9897689eb12bc271c83511f106461878191034728ac39c419189c60c2454687590e120b6c40587910322068a271c30f095e2a3441a874a8863) (ReplayFast.packedGroup 6 0xe82370c75901461b823c6c7890b3e212445385cd0b96173c02f869d0eb21ef429587ab0d5d1e2e3ac873f0a221ef23c4c8ef0ed90a462cf88a70b9e168c148883f05d61e243ac876d10921d1c3c547898b460a4417588a70ed7017c47746558ed6004c00a800b0ca91e1601783da8ef7137c3ee477388da102a3b7c19f0da20cac194804510de0714251c4a30e05034606882948ecb067c535448b87d21b4203ec48f00fa122a2fbc4510bed1d563aa87928de3057c4dd463188da182208fc5c7023d04a61a286f0824f04a4093412d82b604b22fdc61d0bf518b626f88ce88f711ec316416388f6058a22cc47b08b118be23d862e892711ec31843d988f60f6223bc47b08ed0e36249838c892312441c6448f891e0e32245c48b0719125624a838c82bb05741c6416182c20e320a3c1470719052e0a5838c829b05341c6446988d20e32226c44d0719112e225838c82bf057c1c643e987d20e32241c483071911fe23f838c88df11bc1c6447188e20e32235c46b071911b6236838c87cf0f9c1c6445388a60e32228c4510719186e30d838c82a7054c1c6415782ae0e3222ac4550719189e313838c8c4318841c646178c2e0e3230fc61f071905660ac838c8c4b18941c6475d8c4229b23abc33304f60e623aac41f0f4d1d463fa8289003a06223a3c9890f791aa60758970873b0c54354425784ae0e72389c61d0e25195e129824500d9035637581bd01aa20720b3c1670cad1d0e0a4897283e301d40f8456184a20b9c1af4127824e04942b0431984f60ccc2d88318801f0994462828b001e0a72286c0c10e190f9613f89cc841f079c28d820e87670ecc1c2850d07c91cee29f84d68e53056c475471384c20d7c0ad86d08e2301240ee446584e6207423286eb0daa232406c42ad84f60ab2387c4a306ed1c2e2d685530c1516ae24f85aa8cd3147c334409784e6025a383c5530c111c0625189ce8dff102407040338066239a2a6c4dd0c46097428a854d0b051bf636a86ca8df71bac07046f9894e218413e85aa8def16c44cf433d892e04dc4b4830512de0d22183c53f02ca05a42634137860e04dc1a54227847e1dec3e9407f8aa6137430586090b0601fc09986d3044e0ce419e46f585b202fa0b3c16700921b521d6c32907591a9605c86a48a6b031415545118a8614420f4c8bf010b0314036400f801e02120b9c28103d205ca096c25b0c21004600881e5040a04b2290c1f30a69001600285208ca700143294203800a080a1d6c00507591bce0028a0e82d700140b54033800a00ca05fc005017d1bc600289e0876300141d8439b800a0e6a34dc0050d351bae0028a14818f001406346e5800a24aa03dc00500f51226002848884c3001413042b3800a0aca32ec0050cb91b8e00288928dbb001443346db800a204a35dc0050d750dc6002837086ef00141bb43ab800a0eaa36cc0050fad0dd60028374874300141d046bf800a1afa079c00501e51b5600288f28673001419c46d3800a21aa368c00510b91b2e002885887bf00141ef46c5800a223a314c0050c510c7e002831e80db001403646c3800a2062355c2f70b59060622185e2807b23143fa86ab0302027401e46b7949e0324240443188621ef2359c7330dbe1d0c3a444e385be138a2fdc5570656183a261c4c30bf512662618a7685ef130c17b447d893211f22a3c54708f91abe448847c8633130c18c416782ce11f2272c4e508f9089626182248d5b130c3ef439b873611f21a6c34d08f91aa6411847c87330e6423e46a3935e11f2020c04108f91a862618a888d3f21a423e406780ce11f21adc35b08f91a6e43b847c8aeb15d423e46998f9e11f2269c4d308f91a5e3f1847c8d27285c23e46918d3211f203dc07b08f91a2e504847c8d131e3423e4687916611f22bcc57908f919be2618930859b0b3423e46698e0e11f2333c83b08f919964ad847c8cc3238c23e465d912a11f232dc90b08f9196637f847c88bf117c23e44bb897611f20dfc1bf08f906ee0dd847c8aab155423e455d8aba11f22acc55908f915362a6847c894f129c23e41c1838211f22d6c5ad08f916ce2d9847c89bb137423e44db89b611f21e9c4c307a51236261848c838b130c0e244d789ae11f2268c4d108f9133e267847c899b133423e45538aa611f2252c4a508f9127e24f847c872b130c1ca44e189861382021c4c30085195e3ec847c89b3136423e42a984ea0b4c35740fd84ba0aa2007c1190695003607e82c6800b003c002800d0cea107c361465580be19d2329c2d9017e0d8412d831e8c8b05e446246378886028c4e3460186121f4a124c24912c117ee11a83948007171c001445b87f6060c281845a84af0f24340420386ce0d8412b831e8357039c3fd402b840600ac0d543ad84ba18741d685b10ce62854458813e8bbb011c4c743ff83720ffa2e2c6151079170e2e387e880370a5c14885a7003516d6125835e83f716bc30541ed83f6088c0f6452186ce0d8419388188a27142c4a844e789660bf21c8c27d03720e4409f40db818209fc06d813e88fb1eec20f879e885f164414543b58a0e25142ef85e30ae616fc23e83b48823144c290800a8433027c10c41c389fa070c0c88680853f225c536421b885e22e2022c1a10089059e26e84d3073104861fa80c3082102fe1b3835f02b60c7a043c29f0536)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec33a40d181a201ac24f84d9012224fc3cb849f09b2147c0cf87030842025c01180470352054c07140d180d6127c26c80d104ba177438140d1833e01ae06887b9025e1db409580910e1201ac00b87c10a1613742ef885f0b7217040bc870b0cca1d6419a86e30e2201b2097c0910e121ee403580d10256176c26e825d106a1f042d685530e26196c1e1853b105a196434886d106aa012437f839282571efc095812f114d04ae09587c1025f005c3d8876c825704ac3df80d100d616b41da812f05d610643da8473068201fa095c7bf01a201ac2b2812b0dbe0bac3b6801703da1f02095c06b114e172c2e6801706821a743b682eb025507b626e85c90cce0ed4332846b0f161b8c22e412f8b9221341da85f108520d02093c44b08a21a72068c0d10f2d0496139884481a31ee403580910e12010c20d87b501a21db43d885db04c220d43e040d188361ed4021806b0842005c3e085af08da048441689a708160e9c52183f301a21a7405fc48f07820e32049c4510bdd01ae3dc87bd072e1d64049873f0632049c3e087c500d60c8436180be80d709d41af83610d8601ac09285d7058e194440a81ec824f1ef439f831904ea02443848503024e07ec3b682a906461aac1af812f0d8507ee3de85d504ea0244384823f09d61a9c2b686ef0d560b2c29f89b5025e07ec23b43198d8e1df416f82dd05a61efc37785810ed9049e3de80910e121b1c3be81270eda1d1c4e882df03e30d2404c87be824f0b4c19181f081270e5c3ac809306320c744c28361024e1b0a18cc76d01260e5c3ac86db04ea0ccc18c839881270e5c3ac87b905be0b7416987bf0eda024c18083330e0e1f02049c2750f7a0e644ac87c10dee16c438683a905ee1af404981f8872f28344e887bd01221c2421883b30f7a1ee404887090eda1d1c30087c106920c0c39f827307320e5c09f43b393a2024418085610eda1d1c1a44397892e01bc2818887095a15cc0bc818507660e5c3b084e1035a21ba2b0c7bd01221c24218c2eb11361efa0f8c35f06c2053436141a5865a1b0a048c0910ac224643e58273034a18f40f88430834b06943b647938726133219dc33b08e218320d2c1a50f7a1f2c13987970f26108413983e707d204fc3e080170c5a025c1c4479384aa12c400b87930f8106963e582730ac2159421881a5052a02cc055867503721eb23e7c1370afe0c1427a47cb92321d64363877d0e7e274417982e70dde1db42c086c703ed1e4e09f842102ba1e4a3e4c41b113a1ed22b0c561012302443df46db802e1f022b0c919064b1f943ac41f184aa065c17386db0ac2204436a832503e11f1600b876c8d57175430682c90d56183a3ddc8b5002d1ede0a6816100d909be453826e8f5f00143d743418a4a0d0236fc7bd10fe17c42f989cb0a2a1b7a370c6170dc11ec63df82eb13a118ce24f819f09b618cc38147ad913a0d3a22ec3e707d201b434e85510a2a160a130c5af0f2e10840af846d04c2102c247838d05d20fcc22e47a787d20e323cfc46b0d3914a629485170d391e4e1f4838d08da0d3a0fbc26d060623641a5807103ed1e462d7846d0c191e362d8839103ba011c0248675067209fc36546298baa18a23c5c4710c0e1b8c2c4478388721bba101c2d504060d7c0b0831e8eab28bc39e43cf90c20f3a39ec205021a044c07487ac8e0f2a743de46fd8b761e1a373c1b909091b864f885f28cab112c22886548dbf112c34e46898daa25d2340c06d0aa2160a0d4c1a9147e006c13a82fc876b16b438341df870a19e425a409986a2046c283856d076a08842bf4005800a1e24453809903be067c02f872284af1d5412b400f8eaa003a19ec755067916063aa8580876b1d541da403d8eaa00f210cc7550431070e3aa81c283ef1d540fb457f8eaa15fa27ac75509e9119e3aa84668c9f1d543f646478eaa29ba31fc75512d118d63aa88da8bef1d5452245eb8eaa24d224dc755093504e63aa81388bd31d5451945e78eaa254a1bdc75506f517963aa894a8b2f1d543f044478eaa111a2a5c7550c8d12de3aa863e896b1d5434043c58eaa18d218dc7550dcd0a463aa831a83bf229c04c81790b9e222402f8758800b077c1e282910bce001425a8110800b00142cf84df04ba230425b44b585e202640bc88a70b9e16e42cb859f096a152c3cb86e90e72028c146454b883e1d6439f878b09b60e7225ac0990342063c1d084b5097f1e8420f87bc896b229c2e485cb0b72165c2d1864f06020c9423c8787079f07042ba43c58b9a172c1c3c69d06af004c00a800b0573107c1ed4291800a04ac5068005083a04aa0efc19f013104ae31285f6800b17ac04c84b50b9217a42cb851f0b9a172c2958013001600541b98689114e12ac3c1869d00021a142f285cf124600142888a6281330a4404c81118e3e039620f872281331e3445385cd0b96173c2cf84ab0132004c00a800b0e6e0dc425e84bf0bd61e0c2f280050e7a144426d400583be056c00240998b9e255c2cf852b097e0f141e7878d0b9a173c2cb85a30136026413383830dc20bc44d48111022604ac1ab40998136167c29584bf070e0f141df83cf0f1a229c2e7809905e222aa04cc09b0b7216842d1859f0dc204b40ef809901c9077e2cb85a30df9039636f80a30e7d02662a58315095202e415d82b9035a03940ef81770132) (ReplayFast.packedGroup 6 0x6e40608319039505b60de86fa8197032c40d86eb02da072454086748393032c40d8067005e072a0b6c06702da216c36180d9864e14d2065c06703921e5c065835d005e036406482c286bb019c0e4867502e21f22065c0cb05850d560af82250c4e1e9c36a42b3879a1252158c15f01c50a9e06481cf903a1bea06cc81d0dd603620e3c067038e012436a82aa833b1cac26f872680cf019c3f3841b00cf073c0ce81bd0dd6019c3fe82a580921a243cc41cf833a06f43758067039e038402486891451073e0648a2883971bac394808501b90676033889d02cf03540adca290f31035620d87e681171084312407b80921ffa033c06700f6074c06a82a701c101ee03387430d85019e2ce806703960aca033c0d504fe09f402383db08361adc338402b83821a6c01581d3008e012432e86d504fe09f434986d907b60eac1d080c9083627f2015c69b005601240e784d30cb900ae34d81670382218403d8063005609cc1cc808b031a067444e832900cd00ae03d80630d36059c0e0886100560e6444e82b1065203040ad84a70a8e11e41d784ed05490c6e20d87a2854b0fe437c415b838200ac44e83990652218415880c100f6056c031869b02ce0c74033c6d906ee11e4345402b80f6056c2d4802b01920364017897e805709f413f85a700f6056c031869b02ce0704430868b00560ca4152847901b200bc36c402b90c2169c0e0868b04fe09f403d815b00c6019c34d81670ce60d74015861101c600bc36c83a108f20f6430f407b8cba1b5413f827d0d26032403d831a863b00bc071431b81c60c66017823d87b6106c338407b81921f540af403f8d46019c1e7807b0d320e641c98049046a00fa0e1c15d029601b2097c5e5030e05fc097405d80ba070a11cc5af0f22182403e848f06721b4c11a836a826f08f411c83c4825f04bc09b43078baa0b84054891d0da60cd419b814f12110b4e31c85e8856f189c4e242a9861e064a130c2050ea9096613a82d31169095e12b82d30a79095e47e874c8477092c37542278a3e17d2112c6270351086e187800e842b189c40041fb87ce0e220f8c5230d2d07b626f80f082731d7431741378bbe163c2c685bd0b7e0a2c25685e3030202741dc837b0ced04be28484fb09fe10ec12b826b12cd047e28585e28217189c12c40f78d1e1f02053c4870192118440f409786060a6a048c19f0012011c2ee809703b209340e2408b81560304232401f8042007c147405d813e0172038c18312c9000e0358759000601c43e085ad00d61c8c045830106061cfc0e083990d261a0c2d1827f0d32031433a87b907360834277870881170d24444823702f2022c39f81c10722074c0248047086604fa045c6c70efa003a038c7590e46171c18480170d8e1df4007873f11ea0f3a033c07b0182019a037c6e30b0d000e037809100d61c8c3ac826700061ee424b828b111213bc00e817f0e121bbc03587230eb2099c363877d014e022c2ca85b90b8210e43df40038dde01c426f806b0e46099c363877d051622240bc80030f821e3439f80d18606003a001c2670612047c09c85f7000501c626f806b0e4608dc12f824d0dc623641a488890e7e0c0418481790f8216c436580c50b4e22fc381406f81221d640358723026e099c21e806f06920d2c03880f701a21f042e382ba81a301ac391843d013a222400e82670d8e1df4007873f01a2085415b406f80d61c8c21e809d1112007409b830906060c143e0873f01a201bc09f85a30f2e1b9416140d182f21b1c3be863f0a961ee41d1817b09be1c2412a878c812301ac391875904ce1b1c3be87bd05161eac44487c1003a02443df85c902161ee4068809d026e07b454c812e83db00741a4834b047603dc2f48401056d04be363877d06020c0c182873f0a9616c41d183070c1503463df80d10b9217644f887d3047e2794180873f0b62182c29f83e30f2d042e3de875900d61c8c3d587c101221efc44481830e12042c2e48a990f05042e03587230eb21ef444481830e121eac3e080910f7e1724363877d067a1e0a068c5c9107a13cc296870913ca089c2d8873e812301ac391875904ce1ef41458889003a1b1c3be85c1113620cc3f288c3022e0ef423383050122090418d84b7084a197c4ed40918eb21b1c3de806b0e46099c3be87e510660ef423383030e7e0c043e7843511360a2c3d587c106a204d43778709013616c406d83a90d06086c085867480d71b1c3be80910e1203443de81ed0eda1d1c03581f0813302641a4406b81a207b43b680910e8e01ac09782df0eb207ec46c873e83f7067c535812f05be09cc18b80970cea06e424281fb074a0e2450341fb916e07bc0e9806300d208b40698a0083db01ac0f687bf05d604ba0f6c0d10f7a0244384806b033e194444d87588353057c1b24195879e1cfa0abc15700d904be0ca880b14e619d2068c0d10e7e09cc09787c100d6067c26f81a9027d06de229869c8353097c3c640d18532034403581a90f7e147c0cf84df0e0229ac26082250ce906a60d4876d0aca1b1c0db81f70eb106de035819f14d6137c13a89b1094619d20d4c06b01a204bc3e081a909be09743b78364835301ac26f87a904ba067c2ee86eb14d606dc33a412f81a201ac09785f9033e137c2608123097219bc2d383bf13620e22097c06b09e6147c44287be8257)) (q (ReplayFast.packedGroup 6 0x9321cec51d04990e6e28d824c873307cc29b405180a209320f2c1e504990be617c824c84a3094412641ef83e607ba105c20b0499013e027824c872f14bc12642118422093217ec1f305f90bfe0f982fe871f145c126437d8a4e09321bdc52d04990b8e171824c85b70b6c1264199833209320c5c18b0499069e0d3824c84a7094c126425584aa09320cbc19704990bb6176824c85c30b8412642f385e60932173c2e704990dde2d7863086bb215c12643558a721e4a1a5c23509190ce6474838c825304a41264331871a23b42474327923209320a4c0690292031a0f1c1e3049908ee11d86f4863302ac33541a58c320692103c207049903860338732811f038404780e28217057c085824c862301ac391430d895217fc0d6873a85eb0bd4126430b847e0d4216ac469091d007e2108183003d0aa630d846d0769064e2dd85490622064a113c3eb049907d600281f5044e18ba150c523049908e623682388537035c38a4213889a084a138c0150016004c1b9419b83360932123c85b0389084e1098451048d084e3d984550dd90676283856c8233093416a8716816b01dc38f84210d621c6438d8119043e1c5c09b872f0baa1c942d7804308da1c8c18c872b0c360e9c306823901720c0421a80b4826f0c3c2dd888511ae1f0c47f834b1096143c211863482331c7c09b81190e4d04de28585df0b1a12b41be872282331c6c38c86b105521cbc38f811906020c340ce81370e5506761858507047e16041a888e50ad104de40b82128233127c25586b106920d2c11f819d0e5613940d682a1053604641388a61026d0c6611f850706160d241a884fd035e0644180830d0c26165c29f856e85df0de421a894c8407080c12642cd8baa1b4c30942bb85aa09320d2c1a50dd60cac2da42b385de09320d2c361034a0d9a157c2d505de1d8a155c50b0fc908862d7846d08161ef42d081c6843b088410e407f8cca16b42a984dd00fe1b0c2c142a7800a11544fb4157828e055a152c0250e7102b6033874081171e5c126876d05e202b404582f109121d64210845503ea13bc3dc41b5800a07d422b85f1089e06d2151c133091d02b605687228067002401942938b8e0e72126c24d0e0909ae312815f0ca508ee11d865284bf150c3c3858f12760a743368602849b107c384423d84da0c542e382bb0fee170a111c64715322844186863e843f1704181826d03ee177c2828466842f1d743d742138c36154c26e860f059a11b41c941f98b7a16fc25a41f5800a17ca0ecc0050b55073e30e85fb0f6e12420e5c75d14b906f62ea81bc83671314264821f0365072643084db03820f941c7857910dd007e1448965129e09a4135801f14a1071e30d8790837b186c38541ab894a13c20b8c41901b505b629585190025040e235844b092102160e0886100ce101409f83390b4e0aac23e808481030574024808101c60acc08184948297105c03340d780ee019a053c41900cd01de20d871e80cf052c0ad806700ee035c2db80a680cf019c0ad80c90546227c527414b80ce056c06480e109020124527889d037a052c0e040cb80ce056c06480cb149e22740de81c101b6052e03681330086240a06dc04902ba0382065c15b00ce16dc0648481113e0574151881e80cf056c2db80c912ea16a40338a4f081e1204237815d1401019e0ad80c90d26108403340c58baa0ccc13d82c9059607e40a540718956005a033c0c500ce1c14038871f004a1da43cb80db0f4a005c00084ab0f4219ec065853281b7143406d843d0ea501c60cb8a6a80cf00943b480c504fe01c4024813f00ce1e92038c0c5004a1da40b6879d018201c43cd871e82db1e5c01287690eca1c7c060827f00be1e942d882af0c760a2c06dc09b0146036c37440d9848a291a062c0c501b21e920a5c2f7029503160128769018a0a4a039c5430fa608fc18883130ae20d442b683b700e613e42f58a48818b00943b480c509be03640d5414b8b62184c1f685d1114503663f387990d421fcc23640d3802e1da2062c0250ed2031438f827301a6012406581c681a7034c1ed80b38166085a069c1b9031a0762062c1c902da036406981710dc603140a580e082e3077442d878481a700943b481c902da011c06580d307b61e740dc80710e0a09540b840d981b20726024825f03ba216c0ed817907b606b40d081990f3a1c1424b888711a613cc3d1875d042505b606c816d018a052c06e416d804a1da4371806d037a076c4cb80cb03910366012876901b205b4371806d037a265c0e4c3db04fa071e09f81ab802e1e920b6c0250ed203643ce80c502da01c4382808907b606e40b8c18b03a90226023899280e31b040c1892709de01c414488870ea6007c134808907761c3433b805f0f4905b611b825509d61c14374818309de234c14483490ea61e8c131830103550366012876900560f6c2ee82370dc6093427580c5117e1ba2065c049008e00ac1ed827f027e1e94012876900cf017c3cb402b84fa06e40c7848507fe088c3718255018a0aac198812303dd009601581c70192019c0128171069e105c20f82a4804b019c01581c701920304012823c80570a9c065841d02da036436181db00ce00ac0af81c9031e13841d68355044a189c1ee84290daa0fa424a41c980ce057c071802f039e03040fa80ca82db019c0de816d0192) (ReplayFast.packedGroup 6 0x6ae0f381aa84530d1415a814f0bf21efc09c87bf002e0d1415a814f10fe0c243d587d30081084e39182db04ea12fc188861b0f7603da103c61b01ed07d62e0826706d907b6170844e83c306240f086430cbd07ae23680f6819b097431380cc83bf107400940ed8baa1b4c03680ed0769073e18383b882c7058c071411382260ee20e3c555046213420dbc3810cc61f420d2c44d036d037e06f83b882cf004c3d141538b3616942e3830c82131c7c012873911fe1fd41fe8796820717442ac837680df127452640138c42004c037815f08ee059a080c837062101be310801308961ebc0804015837605da009c01301ee005431081030f5e01bc32a4103802603dc00a87c5002a004c24280f68203004c07b80c9890a1f1205dc1c3018d005600a854d02be005405d8101056618840b383b90a2a172c32080430192040c28a85cb0c82107c38f80a3051a01bc3ce41038a2a172c32087230e7e01bc1f887b8819316dc064812101ba120405b41018c421bc2066c15f06cd02ee310845505e2270a037c515074a12840f64015870e00541f38621002609742c5858709ba130c11240158a4a0d5c1a0401380de004c29281530176005431081cf0916033205dc0130bda069400a4013802a01bc2e4801307d217143688127038e0402009c01502be01bc31081030176114400940bb8c42005405d81cf08e21b1403685870c0e19ca080c417021102ee1278916802b077c05d84510b89004e09380150016004c20b81010b5e19c20efc525017701bc05d815388da11ac4fe841b13f502ee03785c90c4202ec20d841f024e08e43da40cd8c1e15dc41e406f8a9e1884037860f019a0eb436840cd8b921884037854f0a2a183c2f886090b3213c415f814f019a105405d414f80061db2037c5150a9e1884238806f0a2a11fc2e240cd8c4217241bb80cc8213112c22889fc82030dd41b984170ee619c206fc0f504250036006847c81170b8402880af001a04241628a3b080e0664103400d8de60f34045815302a20034407827b04ea02d40c180df118a1d2a06fc27b04ea234c05a400d82a2022c023800d029e054c05781a100a6002c19f80df097e124c08081438f7e1b1c3be80988203150407b86d3070a1f5206fc153001a02bc02381a100a6002c379859d08c2010c14f87d480a7014c516408b801a054c0ef80df083a022a06fc00d05ca168c0ef813501be257c08040df85ca0034490815302a2002c06f81f504861f5206fc2e50b46003449085f503be053c0a180de82030c2c25f40df81be04041cc41df8b460eec1de800a8203168c2ce8615076102d638a80b50e59037e00b80f6801b1bcc006810101be16742d381bf09ba133a06fc0df02021bcc0f585a30b4e0034278859d037e15d420840df8de607ac2d185a7001a13c428c8101029e054c0a880af0b3a011c0df868b09ae037c11480f681bf0b3420480de82031bcc0f585a30b4e0034278814f02a204d413a859d03be03dc369855f0202185428c839d097e0c2c38c899d0ee1040637981eb029e077c07b86d302a61674006855f0b46169c278815104ea09ec08044118a420f361708051071f06641ee410189e60ebc249838f082204041e687cd13361cb21e6c0b511a6203a0efc6f303d6168c2d3800d09e20ebc0a9815104ea077c2088229802e0cfa0efc1df067e150400b87bf0f7a1b1c3be80990735077e28c839d0a2a005c3b88719133a1dd2080c71513361d12006c6f303d6054c0a8855109d208d4114855b001a03dc317886504ea09ec13181df020212fc39180010e31077e399873f00021d22080ca5f1132086c3bb876d00ba0b841e6400d820200320c2c43b09fa142c08f84af0bbe11140c2858d03be12b2243c6c504490a360c1841f004a0a3439c4485802e23ba23ec0af1439033e0a983b8811f012404780ce88f30944159836685db0bb41dc447788960b52224c2a7077105660ac83b9911a1bba1d6c1610f4d0e162d78a0a85970c0437e40ef87720e140ef86790d1a13f4224404f85060b2416581e301de03b403683ad080e013c108407f8b9201fa04cc23f013101fe3ae837d00fd0cee2d8833a88d308d40e1446582d2126c20944618aaa06fc2ba444187ce110221fc34504ca0e0c47886b2848f179c21f81f8834f069c33a41db848e076a091c4df02451176295845110790c6620e8674849b0c641264089811209320f9caa50499022e0f9808a810307cc04042af855e093206cc0d904990a9e153824c84c3098412641f183e2093222bc52904990c1e183824c84df09bc126444f8e7a093221cc6290499083e107824c8867208412644318ef60932008c0110499108e354824c881f07cc3a344078cae0932200c4bb04990ffe48a824c87f31d9c12643f38d0e0932124c24904990fb64b8824c87d712cc12643e3896209321eec9b704990f66203824c879f18b4126413b827609321a3c34704990f364ae824c823b047412643c5908209321dfcaa304990106020824c877b14c41264209841209321ddc8c704990816102824c876f1fc4126439f873e0932106c20d04990ed638e824c8767265412643ad8d9209321d4c6cd049903ce079824c82df07cc0b743a3914a09321d0c84704990136026824c8097012c12641ff83fe0932122c245049901660f9805883cf079c12642018402))) (q (q (ReplayFast.packedGroup 6 0x1cfc00e87bf00061df436384bf013200340cd827b03ca1b9a006c033003a1efc00689450d8e1df404c805701ee013c39f8029000600841dc89d7087612d4413805b0032143433a405b8c9612ac0c4816502d2132403280ca8043015c07b8029009e1cfc13d85d5000628bc010404f803a1efc0198029001a000c02b80f70efa1b1c14c804f0336016c25f85810fea003c1dc809b06020b841028a190cea01441ee820f02ae06940f6405b8336137c30d82a104aa0f3c12484410712002401381c503ad013e02b80f7003a1efc36380330efa026425f861b0052175400783010f220d3a00ec03300ae03dc01485d500061df436383450c2e004c02783c5097e1cfc2078a110fea0d44462801d02f6016c1dc82e50dc1016e04e82d280a70b841dc404f866616c42ea861708ba1bdc3c8860d00b61e7a019c02900ae03dc3be86c70e460c4430d8617097e1efc04c83268053003400184ab00ae03dc3be86c7068a1d640a7861b0c2e12fc3df821f0e7e00a43918273062e04fc0598765116a0494058804909ce19d2014c5c104ce10f404c85df09ee14142338117111220cc182801d0afe111c21284270b2a0af424e81e080430ccc10282e1004228640d3402186660814170842307fe10e450c869d0cea0e5c02980790745007e16e83b8801b1e5c161805701ee000c26d849f08be28340e180210e7e007c01484bf0efa1b1c01987bf0286087c0cd85810eb20efc38183b9001a21e2019c61708ba11dc081869c805319841548392804300fc001401f868a015c07b85d5029e181400180050f7e1d643be86c7043e0652001c003097e1ee4014805701ee1df436380330842007c18880210c2a1efa010c50b0a26217c08f8437030a00840774033800612fc01487b900ae03dc009861b0f7e234c18840038052050c3dc802908b61c8c00180bd0771000e00180290f72015c07b877d0d8e0c2c09e82230c2e0c42001c0290f72140c02b80f70e7e00cc30b83110006266c3ab4033814e1cfa014c7b900e200cc1a284bf00ae03dc02780730e7e125c014818b0f2e01fc1dc80830baa0a0420d87b50b5e01a40318173066a155c0ba82cc80d3015c07b85d5031609542d780690a7e131c0d681d303aa01242bd806d0da6287a034c1e500ae03dc03a804900d1020e02b80f7068a1d640a789c10c3501fe3be86c7068e081439180d10eb101d612a818b03ba002439f805701ee0ee403a80b700d6186c2be89c106ba1d6203ac05701ee16bc39f8255017627043ac85d500d201d4309830110e501d6071847300ea115c10540698b5e01b423a82cc805312fc12a8675008e066404481d309960f4c0e2879700c601a4119823108361ed4110875f08ae082c028802902c500ce3dc8071009e015c07b856500661cfc04286750106022c391827300fe04fa045c3b90aca015c07b877d0d8e04bc3df8a99067a1d6415682e3018902162d8818b04fa06e41c889a3080d020e33a8047033203640f4807f89c20eca019c299009e1df4363807f0e460344111875907720b841028675145e011c0cc8051071e28ec01a81c5080e00ca03fc77d0d8e0d1c08e83b90cea160411387be809f013c25f813500ae01fc07b404f80ae03dc027873f00ff019c13f80c102e204fa027c05701ee013c3918311032e0d1c055861b07720a5c4e0808a809f191402b80f70efa1b1c06887590baa0c1c1dc812f0f7e003c1be82e30602013a038c7b900ae03dc038873f0efa1b1c042804701ce015c07b80710e7e020c09b84bf00fe03b2045c2db0eb101fe02b80f70efa1b1c03f87bf043e003c462875906020f2412381bc810b015c07b80710e7e022c0dd80b90cea04dc25f825509ba07741d08179010904de02b80f700e204d639f813701db1c8c0cb8a6a8173022c0df81ad00ae03dc038873f0efa1b1c0768723026a12fc11188cb077202e445f413584aa137404440ed80ae03dc038873f023a12fc26e83a08117015c07b80710e7e1df436380ed0116039e33a83f30eb2087c06887bf044e1c8a045c05701ee01c439f877d0d8e06640e98255080e12fc08e872301a2088c3ac83b90baa0cdc073808b07d904763be86c7068e10cc1dc82f50b021efa076c05701ee01c439f8135023a08dc1228255097e04dc39180ed11b21d6209bc05701ee1df436380d10446073c3ac413584a604760e98179032e0216462872280e316b40e0808507ca0184024820d07d619d202bc07100ae176c2fc877d0d8e0d14039873f043e0c3c3ac800f026e0c4423d821280e70b04033407180ae16ec2ed85f90efa1b1c1a285650c560c4400185df0436064c283873f0bc210d4038834906a20c4c09a857f07720b84130407180ae141427b85bb0efa1b1c12085670bfa118c03340578efa1b1c3df82290eb204e400984bf00ae079c391801700e2086c39f407180ce01cc0e4405782de08a43ac87bf05c604e42e7834500e21ee44f5819b023a195412983d900ae083a0b7c7bf02720a9c00b413984521d640b787bf05ca0d142fc8139036a005a0b7c3b9002e13ac11b87bf04521d642e785f9068a047420780130a3e137c3ae81cb042e162c2c183c108b20ebc2168209031e06840b786bb05a2130c1ad42098b9e212433485a70932130c168411d8bf20f1408e819b041204e432a41e78f7e08a43ac82df13a1) (ReplayFast.packedGroup 6 0x2ae03e800f01c6032c0af807d001e038c0558364819709440d440ab846e1b0c07380ed0a7e067203ec0ab001e03140b080e30f4e02ac00780c501c60dfc25f84ff036201f2057c0bb020a051a00fc00f003e0312055c00f018a07ac00fc0ab003d02361b0835f029a0f7a01ac0e3010604d40b481030b3a05da00fc161011d00760ac813506c5004604b808d01b203ba007c789003e229c01b8013097e003c008808b03d6040c18087d28023007c1bf800f0f12018400884170159004600984bf08b6279420b87250eb60b7c3ca880b1481003e030814b003e004c25f878906fe018401b88a7001e022c0f58103031a0c040a28035006e07ac45381170116040c11a81c3071a0f8429f8013097e15ac279803703d6229c08b808b020608d40e1838d031a11442258905002605fc47482e31226004400e867e806b028c3fa86b50e6a191a007c78900c2007c00784170e4a0bd4219880b1315003e453841700421d043c08a5b0fea003c068814f019e051404d83010eb6044c086839f00a203a4338401f806a018447c80fb03d60dfc20f801f097e081c0ae80cb05561d4a00fc37f0f12107c07d80af0a16101403387390d821de442f821f0b0205e43a980b1003d02be2028067016a060c20f8140803f007c14b403586fe1e2403088f90342101403381eb0116241403081a7040e12fc27f818109fe033c0a881870e2a037438b808300a6043c33f80af00a2011c0cc803505de044a0d3c40500ce07ac03081a7097e0574065841f0e721b040fb875282bb05743d341a780c2107c27f840500ce06040a881870e3d068607d8060830f13fc1b48021013e253c46181af079207e20bfc013006e229c04581eb031a045c0818451046a0dac3f78338819707ac0458083022e032c0814033834217940bf8187087625ec32780330efd068622285090bc5063601b88a703d6045c24784690205062e041810e8313020c08780e90cfd032e11a80cb00d9026612e84dd013105a60ac80b9026a0ada04cc0e30131013e462804f014a10f2087c28102d10136075804d021e0c7c0ff82c682f7112c0af82d4813b02742484177810603b4164810305ee025a04cc0a10b120f0c1f4809882e30584494414981c6057c02480c506ca0974361824b03a2073407380ed0d5a1234418808d0205026604b80a1018a05ec04c413181ce1b0a096c1eb0205042e17d876281bb1ac438d821e8133028404c80ee818701440578112814f1d2c18d8066810305c438f405f82be189c053801304ba0334012836500be03f426f83e9042a1774062831f046a047c09880dd020a07ec26083cf033e055202fc18902be189c12e8365019a02040998131025a052424086bf00be042c1fa80b68103004c3e680250e96057c313825d06ca0334053808108fe0fa403680c5063e08d4118822d0ec6160c0c2826d0b8e137424b80430b2a0e9c4d383ef0186102c34a8599136605dc06f818d02aa062a040c4870d8a057c31380a7071a161c0f5823500da047c04082028313004c0d087a2825b057c313825d06ca004c06687a302660c84098838d01ba0f9c0828155031210ac3df86bf1521029e00981a5012213cc21a890c80b3055402c831f07d204b2048c1a7079602443cb8207082e1e6408b84e90aee029a048c091011a27ea0d3c2070836107c3da806102be07ac1c6857707d2031407641a5832e1e8a08bc1eb0116045a0d0c41b0f8d065e20f87be814f029c0e1841f071a10a44fd4195846a04740ed8193809203120c4c01303120332062c0c5018201b20c4c85302490616023831d03a505ee04b859f0122023413884cc82eb2a541884137826e0d9a0b9c0130fe605c6210801281c3106c070404d809a043a0b7c4f30a0e066c25c416980a6079400880eb059d04ee074813a82c70a3c14480a504d2193a0abc1170696040a0a8c0b102a229e20a3c48f00fa051c03640f581ea0bf20aac0f505fd02de07a80b680b303d402c410f821e0ee2086c10d0771054617983b8829f0be41dc4147828e0ee20a2c4550771050e22983b8827f11341dc413d828a0ee2026c04d0771014602883b8815f02bc1dc4105820a0ee209cc155077104de0a883b8826b0b5c1dc412f85e20ee2092c2e9077102a605483b8816302c41dc40eb81d60ee2074c0e90771047e2fc8342823b17e41ca40f78c2603da08bc60901ed040e30680f681df182c07b40ed8c1e03da073c47101ed038e30f80f681b3156407b40cb866e03da062c32d01ed030619580f6817b157407b40b9864603da055c32901ed029e2ab80f68143154c07b409d8c0e03da04cc61d01ed025e2d680f68123174c07b408d8ba203da045c5af01ed02162d880f68107175407b407f84ca1d4203cc36f08c901d626f809080e7175c0d5401185020042015c4df005501c63d8806080d309541f14065895606da031c2e70865017e1598a248007017c001406180061db202bc0570eed016e3a0841b0e71015e00984be809f17041818265009e0a740468870809f025c44d83d48097055c1dc403988d603da01bc61701ed00ce050809d0c9d00a631289ac804300dc01c88cb0d6900760308407009606641084019883a000a006c3d30415000e506800300ae03dc01485d5009e1cfc2d88333001a137c30d890f06761834371846b08821a72006c029009e)) (q (ReplayFast.packedGroup 6 0x3e00f8097001e289c0b4817b006603ac05e8115078e06140c481bb06e200c40bf801b01760d5200fc00f144e007c00180eb02f6008c0c2818907ae06ec51b8685033a03d40bf4023804600cc0b4817b022a107c0a7810d004e0ac2011c03302d205ec08a828700c20c440118359030a06240bf812a803f003c019816902f6045403681250045003e02e8111001e069451381a314b61df43638061013212fc00f85070079007e03080bd0f6e038c00f405d834a0444001800f00ba018452d873280bb003c513817b015e052402cc62704ba069c066822502fe0162026c18b00a603a406180a90cfd012e2d083f5021e0dd200ec13f02861c82007ca27009a007403080e7001e23e40308017883e1b043bc805c801f039c05e804b02f6066c00b86d70f1e1d2c3bb80d10ec603ec09f80df036a003a00bc0a1097e039c030817b02d203cc07f841f0e721b043a98779002d03fe3a685c102de177a050c0a1040e063a079c3f30336018405e804b02f6107c07940fb80a605a4061814e81e7014c0308097082e1e640f5890507b601440a380c3030604fc4fd40e7952a018200eca27009a02f4071801d013212fc0738111034a026e1c18507064a0a2c04d80bb01f50136026806d8ed60182026ca27009a04440d280af02920d1407980ff02b205ec31380cd04ba0d940368393038e0a8c08f40f382f605a439f87970eb2106c3da85b3052502be0bd816904a2066c044814e80db16cc0d4811f026602ba026ca27026a013406681490349013609a8159068a09440368105023a01340cb81b501e61a72026c135027e013207ac0f50401008e0968137102a09e40118370817b025c05e817682630bac0bd81310cfa04dc019827900460dc40b040eb806605c2036c19b04a206f40cf404d81d6013409c813d063e01b20dec10704210156002805483731c7c3bc875301a21ce20bbc1bf02ed06de0688762836b041408e87b2836307d43a740558202045c02a4081810212fa0a4c8850a0e12fa004c149001105be0b78008809f1c3c0044017802e013a0d6c44900110196032800881fb03f40044123824600220d5c259001106a62308008834f1104004419b833600220d0c37b001101060208008833f1004004419d93ba00220ccc3c5001100fe01f8008832f07cc004416d82da0022015c02b0011064e0ec8008800b0014004407580ea00220c7c1f10011063600b841283131d94004418784de00220c2c6330011060e1078008830310c4004417f8bba002203fc01700fd05ee26d800882ef15d400441718d5e00220b4c49f0011006e00d800882cf0d3400441618d3e0022034c06900110116022800882bb0f3c00440f181e200220aaca8f0011053e3818008829b281c0044147876e00220a0c6cf0011008e011800882772094004413790060022098c925001104b645a8008823b0e6c00441178a32002208ac4bd0011044e0c78008821b04540044105872e0022080c52b0011039615080088103137c0044033833e002200fc00909b6066c12881dd03260d9200ec0b90039005e2558009944e005c019806102b2007c176837f0012033404087bd12b21efa064c8e9092101ae028867e802f002400b88ef019200cc0ac801f00d604a454a40c98066056400f808111f101ae019801f02a100ce07281010f7e1df4363837f00d600cc391406b8012039408087bf0b7603241bf806b0c4e230c3de41018192007c07640e581ca032420f801f00c60b9c1268a5481db057c04040e58192057c0728a95003e04a2072c0c9003e039203dc25107520c0418f807b09a90396076802514b60392076c15f01021cb2072c15f01021d2a064c0c9001103860b387a08103189423c407780ee1c92039c77700e61c62036c06d03c60b1a02bc22f0239007e1bf800900ae007c281888480af02040cb80e100ae0bac040841f13a10386040841f00c102063d180570102034e175880b0cfa278c1ed408181a6002202bc08101ca015c20f80d90012005c07040818e3e015c0048017054a1da202bc3f106fd007e08084bf0102002400b8057003e03b4040801311f10206080808081db01ac31187be8103007c20e8070803f007c040872b06fe002400988350e5902061bf8009106a007c004801700ae020425f8025019a0974009874b02aa089418080cb063d007e00f881681030404076872b01021cb2076c0ed0203002441a837e81db12fc0768025087e0fec1bf40ed8012005c3bb81df00c103a6089810d00a20622073c2ed04a204da00fc01f06fd0366012873e8013002421087f3001102fe43a81da803f0fc400f408d81ae02d203ec283027501ce17a83d6803f106403389bc801f03640394009801e01f404682eb06fe004c07184bf02be11e4453800901560d9436180e70206025c4ce8100801301f41bf800f02be0094046812f05d6229c07180c106a603a400f817b011607ac48280bb022e02fc05b8721001206140e280d881d30314071823b011a0bac0af8479004a004c25f88a7011e05ec04581eb022e02fc0748284811f057c012808e811b038c0b880c5114e038c1b0808d01da120c2f940358d86039c081401d81c600d4098801c81d3267406c40dd81c6057c1b2825d04b6036e36180e7066101f603e81a481971a9406d40ab811604b203ec07d001e02ac25f825d0449) (q (ReplayFast.packedGroup 6 0x1c004823f144e000401b8155000a0d2418080ab00b6002400f8001000e08fc513800b006e00141a48301015627944b6400b8016001c00480110349002e004800b000e08fc1a88349144e046c00180b10012002c003823f0066237c0ce82950216098c283887d0061002e004800700060034283889b001600aa008c01711ed002e12b80170bc5002625f8003031200cc04080390021001e0018189001612fc0048001000e0bd40c3822708660c6401b4007800e000c193800b097e00240d280010006062400b88330052275c35c874f0b72160427a87310602003e13980b3010a1a0c36e400980060c9c00382870012004c00b8832801706240c0815d00720dc2003c1510007000c00f8001001608fc0038a9906920d4408d8111002a00d421e828b0b2200b40078290800f007c001800b047e00640008007006e00140a285ef09e60d241a8856d0ae60c0408d853f004a0f4407786b1010a0082005c007003e00640018001006e009c00281a1035a06642f784350896002c00a802f087a0a2c0bc87370b2605341bc801c8017007c00180070032000401b81990d62035c01181b8800f007c0018001000e002c11f87d306a2046c01d8015003600d454c843d05161b5c1488591001d00ee003801f0006002c3e9823f06a2006406a811b060208fc0008067004200c428387c70e96042c0f5808b1422020c07b83d10819002e003800b003600d4053400b81aa002a004c00900e5006e31b801a801f0874007403980ea003a01aca5b003500c6280800e805f0cbc00d402d8076003a000c001003500ae00483d6805305f400d40258a8a003a011c41f00350076201801a802f110c00d40158146006a009c0090e99003600487768017006c0018007013e019c010800b015a1f1c3c08265118a1fd40d78191128a12d405286490c720594043400b8036019c00f8019019e066c001800103d6022c4828013031600540a1813f001a014c02881830015004e003801f0042004c3c781b70e95004e00d8007003e000c1c1828b014a158c000808b003207ac010809f036206bc0c88945031a01e425a801302ca19241c58087081608ac07c401581162414029818b0186003602583730815001e00d80090e5a1ac438d801f0006000400c808d053600540cd821f019e1c5c0268053031600740c1807d00d5000e0018173097d000e0118009003e006400b801f0032003400384bf0006081c0ae81fb00d1005e00b80b4801b12fc0b9800d0047052c00d400d8012003405a801f0032005e00d8017083e038200bc0170035007e0048788801b12fc006808104aa0574015808906e1003625f80e50102066c12a815d144e00340fd80690b0a081c00781070712082c1d28056801b003c0cd8047005a00340eb401b8012018200ac71b0d621cb42c0829a8027003c0c884b50c9a192c04f816300de086403f80a5085e06ca004c013001201c447c841f01a5004e00481ab0026005444d896a802b00240c482e700c60fe415c89d08027003c0048189006612fc04080750023013c0a74009804a289c008801f0046038c06e80c501820c04009856502be0024065874b0e72005420d87408013003c004815f003600a43a54023944e004400f80130aca1cb4011801b01c6057c06280c1002a023a011c0e3000a02ac03b4015801e009c002804303d6022c0638157024200544d0814c803f289c008801f002600bc01180b90182026a017c00f0012057c09480d9005325243fa401382be038c04084bf00262382011c56502be038c33980db06c9007e07181748027097407180c507d203f42c480910139004606a800f144e008c008856502be004c05685110eb6007c0a4826b0f8d007e0cd82bb00f5004e00980251322007c0af802903fa0362014c00f0a22296c12f87590f7e0c04014401f80360692009c00f02be03b400980250e96066c28882af00f61d8a009c00f02be009409480130e7e0aec28887588027003c16583a88023289c00f815b097e189c009808104ba0094008817f034e0e24017800f0c4e057c12e83650102009405f8049034e004c02f82d5091e01943d9846f0d0100be084841f0eb21cfc44284f3028205aa00fc00f144e007a011ca27004600bc018862502e900c64c8872c805f003c513802301da1cb40af86fd004a1c54180831502320ea2011c4bf0c4e05d200fc4bf04ba0204072819b042a009411281230329005601780b6801f00fc007401180b204d4066400f944e003c0088131002600140b48041006603ac0b08101022e007c04b8037017a008c0f7801500620dc4005844b0072040c3f7836b019100c600288a102d90056019816904ee0052011c27509c6112c02a401f801e0044513813100610046513800f003e004401b80bd02f6009c0b480f1022e0184013841f13f6105c0e180228023289c007801f0021009e00281010125004601b8097000a05a40bd80bd02ce1edc01a8011018a009c0788117050a112c01c804507560fdc04a8192802300dc04b80050206004401c8284806b00dc00282d9017200d41b1401f944e003c00f80318026018425f800111dd009e089813a803f289c0078625000a05a40bd8167047603c40d1811702be006c312801f14b62a52011c4770f31007e00281270d3a1d6416a83150726054c11e401b8c4a00140a2812f0be5) (ReplayFast.packedGroup 0 0x38009003e08fc1a483010016000400280030312003c0058003003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482507 : (runProg 6 (evenMask 217) (s2482507,get4 s2482507 0) p2482507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482507 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1117,Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z386,(R u121 Z1279 121),Z2464,Z3665⟩,⟨Z694,Z1553,Z2765,Z4003⟩,⟨Z881,Z1729,Z2906,Z4087⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1149 7),(R u60 (R u44 Z2240 44) 60),Z3304⟩,⟨Z457,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2519 121),Z3825⟩,⟨(R u7 Z722 7),Z1582,Z2791,Z4024⟩,⟨(R u84 Z906 84),(R u101 Z1890 101),(R u121 Z2940 121),(R Z4110 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1202,Z2346,Z3327⟩,⟨(R u76 Z522 76),Z1487,(R Z2593 u122 122),(R Z3915 u100 100)⟩,⟨(R Z780 u12 12),Z1604,Z2808,Z4042⟩,⟨(R u84 Z952 84),(R u101 Z1933 101),(R u57 Z3112 57),(R Z4139 u106 106)⟩⟩,⟨⟨(R u71 Z320 71),Z1228,Z2382,Z3491⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z1534,(R (R Z2694 u100 100) u124 124),Z3964⟩,⟨Z804,(R Z1655 u92 92),Z2856,Z4061⟩,⟨(R Z1046 u5 5),Z2011,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1124,Z2214,Z3258⟩,⟨(R u1 Z395 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2477,Z3691⟩,⟨Z699,Z1557,Z2770,(R Z4008 u106 106)⟩,⟨(R Z887 u20 20),(R (R Z1760 u100 100) u106 106),Z2910,Z4093⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1165 71),(R u101 Z2304 101),(R Z3311 u124 124)⟩,⟨(R u76 Z467 76),Z1384,(R u121 Z2532 121),Z3897⟩,⟨(R u71 Z739 71),Z1586,Z2795,Z4029⟩,⟨Z910,(R u101 Z1896 101),(R u121 Z2944 121),(R Z4115 u106 106)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1212,Z2354,Z3385⟩,⟨(R u76 Z529 76),Z1495,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3922 u106 106)⟩,⟨(R u76 Z790 76),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2824,Z4046⟩,⟨(R u84 Z1000 84),(R u101 Z1938 101),(R u121 Z3132 121),Z4151⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1244 57),Z2409,Z3506⟩,⟨Z631,Z1538,(R u101 Z2729 101),(R Z3968 u100 100)⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),Z2869,(R Z4067 u100 100)⟩,⟨Z1060,Z2057,Z3192,Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1128,(R Z2220 u108 108),Z3262⟩,⟨(R u65 Z418 65),(R (R Z1336 u92 92) u122 122),Z2485,Z3752⟩,⟨Z703,Z1562,Z2776,Z4013⟩,⟨Z895,Z1791,(R u57 Z2927 57),Z4100⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1172 71),(R u101 Z2320 101),(R Z3316 u124 124)⟩,⟨(R u76 Z478 76),(R Z1391 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3903⟩,⟨(R u71 Z748 71),Z1591,Z2799,Z4034⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),(R u121 Z3038 121),Z4128⟩⟩,⟨⟨Z290,(R u84 Z1219 84),Z2369,Z3412⟩,⟨(R u76 Z573 76),Z1499,Z2643,Z3929⟩,⟨(R u76 Z796 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2836,Z4052⟩,⟨(R u84 Z1015 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z3142 121),Z4163⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1251 57),Z2418,Z3548⟩,⟨(R Z647 u69 69),Z1542,Z2748,Z3972⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4073⟩,⟨(R Z1075 u69 69),(R u57 Z2067 57),(R Z3206 u122 122),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1139 7),(R u60 (R u44 Z2229 44) 60),Z3294⟩,⟨Z436,Z1341,(R u57 Z2493 57),Z3816⟩,⟨(R u7 Z710 7),Z1569,Z2784,Z4019⟩,⟨(R u84 Z902 84),(R (R Z1841 u52 52) u164 164),(R u121 Z2936 121),(R Z4106 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1184,Z2335,Z3321⟩,⟨Z493,(R (R Z1469 u30 30) u157 157),(R Z2589 u122 122),Z3907⟩,⟨Z768,Z1597,Z2803,(R Z4038 u100 100)⟩,⟨(R u84 Z945 84),(R u37 Z1910 37),Z3105,(R Z4134 u106 106)⟩⟩,⟨⟨(R Z298 u69 69),Z1223,(R Z2377 u106 106),Z3470⟩,⟨(R (R u76 Z593 76) u92 92),Z1530,Z2674,Z3936⟩,⟨Z800,Z1647,Z2843,(R Z4056 u106 106)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z3150 121),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1271 121),Z2434,Z3635⟩,⟨Z656,Z1546,Z2757,Z3999⟩,⟨Z864,Z1712,Z2889,(R Z4079 u100 100)⟩,⟨Z1089,(R Z2112 u106 106),Z3211,Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1119,(R (R Z2142 u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z387,(R u121 Z1280 121),Z2465,Z3666⟩,⟨Z696,Z1554,Z2766,Z4004⟩,⟨Z882,Z1732,Z2907,Z4088⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1158 71),(R u37 Z2278 37),Z3305⟩,⟨Z459,Z1378,(R u121 Z2523 121),Z3854⟩,⟨(R u7 Z723 7),Z1583,Z2792,(R Z4025 u106 106)⟩,⟨Z907,(R u101 Z1891 101),(R u121 Z2941 121),(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1205 u20 20),Z2348,Z3328⟩,⟨(R u76 Z523 76),Z1489,Z2594,(R Z3916 u100 100)⟩,⟨(R u76 Z785 76),Z1605,Z2811,Z4043⟩,⟨Z961,(R u101 Z1934 101),(R u57 Z3116 57),Z4140⟩⟩,⟨⟨(R u71 Z321 71),Z1235,Z2394,Z3495⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z1535,(R u37 Z2703 37),Z3965⟩,⟨Z808,Z1656,Z2858,Z4063⟩,⟨Z1051,Z2028,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1125,(R Z2217 u108 108),Z3259⟩,⟨(R u1 Z396 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2482 u108 108),Z3692⟩,⟨Z700,Z1558,Z2771,Z4009⟩,⟨(R u84 Z891 84),Z1765,Z2911,Z4094⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1167 71),(R u101 Z2307 101),(R Z3312 u124 124)⟩,⟨(R u76 Z469 76),(R Z1388 u92 92),Z2541,Z3898⟩,⟨(R u71 Z742 71),Z1588,Z2796,Z4030⟩,⟨Z915,(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z4119⟩⟩,⟨⟨Z285,(R u84 Z1213 84),Z2358,Z3386⟩,⟨Z535,Z1496,Z2630,Z3923⟩,⟨(R u76 Z791 76),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2829,Z4048⟩,⟨(R u84 Z1002 84),(R u101 Z1939 101),(R u121 Z3136 121),Z4154⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1245 57),Z2411,Z3517⟩,⟨Z635,Z1539,(R u101 Z2738 101),Z3969⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4069⟩,⟨Z1064,(R Z2058 u100 100),Z3193,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,(R Z2221 u108 108),Z3263⟩,⟨(R u65 Z424 65),(R (R Z1337 u92 92) u122 122),(R Z2486 u108 108),Z3754⟩,⟨Z704,Z1563,Z2780,Z4015⟩,⟨Z897,(R Z1813 u100 100),(R u57 Z2928 57),(R Z4103 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),Z2325,Z3317⟩,⟨(R u76 Z480 76),(R Z1392 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3904⟩,⟨(R u71 Z751 71),Z1592,Z2800,Z4035⟩,⟨(R Z938 u20 20),(R u37 Z1906 37),(R u121 Z3039 121),Z4129⟩⟩,⟨⟨Z291,(R u84 Z1220 84),Z2370,Z3425⟩,⟨(R u76 Z574 76),Z1527,Z2644,Z3930⟩,⟨(R u76 Z797 76),Z1634,Z2837,(R Z4053 u100 100)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R u121 Z3143 121),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1265 121),Z2420,Z3610⟩,⟨(R Z651 u69 69),Z1543,Z2753,Z3974⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4074⟩,⟨Z1076,(R u121 Z2102 121),(R Z3207 u122 122),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1145 7),(R u60 (R u44 Z2231 44) 60),Z3298⟩,⟨Z440,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3820⟩,⟨(R u7 Z713 7),Z1579,Z2786,Z4020⟩,⟨(R u84 Z903 84),(R u37 Z1885 37),(R u121 Z2937 121),(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1191,Z2339,Z3322⟩,⟨Z509,(R (R Z1470 u30 30) u157 157),Z2590,Z3908⟩,⟨Z772,Z1598,Z2804,Z4039⟩,⟨(R u84 Z947 84),(R u37 Z1911 37),(R u57 Z3106 57),(R Z4135 u106 106)⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z1225 84),(R Z2378 u106 106),Z3472⟩,⟨(R (R u76 Z594 76) u108 108),Z1531,(R u84 Z2677 84),Z3961⟩,⟨(R u76 Z801 76),Z1652,Z2847,Z4057⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z3158,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1274 121),Z2435,Z3644⟩,⟨Z665,Z1547,Z2758,Z4000⟩,⟨Z869,Z1724,Z2890,(R Z4080 u100 100)⟩,⟨Z1103,Z2124,Z3225,Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1121,Z2170,Z3239⟩,⟨(R u1 Z389 1),Z1282,Z2475,Z3668⟩,⟨Z697,Z1555,Z2767,(R Z4005 u100 100)⟩,⟨Z883,Z1734,Z2908,Z4091⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1161 71),(R u37 Z2281 37),Z3306⟩,⟨Z460,Z1379,(R u121 Z2525 121),Z3866⟩,⟨(R u71 Z733 71),Z1584,Z2793,Z4026⟩,⟨Z908,(R u101 Z1892 101),(R u121 Z2942 121),(R Z4113 u100 100)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1209 84),Z2349,Z3382⟩,⟨(R u76 Z525 76),Z1490,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3920⟩,⟨Z787,Z1606,Z2813,Z4044⟩,⟨Z969,(R u101 Z1936 101),(R u57 Z3117 57),Z4142⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1239 57),Z2401,Z3501⟩,⟨Z599,Z1536,(R u37 Z2712 37),Z3966⟩,⟨(R u1 Z814 1),(R Z1657 u92 92),Z2859,Z4064⟩,⟨Z1054,Z2033,Z3186,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1126,(R Z2218 u108 108),Z3260⟩,⟨(R u1 Z398 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2483 u108 108),Z3745⟩,⟨Z701,Z1559,Z2772,Z4011⟩,⟨(R u84 Z892 84),Z1773,(R u57 Z2923 57),Z4096⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1169 71),(R u101 Z2311 101),(R Z3313 u124 124)⟩,⟨Z472,(R Z1389 u92 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u71 Z745 71),Z1589,Z2797,Z4032⟩,⟨Z917,(R u101 Z1899 101),(R u121 Z3036 121),Z4121⟩⟩,⟨⟨Z287,(R u84 Z1215 84),Z2359,Z3388⟩,⟨Z538,Z1497,Z2641,Z3924⟩,⟨Z794,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2833,Z4050⟩,⟨(R u84 Z1008 84),(R u101 Z1940 101),(R u121 Z3137 121),Z4156⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1248 57),Z2414,Z3524⟩,⟨Z637,Z1540,(R u101 Z2740 101),Z3970⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4070 u106 106)⟩,⟨(R Z1072 u69 69),(R Z2060 u100 100),Z3204,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1132 7),(R u44 Z2225 44),Z3292⟩,⟨(R u65 Z430 65),(R (R Z1338 u92 92) u122 122),(R Z2487 u108 108),Z3756⟩,⟨Z705,Z1566,Z2781,Z4017⟩,⟨Z899,(R Z1814 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4104 u100 100)⟩⟩,⟨⟨Z87,(R u71 Z1175 71),Z2329,Z3319⟩,⟨Z483,Z1447,Z2580,Z3905⟩,⟨Z758,Z1594,Z2801,Z4036⟩,⟨(R Z940 u20 20),(R u37 Z1907 37),(R u121 Z3040 121),(R Z4132 u106 106)⟩⟩,⟨⟨Z293,(R u84 Z1221 84),Z2371,Z3427⟩,⟨(R u76 Z577 76),Z1528,Z2645,Z3932⟩,⟨Z798,Z1635,Z2839,Z4054⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R u121 Z3144 121),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1268 121),Z2427,Z3613⟩,⟨Z652,Z1544,Z2754,Z3975⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),Z2886,Z4075⟩,⟨Z1077,(R u121 Z2106 121),(R Z3209 u122 122),Z1077⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1146 7),(R u60 (R u44 Z2235 44) 60),Z3299⟩,⟨Z446,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3823⟩,⟨(R u7 Z714 7),Z1580,Z2788,Z4021⟩,⟨(R u84 Z904 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),(R Z4108 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1196,Z2341,Z3324⟩,⟨Z512,(R (R Z1472 u30 30) u157 157),(R Z2591 u122 122),Z3910⟩,⟨Z774,Z1600,Z2805,Z4040⟩,⟨(R u84 Z948 84),(R u37 Z1913 37),(R u57 Z3110 57),(R Z4136 u106 106)⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z1226 84),(R Z2380 u106 106),Z3475⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1532,(R u84 Z2680 84),Z3962⟩,⟨(R u76 Z802 76),(R Z1653 u92 92),Z2850,Z4059⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1276 121),Z2450,Z3651⟩,⟨Z682,Z1550,Z2762,Z4001⟩,⟨Z871,Z1726,Z2896,(R Z4085 u106 106)⟩,⟨Z1105,(R u44 Z2130 44),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1123,Z2188,Z3257⟩,⟨(R u1 Z392 1),Z1288,Z2476,Z3670⟩,⟨Z698,Z1556,Z2768,Z4007⟩,⟨Z884,Z1757,Z2909,Z4092⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1163 71),(R u37 Z2285 37),Z3310⟩,⟨(R Z462 u12 12),Z1381,(R u121 Z2529 121),Z3868⟩,⟨(R u71 Z736 71),Z1585,Z2794,Z4028⟩,⟨Z909,(R u101 Z1895 101),(R u121 Z2943 121),(R Z4114 u106 106)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1210,Z2351,Z3384⟩,⟨(R u76 Z526 76),Z1494,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3921 u106 106)⟩,⟨Z788,Z1614,Z2815,Z4045⟩,⟨(R u84 Z999 84),(R u101 Z1937 101),(R u57 Z3118 57),Z4145⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1242 57),Z2404,Z3505⟩,⟨Z628,Z1537,(R u37 Z2716 37),Z3967⟩,⟨(R u1 Z817 1),(R Z1658 u92 92),Z2863,Z4066⟩,⟨Z1058,Z2051,Z3188,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1127,(R Z2219 u108 108),Z3261⟩,⟨(R u65 Z415 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2484 u108 108),Z3746⟩,⟨Z702,Z1560,Z2773,Z4012⟩,⟨(R u84 Z894 84),Z1787,(R u57 Z2925 57),Z4099⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1171 71),(R u101 Z2317 101),(R Z3315 u124 124)⟩,⟨(R u76 Z477 76),(R Z1390 u92 92),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3902⟩,⟨(R u71 Z746 71),Z1590,Z2798,Z4033⟩,⟨Z932,(R u101 Z1901 101),(R u121 Z3037 121),Z4125⟩⟩,⟨⟨Z289,Z1217,Z2365,Z3390⟩,⟨Z545,Z1498,Z2642,Z3928⟩,⟨(R u76 Z795 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2834,Z4051⟩,⟨(R u84 Z1012 84),(R u101 Z1941 101),(R u121 Z3138 121),Z4157⟩⟩,⟨⟨Z334,(R u57 Z1250 57),Z2415,Z3545⟩,⟨Z644,Z1541,(R u101 Z2742 101),(R Z3971 u106 106)⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),(R (R Z2883 u64 64) u184 184),Z4071⟩,⟨(R Z1073 u69 69),Z2064,(R Z3205 u122 122),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1135 7),(R u60 (R u44 Z2226 44) 60),Z3293⟩,⟨(R u65 Z431 65),(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),Z3757⟩,⟨(R u7 Z707 7),Z1568,Z2783,Z4018⟩,⟨(R u84 Z901 84),Z1819,(R u121 Z2935 121),(R (R Z4105 u100 100) u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,Z2332,Z3320⟩,⟨(R Z491 u106 106),(R (R Z1468 u30 30) u157 157),(R Z2588 u122 122),Z3906⟩,⟨Z761,Z1595,Z2802,Z4037⟩,⟨(R u84 Z944 84),(R u37 Z1908 37),(R u121 Z3041 121),(R Z4133 u106 106)⟩⟩,⟨⟨(R Z295 u69 69),Z1222,Z2375,Z3469⟩,⟨(R u76 Z583 76),Z1529,Z2646,Z3935⟩,⟨Z799,Z1642,Z2841,Z4055⟩,⟨(R u84 Z1019 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z3149 121),(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1270 121),Z2430,Z3632⟩,⟨Z653,Z1545,Z2755,Z3978⟩,⟨Z859,(R u101 (R u65 Z1704 65) 101),Z2888,Z4077⟩,⟨Z1080,(R u121 Z2109 121),(R Z3210 u122 122),Z1080⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1148 7),(R u60 (R u44 Z2237 44) 60),Z3300⟩,⟨Z450,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3824⟩,⟨(R u7 Z720 7),Z1581,Z2790,(R Z4022 u100 100)⟩,⟨(R u84 Z905 84),(R u101 Z1889 101),(R u121 Z2939 121),(R Z4109 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1197,Z2343,Z3325⟩,⟨(R Z515 u12 12),Z1475,(R Z2592 u122 122),Z3914⟩,⟨Z778,Z1603,Z2806,(R Z4041 u106 106)⟩,⟨(R u84 Z950 84),(R u101 Z1932 101),(R u57 Z3111 57),(R Z4138 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1227 84),(R Z2381 u106 106),Z3488⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z1533,(R u84 Z2686 84),Z3963⟩,⟨(R u76 Z803 76),(R Z1654 u92 92),Z2855,Z4060⟩,⟨Z1023,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1277 121),Z2463,Z3663⟩,⟨Z687,Z1551,Z2764,Z4002⟩,⟨Z873,Z1728,Z2899,(R Z4086 u106 106)⟩,⟨Z1112,(R u44 Z2132 44),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482507 ok2482507)
