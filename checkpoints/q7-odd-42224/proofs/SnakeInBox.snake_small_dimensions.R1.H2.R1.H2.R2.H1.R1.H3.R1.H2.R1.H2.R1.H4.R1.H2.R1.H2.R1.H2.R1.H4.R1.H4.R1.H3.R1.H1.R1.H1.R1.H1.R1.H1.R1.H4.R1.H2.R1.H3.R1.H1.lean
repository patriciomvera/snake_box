import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 141300197630113) (lf 15906717900)) (node (node (lf 112711552966797) (lf 16644522042) (lf 112711552966797) (lf 112711552966797)) (lf 89464347826477860678582308) (lf 14832738501) (lf 3211535)) (node (lf 117108525703317) (lf 3288703017) (lf 53332287332425) (lf 3227973)) (node (lf 10478164982626875768844) (lf 1107989974220161190) (lf 12986944728738600517712) (lf 3375485))) (node (node (node (lf 2483200005) (lf 109962437656616) (lf 2483200005) (lf 2483200005)) (lf 8338730055520019054755) (lf 1613893) (lf 2023603)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 1400875) (lf 6510223433) (lf 3326235)) (node (lf 84022336846697872777953286) (lf 864788446912544912) (lf 1117015867454455960) (lf 3490133)) (node (lf 1302559) (lf 1531963) (lf 9445746396616225063072) (lf 10470088732))) (node (node (node (lf 319495) (lf 123156845821996) (lf 319495) (lf 319495)) (lf 55528357404677) (lf 1646665) (lf 16846119099)) (node (node (lf 1204243) (lf 2031695) (lf 1204243) (lf 1204243)) (lf 11068262641749675245580) (lf 14698586323) (lf 3326251)) (node (lf 84628054252200188107210772) (lf 12282388627) (lf 53332555767837) (lf 3539297)) (node (lf 14966579355) (lf 35738356211759) (lf 1612345847780524070) (lf 13422878792))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 3691372583) (lf 876635) (lf 3187075)) (node (lf 46731190542357) (lf 4228243495) (lf 990910679573217428) (lf 3211577)) (node (lf 972865490711117960) (lf 1499191) (lf 1008927827197264028) (lf 3375473)) (node (lf 53330676293657) (lf 106115691372703) (lf 15638003880) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 1153027620231053472) (lf 202317388120144)) (node (node (lf 1187975) (lf 12885549120) (lf 1187975) (lf 1187975)) (lf 97318121824421) (lf 14832738445) (lf 3490065)) (node (lf 99516339626117) (lf 35737416572945) (lf 123709622493385) (lf 3162443)) (node (lf 86322065875085) (lf 9076653868811560468630) (lf 12986944727638820388896) (lf 3473789))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 55528088969251) (lf 55531042086981) (lf 1859795)) (node (node (lf 5436219409) (lf 2031811) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318609451) (lf 101553310987325458780586000) (lf 3457315)) (node (lf 100615985488019) (lf 3959857203) (lf 12765570287955625000986) (lf 3424599)) (node (lf 6375612447) (lf 105015911211163) (lf 876643) (lf 11543830572))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (lf 99517145063587) (lf 99135754527527676485877828) (lf 3113052)) (node (node (lf 1812127763) (lf 16644735060) (lf 1812127763) (lf 1812127763)) (lf 95119232770189) (lf 51132995625029) (lf 3375413)) (node (lf 88520954929301) (lf 31339638464533) (lf 6241820701) (lf 3457381)) (node (lf 1318945) (lf 34638576148527) (lf 860261) (lf 14228185172))) (node (node (node (lf 6198790635083801870468) (lf 13893025846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059377319) (lf 1925325) (lf 3285391)) (node (lf 29139004465157) (lf 11745452199) (lf 1540282755513466950) (lf 3391803)) (node (lf 10404368998033204142098) (lf 31339772698647) (lf 6510338139) (lf 3482023)) (node (lf 88521357631641) (lf 864796144030826654) (lf 9224444023324234498218) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 16644276252) (lf 1335443) (lf 1335443)) (lf 3422904355) (lf 565315) (lf 1657384043480219696)) (node (node (lf 1433735) (lf 12885721152) (lf 1433735) (lf 1433735)) (lf 128104447402121) (lf 1712335) (lf 3375385)) (node (lf 7822122132367603810436) (lf 91880723694654925561987088) (lf 119311307448473) (lf 3342667)) (node (lf 121506840682645) (lf 35737953558569) (lf 123709890896033) (lf 3383707))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 117111747322053) (lf 141303956300009)) (node (node (lf 14026940557) (lf 123158724870216) (lf 14026940557) (lf 14026940557)) (lf 129204361732267) (lf 941365585509941392) (lf 3309863)) (node (lf 1253401) (lf 3691405347) (lf 14967070875) (lf 3359067)) (node (lf 4228112407) (lf 1126004372998078618) (lf 57731139018789) (lf 12214919222))) (node (node (node (lf 22541666230281) (lf 12080242740) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063557) (lf 119310502109321) (lf 3129406)) (node (lf 10403111059) (lf 1062946280693907620) (lf 12544200349672429731860) (lf 3506485)) (node (lf 119307817394327) (lf 1387137825643986964) (lf 123709890977949) (lf 3408231)) (node (lf 53330676293663) (lf 4228341791) (lf 860201) (lf 1106020))) (node (node (node (lf 1155085) (lf 16644489270) (lf 1155085) (lf 1155085)) (lf 819750800901554310) (lf 1053962173398220994) (lf 3449251)) (node (lf 86321931657363) (lf 8781505959783715651750) (lf 1540282755110715414) (lf 3309887)) (node (lf 102814874558611) (lf 11437260579666835849238) (lf 778331) (lf 3424627)) (node (lf 123708011454623) (lf 35738356228129) (lf 7315742821) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 102265856147496) (lf 1089541) (lf 1089541)) (lf 15235063971) (lf 1614019) (lf 203416228479026)) (node (node (lf 1140957193) (lf 1695939) (lf 1140957193) (lf 1140957193)) (lf 8560081976655523119240) (lf 1712209) (lf 3522841)) (node (lf 30238247673875) (lf 106114751766697) (lf 136904298930329) (lf 3375445)) (node (lf 990879889489084564) (lf 35737953542169) (lf 9445746397716005191888) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 13087637548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894308389) (lf 918844288368394372) (lf 140754200477912)) (node (node (lf 11879587985) (lf 15033172047) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 6107603027) (lf 3457321)) (node (lf 18143619768329) (lf 12148170915) (lf 6241869909) (lf 3408225)) (node (lf 10805829783) (lf 1564735) (lf 13134568224772871192612) (lf 1597447))) (node (node (node (lf 110510650499205) (lf 12080414772) (lf 110510650499205) (lf 110510650499205)) (lf 2751782947) (lf 7969930299079227113608) (lf 17249009888)) (node (lf 46730922074131) (lf 1062946280693858444) (lf 121510330785989) (lf 3424567)) (node (lf 7969714099905612644488) (lf 12148162708) (lf 123709890863261) (lf 3539303)) (node (lf 53328528777233) (lf 106115691405495) (lf 57731139051561) (lf 92369177608216))) (node (node (node (lf 9887797112474236461060) (lf 13893058618) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 22542605918217) (lf 14027432133) (lf 3383707)) (node (lf 117108525670547) (lf 35737416622121) (lf 5973385241) (lf 3440961)) (node (lf 981871590655615122) (lf 135802505322663) (lf 53332690051153) (lf 3252619)) (node (lf 106113677893777) (lf 11806208975238511067168) (lf 893005) (lf 94568469331996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 106115624206496) (lf 16040935630)) (node (node (lf 918820095555379332) (lf 12885450816) (lf 918820095555379332) (lf 918820095555379332)) (lf 89464347826474012186542088) (lf 15906480325) (lf 3244303)) (node (lf 99516071190661) (lf 35737416605713) (lf 53332287332377) (lf 3375433)) (node (lf 88521223397525) (lf 1107989974220161174) (lf 12986944728738600517664) (lf 3391869))) (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 55530505183301) (lf 2056419)) (node (node (lf 5435957257) (lf 819267) (lf 5435957257) (lf 5435957257)) (lf 58826892337187) (lf 53331750363153) (lf 3522845)) (node (lf 87421443301523) (lf 864788446912512144) (lf 6376104027) (lf 3539285)) (node (lf 2214846491) (lf 1414164371814629418) (lf 827491) (lf 11274616839))) (node (node (node (lf 581639) (lf 11543543852) (lf 581639) (lf 581639)) (lf 55528894275589) (lf 44535120453701) (lf 138004414546106)) (node (node (lf 1543675923) (lf 2031823) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786292772) (lf 14295916691) (lf 3457325)) (node (lf 84628054252196339615170568) (lf 12550824099) (lf 6510321741) (lf 3375461)) (node (lf 12819095703) (lf 4362592311) (lf 196819561267238) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 3195139)) (node (lf 29138736029701) (lf 11879702699) (lf 972894631594852500) (lf 3277113)) (node (lf 1269787) (lf 31339772796967) (lf 995415378645057692) (lf 3408241)) (node (lf 53330676293649) (lf 105015911309487) (lf 1925227) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 2617548835) (lf 1153027620231053472) (lf 202317388120112)) (node (node (lf 1302673) (lf 13893107776) (lf 1302673) (lf 1302673)) (lf 92919941079177) (lf 15906480269) (lf 3178773)) (node (lf 117108525670533) (lf 4362477609) (lf 136904298930389) (lf 3195211)) (node (lf 121506572230805) (lf 35737953558581) (lf 141302345474265) (lf 3506557))) (node (node (node (lf 13221568645) (lf 11275108392) (lf 13221568645) (lf 13221568645)) (lf 29140078338083) (lf 55531042021381) (lf 1728691)) (node (node (lf 82209907429036952849055752) (lf 13422420040) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10994736881380318601250) (lf 123709085556881) (lf 3178789)) (node (lf 711652314142883974) (lf 3557187619) (lf 14967087323) (lf 3473751)) (node (lf 2080595991) (lf 138001528610971) (lf 811043) (lf 12080021511))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (lf 99517413499043) (lf 99135754527523827993837576) (lf 25502253148)) (node (node (lf 3422773267) (lf 15033204832) (lf 3422773267) (lf 3422773267)) (lf 97318390243469) (lf 51133264076869) (lf 3391797)) (node (lf 84122774184073) (lf 1387139475112869924) (lf 6241755165) (lf 3506533)) (node (lf 35736342749213) (lf 34638576148511) (lf 7047258185) (lf 15033171975))) (node (node (node (lf 7379382255801213173892) (lf 116560447045686) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100617059360931) (lf 1794243) (lf 3293443)) (node (lf 46732801187861) (lf 12819226795) (lf 1540282755513466902) (lf 3440955)) (node (lf 10404369013426501148690) (lf 11437260579666835947558) (lf 6510338139) (lf 3539313)) (node (lf 106113677910173) (lf 860289795624386718) (lf 1941613) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 94569274638376) (lf 1597587) (lf 1597587)) (lf 87650737709102135901454371) (lf 581699) (lf 811091)) (node (node (lf 1433759) (lf 16644571200) (lf 1433759) (lf 1433759)) (lf 128104447385737) (lf 1695943) (lf 3408153)) (node (lf 7822230218758660702340) (lf 97318524526761) (lf 136903762026649) (lf 3178833)) (node (lf 121506840682637) (lf 35737953558553) (lf 141302345474209) (lf 3408255))) (node (node (node (lf 11074183301) (lf 102266124582956) (lf 11074183301) (lf 11074183301)) (lf 24741763391493) (lf 117111478853765) (lf 136905775456473)) (node (node (lf 10805715081) (lf 13422592072) (lf 10805715081) (lf 10805715081)) (lf 102815948431523) (lf 1008921229322190992) (lf 3375401)) (node (lf 18143619768341) (lf 3691405331) (lf 14698569883) (lf 3277149)) (node (lf 6375596055) (lf 1126004372998013082) (lf 13134568226422340206660) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 13893009460) (lf 40134926082057) (lf 40134926082057)) (lf 99517413499013) (lf 128106595131529) (lf 25636356158)) (node (lf 7748434236364146507923) (lf 8707655931444491223180) (lf 12544182333624451366932) (lf 3522869)) (node (lf 119307280507017) (lf 1387139475112755220) (lf 121510733455517) (lf 3424615)) (node (lf 35736342732825) (lf 4228309039) (lf 7047028777) (lf 2031623))) (node (node (node (lf 24740957921293) (lf 105565599039546) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 1679437) (lf 3482023)) (node (lf 99516071190675) (lf 1450033) (lf 1777753) (lf 3350935)) (node (lf 120409073885339) (lf 105015642841255) (lf 778271) (lf 3473779)) (node (lf 88521223381137) (lf 1441187619047669808) (lf 7315742765) (lf 10201366552)))) (node (node (node (node (lf 872488965) (lf 105564391079976) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 1630403) (lf 2056439)) (node (node (lf 2214731789) (lf 14227767363) (lf 2214731789) (lf 2214731789)) (lf 1044928033423917192) (lf 53331750395977) (lf 3195163)) (node (lf 30238650343447) (lf 97318390276241) (lf 136903761928345) (lf 3391829)) (node (lf 990879889489084556) (lf 31339638497305) (lf 8302034753247350751392) (lf 3539327))) (node (node (node (lf 1105927) (lf 109962706092076) (lf 1105927) (lf 1105927)) (lf 55528088969221) (lf 954875284410613892) (lf 136905708339416)) (node (node (lf 14027071633) (lf 15034081376) (lf 14027071633) (lf 14027071633)) (lf 1053937981860438178) (lf 5704933395) (lf 3522857)) (node (lf 31338296188951) (lf 12148170899) (lf 6241869853) (lf 3440993)) (node (lf 12819112095) (lf 35738356244527) (lf 13134568226422339960868) (lf 1105987))) (node (node (node (lf 92919001325701) (lf 16644472884) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 8560262138234951729288) (lf 17249009856)) (node (lf 29139004465171) (lf 3288719399) (lf 117112149942421) (lf 3473719)) (node (lf 972865490711134356) (lf 99517749035156) (lf 121510330736797) (lf 3359083)) (node (lf 53330676293661) (lf 106115691405487) (lf 7047028777) (lf 94568200896536))) (node (node (node (lf 86321394720901) (lf 116560715481146) (lf 86321394720901) (lf 86321394720901)) (lf 31339370061863) (lf 14832771277) (lf 3178761)) (node (lf 117110136283283) (lf 3288719401) (lf 6510288969) (lf 3506497)) (node (lf 981886983952621714) (lf 135802505322647) (lf 53332690051105) (lf 3449251)) (node (lf 123708011454621) (lf 1441187618644951072) (lf 892973) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 140750441922736) (lf 16040706222)) (node (node (lf 918828891648401540) (lf 13087801408) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347826477860678582280) (lf 13758931085) (lf 3260687)) (node (lf 117108257235077) (lf 4362477613) (lf 48933972287513) (lf 3408201)) (node (lf 88521223397517) (lf 1107986125593821334) (lf 12986944728738600452128) (lf 3416479))) (node (node (node (lf 9463472261) (lf 13892911144) (lf 9463472261) (lf 9463472261)) (lf 24741763391523) (lf 55531042054213) (lf 2056403)) (node (node (lf 3288604689) (lf 1597540) (lf 3288604689) (lf 3288604689)) (lf 10994520702001000833058) (lf 5436416017) (lf 3178785)) (node (lf 100615582834835) (lf 1466419) (lf 6241869851) (lf 3359063)) (node (lf 2214846487) (lf 1414164371814629402) (lf 7181475939) (lf 11275395112))) (node (node (node (lf 1122439) (lf 16644407340) (lf 1122439) (lf 1122439)) (lf 88255274378863047984037892) (lf 40136939708425) (lf 25502253148)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 11068532859376786243596) (lf 14698569875) (lf 3522861)) (node (lf 84628054252200188107210760) (lf 12550824083) (lf 6510321693) (lf 3391845)) (node (lf 14966579351) (lf 4362592303) (lf 196819158614054) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196643) (lf 1679555) (lf 3227907)) (node (lf 46730922074117) (lf 11879702695) (lf 990909030104334484) (lf 3326265)) (node (lf 32437673631771) (lf 34638441930791) (lf 1008927826794610844) (lf 3441009)) (node (lf 87046200935750735069642768) (lf 105015911309471) (lf 7315742763) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 140750441808032) (lf 202317387923504)) (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 663631) (lf 3211543)) (node (lf 117110136348821) (lf 3288670225) (lf 123709622493337) (lf 3244363)) (node (lf 121506572230797) (lf 31339772813353) (lf 123709890961569) (lf 3539325))) (node (node (node (lf 10000375941) (lf 16644374568) (lf 10000375941) (lf 10000375941)) (lf 55528357404707) (lf 97926090784102505085681668) (lf 1126035161941164210)) (node (node (lf 9731940489) (lf 13893173320) (lf 9731940489) (lf 9731940489)) (lf 96218878664867) (lf 123709085524113) (lf 3211559)) (node (lf 819742003801809030) (lf 3557187603) (lf 16846135515) (lf 3490135)) (node (lf 4228112411) (lf 855786745484361882) (lf 15772442787) (lf 12080701492))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 99517413531813) (lf 128107132035269) (lf 25502253148)) (node (node (lf 10134659219) (lf 16644833376) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 51132995510293) (lf 3424565)) (node (lf 119307280507029) (lf 1387139475112869908) (lf 105180088500219139439820828) (lf 3539301)) (node (lf 35736342749209) (lf 4228341815) (lf 7047258153) (lf 15033491552))) (node (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 783718705347707014) (lf 1925315) (lf 3350935)) (node (lf 46732801122309) (lf 12819226791) (lf 1540279456575832086) (lf 3522875)) (node (lf 87421711769747) (lf 11437260579666835947542) (lf 794719) (lf 3359091)) (node (lf 106113677910169) (lf 1581121) (lf 7315742821) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 98967321215016) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 680003) (lf 811059)) (node (node (lf 927837191354318982) (lf 13422362691) (lf 927837191354318982) (lf 927837191354318982)) (lf 792726454291169416) (lf 1827023) (lf 3424537)) (node (lf 7822230220957683957892) (lf 106114751783085) (lf 136904298930377) (lf 3244369)) (node (lf 720662262378037388) (lf 31339772715033) (lf 141302345441441) (lf 3441023))) (node (node (node (lf 13221666949) (lf 105564659515436) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 117111747289221) (lf 141303956185305)) (node (node (lf 11879456905) (lf 16644636744) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 1728595) (lf 3408169)) (node (lf 13745439023113) (lf 12282405043) (lf 1810525) (lf 3318163)) (node (lf 6375858207) (lf 1126002723126591642) (lf 13134568226422340206628) (lf 12885426183))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1368103) (lf 128107132035209) (lf 25636356158)) (node (lf 1220629) (lf 1062946280693907596) (lf 12544200348022960848916) (lf 3359031)) (node (lf 88520954912905) (lf 99517816152213) (lf 123709890928845) (lf 3457383)) (node (lf 53328528777241) (lf 4228309023) (lf 7047258185) (lf 2031751))) (node (node (node (lf 24740957888517) (lf 13087752250) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663461) (lf 5436448837) (lf 3514795)) (node (lf 117108257235091) (lf 35737416622125) (lf 6510288981) (lf 3375425)) (node (lf 102815008776339) (lf 105015642841239) (lf 122610177917086) (lf 3506547)) (node (lf 106113677893785) (lf 1441187619047669792) (lf 893029) (lf 16644243480)))) (node (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 12013854883) (lf 1728707) (lf 2023651)) (node (node (lf 3288473613) (lf 14228676692) (lf 3288473613) (lf 3288473613)) (lf 1044931881915957384) (lf 5436448841) (lf 3244315)) (node (lf 3691192343) (lf 106114751766673) (lf 1117015867454554312) (lf 3424597)) (node (lf 990878240020267148) (lf 35737953443865) (lf 9445746397716005191840) (lf 10201653272))) (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 29140078338053) (lf 598087) (lf 140754200363224)) (node (node (lf 14027202705) (lf 819279) (lf 14027202705) (lf 14027202705)) (lf 1417261) (lf 745555) (lf 3195179)) (node (lf 31338296188949) (lf 12550856883) (lf 53332555767885) (lf 3490145)) (node (lf 10671579287) (lf 35738356244511) (lf 196819561496646) (lf 1597575))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 3691323431) (lf 8560262142083443769480) (lf 17248813248)) (node (lf 46732801122323) (lf 4228259887) (lf 121510599237781) (lf 3506487)) (node (lf 972861642219094152) (lf 99517749035156) (lf 1008927827197329612) (lf 3457387)) (node (lf 35736342700049) (lf 106115691405471) (lf 136904835670185) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 15906513101) (lf 3178765)) (node (lf 86321931657349) (lf 4362477615) (lf 6510288921) (lf 3522881)) (node (lf 1286173) (lf 135801968320663) (lf 53332690018385) (lf 3187075)) (node (lf 106113677861009) (lf 141300197744817) (lf 7315693645) (lf 100066027552796))))) (node (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 140750441922720) (lf 7315529777)) (node (node (lf 9961593105864873607174) (lf 109964048269376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 89464347826477860678565896) (lf 15906611405) (lf 3326223)) (node (lf 117110136316053) (lf 3288702993) (lf 53332287234073) (lf 3490121)) (node (lf 121506840682651) (lf 1107989974220062870) (lf 12986944728738332016672) (lf 3441021))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 29139809902627) (lf 55530236715013) (lf 2056371)) (node (node (lf 5436088337) (lf 2031683) (lf 5436088337) (lf 5436088337)) (lf 10994736874783114616866) (lf 6510223377) (lf 3211553)) (node (lf 100615985504407) (lf 3691421747) (lf 6376087579) (lf 3408215)) (node (lf 4228128799) (lf 1414162721943142426) (lf 6778806307) (lf 11543085063))) (node (node (node (lf 1237127) (lf 100067638165556) (lf 1237127) (lf 1237127)) (lf 95119098552483) (lf 44535120453641) (lf 3113068)) (node (node (lf 3422724115) (lf 14227898452) (lf 3422724115) (lf 3422724115)) (lf 97318390292645) (lf 1744981) (lf 3178801)) (node (lf 84628054252200188107194376) (lf 1482805) (lf 6241820749) (lf 3424613)) (node (lf 14966841503) (lf 4362592287) (lf 1908841) (lf 14227767303))) (node (node (node (lf 110512261243017) (lf 12214460470) (lf 110512261243017) (lf 110512261243017)) (lf 100616656707747) (lf 1794253) (lf 3252619)) (node (lf 46732801155093) (lf 12819243183) (lf 990910679573102740) (lf 3359035)) (node (lf 50029725442067) (lf 34638441930775) (lf 1826911) (lf 3457393)) (node (lf 87046201075363972919820304) (lf 864796144299262110) (lf 1630362445917470762) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 10469802012) (lf 1335431) (lf 1335431)) (lf 6644097059) (lf 1597507) (lf 202317119488048)) (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (lf 97318121824393) (lf 778319) (lf 3277079)) (node (lf 117110136283269) (lf 4362477585) (lf 136903762026697) (lf 3260747)) (node (lf 88521223348365) (lf 31339772813337) (lf 141302345474257) (lf 3359103))) (node (node (node (lf 11074117765) (lf 98967589650476) (lf 11074117765) (lf 11074117765)) (lf 55528894275619) (lf 97926681079912863791333380) (lf 16712130743)) (node (node (lf 10805715085) (lf 116561655005256) (lf 10805715085) (lf 10805715085)) (lf 102816082665643) (lf 1008921229322191048) (lf 3227943)) (node (lf 819742003734659206) (lf 3959873587) (lf 14832853147) (lf 3539287)) (node (lf 6375596059) (lf 1126004372998078634) (lf 55531981545509) (lf 12214255623))) (node (node (node (lf 22541666164741) (lf 109963242962996) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 128107668906181) (lf 3129438)) (node (node (lf 10403094675) (lf 2031716) (lf 10403094675) (lf 10403094675)) (lf 792728653582860428) (lf 12544200349672429731908) (lf 3473717)) (node (lf 88520954929289) (lf 11363446580124630417428) (lf 123709890978005) (lf 3359079)) (node (lf 53328528793625) (lf 4228341807) (lf 860233) (lf 819207))) (node (node (node (lf 7379454317793297612932) (lf 12214632502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 819750800968704134) (lf 1925339) (lf 3416479)) (node (lf 83418980732527781374738436) (lf 16040583343) (lf 1540282755513368598) (lf 3277119)) (node (lf 102815008792731) (lf 11437233557518980268054) (lf 6510338079) (lf 3391859)) (node (lf 123705863954585) (lf 35738356228145) (lf 893035) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 100066832859176) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 811075) (lf 679987)) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (lf 1044931881915957412) (lf 1958095) (lf 3490073)) (node (lf 1237015) (lf 106114751783081) (lf 123709622395033) (lf 3342673)) (node (lf 8117288054694580748428) (lf 35737953542185) (lf 141302345375905) (lf 3473791))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 954875284611965122) (lf 140754200477928)) (node (node (lf 14026940553) (lf 14228774996) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 696403) (lf 3424553)) (node (lf 31337759301653) (lf 12550840499) (lf 6510321755) (lf 3375457)) (node (lf 10805829787) (lf 9224227823600260169882) (lf 13134550210374361710628) (lf 12886007872))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 8560262142083443769540) (lf 141303956119745)) (node (lf 29138736029715) (lf 1062944631225090188) (lf 12544200349672429617172) (lf 3408183)) (node (lf 720660063086346376) (lf 12148162724) (lf 123709890928797) (lf 3506535)) (node (lf 35736342732817) (lf 96111964126363120197550110) (lf 7047258153) (lf 85772107743256))) (node (node (node (lf 42334217805837) (lf 109963645616186) (lf 42334217805837) (lf 42334217805837)) (lf 31338833174565) (lf 7315628109) (lf 3547567)) (node (lf 99516339626131) (lf 3288719405) (lf 5973385289) (lf 3408193)) (node (lf 120409073868947) (lf 105015642742935) (lf 1843297) (lf 3539315)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 7315693613) (lf 92369446043676)))) (node (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (lf 15235080355) (lf 1859779) (lf 2023635)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 1044931881915941000) (lf 6510223437) (lf 3293467)) (node (lf 3691175955) (lf 106114751733905) (lf 1008925627771322520) (lf 3473749)) (node (lf 990879889489035404) (lf 11511025036863824265240) (lf 9445746397715736690848) (lf 10469212167))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (lf 55528894341157) (lf 113263053914246) (lf 16846250171)) (node (node (lf 7674638256168252833928) (lf 1695844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055131685) (lf 679955) (lf 3309867)) (node (lf 84628054144109948558278664) (lf 12282388643) (lf 6510321749) (lf 3514795)) (node (lf 12819095707) (lf 4362592315) (lf 196819561496614) (lf 13422362631))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 3691307043) (lf 8560262142083443753096) (lf 3162371)) (node (lf 29139004497941) (lf 3154468903) (lf 990910679573217476) (lf 3522871)) (node (lf 972865490711134344) (lf 12148048020) (lf 1008927827197329564) (lf 3285391)) (node (lf 53328528744465) (lf 106115691372719) (lf 16644907208) (lf 100065759117336))) (node (node (node (lf 95118293049477) (lf 12483067962) (lf 95118293049477) (lf 95118293049477)) (lf 31339370061861) (lf 14027432077) (lf 3162383)) (node (lf 99516339658901) (lf 35737416605737) (lf 5973286937) (lf 3547567)) (node (lf 10478164982626875818004) (lf 855784546461073558) (lf 53332555735073) (lf 3219847)) (node (lf 123705863905425) (lf 141300197744801) (lf 7315693613) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f61bf828b06b527f653889fd0c9129ee315835c94f318543258a77853216d253ac4b709ee109426989af0b6529ce28d85dd00ce116a471c5a90b56238a538c53f09a129be08d811911d929b611c8a6b864e0d3a534c39906a528b62128a2c94cf0d3c532c61709a1268639286b28d73268435c4a638c9629864fe84d094bf09541424a5d8c8e296e4a5861094b3099c4ac4a57823a0db252ac1f9136126a621e85c08d8f0c7418a809486230c4436380868e93191414cc2990e911a5e4d486968d3317d432346958ef61a5233bc6770d311a06340808694a71b2c0a34a51887a293e2d185bc949b041c1ac4a4b91d60d4246fc10d06b119e633c811d11bd292637c86d9145d291e04082d68ce719cc35c4a458dfa0fda521c3b9080d290606683588d6f1dec35b470d8e1a118a493c1d307e91c6e493871a947f16ec4bcc7450d691db62d184b709a625e438c87910ed928f62bd8140947710942ea85ba946703445194a398b4617dc2da4a37884a262a399c0e709a5053e0a782948e1f099c1c0423384660a1a334c73308c619a43874a3581020b62519c1bd02f528c639f869691df23bc34a46718d9a19c43c3864a92370cd41c241ef83de246a517c25d06d528b62d185b29457023418e83eb081528a647d83f2944f15b4512c53f0ca6288e4ed8648943f173412e8280876f18b41db84c1143d28861d783ad0c82287e0de8178943b09742e9828292a707844a986469437039c1a947258f221c9250cc0cf142f14bc0bc46ef8d0a1d7c377468b81720252077c00301de197c3be868a942b0f0c1f9492392461b9a384c10509c51986330870908c5284e194834a9423168c2da4a0f8efe198a506c32906a2282e483864694131dec3c348d58786174446a4a07896e13aa502c5a30b7d280e42d8239119d28060fa81f7111d27fe30d863a93fb1e1c38ec77b0e39165e0dc859693d70c644f549fb879a0db24fac9f5012a27e60b783e5076127d615789f493ef12e429c84d492e305c44b8470b8e16118a4fac3e3075d27ce46889f1939e1f7a4f7c50f0c7527b619a83588cdf19bc38d84d293d7091c14a49e985660ed24f3c33d02de0f944e1466d8cda1c424d8c3db136127962b6865293c70c4c04a49e18ada1e3e33c878f0ca5277e13483e306fd0b162ee897a85831444080815885570b0416285e50555161629385250b0927761f0840293b725043c0495f853a085414f45898a7e16223a7c95f0e9d27661ec838293af17744e749d584d202524e8c51313a1274e49084d293a304040ae49cf8c5e18ea21fc04b087d2736125835c93970fec4c0c98106a527262ff8646938f23cc2db49bd937a26424e2c62106ad165e2cb820493870e0c4e0c61b07611b0e16286c30c8d0a663b4878884cb091c1898265053126fe133833f070926f622e845b086212ca4ddc2010a32057a4dcc017136f106420d845a936b23ac2db49b3859e0b44245808293630f7404a49af8e921da438f49a384d2268c1ef89ad8c420e1a4d5c267067e0dfa4d4c73f0f15269e17389a5837602524d1c3df06fd268633986ce933f1244249845c8d4719dc35146c38f121da4361499d862e02524cdc7630e8b1e143a2499984920d5a4cbc33906ad265619c824b06ad264e26084e09323117422d84790875263e338873a931b15140c0498b896e134a4c4c5490c95261e2d185b68d371dfc34d4985867603cc1ac48ff91fe1d124c1c319049a0a524c0c8dd0ded25fe28880f502b91af63bf86bc8b73168c2dc497d866e0d5a4bdc51b0c79227644e801692f312dc30c49778a36145c46649758f9222dc04a49738a36144446449718986034a3a3c77b0e8d21d643a87b3002d25be4488201119525b64a283f292d718bc31c49698c9e259e4a0873692cb0cec1ac49638ada13aa4b0c62106b1257e3c8876092bb0f34329495b810e118c340877f0e1525661c08385038604aa4abc62106b525562ab84e092a723ec1fd473d8e7e1cf24a8c5130c75253e2c187838f061e1439c494d87860fd24a5c8f90ec525264a08760928f0cec07d8358928b1944496c92d0f1d1d4e3bd87528dbf19dc36f49438e8625063c8878e927f043c1af493d8ea61dec3ca493b866a0e0a49cc56d0b0524de0e983fa926b1e5436cc77b0db124ce27589318f2a24be3bd8728925b1e4437a492b8ab2154423846d38cee1b4a494c1430d971b2c493c7850d25249630c86490eda248e3c88780924319d4368491f81ea130c270491d8a92192248dc1ff012919ee3b6861880ab021c02a867f0efa19ea48cc10d06b9245e2df861506dd245629a8644922701f416c4687810e19b434349118a8a160a487c23f0695243606a8358921708e41a549098652192c1a6890791c21e1a33ac6750e412416194834c920712dc268490191f60fd247fc7850ded23f61fa864911f71bdc47cc7850f0523de289863891eb16fc479c74311e31e443a746d58f221b52477c77b0df123b600180870cc61dfc340466780061996333866491d71b3c474c7690e91239e193834c8dfb19dc37e48e58f0a1c6a471c00308c619943bc870c91c319c436648df8daa0db246ec7850d951b1e33f877d0d8d236e126835691b30ea416a48d790ee21fc43d8425099d11b6236801691ab09741c885bf0c2a0daa469c2610b7d23461c583930fb9) (q (ReplayFast.packedGroup 6 0x70c58ac0cd02552c4e0f081d310192c4643480150016004c3b94afd8bee2bf2587c0f70ee12c3628180e10a821342585c2ed04d92c2619a8356960f193c49884e8960b10942db4b03877e25b2580c3bf15ff0c2c4b64afd8b6a2bee3a287630c1528f608e84b70a061b243688725146219d421f8a3d09a12be63cd86df145d2b661e68ad8959f002c5674af78ad615bc4ad4af580a6176c1434ad9872a2b62579c0150026002c3b74af1865e295c577c6d90f2a2792576cae914ad2bae3ca865095d324d43284ae7821203dc3ba4ae581ce0d3251dc5f714752b8e19d8ae181ee0d6256fc945124d1afe00186bf054d2b76111835695b70c2c1fc4ad9865e295a56bc2ff07e52b564a0865093c3278437a4ad3802a004c3b44ad18a82076c49c4acd84b62b32567c01500261dd2566c25713f52b2e08e81430d221b5449d4ac989ea1fc2563c8ef028d292652483f2956f06f4068812e955b01f41674a6f8c4a1382515c89f11721f2c47649c185fa17bc4ad48a986360c4c55b48a5867a0acc1238267044218741c28381024e0f8c04a806106360a52091c0f5024a048c0ab859700c20252450c3d9113a100c18a86c7024e226244ec3190805226619e837f0706186c1d782b304d919b6159866d0029225e1a2852d0ab605c4009863f0761221625680be90c70c9c3bf834d11ba1b5a426c345068611aa41cc32b065a199a40fc81f09120b5424284e4903f121c24184e4900b05bc1f283ac8f7b0c5418e87bc8fcf18844e047c58bea20aa091c3450986048c0ba80d28f7b26c404a816f075905de297864102ee1ee61a183b48f43189427147918c5613923c2c7f70472203a3bfc32706d91df6193836a82ef19042358177068a0ed20bbc17708d51dee1dc89e48d571064272465f8062020a122c65f0cce1aac38685fd0489106e249841a802f1f3400b47778f3a1dda3bac7d50ee91dce3d887728ee31edc3b8476f8f5a1dba3bcc7c911391da63d087688ecf1f443b3475d8f4a1d7239fc7a90e7d1cd63e0873488e31f1423846f380761bca207c7bb081d1c2e3e2870a88e31ef42384015802a11c2005c00b08e1004e0098470802f228400b47778fce005a3bac8a9002d1dce43180168ee3221400b476f909a005a3b4c805002d1d9e45280168ebb207c00b473f9072005a39ac897002d1c2e44c80168de71ee400b446b88d6005a207c40f002d107620e801688cb119400b44198832005a20fc41f002d1b9637986e48d431bcc35040038e6a000a34fc7350d3d1abe3bc86ae8dff1dfc38546638efe198a043c77d010d1aee37f86ba8d8b1bfc36246898ef61a22341c7850d051ba63c286e881571cfc055472d8e7e1cb2383c73f0e0d19fe3b4867e84271da4109475b8ed21d9a3aac7690ea9179e3c885e68a531e4429446198ee61862398c7750c311aa63bb86188d131dc430c46838ede18622f3c75b0bcd19fe3ae85e68a531cc429442138d52084a055c6890155021e33f80868cd71a0c04340038cd6000a4dec4fb155926de4db89bc93f700fc53749f5811628aa4efc33d13e9238e20b88e2932326dc4c84055807a015221fc4f9158d106e20d843e93870cf44e1492b904a24aa2cbc33d13bd02ee05d8596939b0ce44e6493b865e27ea131c04104c5048601f8120885f1044217442d882210b2254c48d0951180e317893a80db0114036406b808a01aa258c491096112ce24884b2895f1244257412b808e04aa097c047025d04b6023812c84df0124137426d809209b2138c04904e110de20c84368873106421c4497892e180a302c4970c0915d624a857480df01140374a8f808a2a3a034c04500d128660c58a18958f12dc08e84ea87670ecc0434a0f8006283c346475f8a921d7a342c32d065608dc33342fb8ca2182c17d864f0c1606d4186868507ad198e331800280af015c14a4ac5854217ac1684ac380c227aa560c78d074a1bb637f86ec8dcf1e4437349a78172269a360c31b012919ee3c8867a8d3b0acc1d7466d8c7e0eba332c1690006199434e4463854e118c33686c0957f29941a64489890e122416a4abd8c922aee4838352957329843244ab79412025419e804700920dfa504c87914112ad6033816095670cf431f82b5075d2ac60bc83b0955f15cc2b8895a8d4b1a940434aad8b02110c27446a58cfe1df43524a95811a022c1f5475f81d62a52377c4950922167a342c6ef010d0ece3af8684875b0ecc31383ac955708e44214aa9864e28ba296c52d0a5e0ec2553c56d10f92a961938a948877106421d4aa3896e298a4eac3830702049c4ea4aa183ea08042af4a9f8066045254ec0fd02c12a6e1f083df01292a6611f8231105524ae40f892b0fed267618f899c952f018405f4565896e13b22afc56508ce157a54ac6cd069928263d980948d9b1b3450486489527091c15982ce9523019414e498f86520d422b4c4bd0ad213a232fc77d0cbe000a380c7790e011ca616d860a88bf146c2ee806708bd1c86390873f02ab1e2c32240b38b06263c39440698166009c0aa8068951f02cc013815500d52a36478878092430d3449084d09517151432447118e22118a544c33706b92a1e32e8638943f051447783fa92f3168c2e68a1f12f216d2542c1470d960d32541c32706dd2a0630f84de94ff155c28484e6934b0e141c182ed1349) (ReplayFast.packedGroup 6 0x17fc630c5a30c8e1e1c3a38c5f8b9216d262ec64718b72b543c048ff91fe0fda62cc5f10c8d301e603873894bb17d42ea8a5c98af17d44edc9db0c8d3156628887e98a7194449e85c298a317d45288a8d0c8d313e0618120937b12dc43e853f154e19243c087870f161c9438e873d137a133a3c1c6450f061602626c5350a8a138408087fe949f17245274c4b8b922812624c877188f30bc43f86470f0223c42e38a509777177443f8bbb103131162bb865c9887177427f887698832d541fa4c3f8a6a192261ec9430c9d30de61b8c3b967a21f261cc10d09c130de32b8c3596621012619c8f91863191c617c5f510fd30b628a863a985718bc5f949018c8e0f0c4804c29884216ca613c8f90c911d5e3ab84ee984b1b1c2024c238942161a610c7410dfa0fea499c7950ca919f61c083850772045c4998654810f041c4f64079810e19f403c4c1f967e1d8260ec4b709d1306e1e282fd07f1306607f8358982f184c2de4c15820a138c015815c8e1310cc3844c13823a304627e8a570c2e13aa607c87d0c5e2174606c3c318152c9611c8b24981727845b54c098bee182a485c3271215301e47284d0980b16d4111823916122122601c8770b46128421e874f8c121d3c2de4c018b7a1d4c5ffc79516792ff60fc831f08192fee2a084b709a213a45fcc8e50e4d04d62e5813494eb039c43141358b4612dc27b8135084a14d42d98449935e133a09ac4f7087a12dc2d1842514ea16cc3a1874b0e4a1c1c27684e90892112c2b38499026a166428c87e093a7039c4e94bf7861628525fac4b7098e21dc27b88d694930c2c1e18a4897e7142c31c4bf1887a2c1a5f7c5d104ba0dbc5e485be97db0ce452c4beb83aa050236ec43d0db92fa61e1885c8eaf1cb43ab4be796722cf25f2c251049221d25f1c39d06162bd25f0c62b09c12f7e0e883f4948b07245224bdd8bba18ea530c0e10a92298448e4bdb860a17ec1fb8bd991f6191a587cb0f10692d16579839716892b1e07189cb07f6007456342bb85d20aea5ebc243069d1a761a1869c97ab0d140b883b08577086c15d4bd3864e0f0c1b64bd1884a168c21e898b174a1c625e7c24d12f92cd61268b0893b30cf44ec49d3873608e459a86150c26274c1a74b3584722cd25e6c8e517152f2e2ab810109c128be12e8a2f0b862f263aa86da978f1e842408a6e978b0cfc1a0841886630cc419986628dbb174c5e286150c2628bc36e84e8978b09741c885c10eb21d5c36f872d145e185c2744bc38a0602cc21f4bc18a7e12842b68b98977f193c4a4c9490c112ef62fa8b898b4619143c087870f1223c43a3875b171216d25ddc30b0b8e2ee62fa8bb78c8e1e243ad860a976b1a5439d4bb38bea19325d8c33506b22c241258b82975f2c6c2ff8bad91d21e243234bab8c8e252c3044ba98bea08e45d3c647120e0d2a5d2c8f10b792e8e1ca8af0963717fc58d4ba18f161cf43c3871d0f021c94099c50302651c6e38d8142973f16cc30984ce8d430e9406485e587460e942f281690d421c425cec5fb060229725cdc515139d1b7639686dc973325a42c04b9789f214fc32287810f0e1e2c392871d0e7a04ca5cac7f915c61cfa5c9c7fd02121dca4c5c4f913152e4607b835c92a7254c3224b8f866a0d6a49bc30b126d2e361ca839d10bd2e2e27c89028b13140c25381df0b1104ce29f84b70ada29c427581330b052bc61e68af0961f0cd458483590066092c5874b898c1609d42df4b878a0629c25c2c32f079a2ba451749538f0e1c7426b491385fe254a1dec31d1225068e1de81a307e92e0e08480f70ef1068e0d183a487970cbc08d83ca970309541c04b7f8e1a169c3334b7d8dfe2d943284b7b85f20f141f94b6186ae0d7c19d833916c12de619d877696ef0f343284b758972133a334c30903ba0fea2a6c6690a9906ae0d583a496e7203407b8109002d2dc62a385f90c892dbe05386108e270cec3b94415882a104426742338e2612a2114c5a70451089645e88a30f9e256a027c2250cce013c1194225844a095c1404acd86d62b341b64b6d83ba19aa1e5c3cb06d92dae0f083f496d30efc18583f296cf0c04185883496cb0f541e9868096c720e43864229845216d25b0c10910e92d7e0ed83f496bb03dc084877696b71234307441f883a107c3164b59891a123c2c3449f893e14f42c043bb85f20eec1f94b5781ce2412055c1df01552d560d381a90ca5079e35281e696a7123c32740ab80a20c3425380aa96a30f3c32841c1838215d25a2c82516892d3e3448794968f204c4ca8b4706761d745a6c1091697094c1af4b4786ae0d641298b46969325045a1451f8aee147a5a3c0f70eb92d16005801500261d725a1c3bf0ca124b60f083bf163a24b41fa4a41866a0e145208958968312dc3414b3f92822cf62b6864e8bdb17b42d285b4966f175c59b834e9677024c0458322967325243054b378d9e23a45084927877e249a59ac5b70e9a1d2c3698675069e185c3994b33881a101c1f086c6947320c451c886e96630ee43284b2f8c5e18da596c3bf07e92b4e0058ad2955708c45554b2b807e00f40a14b298f1e1bd2593c3c5078e19aa592c5a3164717342da4b218e3e23a42db4b1f8dea250458ec3bf13c92bce4298af2963708d42da4b19866a0a1c142822304aa0d6c1c280d5022e050a58bc381070a))) (q (ReplayFast.packedGroup 6 0x8e42dd40a383f2028a223c1351101028e0f5809481430284051861082731b544728a6506d904d609a885d189a04e41c98873186e206422383190f6620cc2fd8aa6888f326c1dc8c33088e1e4c09a885d189a04e41c98876888f04d442e8c4d02720e4c2028872827304d442e8447027218c431a887f0afe21cc1e18c988aff195c607887c827330bc09a885d0afe013461b8819189a191c3c086d512da0bcc14e825516c221cc1e1890102720dc25b0c447154f191c3c0865718ed25b622386470f1a1bf43c08941026a217450a8877987621ca223c13510ba2e6c22387811861111e61b88190afe23c44b685c7185e177443f8877149e111c5d5496d8f6630dc40c81350afe013414e895f04e20bb420247b385e630bc3238bb70f02171c2e789410c7a21dc3278515154d17ce2f986468e3707841fd457f826a21742bf88730e360f0c4b6457f8f66195c43e8c1f026a21746268c3710321ecc32b811d10fa2d845f48319106617ec38d8c3b0f361e4c47c864518d615fc3064be598b619123d9c7b3186e20645f4813510ba0c6441985fb0e36313420383b9188618f4279811d0c8e313409a885d0f021e3436a86770efe050c5f288488f6730dc40c8be90f6621e418f8317012a07240f881eb10fa1ffc5b08545154e253a5f4c135189a2fa442e811d10fa30e46084caf8b922ce25f4cc390e36313432b8be9080a10343ff83b9039232bc43d80e10a92051c5e68692995f142c6468c438b8e30bc59c4c39986e206462684f316c221f46218c8c96c313f4626494d8a7e140c55f471b929a0bcc626813510ba047427c8b6110e624a44248be50e362f9425b8c4d17162e1c2a4887d0ffe2fa632b81fb08192f9661b881901aa0d7c1ac833b17c924a627c811d064e039c4948ae496c3253462684f9026a217408e8c3710320c144198be914ea21241268b610ffe074c636494d90f6253461c4cad8ca2312649e8a50987321ec43e850b1892323431d88730c3e30e2624cc37103217746244c39826a2174626887b10fa142c1e18aed10922b5462686f50f020fd432481d30a6a30e43ff4aed864e2bb24a6c94d10e6313427e813510ba04742bb82f3182330441dc84030392051459f869098d719dc0a24c0f986e2064635863a929b15dc61b8819189a303c63e8877189a141c0f0813510ba04740a286950df225324e0c30f0bf22702655c5730ca5323632b863c84b7096c12b88ec84f309e40a14c87869a321c3244c378ba221fc2d1813510ba09746468873185e30da61dc65718752f262e9811d09fe10f465584ed0c2e184c1b78bc90b8132ae397872b0dbe1d541b786150b8121d619c833b10e9329608e825d194a1942608c13510ba313408e887d154e27943cd87990dbe1cb46084ca983c227940a286770f35329e30b84ec92cf194c4b38582994b24d41b84ca3823a10f42b24ca18f261d142d94c9f81b203943314c558a72256a59ccb390ca1313662a8873026a21746268c05103129261c88327149131566268819026a217462a85c710fe17d412e85a3186f16fc47887530ec21e5430582f3186d31563f08c5510ee25ec32b887d026a2174626881904ba174459e87970eaa16fc2d1887e993b31943224c4d985e313432287811282327461d4c4d993a21f462a88770bba1f8428d853f10f6313430f863a993b315443b87e1058a04d442e86571737327443945698ad22e6c3244c9d8786326e43f8c9998ae194264bc25504460a5a64ac1f50202056a649c8f9192314fc3244be9826a2fa2647c61f09c52876324864708ee14dc386457b864e28741b5827506961b2447089410f0e15ea50ec6d70db223e43ca857b8c9215ec329444584ba287422285c0991b04d442e8c0587860e4457f4bf58eaa170a5cdc8f90e4d26f63aa871e826b2e6c09a8849165e171c317863917ea20644de87e1185e323443b85150a1e21f443d887f0a7e168c4f680d517161c7c4748c04991b2fd45cd8b2f08821782601c7870e3a2e2a4dec62f173618e427988f70a36146443d89bd10ed235e18088d697eb2e6c59785c70c5e18e42ee887710fe17d4601887b145a1d2c33a8c8d0fc2146443e853f17e9323609a884917362cbc2ee887710fe17d42e38c0310f628b43a58675084a0cd4486898a98072e6c43f8b2f0c5e18e42858c0310f9322e1e38c2494a70e6406f81d314a629a2644c62f11ed321e06a853509c131a6534834b188f038c41c4c258d0219ac331883901ae0d32508c5f50472284209ac13510f62e6c4b5850f10ee311c5974a5b83f207ac54d8c24826b04d443f48d794b6193209acc6909e617d409a88770a3614543f0887d18e614fc39041358bea31a42798b9b096e235c09a887c91af11042fa84c70a7e1c8446b4abf81ce19243c687870da61c7455f4c858be21c32641c42513a531a65cd896a977708e45d685ba973731a443e865710e6315443b8bbb18d221f462a8b9b10ed32063408237044e0cb43314c558b9e31525f8c4bd0ae22fc263fc3c5078e256a63ec5dd13dd31ee2f7864698f327043234c77928230ea342c3530d0a0d3263acc710f0127f625b853f13f931ce25b80e714e1253e4a7864898e325043274c6f8da60d2a636c3f511de0512635c87f180717d42e385dd180531a659e8c330f25319e25085cf0c11319659f878098c7) (q (ReplayFast.packedGroup 6 0x1bc2601c62f18fa17746648223117623140738c73190a283409a833d070209a4648880d0a92300c3244c918146100a642c5f5119531ce1dc83d90ca204d4648879a98c7140c2b68c7317332fe45034ae18c5e177457083ed169d2b863178c7d10aa212c32b8b9910ad289e1b388d1043a088c5138c9b0cae333c642821d19a22b8412788d10446318a668c8d1043a088c1238cd118c70e3c4378c631061335e3a38cb299a308744688a2706ce326c32b8ccf0446321642c85f518be250c59e4ae191a2289c1b38c9b0cae333c57084f30a1e335a570c8d1144e0d9c64d8657199e2b846688b998a06331a570c8d1144e0d9c64d8657199e17741798cc918fa187c27e86070a6a151427084df083203e43fe838f0ff50bc620182f10145289e468821d049a2e64513821d04a209241b385dd05e633244688ae10cae1dc44a3888c95c33214279850f0ef2231419d8ae0990b18ec310861f190a13f466c8cdb8ef22b865708cca99b3333429a84fd0c0d333627084df01f61062642c8c5128e005a5d0c7871391289e10e824d11a2088c2ee84c717422e6465e8a2706c7323442f8891096e168c659874311e219ec1b18c4a9743087446884f30a2a289e12682510492289a5ccc3931909289e25b8a271082005c465833b0bfe0d6406a8b73165f15245314a278a7e2e8432443678bba0bcc468821d0c7a143c28a836702fa2cbc666840507722e6431b82490c420d645c18a2716e52e662798b9899af331c668c86b071e2152667c857071e21b2666c63d09e6326c31b82490c4205f41ac80d5170627f45b94cc9808a012414e4b2f8bba2cba1b3c5dd165e0d9a648c6d3131d2c361cc888c86cf0d9c3fe85dd0c7a1454436850f10d6234425b8b0d0e3a1e1c64843678bba18f428a850f11a208741c7836710aa215c3fd84b7161a1c64392856d087d0d9e2ee863d0a2a143c279824d06ce231440688cb108212dc070854919910d9e31e84f3199612dc1b34ccb9016330e2b68cc286cf14fc1b3880f0ff217fc6654367961a0d9c38c4cc98bfe298a468c21d0bba33343ef88d10fde143c6648793167a1fc46468cce9993087411187450fe632ce2fa8c5e91a31774664821d199a1f7c65988d10fc6195c3f8853f0fe617d432287811282334266acb650d02334e2b7865298bf168c62f4cd199820d943284ccf8fc623464688305049a1f6a666c62f18fa1fbc2ee863b196713cc6594cc98bba18f42798ccc996714546644c07980e160a138c95f04e10d9e2b687251282281c1b389e493e323443ef46078ada181a10ec21d196627c4666c50f0a2a1fbc664c7f1198f15b429f8607967a1e4c3cc88f90e7a19143038580997717745a749f1843a0bcc2ee829704aa32ec3f189f10fba27145ee4cbb87da17746604cb98bea32ea65bc56d0a7e27944b38793027a2f32658c8c5101615b42a2896698ef15044b3421d8bba32c410e8b4f8c7632dc31b4697969e194210eccb119661774179829f00be0a5c34b86370cae0d5c12a821d0676005c65f87668d2f177434b8636972f22ec65c88b68d2f195c63e85dd05e60a7c02f829718ee333434b8b97198e0d046644b9790aa215c42c85f5172d333663e826717312a3654686448d2f195c63e805f0d2e1dbc664c7791972005a34bc65718fa1a5c5ccccc710aa215c29f856d172e181c5cc4cc7871e21ac65c886c997733143224cb998e62cfc38c46978cae01242ee82690d2e22ec4298b3d0f2618ec472850f18e622da34bca9b0d2d32de28a865c9937326c65d885e99370e6464d4697996e025209fc697027d32c6317862119720e646584cc38a8a07544a74cb98c5e188465c8cc710bd32e631786210bba0bcc14b8255197214541ab8cc9071e330c65f8858997317746468cb899972e843224cb98c5e32e4664c86d197e21ba65cc621071e32e465f8cc2998b1e044788c4a99730d5c42c4cb385e6177414b825509e632cc65c8cb5198213cc31d838f0c42331c6468cc4998f0d5c65d4cc589fa330e1ab885699831f8c3f98c8d0fe232fe59e893d189532f62798ac9191a223427c87e295932b2427c84fd11892b2656487ee9977212c1c787e2997313cc4eb4cb782520e0a65ac4f30fbe217c64684fd10d932ce2ee84f313e218ec310862f19630d5c64dc8d1108d3216182883093e317741cc838b13e1320e2ee8067053d31de2ee8065053d06f60de812a98d7040428884e68afb1e243ad878112821724304857d0c9d3136036815e98870adc110457182b6009c0af44f18c8e2edc3c083ef15a906b64a087250ae214a42788653035a048261dcc3b10360e643ec4c3b872e0e6c3f14c39986e206c1c58816986f0e5c1c6885e986720841cb8886986315245c54c2f8a0a17646414c1f8aea166a360c2e70d8130460ed856d181f15144a74c0187320fd2569c8f90c9520264048ad297d317d42ea8b38935b0c2c1cb83f286ff26b41bf4b9b887a13ec2b68c010c262c1a345c1b70d152dfe17582ed044109e613c836e96c3134c30985b2954f095414a4a658b4a2dfa1c3c31f062e2a6c04a8127070d25fe092897e936b29dc4e4496d8a761922480c3530696036c074832b0c92199c323853b0a963212440c12702bd21de0b081b902b9206627084df01aa10844da83528f6708bc12188390cc618c606d834c8aff) (ReplayFast.packedGroup 6 0x301c66889db105a31c44674cf78bd6191a67ac3410ee933ce62488b499e3042c3ba4cef81ce10942694ced87b20cf41c04c71989231c202bc24f00ad31c61cc8893116a15b46768c710e8633a4422831919de15dc32c840499df31c43a18ce9108a0c6446187d515360194665829499db095465f4c078276216a575c5f705ee182a4edc39b10b525663a98aea839f073c611427f995e256213dc33d04d20f8c1c0413b989204ea13bc0d1070504ee4ed8ceb19da09dc279850f0276215213bc9db19a233ac67688150c5e301c42a89ef0b8e21642fa827718961d4447887450ec232cc13f860a84ef17d413d82771337182c4cd8cb2980f276c676881519de171c42c853f197209ec6034cef939e3342676cb3f07361e043e2864699d720841cd884e99d308fc2fb8c5e93b704c409b8ce913b62cf2674c5f5116533460988cc719ce04dc6248cd099cf216c1c7887099cb101420383170145331e6638847072a2052663c38f0736205a656c82b10b20e344374c738b9e17d42d94c498b9e2e6a582ccdb13e22c146398c49026931ce128897c989304dc63985d5195a217c6248b42995b04dc63985d5079a32b2582c9f1026e31cc672885f19b617542fa8cc7026a0f344cc8771067619443c987950e8a2c14665c2231965331e66d89f1026e31cc6738bcf106a0cdc2fa85d513921e1c5828b9184460f5a582c35b172203ec5828cc70a0a332a673c9990ee133966398cdb0baa338e2fa84f0960b1ff41c9880094b3004452c45878b96168c58244a38946161a670c171033926a62e585a31351337e62c8a1c99bb168c2e58425194633042db4c9b870a070c1c049f1993627c43f14cdb91220e4c4374cd9901e04245cb4cd190ca0e3c4274ccb8e8e1c7421280e116c11cc6276872d0e6123fe25b88fe999321b41c9888e998f21ac1c9888c99831cb43a54a4b8bee08fc5258c5e8eaf10f408e87570b792e7e32587870e3a1d1c5cf4cbd847e0d4253dc4c314f632ee1248251083932de27184e1084214d465ac7490b6532c627184e1090210e2657c04700920e125c8c33b172131ce443839310c9296619f8a588e1f0cfc3874afd8986033427249f3819a0e0a0b5c8570732223a09bc9f302d62bf46398137071e2f9c4374137826e2bf40b58be710b1324e2b6843f125e2ffa639cafd13e605ac6398c8d8a0604ea639c62f18fa2ec44634c2d9806231a0dec5fb0c8d034606881bc961b2c3442a4afd95fa18bc6164afd93e604dc2ee8ccf15fa326a616c16b185a2ec44654c2d8bba30b2601c5f50b921a7c30583b90ec20e044788255189527ce09b85dd18061fc428a8c8d13e61f8a603c5f50a7e182c4a5864498071fcc0b58be78bea2de62e48be6969f1e4c59e4b2f967a324c3c949c5839210323e4c47d09650d8e0ed8541180d04de09b816b0bba0d8c3f88515191a273c3f187df07861bc63f9869f8bea32ba1b1c13702d617742bb83630fde143c31e89cf0cba1f7c1f687f30b9233042fa836516710d8e25b84f517fe1c7453880d506be0d64124825116f104f625b8a60826f177409b862f139e14542798c7d161227b4111824904a204f408880cd0c06300c1dc8cb70de2232a09ecb09049227b4317817d0f9204ec5b94137826e177409e885f18c232d4436813b10d631f43108b2e827b04dc2ee8363169e04f44be8135079a318434f89c518f91a7e65e869f06be0d5c19c8b8298c3177457e469f901623140ea8cb0827b177412482510d3e31f431b8cbd0ef2195c19d813d11891a7e1288249044618841ac8c6101f61a7a630c3d70ecd300e279850f199623125a7c5dd111a2d3c3108357049209444a38770976317245dc4363826e17742638cbd17622d3c09d8621111e14541ab822306c52ec62ee8137098e32f457e813b096e29844068b9995c6289c00b899986722662513c109144d2bf628a8c8c826f05ac1c9813715fa1884317886b165f0d5c1248251128e1dca57ecc7d10d60cd41ab824d107e088c46385a30b922bf2520cbb1107d23fe0708b2e826f0e4c0b5813711fe1884317835704460f5c43748ff97ba1454436833516120d64111824904a209345b98017119621040e980cd0bee180c1dc88ff18bd04de0f08a41066a18bc27c8b0906b209241288137043a2e5e3b380f7101d04de2b684f9026d29062b681e109f20e4c09b87fd15c6234419c87731726289e128835e91a31ff4571835706b209245c9413b8ada04ea09ec24904a2336a09dc4b711a204f409d8b9914e104de2a0813691a313f429f81368f931f2407b8bed170504de2c187370e721c944728a07026e2e2a33ec4830875087625b856d197e095433e416b85e6289c0b585dd139e1454279862f043a092463e8cc90446290412a88d11196331c46348d18bba273c28a862f18fa1bc465f88c48de32b8429f854916e627b21b3c891060a210a0b5ca2706ce234410e816b0de12b862fa874919651bc63178cba82d72b841cc862f18fa088c32b816b01ce1a7e1eb88c68ad72cf42fd89da87af17d4630416b85e6300c111816b131e2cfc364416b844631cc1798c030c5e31f41b085dd199204d419e838107060a2c134811702d60f5c648899f09e62e5a1ebcc63101505ae0ea85450c921e043c689410da61a8c328864f06a205fc16e81b50ad60cb40b583d70d3e)))) (q (q (ReplayFast.packedGroup 6 0x206c328863392862842035c13b06860acc0358513043218941d783b5037e18cc5f44ca58c9a1e34369834b064e29e44374c07861620525f4c513178f178431d4a6999120f6432e481f837e269c1738095016a0582319c2650566003c54988a5147d01ae0078009109a01ac336869d0686111409d82b3075a0344312816f103e2f1c1f18a69070618cc5f48cdf078621942508a5c97d327841f9463390da0f0c3194bc7870627c2534c343088a04ec035869d05660eb40688625001e0024426866d02de207c1f1808105e62a4c1678223042a0e244f88a69169f0c2c4144a698616208c40e881510561e8c3ec8a69169d207e363881f0306100a035c06b001e09944d382ef037e0b9c04a831b05661ef409d865d0bc218da4afcc070fb918ce4588be911950bbe159800f001221340cd87b90ab60052166c32714ad01ae035806f0bc10996159800f001221341a1808100fa00544d885ad0f7218fc0df89df07d22dfc17782cd0bd101be159800f001221341a1824715262ab404080150b5a1ee45bf84ae80d70acc0078009109a01bc1238a93155a0204035801504ca1ee4257c1bf01290f8e4478c49110d02fe1598343001e0044402827f07c60854556809480df04ec31b800900de0acc007865d07fe26c403e80bf05aa11f4257413b86861114159800f0c3e186c3178189075e0ed428585130a1e18cc1dc81bf147e257c09d86b492bf00244af8a93015a01aa222c24b123104ee57a862f027622c446587f110ae21b408e8444827718bc62487e910ca04ec65246b59052312441041898566003c004884d0686086469580150cda16b43dc863f077206fc316862f0aea28fc0c48a470446092c549818905aa17ac35a84210c5e34b45e38bcb0aae25540c1859d0cae27c469988151a6b205c57687d89a6706342dd8be395aa1d0a5e3cd2d05aa17ac5e3853509c203540808be31a6632b44378ca50fe534ce2dd87430e9a25043698d3114da279442b4d3193ca21b25f1cd2d17c534be1eb882a831b21644378a49112106260c6818909c128fe1738a3e978f0b542f58bc71a5b17442e4882a978f2f1c5f1c829105616ec4a189e4978f19143c087870daa1d1c2dd8cad10b22aa44374a4785660d0c0078b7f059e28fe3de83e88d6b137c0c584e284331ad4159800f00122134658821909be156c0c587b9002908661598343001e002421c84830902121452382d50432269c17387bd03360eac0df862d0c5e0fa235ac2b3001e0024426869d0cda0eb45e3855b010205bc06a8101021a137c2108483148e0b54111824705e61b1c51f86b5102a20844158c3b0baa261c47583528d6b1ad457ac5d70bb622ca35acaf5073a1ad257ac7dd19fa1fca35acaf50d6a2f8c4278cfd11652bd646e8745130e0d4c42c4a3f8fc6221c4258891103630ec2ec85f5147e2bd2695c4310ab6137a694c4330216138a690c0df03a6272a68dc3cd06d52e4e19b835893d303a441c484d82e6190442689e891a305f4468886b128e04345c983590c561c4c129803704a220c4437879109c6205c2eb855710da2e742508d1b10c928e61ed83ac91a305f45718d2906b221bc46888170bae2e4c0848d21106217dc180822315f628e2694c17d15c62e4c389825304a2205c43785d7064a088c51c85a311d212dc30c4b9386be0d5c19c8b929a4f15b44b34ba191c22e82692c5ff046a1b0a389c3390e25348e35d82868f7318fc3dc4b118ab6154c5884d2181ee092c3b94d1f855e0b3a68ec64102e60ec268dc50f10e1337e1e1886e96d72ca45b54c4798b2191c32485fd0a6e256a534c8dd11f229a41a58c4719bd34662a484b709ee2ae268bcc9b0702088417583e68c87107c236846b0c8530ae32b8c2a9a2b08dc11386668d4b1a940f24445871a08e42d1832704ba0dbc36b86db0e8a19cc3aa84450b6d31e60308156843b13d410e46dd87221b7253ac38f14e9048e006812297db003c5f64b69872e2da2452c00f1149242e1c6890a96fb0e645ab4af798ca192217dcb5305f52b361878c78897b2d4c5be41ad897a06b22bdc38d0af509e61ca8278809f0e540274ac7872a2b32222c5d308891d5e27f875684b7010412d4aaf87322b1a247c48f155d26de2478af6933f267c4db4cdd89fe33724fec4f513f928462e88a1097db00445f64bd18b9e2f42336c3430cd9269665789a494b3003c52c4a518b922942494c38f1251328e27b8ca294db0e345364669873a19a25e4c3951791015e18d8056945b172c5164b0582622c125e5c50d1795276e4ed882c970704345c14b5d81fe2d72567c8c3159d21d619b88748cbf121432f488580fa2212689c21b04d934462e8830b050126f636f86a88a5714ac2ba46b98d720d2a3a5c9bd09a51c1e08b86758392056a276c4f7087a12dc2d185cb084a16dc3a1874b0e4a1c1c33a84ed0896134c08b804d01aa0572687c67b0e8534364c88d0b820609441ad4c158a263052684ccd10e853056003862f0c3e041402d8c1510ee04ba683c2b5076902ee033816108ba02ec0ae4beb823a13f45f548ef91de0502614cc2909bd2f2612e8bc89a0b022c030812f02bd340e2a7855500292f2e30f8bca9a0331244274cff989222ca49bc39d126d33f62fa8bba99f711e42584cf98b46172c2da4cd18b9e10f460bc72511e2305c2764c718276) (q (ReplayFast.packedGroup 6 0x1a7431183430022088c16b83230cfa121c23e808d016a02e40cf8113050e280a257c4af10550a1e44c814d13fe11642f0422585e634b469785ad0c0a0e5c17985ad0c0a0ee4007866d033e03544e58353034e1b3c47086730f0e0a1c14086470c9231ec04f82e10bea089429c88c68c0b181442c466d8d160b941c046118392067a302c5f5133517a646380e70fe516b644885ad10951366159806f044204ec1dc869d0c360d0c16784cd842a0e0209dc06f056608844028445017e11a4007849704de04ec1bcc24b161104ee1bc8d2f027617ac16a82f3099a1a7c44844cd8bea251442c437984460b3c17989df130e28fa137c3d904dd088605f8469001e0acc03782210f7a2a4c16a82cf091217ac111824b092e09bc1dc89b103f2067c06a837914aa21ba1bcca0f10b232b4193834f05e32b5436442ef8daa2aa2137c2b300de003c3de82cf042a0bc2110c0bf001e0acc037822104de0bbc4d38379048e111416b816f09b10de6137806f0442278a177ca9313c509be11082b300de0eb40b784451036205c1e189df13e20b3a110c273001e0acc037834305de092c1678b3b04de088431187c884df0b9413742ef801e0acc03782ef147e0c2c0c68239108e0f0c34f42ef8d820acc03784cd05aa17ac2f4830b06f20bbc437825d064e1ae468845e984e634b4448885f18be168c12e88f4899b1b041798379099a22442d6c5f50c21133603586c105e60de41398d2d128a337c2fa84cc817f003c004884d056601bc00a866d0b5a18fc05f82d50bd20b9c302437990b2211c2fa8978817f01bc159800f0012213400a87b902de111433683b9129202fc415881b0f7a0b3c1118a54817f01bc159800f017e092c16787bd06860acc0078009109a00542d680bf04960884336806f059e0bcc3dc816f12922244523834306f2300a05fc06f0566003c004884d002a1ee40b78445129234b405f8a3f84460b3c3de88910472212a05fc5eb001e0024426866d077202fc0078009109a00542f5806f05661ee40b784450cda0ee41ec8a3f195a29565f18cb2947f283c42c886f15d22aa2507cbe318bd25260078009109a005403782b30f7205bc222866d1292278e4f189f1844634ba4f1c3b905660b3c4efc2f31a5525260078009109a005403782b30f7205bc222866d077216b41a1830b129208845bf826f1612261e4a2869f10b1252603782b3001e002442680150f7205bc2228d2d07da17ac33683b9044602fa11dc5d7047610ac4c34323859e08841728322899b32945dd8a0b12160d4c266886a928712242ae48eb81ce14fc28186450f1a1e1c369871d14cd1b2e365814085df175c159864717521e1c30a874705dd1f2651f83ae8d8330dc4258391108d198636788e9164918ce3178cec8c23175c57d8b2489b714642cd44d9890e066a20ac41501ba198a160c0e70fe909965078c4e84671984119406f801e0024426808104ca19b2035c06b0566003c004884d00de19b41d6808102de0b04222882c895f0bcc5dc4445801e2a4c18d89e285df0b5416785eb044616d2160c06b0686111410cca0303130f5c467406f84ca01bc1608219056601ac1a1844505de0b5416785eb044606241ec86590aae067c06a882d119e216c4388cb311d629b2177c219001e0acc03587bd0cb50b06132800f15260c6c4d382e7095e0bba10cc265001e01bc17781bf04321b045494219868611140358219140620b210cc26500de0bbc0df800f00d60864141c5f5119d08660c486c7081901be00782b304ca269c03782d5059e17ac1118a5503130ee409dcd2f1a5a02fe3288b390f260c2c3a28cb3112101ae09d806b0a1e18e409d806b001e0d0c22282b30a1e062431283af04ca31f426d83b5037e136416a821907fe061c0c184e7084234b42f58223077219740fb8be9017e27c4141818d1776301c34f4283902a20ac40b87d919660c9c33c87428433003c004884d06861114035850f0312189415983af076a06fc132813b18fa136c11184d905aa08641608611077215d43e48283105220ac4f2894319650a0e035850f001e00244268343088a062431282b3075e0ed40df8265027631f426c82d504320b0430885750f920a0c31c865d07b226c466380630fba0e343ef428380d6143c0078009109a0d0c22281890c4a0acc1d783b5037e099409d8c7d09b6088c26c82d504320b0430885750f9201341dc863307b20a0a442c25d19710a0e69682230ca21e6c3c986bb0e8a0a0c659825d10dd1f262ab859a8c2334b405b86108c6734b41dc863306160a1c35b86f907e518ce447884b112218cc4f242c180d6143c0c48343056618941d782650432003c1da81bf09b20b542f5813b18fa111422c84990836116c2e38611110a0b0453480be85830ee455b82c10f92252446587f110ae21b42d18ccf023a0c9c5f74949929227923e4c8290ada2efa308c4990bd60ee44d887c913be155c6358be913e21844603830b1a6918463088d3395aa1d82695c69f1055136628789a705ce136222cc41b08b1136e035850f031218a41a182b30c4a0ebc13283b5037e003c1678b7f134e136604a80b5017a106c22c821989b613640cf406b85660d0c007806b0a1608643148625075e0ed413281bf1a56091c549831b16fe0252695c06b0276142c5e34945928a26b25f4c84b1122) (ReplayFast.packedGroup 6 0x32430981210d1e0ecc16d85c48d570ee434bc56913ce126a336c41d0d5515a603081f302ad126e51f8a5b06fd0d8e2b4849b06c619b434b44498b46109422485b68cdb18bc58489ed01e6040c0a6866d002d1a5e466836389360d8c3178b2f0d2d02ce21e81db0a8202cc60e497383b631da1b1c49b06c6021c4644697866a0d641ab80f30206041c0a687790cdb085448d436389360cd4279866d06c6204224dc49b0ad3224c28d83e28937126c42b88cd105218bc28d8513072e22c4462843d0ba615a44b984468b0316a434b456989e620a41cb89a1101a15a42c08840934315245f74581867a13cc0048be90b02045c092814d0aca005c393807f11f230fc0cf4973969e2c0a2c0c33d0f7a2c2c1c14569867a0e5c17f82311a562b5c1dc83830702045c12a89a10ac9126e59789731a6a144c4138cf5115d07462b68649129e15a43c581d103c61cf44ad849b0b0134d64b98cf2934326841404d2b8dea1be439286b70aca0a0408b82550f7932466248c909a370cf41d783811a230ba46894d03989222ba67ac5d3173533c61948b2d0776068c35283bf014a0fca677ccf119dd00fe01f804309dd018e022806299e30e2410d83ae82f705ec0df819499df0e241d782e904d933b6129801699cb076c607490385fe0fea251c54101d6240a0ecc1d90945334e1848b268397072c0eb866a999f345441e4bdf878e2f7a60ec56d1839329601f80430ac920f641e834a986f040461b4c9b86b2243607981030ee90d8e2b684b7121a0d8a648cb7f100d31ae4078b7f8ada2dfa627cb2f104d2da658e879b0dfa2da25f4c15117d130de07880fd0ef1308e11882ff072e2dec1f983fb078e078c335883906963086470878703792c7e58f8b5e96ff12dc5bf4bfd82e20652534ca690f3525c619e812512e12fbe075875f0c2e2ae2063c53f0c921e34369878112820d2c1a980c7065603b433186670d022c9c6694be983e622ea350c24904a21dd20d5c1ab0d412f8e1ad825119612f662a9855b15e52d264cc835916920d5a5ddc0fb021e107a5c0c05b05292dfe0758362969300cc3ba4a7794ee191a59dc1fd03da02521e0c3c105fa0fca599c00b002600543b34afb81fa2ba60788774955715545674a9b811a081254cc4f509f622ba031c063012929d629a854509c204044084a698dfa26b214bc22305e60a5a533c0f919e1296e134809494ab06640ce81b9015e081a21ac55b0869291e19f8cf48e4314fc3904a3f808e01241bf4a0f9362269a4d7ca2d135e278a4ffca2d119527a608b825507720dfa4f1c50519dd277e29a84e688af2a645558812844b115c112413b88ae04ea004c4570011267622b899c903f115c40f49d588ae340a035c45700d5271622b8c90870f115c1c349b188ae296a051c4570145269e22b8b328017115c005401388ae004a44bc457112d048e22b81228d8f115c36348a988ae22a2452c4571149005622b80149143115c45049a588ae2a6a461c457134d22fe22b89d49177115c4d241ef88ae07ba45bc4571361025622b809482f706540cf852f02f510d6085843509cd22b62fe854c9117137c01a84e08e431c845c34869816e02f414e47ed8d9a0d2a13ec27d02891ef619e8384892b1d1467444918d5e2c9a23ec1f5113911ce12887b888af230c3de888b08fa124424a84571176195c6308473115a1fb427f89c50c5e21a408e8cd10f02277c45b850b0b3214d45d988be93bf1ef4445847d08ae22ec63088ad0cae11cc3f689c50c5e21a4651872b0eaa294445f49c588fa1ef4445845711763184456865717e622dc45f84938bea117e52888f31459115e23e84930922312459e88ad0f2617743a2845f116e143c22b8421117e17d42d185c90b65117e59e87990e7a1cb43c988e5189222b423e8491096e13d429f8133099e1fb4210845e904b047453a447d88fa20924c3c3050ce521e62fa864716921e023e4c43d09d11ef63de88790f922d0a3dec7bd07720f0c434833d117e17d43238781118623c43178b8118951f263e4879292f3316c32447bd98b61ef2476c20b11d92526084807f033923d62fc854b0c99226612e8c4a815701c4055485381a20dfa426c1f5080520f64f4835288d32ba4234480583c20c2c1cd8c2118451f2647c87bd8c8e17d445f447d88fa214c45f870b84720f5a35cc4c3083904f627c813c88fb11f443486b916111bbe19b88de88fb1bbc19b8339067621e4385868b170a20f41ca847d0fda1ee6081835e8ddf0d5c35ccb91117d1a2e2e8867d860219ce2fd8bb68cdb03fc4f64623884a17d439084ce8c0b03fc1af45ad823a318a26cc2f3138911ce28c8472899b0f0c5b544af866e306224bc32f1a35121e08689ec88fb092c129870a88e708043774469871a2aa2222c38b064e0f0c1b5437997b2285208cc33302320dba110c37910ae088442043799a020de4137832286f30c14191cc4910750a1e67f88ca84df17dc67485c915f508965fe89b119c9088667487470eca17242fb83050c1506c6193838b069504ee64d827b012902fe1f988fb139100261108379001101be0d8814080130acc110806f017e2014234849704de136409d83b90d3a186c1d6844508e601ac1a18009044a121c26682d680130acc004806f0442201422280bf1a5a1364257806b08d2125c137813b0772))) (q (ReplayFast.packedGroup 6 0x107205cc9bf138e0e12057c2ab007e019c0f98a99019100fe0f982ab024218bc1f3802f007e02ec4a88c7d0b8e0a1c45d8125024e13ec11080af12361cd2057c5a3020a093c0b08205017202bc02b803904aa108462587510e8a16cc2f582d88177106c05d8a98807f07cc15581210c5e0f9c017842f18fa0a1c45d8125024e259c6248cbf04421cd412a803e92cf18bc63e82871176049c0828161040a32fc110825500ad246e133803e917705744df80f5020a1a5a217c1f305560484017841b085e02ee16285dd14e602ec01a8990885f03240f9c121055600bc0f9805b00c2019c45d8a99085d22ee033806100b618bc1f389510202259c658829105260494314862b083a04ec68b442f805e0aac090862f07ce10bc08b812712360252217c62f137e10bc0ad88bb138f0d0434b41f3805e0aac09081f30c3218bc5ee8a9883e704840f986198cba32220f9c02f055604843178bdd005e0aac090862f07ce18640938117138e02540f981610ada18bc21789030e1e24bc1dc8932938f18bc48dc27b026a15b458e87990e5a240e503891a8c33240c20d862f02ba26fc07e841914e610ba090c121119913be3e6887702c207240f98b2d012a09ec43e412191260aac017856d0c32048446782830afa191a090c121022e2cbc46481010ada271c30f8a750c92253c3c081c90e4a05842778067087a22d24e3c121022e2cbc46481010ada1f544e3816100b601840338a47116a22fc21e83b909de24c44f249c78242049c3ea81f3012a09ec2238b1d13531e4c47c89738506191a090cb2f11921f544b381210c3e1e4c53a8c2692cf04040ae815b0ad2016c45d862b178a138a48dc4ef087a22ba3dec1050ee90f9e0238049011e024451f87bd07cd240e09280f102b9230e50986c911c21b9c37c8cf081370bfc4e485ff0d8602fc3c683c7078a1bf41fd809b0d490aae155862f005e2a1a00fc397003d22ae10e889090932ebc41a477b9892201a3a5c30b180510de1cb8a8b0f1a007e37e86d3086d000611882ff072e240c0f186810d7a00043c681bc8003000436986c5003e0d4a318cb1d10910aae15588cc886f072c1b1cccf065a18c20e5cb7b03960fd466983fa8557224c2e282ab105a111c1df8363020e040442d8811072e2c7a1b1c9ed086d0aae2e282ab01aa041c08088c1114e1f4c416885b10220e5c0ed85451516309c3c686f70da60fec5bd8bdf06c50aae19e85c5005e0d6415547378bf61932337c5a30b9a2c6a30cc81118ea2a2a155c82d05562cf221bc44716d2216a1b1c353069a0c2464042ab8f261d1447c86490a6a139c21088cf1406168c2e685b6803f007c1554165867a33ba01fc247052a0c4c18d8094805f0d8c0b2862f0a36144c01788b1118a10dc4df803f1236095430c89e7171d186611188cb0b46172c21289c7135100fe0b2802f0a26231428d88b109e6215c01f80d5093d00fe0b28513005e231421b851b116213cc01f880d01d6127a2cbc4b7084a1d2c528449f896e01ec4658751084a19ba21bc51b116210f428988c509e6045c2b2872b0eaa01ee52888ca807f0d8c0b2862f0a2600bc46284b70a3622c42cb887d0652232c2d18a510eaa1862017c1650a360d8c01783e30ada0cd41ac862f0a2613cc07980ff0206053430189bf07721de44b98768805f0594289851b0c5e0d8c279802f029a26fc03d884b110e22342b6842f087a00fc400407b8a26146c279807b085f03f40788696805f059428d83e302ca00bc21b407b8192230a017c02f02ca144c28d83631a0615b40a88127024a011c08b851b0c5e13cc25b8a070e4e1c9449788e50e6e1e5458e8447067a09ec04a80970ef61c3c4f28c490f7e22ac39a8b27003201ec380819f0a6a087424f842f099d1dee27981170ada281c49787950ef500be0b2851b005e0f8a01fc0eb17f500be0b28363005e00fc21bc5130a3613cc21b88c3909e21543fd80b38ada02ca21bc5130a3613cc064cc911a0500fe317834107060e14134800d0ad202541f2816d01a612d409a851b007e0ca4680403f89e615b458e87930f321a0c39685a309d210f4459402f86c6059431789bf0a2613cc01780c900b600fa064c76f0ef22dfc3b4403f805e0594317836102ae10dc4618383064a04d40e485130a3613cc09889670b4615b458e87930f321a0c396873d096e00fc5ac8855115e032440548c383762a6c1f3443786c6055c01781650c5e26fc28984f3067a32bc1c188bb0772230c05784370ef21da4241c56d12e510de289851b09e62c2c01c843712ce120c16c82209617144c28d84f3049e08844b3c85918d6231a017c16506c618bc2cb8135137e144c28d84f3005e016c3bc8735163a10f43cc872d183900be1b181650c5e26fc2cb81350ad2146c279815703922fa40f4832509360f9c1b982e7052a00bc34bcc490e6900be1df802f0ada2c744b3879b0a6a1bb41d281630339165e2b4833d0b2e1a5c1f28caf012905960b288cc94b70924128801693cf03cc081801693430fd41f980a505ea1a92355c0fd0d551ab633186ad04c503be01080ee8d5703c400b468f849209443b845c5965e23220ecc24904a21de20b2cb2f1a690486080856d163a194c35584468193076c2b6843d077e2c74194879b0f321e5c37e86ed0e5a1cf43aa83f7074a13bc27481d902ca) (q (ReplayFast.packedGroup 6 0xa5e4cc890d06be0d6419d86a08523095414b415d90ee04bc0ae42658626347a12bc24904a21dca000c001111e20a401781e3980a21b20edc80d018f2dcc5718ced06bd02ce0ca819901020b240bb855c8003000406381db103600bc42f80b304ae212c08381e309c2138c2408421112217342d1826513ca1e4c3a285b7150e088c4ab426587720f3443984af066e14b42b042578002206c017885f018e02cc61c82570522138c210826511210a4608082910a8a2002148c0d51549095e017885f055622441e6887307721edc3da8883111208e42e685a304ae2124364878105de24044004265847217342d185b70e86095e2e688f104c9076e0008892823f151451189e48003031c000802f023e30e440a8107102e076c05983c313ca1e4c47c86490a6a13840f1c61f150d047e0178001102e0f0c08f80c90fed047e0178001102e0f0c0ed80c7098e02cc098817d13ca1e6c37e86d30dbe047c257813512760fd408b81c90521047e3d1881d102a03be193834b17a61114473806b8416047c0774001818e00bc00083910d82041c03587fd03c605a436041e38a8a288c698406b805e041c257807b1a621e4c47c806b10620d7c60c82530e2501ae4e4886e8003076c06380b3005e000403581e3078627841e18b5f0ff6041c4f28b930f3604d436f893b0e0e0fd20f1c8470ffa041c0648169972601ea035c001005e0a9c1e189e10166076c000802f018e0a9c1e1817d15ae01ac09a83bb07e62f7c184816911be18845434169865e0f0c3d588510c6215b4340879b03c61a6c35e86df0dda095c49d83a3074a047c0b4406b895e20bc4f2879311f201ac3d68101082a138427185350ab6154c5ec86450c7e0ad42f58221083201fc01b82d6882b01ac080862b0c4a130426182ef083a10d403f800b056a0ed440f88d9059e17ac01b89df0c890a9e3d7886110ce211c257807b1a621e6c3c986fd11f20fcc5ef8b7b0612311c4374001805e00040ac83c3005e000415381598f5e218443384370ff9000606380b3005e10541dc83c3077e0f1c1e2807b02b220c400084618dee23e40de41598f62040403582ef09c2138c5888897056a10641d6802b156e061c0ac42ef80d618ac31284c1098610741d78435056a002a000c86710c21ebc418800118450a9e24182ef0de905a60b48461054d120e1f9857b07e9105653489e4840b0ebc20a83b483b700bc41681b3040a21c2064c1db0905031e06380c8889717dc59c442f8446317a063cc4f018e112c217448387ea1bdc47c8a8a889715b41c883c3165213a2217c02f165e21aa20ac1bf02f10d160818b4a83c7078c24b40c78ada031a148c0ff02b5031e06383c30caa1e6c3cb86df0eaa2352110c34502e2341c00941e38db224ca063c02f10d61ff42b680b3005e031c36080ff06be0d6419b871300f600a43298161061629143cd40c789ea00bc512807b044214fc1e283c710ce21843d78649129e1e1c0f1871d164e1a040638227046e345441c841509762482132c25d140907ce5c984468243264401b845a816702cc28988cd0166144c4498121016700bc059888f10da301441440b381660326597888c81670324279802f0166205c41387f70786120a059c0c9005e10bc28d84f303e60e4443587fd016621920f9c51b09e60a4413283c303e5099622584d304c913a60ed8ada89a72d7c37d873d15a1127e07588e68897076c43585410ada160c3a086fd15b50a4628d84f30ffa0a44403442f819213cc21783c31192120c408442f805e21c2064c0c90a262334064851311260324090c513005e20b40d98121040b0f0c4f2879b0dfa2fda090c51310e100c60188438819300bc064888f085e146c458886d10520e441e188c50242215c07f820506be0d6457186f704460ce400b874504a6210451d88ca824322c4436882907220482217c0c91199081607f835f15c60d6419c801715ae094c42040c989e6171428d80c9111a2f0444340c9805e03242e2851b0d6a0e440f940c98b8a146c35a85c50a3600bc102885f110e223427980c8840b08141e1851b085e03fc1ac8325066e04d457c8b1c84cb0994457442f878615b421784f30dba213a217c3c305572bbc5544291878609962b686dc844312bc42342058a3607ce62488648367224c1c8887082430c9c1e1843d0ba628ba064c25d087a174c60e80bb97ea1caa057c17117aa1894069407b87860efc42e403f855e344a017c02f055600fc19a80af024218bc5ee828711b602ec46288b1108201ec2fb87510e8a27fa05dc62f1a060cd410e40af866a032405780ba8193019c02d8045020e0d6c12486b9196102ee083815d06b6342c02382491976106427140b989ea2322057c0f3024a057201fc2ab005e048401f862f17ba0f8a01fc02f0556048431783e706c200fc44f87cb10ae232c057804d00c2019c45880b9118a2544148807b0ea61e545a1887d067a04ea05cc43d0b9604c425b84f7084a13b4225822f04861c0c382872511ca159427484d30366030c13240af805e0aac090803f10ae186431788c5015e2f7445840af8c5e232c27b84ed00f6127c3ac80d506921bf427780eb101900fe01f82ab024218bc0178bdd1a0100fe15581210c5e0f9c017803f00b6018403380af12a20a4414980b9024a049c0a58095196209ec314862b1a2e) (ReplayFast.packedGroup 6 0x8444ad84b91249032e1f8807b066e032c1ad41678bf6174427840cb878601ec25787fd0a9219243c686a310c2219c3d783c7078a035408180f302fe060406587728167046c05783f100f2084c58489ed00f20ee41df80b3130a03fc0b381db13321fda110c6a1105902ce059813484270ee41df84470166233c0f1c9c90f0e1d1c33740b38a3202ca0edc7f704a21da20d0c8c1034106ce51f88bf00c207fc0b041a1947e1f4c416839f117e1b8c04b83b282cf1524324878d0d4623043e988a7078e0f1406a890d030205fc065c20900ea01dc0398b270d0e199c25d816701961c442d489248237131c08d41398bf613c208dc3bf0fc20f0c3ef83b912fa1fd419b862f0c0627b41c080cd006614b408840af87860efc1dc807907da02bc08d8139036601ec4188bcf102d04e609c8b0882ef05dc126824904a21cfa0bbc81304a6092c3ae4139908a092c48689ec823701e41dc83bf07861fd4057c135066e0d641ab8033015e261428c80b30ee6092c41840b3930a0cdc1ac80ff06ae18bc30189cf070228841468d10815f00cc3ef87db0c06092c066877680f318640578b2f00f220a41f684c7005e215c00087f101662e6416b40b38fe20fb466484d703a62f6a057cb2f119a0fb4263802f165e215c03c88291082093400087f113322f3c58481db160a01ec56f4079965e2334597807907da131c017885704462c240f1407987da2cbc30c80010fe20e740578b2f07da131c03c813500021fc41ce861905ae05f40178857113e22e408d8b7313da02ca08dcb2f10820fb42638079026a00043f8839d0c320b5c0be802f10ae227c45c824b161202ce436832f18b6192432385470a7202cc37a86d50dce06ac49d40b3873a09cc5a783f280f30fb40008b2f0fe20e7430c8079015f118456b407987da131c0178b2f10ae0cdc00087f1073a186416b817d0f9a21040048b7313da0d744368253002e05c405981c9023a046c096853500f202ba096c17114aa338406980810c4a1314110411b87da00042638ac8815f0e74274814104b604e43484079898e2cbc3e683ed00021fc41ce861905ae2104017885702fa00245b9833706ba094c00b81710166072456483ed00022cbc3f880e5073a186426382d7108200240178857066e05f45b9835d04a6232c4f680af00f20fe437b88f9176501e64208009002e05c4060886d07420fb400087f1073a227c3e587cd11720bcc17c830900f223e432285f1023606841f4808d05d6081c0bb819882371f2c45c868104261af415440798dae096c03c811b0d0102be1f68001165e1fc41ce8619098e0b5c004802f10ae0cdc0be8b7306ba094c00b817113da02bc1d682c9032a06e4096425b8dae1a4c13e83708427227c3e588b90d02096c51580790662169c10986da8c330fb4263802f165e215c1df887d066e0f0c43683b9119a2c24317860313da0e0401980cd042a005a2e2c3bf088e0cdc56e458195ce2042277c84509de20422bdc3b919be1d9c31789f28a832f3c4cc8b948a5b27b4584821516b905de0bb894289df002457344e991de0fe226bc33513322dcc1ac44d3960a205a260c99906be0d64128824d06761cfa03cc331158d006e00d807889070cd45a444818bae11ce2fb899a80d730143ef402f805e00043f1888f111a01ac4a6444585c216fa035c7e3068e31c2017c02f00d600043f788c5068e2c3460583c310d60efc09a833d0c5e0ee41c08437118d0b5e4068b130557152447e40ef897619ea017c06b000200bc09a83bf01de0aaa017c06b05ae0ee41e1802f10da18bc19e88cb070210de2fa8255198a191a20ac8dd184e0d3429c8b628627039c1cc8a1b139623840ee87870c922dc463d8c54805f01ac16b83b9078600bc00087f10fbe14fc19e862f0fe60e0412a8cb885af0b5c18943bb85e2239a189cc9911950b5e000802f05572cbc3f841d18daa0b32077c2f116f903760f089e11801030e21484d680d7232400088cd0fea00be1cc894c804300843bf80c307160fcc1fa877d014a0b6c4764001800201ac15580dd00d6223c017886d064e0e2c466851305ae1b243c08c870c3e03ba06ec06b00020aac000806b005e21b444788c50f96227c45c8273026212dc1c583270ebe0f0c2c082d70d921bd43c081b111ce074432386490042037429c8547048a238c10586a90dbe111216bc3c315a907461e183f5134206945aa893517a5068e5a18b030f360c3c17e86fd0da61bb41fa834d03460742155c857133211cc4c2801683a303ac35240c99742243a035c0c900d6000401781d108360aac1f141d19126032603580010192041c14b896101df197447b40c980d6000401780ef083603241558d00819301ac0778001083600bc0e883c30716032415585130cba1dec47b81010c3e305465841d1800201ac0778513005e197447b82c50c3e15b443388610f5e219427d843d19ca1ff408084e10a6a2c4432485e30f0207441e2878e81df01ac017885b098e04c443883c30716229c3e980c913ca1e6c36986df01dd0aae289827180ce1774539845d086209c2153c6810cd61ecc41e406b965e000403581d910a901ae597888d005e21ac1e1889b0f8e04c4193838b019227943cd86d30dbe239c1a5836b00d62f4a138c4b3011a02f4138886881db03b45eb41d9933226143bc81d90f71))))) (q (q (q (ReplayFast.packedGroup 6 0x203c421894500120ee41e283c7176e0e045598d1b062617ac136864104460b9451a8b328313203c421800919b227b20b6c93711f6247209cc329077e068a07fc30b037a08c4691878c80bb03fc1b0805d102a1e8c411882b1a5e1f145d8822f0c8e0c3c17e878111e225046258651022b1244131405d9a5a03fc317803500f20c2c5818135067a018c601851910b21f3c45188bd128a0ee45db8383070217ec08b812504aa210c03b88b3022a203c004876703ee017454e4115803e1e3448e40ff93da0cd43178361022a1f643d18823105603fc08180f318061fdc3ae891d061e0bf42a482090f0232e413189410d5e2c9c3284115866a18bc031810301e604541c083b9006a2bfa08acb09042a1d9c069c30b1761018e3a587f2806b018c01a839d105a0e6442d839310e22cd44228305119e17dc2e4899b0b8a04e2053c027052901ce094816d01a5018e0318035073204c41ce8815026e213c2e784f10bea2162031c035026201cc09b8063006a0fb41ce839309a60cd41ac803500e604c41f6839d0726134c3178a5901aa2f4468c8cd880e70e740d0403580e600d4053811503160624109c859071621ba108c5dd17ba019c310841b1a1907963c387471459062e328879311f206240bfc91d037a05fa08ac0a7006a01cc3ef87f5026e1fa42e784f7087a1944629879906d21cb42b240a7806a06244378391105501d60308160806b01d408a8079098e029c01a8189119d00d61f6862f07ce106c01a8063831222ca01ac5190bba019c53981211322320c14d803505ca018a08dcae91021029e03c80730aee06243e788a3117a12dc27b843d0b9e13c45f8811b15aa2c1c2fc86a70dea1d843c08573123a2b341fb860f014e079203ac07503160e5c0d0c1891055062e0c48858829b094c125877480c7145c0f7815b02c2049c0314075822a053414b83350316211441682ff119e173403a418b932a326a0c4c5c919c505fe407884302cf0934302414d868e04541b0807300f218bc28c814d04e62f741cf86e100f214644e785c719c6228c45e811b11650536039811500f214644e785c7068e0d842bb86510f361e4c3cb86fd11f21d543ad8b7102ce2ce45ad860f0bde05340ba864907ee14e4053823282eb104c20b85bc82cf2dc4185864918f62074411839f0a721b94388414d8ca21e5c3ad80790a32273c2e3860f09321e64396879311f21e6c37e80790c920fdc29a81c909b6159c25b84f70f91045608a87f482730c142254115822a1f741f68c3b026e1fa42e784f10bea1fca08ac36100e60d1c08a8273026e0e7c3f481390dc105262fb845e82731fac3f2811b8b9e194427887930bf217bc47c86ff0a72192208ac7d900e60c2c37840b786fe04940608447114a046c12787748167045c12a85c700ed01ce1f783c300e602be5d8886e80e701cc05780b3016e032e1118188817722d442288cf139217fc14c8cf8816f01cc05780b3077e111c1dc80c1096e02dc19e8a3f07e20f1c1e283c300f202ec09c826704d207bc06587750032016c0ab8161022e0df42798517117e045404b88a70fa6230445a8b27087a20e42b287310e4e16a447c86470c9211dc62a41398182111c19e8a3f07020dfc30e8125024e046c09c805b00c21dd462180948273030414d85c70272211208dc37f024e04940608447114a22a45c08774822b0ee40d040cb867a28fc092838302ae187c03080d302ea025205dc0c1088e0cf41f680bb07020dfc30d87e7024e05340a4814b075e286414a82e311520c8432d80bd0b4102ee06a80c104ce2bec51f80c104d207bc25b833d1022152468c8649157222d43c684f300ce1a8c0af888103020494510809502fe01c415d831b095a2a5a059c3bf088e0cf41dc8a3f07de01e4317851901660e0c1c08125042a032c019802901760582065c62f18061d9a060c82d016f0e5c42d40b3877228fc1f783bf00f204d43178519067a0e0c1c08117024a049c05981b3017605840658815018205f408a875d04d6346c04a863f0c8202dc495857509b504560be833d0c5e0e0c28c81b3147e0e0409280bb02c2009408d819f10262acc49540c187720fb451087f705d203ac68c8063186502ee0f781f705d22882059c3bf026a0cf41dc862f0706049c09283810a3228fc1f784c70176059c08a80c1067a0e0c0a48127024a0e0451f875d043609ac68d83ad012a18fc320818b0165059e0a480fd005a288417480951a2205fc15d831b05b22a5c255860081770cf431783830292049c09283810a3228fc2638273072e059c3b78115043609ac68d83ad012a18fc320818b0175059e19e862f0706052c06a8127024a0e0428c8a3f01fa00b401a8a2102ce0aec0bfc46f0c7e2ac20b3c3970ff634644278459095a025417282af05a617ac2e88bb682371464317863b0b8e19ca065c255072e046c3b7826b00c6032a08dc25500ba032e42785d300ed03063878c030af502ce0598b4481772bcc059c5750956166a057c073077e0ee41f687dd0fc230ec19e87f50c5e04dc1c183810fd2045c12a85cf00ef13dc21e80bb0ac901d611a847280e702bc1f783c300f2046c059807b0f5e219c4308167102e032c111825710de030407989c90bfe1e3436186c500e20b0c03987fd03ee2ff2039c3c7078a152403a807700e62c9c33385a70546) (q (ReplayFast.packedGroup 6 0x1e0205dc64904121fb43c08423084e0cac1968a791072198c2f8870d0d1a06b205bc3b902fe0efc2238021078621c43fa806307da000409d850d0faa02ec45280b704d207bc091835d0ee905fe01088cf004220b401080630166216a0b4c037083104ee01080af815e232207fc009108901764c383bf06522d0c56a8c530f361e04376864718f619241d283a30bf2149410682df08c500fe47887530ec21e54305860f0c9e17bc2fc84a5091d0086031803f02d207641f680ff04d609cc1be87cf114622f409d886f06d2084c02e86510f361bf436986df07ea06c43bf81a5004104ee1f68001117a228c13983610c5e0a5c4e788b30b8e10f44c388430716194456a8c530f361e5c3c082550dda1d54323864918f616f42fc85350c2a16ac48f813b088e0e941d1852505be05fc386413b914a04ec02b8766871718bc1dc83bf0e1e111c19e81b3020a15ea1bec18904d50de6018819686bb016c082816084d7018c01f816903b20fb4000837910560e5c41587d107da03fc0c6862f178e34b45808aff088e261c1dc833d10860e0c1c08127024a34441ae82a30ece087c135862d03de025431f8641095a275460f43799a5a01e21aec6290c4a0bbc1db41d990b206246038bb082d307640b44231949204520ecc023118e06240118827016708e4059416980c602bc42a40ff8a32000201fc0630fe600fc08a401b8bb60c2c1cb85fb04622e7407f86c3093a006a059c3970bae2ea42fa806b8c2a29da01fc7dd007e29243ef403f8fba0e5c57f862f04e60ee41df87e1067a0e0c068803e80c7018c0b480b280c701ac03181d902d20fb4000836906b90dc6033805b19610d760838513022a194441587d10f2629ec47c84e109c614d432685fb108609341ad895706720cec47b835d0ecd0da608a8cde86bb164c015816082d301ac0ec806302d2018c190cc0506161a7c4374169820e05a20ecc0af00d6018c19081d9104d0c86602886a80d7018c035832080c70cd4057835d00c629341b3c115118d0d760318321822a1fca18dc10f01f61dda031c0630c5e17441858bb9119d018e057806313da0cd4083830b1859018e3fa862f066a018a021c04300821702189c1710752044c0198aac85fb0e741cc881485f308841af42e9829a2a22172c38f15d90b8e2e58448807b141c402401b807a006a09dc33d02750b661cc8d2085af13d4251402186920082169c4fd19510b262e78c50858717244cd42bb89ee165a108c39918d1026628d82108037026400d42ab882e299209dccaf027501ce1a0807285530cf44fc42a581f225c2151c5110e110a660fe8c7880631214018420b866a1c4a0ebc32d069906a60eb83fa82db09cc05941398ca2168c65040af815e09cc01180b3822a233a057cd2d0046233c03ccbb90616045202ec3c30775008e057803500f2008c09a83bf0416216402e82f116ad017645e87cf0aee04e2011c0af006a01e41d0820b0f9e228c45e885900ba008c328879b0f261bf447c8c2707e605b41fa4023917a228c3e785770045017645e87cf00ba00d403c8577098e1fcc05986510f361e4c3cc86fd0dbe23e439683f307ea247418782fd0d4a06a40d28bd310de0a5c45984f7120502ce02e80790a320ee466f862f067a0a5c4e78383070202cc45942978a2a275a13ec32715c9082e0c4805c83cb13dc51b418984e604562e485f50c8e0f5c5d88bab0f020c3c17e848d11e2250462586510082082c1e1811482ff1abc13140af82fe017401a81e5026a09f41df8189117a228c3e783ed16862c0c3cd879306ce1bf447c81a1015e21ba13ec879026907961f68bcf066e07944218367037a17ec1bc878d10de1bf431783f307f60ee40e9870f19b20d620f2cbcf0b9207942e48987027a1fe20f2c17d130e289c2a0417f80ba01e40f2813500ba2d0c3c988f910f205fc3f941e5898e2f3c0f2851504221fcc14b87da83cb2f3c13e84af03ca22cc41d8297860a2ec20f2c1e5101e05243fc41e58b9e0794146c9871085079648e85f503c909f63f487f302921f6a12dc651127a294211ac4b70cf508ce36a81350437047449d42098fda192430a87870e8e16da0eec1dd0df100fe19e83811a360eb431f803f057507360e68b6c83bb1a5435b8b1883432c244f6825304962e5a0c5c4111146175c67e416d96e214e417e81cd0341008e1df83c5078e05b41878b270046062c0d0c9c1061e1a0435e8305159a1bfc3c0878d0b52179c36982a506562b92011c0e70a72008c55e416d82da062e2a384f9157d05b6073816d03ba0fec37b818b09f22aba0b6c3c7078a0c4c59386870e2e008c63f85ef18f62edc3c485cf0eb612a4306402381ce14e4324878d0f0e1b4c38e8ae513ee008c41c40af96e20f0c50a83c107ea192463d830f039a315202ec05d006a02bc40b87a3103a208c1e186510f361e4c37e86d30dbe23e40de891d0fee2d1c40a81b10efe0fd447381a5004102be02e830b180a02ba02ec03500ba05b40d081a3902a208c40e87a31a5a1f144158d2f176e191c121822f061e0bf43c0878d12821b4c6458650834318bc19a87c50c8e1e0447889410ca20ee41c08255189620aa0c5c8f918f610520c4c1d3055505b602e803506162c0c09a833d0ba20c2c3178c0302da261c0c485d1130e05b4185833d180621643e788a3117a) (ReplayFast.packedGroup 6 0x233c057885b00ae211400d803d0a120ee41df84470422204400f80230042229c3e988c1028a204200fc02310b6233c46087d3114e008450181cb0f1a007a02bc1cd00ad02be01188cf0166008c43883c3015e211404e803d0aee131c46088a7004202dc16c8446816f0cdc4a3814d06ad02ce01188cf007a02cc152882c8167008c04e803d015e2114059830b14521a62059c3350036142401183b9077e111c55980b701661a74312864109be10c456740b38faa084c30f862509862eec17440af804627243c686fd013a00f4010811505fe34941fd80710392074c408810d0aae067a04ec03d00460304010407b89f223fa03cc02307720efc0bf8446807b008c057402f878a0f1c0f0809c8047008c010802f00f601e401e885880f3062403c407b8036143c010813100f204dc1398999128e2f74310835704a2095c0bb876707860c1405f4023804601e41398366805f008c00d80790c5e31f4010813114b20a5c172802f159204ec4f64079803601e40d1802f0a1e008417e83ed016606c40f781ad150e06340b680dd0c42187c30d83b9078601ec1d883af02b220c40b882b31a521dca059c62f00f2006c0d1802f0a1e008417e81310166208c3d1881d0f4a20a440a882b03c224b427e856d01ba111c607894f077207343fb8535102603fc00480d2816701e401180b3004103fe31284c302ca0aa409540b39a5a0bc405982a7031603fc3e7856d05de09fa0d1c0210aee01e401182fd03b234b40d180ff831602cc153830b0f9e0bbc3c6879b176e31ec32485f901fe07742a64079804204c40d48d2d00f20454415407980f20c820d4c62f16120cd44f68b17042a024e049826c82772e0c09d40938c5e0cd458b809305da2c54301402f87da00bc0d441ad835a21b204eca8b01be0bd43c68243045e1bf436986a3184a1c6c04e898c85eb2a2c06f8aba80f301e466f42f180f2216209cc5c902710a9e5a98c571179007e3238c59003d051634c878d0da61bf41cc81d3028a0fec60d83c7061e0a9a00fc5fd003d03fe63d893712da1bdc07f870c85df1bf40e589ac806b00840608035119103061ce882d0726030419a887082d704c41f6839912be05aa172c02311890b7e08780fb0ee908460bf80090ab6020421a821085b30cbc52b83bf0dae1b5436c86e911f21bd43ca83a518b2191c32489270ca6149c45642d39932233a152c3350183251c5a4401b8036233c00d80c11169015e1cc89c9047e02fc3c082f500ae2504655417f867a2acc68e8ace828b05fc0a2428d847e048a108c77501f233820e6c3c5078e0e644e4823f0f1a015c37e86d307f608440e640ff91ba03fa135c56d04d62792143c10f01f6005a07fc39901fd09fe3cd864e84130cf446f41dd8a46193a0e5c3990dfa1b4c3348b2701ff084468a80d70d09034e10484e080bb042c0cf405793920c0c3c6866b0da6084200dc0d301fe008400d81cb007a20ac143862f11661f4445e88a3004204c428589cf0b8e10f402e8987088e210c19e827b03ba0ee41f28c53012a095458b827f00ae09162618cb083bb0cf427f87d1073207741c1880f022e074c06f8cd10d220502106c3c301b9072e00d811482ff08bc121823f0732074c06f83f50dee237447c834d0c8e31644b6832d048900f64378cdf05c9006e069802101fe05fc459801b119615b401e401b9166008427f89450a16008402987d1117a228c3e7827307320ee41df83c7078a111c00d823708ae077440781d301be051c542869510721be40e5401b8a16014c3e888bd14a6203c0ee801b10850776177820c834303e4085801682ff02cc069401f85b2007c184878d12da31fa0a2c39903a6037c4c083f481a7034c42c802101fe051441588b309fe04c41f6843d02fe21bc66f8cdb023a19443cd87990dbe1cb46538a5682ff22cc2e787d10c5e0cd45f6828d179e0d6408780fb0c850516459802100a60e7427f81dd119607842b6817f16d621bc1dc8603022e051450f869505fe1cec421891103410776459802100a60e7427f850b03ba203c086855709ce00c4243886f19be04743088c6c83bb0e740e981dd10de337c08e8c6c83bb142c1ce862f139e171c18581dd126d09ae577893118250836004820c8427222c666420d8aae2554104c4df111603e420c41ef9052205c0d9c56d072613320d8c847181a215a069c0d3022906b61e182e48353008c42a41a586be0d5c19c8b8282ff0f0c08e82d282db0e742ff89128277304440541238bfe26d207fc023115e231c060c5d500f102de2a78aaa813703d43de40638a6a25e2010c02100c6026c4678a030229026e031802110b6026c43883c30245026e04d802102d9026e05b80630042216c09d83ed0fea00042bb88c10fa620b4060817f1022230c080844714fe0a9421988cf0eea026c07f417f80c60084060882d10b623043e988a7003e1e343cd86470c9225b423b88cf18b2240447086f916f605fc63f8c4112b505fe18481a882470bc40d840b7804225cc62d817f00421fd41f68001027614341dc83bf0786111c438833d016e20445e58101036502ee30f84e0816f008445a83b902fe0efc22387f5078621c419e843d00c6216c1f68001027614343ea88c10fa6229c46785a30b9602dc05d85350a76152c0918c5918fe025c45f861f1031048e2e585a3174a))) (q (ReplayFast.packedGroup 6 0x1143ea8021011212cc0898091011e012c3dd87c300761ddc6248735026e1174287803d12e908f6007800d000a011c00b856d02261d7412e864f0f2e1d9c118c7551895012639a800f000a003411e80478faa003c002800d008e145428c87350eee012412b875c80931f54007800d000a011c28c877701120244047850b12ea145439a84b709e6044c3e180490ede0e3c00e89e30ecd011e0078005001a090c02387d50042003c002800d18c2195c39a8767087209845f98a8114a217d429a8a8c823f178431e4047823e0014007800d0eba1d9c089800f001a00143ea8047008a26ec3bb83950461097e280853f0c4500860078005001a09c400b825f0f4a1f540898089009601143dd87c3007609e43e085dd133e143c28d8779004204dc01e427984e2003c002800d047909c612f87a5001e0014006826104861f54285855508ce023c32b86390aea2a0423c8598809300643db8113023a1f04024804513061f443d485f704db34245164261801e003400287790faa044c022804700321edc4dd8c6100421f043e88bd119ba0354073822306be1eb212fc00f000a003412181130faa01140078005008e003412e825f0f3a26ec00b8cbf0fa1097e089839504621f4212bcbc9022508f662480168463044c12e8c4b0ea21d143ac86df000a125c6598a1104461eb443a8356839f11fc25841138f6208c4089411f801e00340028242822700643db82570f5a1ec40248045001e0014023800d04be18ac1bf83b90faa044c08f8779096e2cbc3e68657137625ac01085150f8219443c988e513c61f4208fc7b70f62011c024837f077208f419480450f761f0c0078005001a30ac00b811f13ca15b43b4879b0f261e644e886ed11f21cb439e8021074a191c32484fd0a4a11dc0d5853509d6138425f850f0bca073c3e041138f6e1ec4023804906fe0ee411e87ad0122023c044800f000a003406a811312ea30ac00b89e504c21e6c01086d318e22412089c0d5008a0014023800d098e27f408989bb0f9909860078005001a2cbc08f8c370ed1097e65787b084af1ec4002820b195d08f63d88091011e0224024800f000a011c0068a09067a08f41c483d9048700643b8423d8f6208c631787d48457141455f40158836005210ac3d9067a0eba108c24f04c9054659d81511345083e2068407063a22da106c5fb11ad07461ec89c281ff0d3c0e886c8806b0f64426402f81fe00bc07180348413144c31e4037806e114c6584207872a09aa0f7c40d080e0f844ce41e1874a248c323405d80fe01720ebc18d0335016619c82491231015606b81d6803b047407383270e321c8c36a87250da619dc166836f0aca0d3c0a1814100b20b8413c801d013e10f402a41dd865219ea0ecc5450e6d074e206840503fa22da0e6c5711899005628989d704e1004e19d80fb17c5002e23880150016004c20c841d09bd01ae0358ba683970c3414240c9864e03220d9cb2103c906a647388e1035106c61dc826a807b14fc2b684b704d604745e1843f07aa0f4c0ef872f0e4e1a0436f88e5170e039401e41af960a2e3440d417f82fe0d5a0d6c85f15e22e8c582881a810f2244000808710be06bc4468513020e1edc34c85f50f0206b447889510b8e168c44c8cb714f6206a043c1af010e22320d7c4c7112206bc04c881b07ae2ec434c8275198906be4488493110d06b630f86210a32191c3c38747020e0d6c2718223084216e444841a98f0e2a2a0d3c7010e29068e1e883a5035e194a0cec2ed0529063605182af1471024e19a862f01262c5a0c5c2b9075d0626578885e82ff088c1eb889082db143c28583e282d717dc5d68ce882cb185459141598bea282a0a2c3290bea2e9a096c223025a00cc07d8771049620d440d8b670902224209dc78b0e7a006a096c0fb0d1d04ae47886d50ba2097448b4115864e1d7a07fc5f3143903760ea801a818706e409540c18bea231a05fc649120e2412017c839069a035c01740b3847e33e2057c0e11861027629e80c280f30c9c194885c80df12e42684059834e01ba01ecc9f066200f4341405781ce09f427c811d0d9500f6107836e807318fc6834035847a0d4a017c667107208ac1a540238a722dd2010c00d000a1dda00fc36b06da098412f89fa803713f449c40198042008c00f88cd119e00d442d80dd0032008c01088a70fa6230401a885b00ae211401e801f119a0834438816b07720efc01784470422204200cc0230042229c3e988c1006a216c02b8845007a007c466820d10e205ac0f0801b02620fb4279856d01ba3044496894f078e0f1440884470a6a002403c833d14ce02cc21880810eea06740cf801902de081c04b8059188e2c9c01c878d1072088c63740358046008400f88cd015e008c00f88cd004200d404e8c0a806b008c0608845006a00f4010801f119a0ee41df8447042202fa060c023003e23344e48781128227940118021003e233401e83bf088e082405fc81109fa304201ac023003e23340108035015f06cc4384035807a008c279801f119a3044408810d066a02bc4228919006a0534059c023003e233460888110ada00840f0813107da253c4968535025a111a057c02309e6007c466803d182220444e487811282082458e8446803f008c46780af10b6007c1188870803f008c4678c990046008445387d31182) (q (ReplayFast.packedGroup 6 0xbe153802e807b0a9c01e401d854e007200fc2a7003d0aae15382aa86230a9c1884391854e33521c5c2a7184906ae15381aa83cf0a9c0f34389854e2d921c3c2a712b50e1615386fe86fb0a9c386436f854e19aa1b6c2a713f50b0616088c886d7080c02543699892059a1b3cc49029d0d9607b810903fa00644ca877086bb1aec33b80510286051c08b80a514be0e120fec019106900f6646803c803b0e3c00e41558bea055202bc38f00ad058e0dd816283df07f40f743538aee19621a5c5770a390d262bb8560866315dc2ae432d8aee1482195c5770abd00062cf800086271674000430f8b320002186c5a1000107fe0ff80008407080c00041f183e20002181c55100010b962c9800084cb153c00042118b1a0002100c201000107ee2ca800083ef163c00041e98b2200020f0c4ad0001074e2aa8000835b156400041958aae00020c6c1f7000105e62c5800082cf1434000414f8a32000207fc657000103a6285800081b707ec00040c78a120002051c515000100863a1874712821d9417d40178c5e06b200ac5f50bae08e4035400f841e07ac051825707b61012001ca79004100060008829018e215c38588ca8003233400080db00050006001800110da03fc46540018002003c406831301d2053c00a81f5006a100c196804b002e099c561414f824a03c42b4804509360f7c00040e9802a003c40681e913ba000200ac31306320002007c0e90002232c46683130632031c42b800f0029015615c8269029e268a007c0c710ae152407480550bea003c1118c83116210942ea8b9e81ff031c42b8327061a0d241eb40e98006233406dc13701b5015619588cd00aa0056462801501b722c416488ca802b000c00a82e480ab131c2a480eb119a2b2427b88b10c9212dc3c3871d061e1352004c42509aa184c639400380062034004887d04e6227c3e580c710ae01543c0878d18b623c436983cd079e241450980e901b6232c11786ad1895002619580ff0011058e0dc81b7138503fe4668019111e18cc12a80550f0223c462588ca80130024001880d10da03fc3f880df02c6239a07fc019111e0c4c18c81d303da0ae40fe83ff055e0eb40b18313055e006444783270006203418c849f11ce0d2c46280d5044609944d9865f000e05e450b853309c900264668019111e0c4c001880d0632100c1dc83d9008e21b408a88c50776035406f87f10a2601d2001c3130032223c18c817d000621f400480ff080500261898009014606340b881850422005a0b1c1591195000e001832a80ab3214323400382c61fc444f87cb190a191c3c0878d11e225043698055120a284c07188cb045e000c358822f04e62d445bb82631895058e1898019111e05f418c8a0102ce11f442b83b901fe21f4194816301aa1aac48282470d922384373878707462b14323416386520ee4189819500fa012c43683030a6a06640b181bf03c20e9402285eb0dd60bac47082d10446284a0cac329033e065429a816315821922196c00701fa01fc0bd431386260cae0638856850b17fc2a48aa2809f013c14280510cd5069e23a842d034e12a203ac1fd00e90c8619a89a305320ae40258a7d02ad0c762d18d0f19f10b9617287f0862721040b588ca834317ec62e40ff901a011c0fc83b900fa068429a80ff032a23642f58be481ff068429a880d0012011c1ec886d07722dcc35588570fe20c9c1c780ff077a17ac32281d78cf21e0207fc38f064e035411180fe83432034023807d001207e40cf81d716e61aac0d08312861f108420d8a72861b031c42b86990f021e3447889410da60d34328836518950c26212876c86071924081c78112822dda063c0c70fe20c241ab835f02060c0a185c4250bb21d242dd430984460f5c46542ff930a041c289835906be18ac19c816909c50a1e2e885fb06022ce2063c8cb050e231417f83091082031c406854906162c24442886c86170a1c46283091082031c406854904462b82063c99502fa031a184c1e305fd0c162fa807a85ff232c41485a3050e23145cc880d096e02bc38c871f0cf623a41928ccb06ad0a1e46582ff03c60a1a17fc82913320bfa143c841060a0ce4181828716950c164ca828706b10c0e19c833b002d0bfe4a3801714b624fa17ec61f0c560ae40fe83df00910bd61e987290ef90bc602383b085df0ff4154812706fd0bb6093804485d312543a842e5873604dc4144233872a08ca102c20f03a607b412b41ef863e2a5a008c0110566002410241a981be06a2002c00503dd05460028150841f001410742d9800a283a0ebc00503ad0636002818c82d300140b441d3800a074a069c00501a5084e0028212859b001433642b9800a2cea112c00504490aa6002899c854b00143214297800a271213fc005070d09f60028cba84f300144d840a3800a028a138c00517890986002841e84bf00144d34257800a1b1a121c005083108f6002846a822700144dc4095800a11b2048c0050839023e002846481130014450404b800a2692024c005117d011e00288b6808b001404a403b81be239a007c54901d6003c010c67106a1003e30b8a62801b14fc2ea84250bea097c3098cb4800b003c002800d047a1f5401085dd009100860078005001a011c00b869700760084023808909661f5402580450a36117201dc00f000a00340238017047a) (ReplayFast.packedGroup 6 0x126422e40cf8a7e00342fa8cb91076191412a80670f0e0a6c3a3842e819721140a7863d018703fc0fe4073905a251c4cc822105be0d7a013c02704aa01ca05cc62b0c3e130c061838280e7233c02accc50d31009e41680cf054e015406580271192216c16080f10fea01cc45a85050b2e233a039c3d90096025c05c80650b8e0a54141822300e504162e5828c81e3216c3fa837f022e13e425b8c630806036c5308810804f032c41682a7019e015401380a793522cc2013c105108a216c3fa837f022e04841c0862b148e093c14a804d004e00ac05384e309e6049c078881106a60b62078c0df01e104861bf81210fe9049e0bc82110815049627e8cc28243187c2028403039206e40618b15024213f42b6894f0a6a138457e832d089e114414e41218c3e07ec17284e0820b233c0b5885a8197032c58440f183aa04fc54540cf854e20b415483e10632211417980cf06fe0a24467826f1612216a067c31905520bcc0948845119e09bc241885a814f291c3c88033014d02e61f0804b05522a42039c8cf10b6111c19487d3114e01cc32383c90b4e1e0407180d70dce25043338b5103460dba039c8cf050629da02ac82d00520a9a024c20102ce0582014c04900e600a44598b9100a901de29f8ae080e718bc02a80670bba31f428d841b0241012601488b500e607d4024810107850126039827300aa0124110885b119e168c46484b7019e2bec123884519d21d0c03b83d903ba111a03bc27300aa0124110885b119e01cc46480cf15f6091c4228ce90e861c9425b89ab00ee045c05c8962819f01cc0fa88cf005222d403380f1078e049c154884d06ea0dec10e407384e60154024822110b6233c2d18223102201cc22380cf119212dc075898f03ba1b22067c27300aa0124110885b0652233c26380cf01aa07b41238a4b1089033e01488b500aa012446782730442216c1e1820105fa0a8c3ba82470ada211461e8ce880e7012401488b500aa01cc0b48775019e00cc2888151191e09ea067c05500920f644088273044200a445a8067153e033c078c9a30572055a067c8c9096e09cc02a80490442216c08b8077017215b416b8bf909d501de100810480e70cf41ec80550092085c51089aa809300a445a806700aa088c1dd897f024a216c46489a3057201cc0ab80d501e2033c40882d70e461b4c4c781d1088d00a60a580550052088c03b811709e6233c02483691191052e1b38028809310f42b28cc10b0d00a6014815318920802014c07708820154111802900c20a4c0a5804b139e291c024861f119e32c427688c882a731240a9400b812a08f404783490015054e03b8127055204141bb837b053a11042ef80ff0c7101de4d182b900ee057c1b38c4902ce23244d182b900ee055c06a82bb119d01de02a828b00c2012c1bf407380ce25dc0af405580aa01cc0024055862e0152039c07300ee0954133826902a2054c07f81ed15f620442a48cb9119d054e039807704aa09a415c856d1892193c1a987970eaa07fc0338c8311020aa20a8c2b900ea0bb40ad407785de0a54030804b00aa100a039c07300ce01dc177829480ef01cc28d897704aa32fc467407380e601dc02583fd00c20a5414f826706ee18d414c809b069501de0a88077020b049c154840280ef041403983830c5e33ca039c15109e604140a78167116a232421e85cf076e1c6413f815304aa09a41338077022e0e0c30f828501aa0c840ab885b00b603ac3ba807310210a1646488b503ca233a0a9c2ef06fe054c14a427f8772012c1fe8c5300c22a9a0ffcc4b116504161478105052a01541b9840283db026c4644105855207b4147812702ae035444082e9020a03f419a84f3063207fc42c882f10aa0a143fd41ff8c4209fc12a8319068207fc3c988cf167a053a0ffc8f903fd0d061928c4b0b461d443a28ce9168220fa174c62104fe095418c833f06820cd43b7873f0ece0ba4625428f8c420f2c147827e87970184025805508160d04033833f00b61cd42e78b9b01fe291a1e4c85b088e0a0c50641ff837a210a048c4c3012107860ff81e100010f1e4bb8ab4862f0c5c15c43c58cea160a1e1c0670a2205821e0c0fb021e023a1dfc995077d027e0a0809f02850efe4a3876904a624fa1dec84711a21ff2035c5ff00d508de11b80e314d50e4e07f8392863f0cac0f8820304ae011c02282af09120eb4297856283970e6c11c85f511d501ae11f806a80a301440e542f185520c7c0b782f0877703cc092832080e70494078856900e601121dbc8f1182e2b544f485c28767113418643b18c9e18241d4c56709320c3a1d2cd330c110e7e2ee80a30c790e5e1dc82c682c7231c0b1883f0bee06f43c0878711e225043a385a30b920f5c5db8a4f0c9e16cc5d58241060e110c2b681a6858f101420381f1055106ee0dd8396840f0f346934163918e2654103877904a62c24435816310f6040c34c4207918e0cec5c88356836f0d144c2877882c7006444682050fde006444681b707720f7412b8019111a058c4358bcf104e081c1c941b7803222344be820f080a0b1c12b81b70759058e1ec820f080a058c12b439d83e2080c0224399803222321cbc2eb00890e4e10784050406011a0f3c21702d1015e194834d0d921b541e58a3d14ae015c49483c9013f027c0f342a78032224a027c2a7009d)))) (q (q (ReplayFast.packedGroup 6 0xcac18f814b03e2080c1ce81e9042204d412b8639080a1884175835706b21224111824d04a60354034843b0106116416a85eb04b61f7c3f987e9096e0cbc18e425b84be096c437830b10c9097e410882b096e13e4171425b95b22f3436b4191932a036c571819106be094c0f241bb80c6265415e84c705fe251c0dd80db04f21bbc46881a5026a05dc1298ba30eed06ee031825b080a251c4ca825f021e0f040058095040606ec041860105a9097e4a3899506be0d641298621011e08f41a480f084b7251c17f899504ae07c40f5800b06be0d641298875128e265415e800b06be0d640bb82530eee2e8c105400b821e137400541e5811e08f41984063880e0ee403141cd829e057c0e6800108aa18f20a5c0ff12d6084412f4119801a216a06cc32f079a0e8a011c5ab029500360f280d90f5600343ee8859023213cc074885514a2008c3a8421d84be00fa006c00d03cb098c06c40e58a7e191206cc84f043a143c42a80a30ada03643ee8bff0e3a24bc4b4813281b3213c28d821c8047109425b88e50e8a0794267802318e6039406c8547055500360a7800c84b31e1c3b287950c8a182432785350751046610e88590baa046400c884b12d6211c00687dd09fe04745288cd10ea617d43b0879504b10036006862f0c7204661338118801b096c006811981fe0462006c21d10b2096c0068855094217d42208c4509f615b43c185350a8a1fec0fa8c9502022adc1bc84e684b7096c10e84410032212c6808201080d096e1dc825b10b1099e10e82638882340212dc25b043b087408cc0191095013e2e8825d0bf60c04143860b07a60f543b0876b0daa1aec08c804e8443198c1c4421d844203fc10e8847109e2cf43c987970e8a1d541338263102a21642fa8cb318960a445bc4263967a1e5c3aa826284cf177440a826391322162110c21d108e213c31e85dd102a088442c42598c161944179823187721012110c8990ea61e5459e8128843b213c4e785dd102a21644b585f501fe2de459e87930f2e1d143aa8cb304ea312a10bc407081a2a540e182e70089048e2fa83ed04e6168c2e481230d321e043c488f112821d6c3288b5100860f44061420981fe03c2093c0ff024d048e2e485a30bea0a340d08123176201545d587ab05c20f341e8822d015204ec13140cb8132289c57189990ece048407f80db058e10341dc82f30d3d02664078811041217d404c80ff073e201c21e81db0196202a04cc209102202640edc2731332076a04cc80f0bea202c29f800d0c8a201c3c087870f160264392871d0e7a04cc3eb4209901e1fec2e485f50c8e1e1c3a3820919d200fa104c3ed057a17d432387890eb61e044a086e706521e7c13981ff83462d4406141db928e076c49f876883fb0b8413141fb868e276c3fa41e199ce1fd202cc05903c107b61f5840283cf009c43841e1821a13943c884c304fa24620e8c63f0686062a0dcc61f042506a62bc860882f3130c0974059821a01641af8ae302d104ee357836e8187182c0618608814b02945b740ef866603ba093c0db081902f61008977080e10341f0804b017a0784295830c819f0bec305860905ba030e0548310813b23d44b6836318f60df2037c4e114de139c26181e7075d00fe0bc80c3019e20c401f813b0ff22b8c037853f107e0694377812702ed01be0bc80c30276210c2fa87f9019e20c401f88370f4e19143c087870f16250438e87470e7a06a45ca83391332237c1ab8359102620fc11180d50bae140c04e806f0b1217b425e41a982f204ec42185f50c8a1e0447887f9019e20c45138899102504ee0d4803f018607542a2813a83532a2c0614179819e20c4061803f105e0e3c0fe817903521fe20bcc82f018605e44098323019e20c401f838f018606e42d6883e837321140678831018600fc63e850f0c42187c30d8d2904d62bc41dc844717aa0ebc178873f056e0a5a0bcc82f019e20c4421815b84ba28444798c4a82a7276408b8c62819f211431780c3007e054c41f815b090e20bc63880cf18fa204c00a884282b721140a9883f0c5e030c3fc8545019e21144f78c7d0b8e204c5de884282a72cbc06141518c0e2de20a5c2590b7d04fe12e8a82824f2e8c419405180a20db2078c0e90c71032e51688f3149d030e42281fd01fe030c31e80cb10761774409884301fe03c2065c84503fa03fc061863d0b8e00fc42185f50b4625ac4188a51087a1d3c3ab87510932159c47c8915061d030e42280e9107e028c41d84f3007e210c2fa80c31062047413640c3908a03a441f84b7014620ec01f8bd1135e03544f6882e807f211409380c310861f6c01f883f0a7e032c40985f50bae2e22093c8430fb6032c4098845024e053c078c0f1025309742fa85d7113232e447887530a6a1d843ca83b0824f210c42287db007e20fc006883b0a3614fc0658813108a25ac442883081e325ac418403f8fb603c40938845191220c40658813003220d412e803f167a1e5c1188842807f23dc64485c71062144c41b87a7040200fc41d8843197214d41d98a80807f10f42e18c5307720f4c20582f3007d049e104884481e31f6c42280cb003220d407882ff105d0486632869881e303fc4098b3f0e86284442140cb908a032c2ee80cf90860b2441d40cb908a032c42180cf107e144c20d83230ada019c2fa85c9177e) (q (ReplayFast.packedGroup 6 0xe7c4038a510ea21d140598a2d001a076c405403d84b60a4a019c77b101e17d42ee8be7167a0bcc3c987970e8a1d5462f8c97189500c600c88008047174412e83950c162ce402787610ed60f4c00588f102561b4c35d800d004608dc028401b81ce0e3c02b401780161dd2007cc5f05861d0c17989411869002e019800b0062003c00b886b1482202c0ea85450036231a00bc1570066005c00780d5007a049466c4031806200ce00b80d50016003c0ab803313fa06da019c01701aa002c00789fd0fdd00c6019800f0062005c06a803d896e17d43904033806200f400740318016005c01980310212202c092800e8067005c06a800b001e0cec07b805310160d5c11285450066209a029c00f00a600f645187cf0079014e0078503002e03dc29f85f515a61c9c39c8ca500a6200c01e40538a7e0372019c39500a500c609880170016003c08881571706103c379803c802f09e41af823306b20cec3b382230016003c03b87788017003c00b8233049600c400582ff128e00cc3b3823d011e02543bb88df101207542a2801b80361cf40aa4031802e00fc12582330032003c031812d02a21dc404985350a8a138427288010a1e00c45878ce1035e016442f409389fa01a200bc97d002d014e0ea801b176a2faa00bc4c7001e111c4cb801700160d5c0d282ff06be0a44315810f06360754109820b09e615141034017932e00640078063088e005c19a81af0311005e0318447002e0d6c08780fb054900fe119824b012100ce19d823306aa0b3200fc257038e0732007c00f007e03cc057400f82ae00fc05780e90146053c0b1800f0c420d5c1ac8033003e1fa439a8ae3060a201a00fc00f0c420d64074814f0146014a007c03f0c6e024c051814f001e055c1af835904660cec0bb877717921cd2007c03f01d2058c0a780a3003e02bc02987e9060a201c06d800e8127007c0ab803f015e0d1c00580a902c603cc0a780930fbe0c141de40f38bea18f431c85c70c420d5c1118cd704b102a607880e90371024e4f682890125007e057803f0032018c00f885f12d62c3c0748801060a058a00fc03f003202bc2fa888300c60d840d780f3110e1754094881b03d2111c5bb83cd065e1e6c34f8139074a1b7c0548427003d04a601f8019015e03cc4438bc900c503ce1cf80a30252206a057c15102ae02bc1ac835f067608cc3b340af82ae00fc06a80af073e028c31e863912d6171c310886f10560d5c12e822300661d9c07d80f302c61fcc27c8395023a04ac34886b30282136414040af807e067441588b3015e024c3f98bc910dd02be0a7811e80a713cc01f8163003212dc029806306ca2984400405389e600fc0b180d500a604f40ce8093168e1fdc40b8ca317f202ba0cec225058e096c206839d151e067209ec7d9044a0d5c3f983250611014e0ab803f02c603540298b5d1a321f5a029c273012613cc01f816301aa0d1c029813d066e111c0d983bd060a21ba09ec03f02c603541ab82230ba62f2443785a3027906ce1ca8aca827b10940d9409382ae024a01fc0ff027a111c19b803e827b006414d80ff010e018c14e885f161e200409e862f066a03fc1cc829501f6043c14c82610c5a087c58b429d81fe0a7434c8150853b03fc1b081af079a0cbc0eb8062853700641af8233049603fc4b28770835f06bc031429981fe18ac01f4297849605a214ac0ff0c4e00fe00c817e8017002c01f4293872600fa148c3bf007d06de0db803e840b081401f428f868a00fa008c011007d017602e803e841f083c01f428b88fa00fa144cb35007d02de05b803e807300e401f414d829a00fa143c2bd16cd0a1644e803e84af095c01f4089811200fa13fca93007d09f64fa803e84f727ac01f4279939a00fa137c983007d01f603e803e84db0ac401f426b855a00fa134c2cb007d099e18a803e84c70ad401f407f80fe00fa12fc2b3007d096e18c803e810b0af4042425385aa00fa040c081007d093e168803e849b093c01f4247848e00fa125c24b007d08ce129803e844b093401f421181be0e3c43141f1829e0004189847b096107a65e7803e83cb256462541bf855e00fa0ddc2cf007d03360af80cd02c106ae0b18854813b23e404e4191860230220bdc04b0809055e4ca803e8287047427c814282a3006444840cb91c21e1c36486e70daa0c9c1e686490c8e24ec2a181aa80b32bc4223402f8d9a284a012c6d316ad003e02c800f007e171c33e400f80b209cc00c88870c6a0b6410789f510ca085c2068407026a0f3412b81c7037e003c0e680e90fd222bc412800d15c6002c4ca89490e69003e02c82730032221c31a84f30ada00bc00788af0a3e12dc0fa840d080e0ee44f287930f32239439684d1140e035408b8157016a01b40238007004a05ea02cc019110e05f431a8821044a22cc09a80cb024500be00c88870c6a14d429f88af001e208411280591166048c09a400f8a261fa431a856d0c9e09cc00c8887112a1efc3cd87930da623e40a884470dde003c0068ceb005e00fa0a8c019110e2e8c0de886502970b6401f40698bea0542031c0870fc5002e15e8535132a018c07f806905fe251c005825302ee023c04a8767047a1ddc2fa83490c8a121c3778b1104661e02005c947098e0d7c0d2800a80d326541958ae3169a0792031c53500c606ec0b18aa10322) (ReplayFast.packedGroup 6 0x20404240b780fe1d9a02ec21d01ee033c12b817a80a7122c0414035880a101c133839c80470424448800b0bf600d4415830100a603fc00087f3004618e431b80a30bc1008e45187cf0c5e008c4374053806a20ac00580b701ca251c02e835906be18ac19c81690f22138c29a805281cb231c00585fb01ca1e043c3878b0e4a1c7439e800102661fca05bc00b006a20ac18085fb03b21e243ad85d10c1500d600580b7020a2c244be886f006a21fa05bc0890fe6002c2fd833b128e0d64463807b016d04261f68150820b094412487668203233c2ea88b481fb2d440d1838a800f001c122406b80fa00c2031c78d0da600ea007c00f1121004e25a8c28801f1724009884b00c60404000813700d603f44eb885f04e617d42d187b50c8e1e043c488f112821d6c469864f001e1942080c5f50026212c40d8bad1649018e1648886809b097c00880b30769004e07e81011036002c2fd804d0732018c5ee863b002622442e385a302fe18ac19c8771021e32da080c5d100160a1c33940fd809a05b41cc40638c4205fa026c04d112100e60548038809b03f42fa804d1036018c42581cb073630bc07382390bae220c3da84f913a610ac214866114da0d3c42f83250c2a20e43178b230e2a1d343a3835d0eca12a4304409f86da1dfc1ea809e809b03f4448804d110e018c42580e717a1013602680631096311416287e3026e2532026c0631096028c4eb885f064e00043f180e7026e177444884b709f2007439984210b46106c33d845b0d2201340a140fd80021f8a031c063066a18bc45580fc80c703f40318c9310bd03f607e80630016028c080881b17ba275c310885f0bf601ec01a81f3016e1a3c1ab41018016078c44840fd910e002c0a48890810705f40414031833600c207dc1ad006103e6181803081ef07ac018407d80fa00c207ac193006101fe03f803081e703f401840dd821600c206dc1830061034e0c78030819f07e401840cd83ea00c205ec0f9006102de07b80308103020401840b58ab600c2059c173006102c60c38030815f05bc01840ad830a00c2054c1710061027e595809e8037006400d406f97c201ba00ec4f9003900ee1c7803a813b175c0c840138986004a043c225010d02661c6813e80230d0c0084095801602da049c00b09dd0246005814c811f02c40e740898002233a029c8cf0a1e2bd402988b2810f096c0dd4085833e00c200bc28f130a055c00b407794162412036c199006100fe14b803f09c501a62a9803080c321fc10d886e80bb04340184037905a00dc19b89f106ad00de223800b0f4620ac1eb8055176208b401a81a103fa0b8418383d1027500d61e681a0803f006440d4001806a000400c8037001a007c2fa80e50f021e1c3c488f112821d1c3ad85a30b9233a450880430c9e1944304860b0ade11142538310803f01840008035006e003402e80ff040a111c09180ff040a111c19480350bea191c3c086e71282068c5a887890eb6053c31e8201000201a4018814b04fa049c2038217003d01a62e385f50032000c11c87a301850176000803500c200dc00680190f6a1a643c087890eb601744a080350bea000400c85a30b92193c32884b703ba15cc067405d806a1a643c686d3029e000400c83271216206c03485dd00ce01b41118247049a0d4408980eb00ba0332036cc8305e62ec2034c0350d321e1c2fa803500021d1c00c8a2d110d018601a8001006e05ac006405d831a00c201bc0190262018c597814f01fe03ca01ac03500022cbc0a7403582a200d402e80ff12f60e7c41585c7040201840068037017a21ba030c67d001501765978000806b00d40008019112203fc31e85e1005225bc45984b709ee10f4583856703e2016603080cd1a0900de5218468806b00042638a990a7e2ffc25b856d167a1c744978a710f32281c06a873d022e0f12015c25b08190006000851b0a26340c0a7400180020064043884b112217d434c87810f0e1e2447889410e8e1d6c5088019010e212c3da85a30b92193c3288ce9088a003e0da80c2800300ac07f8201001e322447b80010c3e30541628cb101ea34140f885670c9e1e4c47c86490a6a2a0467d830c801f003c0158035068e03fc41382c5115e231c09185a3088e041401e400f805600d407f82730002231c0608239001d000607f863d0b8e0804644803700b2115418680010a6a159c511864e80b30804066815f025e07140e183130002102c29a849905e619244a5860e806f03fc08f403581fe18f400681ab11ee041c310861f00920d6c01b8c8e805700d4034802b02a100d609088c6805702140158059193900ae29a807700561514018402b820207d464a816109c2264c015861f12a2114c036808b016a02b40bc8197006a28ca02cc5fb15ee14d42a28031020207d464a805d17c2264c537819900b20044519408595ee00a429a854500ee247c018810103ea325403a815d025e2adc02d81c3032e0a2c242808480d317d42d185c900d216cc3a1874712821e1c3b2864f03521912034c5f5084201dc322857d00d101de29a854509ce040401840598122034a02bc1950061014e250820c80071524075800280a3237404e404f81b600c60188810806708040444031901e00cc006800b0062078c3fb4033901e00c43c283d6806300c440780990ffe00cc01e85f701fe))) (q (ReplayFast.packedGroup 6 0x415380670002001c0028201078e026c21b827a8083006c01480c7000e001402287f503ce01cc08c85f50076015c0278041088e040c323404184b601a40378040807700140ac803a80830214273806d00fe02a41214029808200041538041000200140f386990f0225040148b77088d00a6003820100520a1402880468083006400380050bea003c12d805b00ea046402581e1052604d403c86470b9201545d887810f12010416d86e712821d6c0d180c280eb002c039406f817a01ba034c10b04fe190431f8081159d012e02d800704b6001434c87810f1a23c4369804b007a294445a404b8232250403c8447069a2ddc56a81e70fbe0ee407f80df0095016e01380498c5e0822021c0011059001e34580070032003c02180370ad603fc04c8941072e1942021c0970009001e00281e3013a01cc034882d03ce009c002809d0086040400c800f0bee0464055823f064e059c5058647197a1e043c380d512821d1c02485bb0842139c3d08b7704ca074c2238acf0032003c03a804700b6001c1b887750c56062a034c1e7013a010c45a81010fa6229c0348073023101a625080050bee08fc14683270c8e282c52e86130b4a169c3c08787197a0bdc18389410e8e0e442dd8423084e26dc1c286630a6e01a2021c0050d321e243ad87870e8e1e044a088f1015e006400785f70b46172433783d71762193c0218ce9175605d457585b3060e0afc08c84750cfe00dc4db8044815f02742638441015a001434c87870e8e17dc2d185c907ae2ec45d585b304820c1c0d340ad8242001204ec0050d321e243ad809d11921f4c45381e7000a1a643c089410b460f5c5d8865101de08b41208307044102ae002811903c2032204cc0050bee1e04323409782d60462044c037133216044b282f880df03743ba406b8b920012034c0c50a51018e08c81e703c20b04535406181e6046a02cc11910e2007446440518406059c02c404d81c21524282842512a5012e0278408800708e42eb85f5000500962fa80150c8e209c012878c805f01743ef40238016005c3fa401b8032003e0078892800b233c002801b000204943f9401b8046006c4678019008a2242011c82b119e054401780ff0d1600d200dc8cf000a008c42c802f0036006444880290fe6037c459862f01fe03c468c88c68037008c42c882b0032224445980890fe60e6c467802f000a008c42c862f01fe03c400d88c6805f233c017886f000a008c42c8001037a018c3f9404581fe0e7a017c02f10de054412d80050046216446780ff046200043f9811d042100be4378023105632b446780050046216445187cf00a2000436b87f3023a026200dc54904550016011802f0036012c0028019112200a4022401b800a012c017802310b2006c467862f0bf602240de87f30f1225343ad88c718fa319c4594005809600bc46780191122013c07f80048097006c345882a805f00bc2b5801a805f21bc00d80890fe600bc02b802310b20064448838f037a1e3436988e701aa233c07f80e9017603c2017c02310b202243f9801b10de0e3c19388c718422b9200dc0190036008c01788cf0002011663887f2805f0444448801b020a013443f802f019a012c02288cf11220ffc0304045912200bc06780f7008a0414200804d10fe0444011885901aa02f406e80d3120a1d9c470826b0f0e33dc12940618fe62bc443780b902121382025c891005e033c07b8045020a100402680f510fd00be467802310b2013443f83290222224400d88a30f9e00043f9802f01aa02f406e8905017e1d9c36486d111c214d42a185370dce25043c380cb03462d4463d886f070e18bc19f809700960a1413b882b015600c2017c111112200043f9804d10fe006c072802f010a01b403e807f01a22bc4437862f00960e0c1388790805f044444880010fe6008c42c804d10fe0ca400d88a30f9e14d40348649017e00bc59987810f1a1e2c06b80e30bc61b9c4a086d30e7a068c3288b5107720a14415822701fa1afc25381df074e1614332404d820a0444448801b009a0ffc20080cf01ee01140df83ad016202b406d81bb00de04241a9404d820a006c1a981111122013405b8069016a2ccc31f8263042a21bc035810e809b04444488343009a190431f8b33010202d40188061015d043e088889101ca043c05b806100da07440598b32821f224408880e500d22ccc131810f075a02be05782570805043e00081130fe50416087887f1122041406687f30036017408b40f58222008c42c853500d202d407a802f1666088c13681ba821f22440878105820a21fc04487f31122006c10e811795e221ba089c1b10035044600d88c70a7e22440118859119e02243f985e918e202fc22380890fe6231c00d802310b2044431781528223006c46380890fe6008c42c85ad10dd043e06780f7008e095c2024105841e224205bc0b700d702f406e876680c3011c03083ab00d502de0368085015202da030c07d00d6021405980a901ba00443b3401b919e006c07f81508037233c087815110fe013c10e886f0036000407480570fe60c4c082856712ba24d4030401b918e013c10e886f004621643e7808900361fca087c01911220436027820e82170d0c02641098a1e33fa00ec0e7003a2e2a082c02310b20e3c00087f2806b08741b580348047008c46740e5816a) (q (ReplayFast.packedGroup 5 0xb4a00dc0190036003c07f800700460434010401d800e002c0068817003a1f62010c007002600640078023009e006c07f802b00ba002c0068005088e01e45d480070016003400280250fb1006e00c800f0046001c3fa801b03ce00e401080370232280c07380050bea19143c687870da61d1c0b2834e8043006c0f380070072008c00c800f009e14d4008809314060e843e98283007600142eb80210b6900ee00280070072008c00c800f009e14d400880930232006c0f38a0301aa0a0c30a8b368073006c0f38023007200c600c800f009e0a0c3228ad30f0e1d8c3a380308073111c00d887103ce1fd40118005005204640738159120900a600c800f009e0a0c01487430ec200c600285d71966182c179827508060ee40f240298032003c29a804f128223c400380050ca2312c1dc82550806214c01882691611006e45387f50046001400c800f000e0a0c01480370232039c01c85d714da1b2436886cf11c21b5451888e90eb61e1c11d857f04521914265801a8073004c0038019001e008c014803706c21fd402c87f509f2001c01180130032003c014803702320c9c3fa80e705060d84453800500721a4436487190e861d8403180ed007616c44c5403b845e0c9c0738b61003613242d789bc8073001c0118019001e00a401b8119064e00142d18234806f013c19b8093002203ec07c8acf007202441af402985061fd422380290232039c03b4029888e2e14011808880230214036808100fe02a40598acf00221dd2011c019001e001c0028023006e00ec005803d001a00a40018816806f001c00280370076002c001800c80771fd4141807a806f008c0038035001604540064035800e20b401a81e9023100d601d87f4805303fc01a4023800a111c014802300060462011c007004601ec003800b050500a600285490052046407585f5121100a62a480050032003c003800b004600dc11281e704b6007c325804d0f0222d436a86e7092e036412a82a104de021c127805f00ca014a00fc5f50009006e17a809f014202940a340138036007c0b38013000e00a400082188053041c4c2803f06bd007e00380290082007c08c4029800a004c00385f5003e0464005802310e2010c1ca80288087001c00f80950231010600589ed02ae0b7a014c447065e0f340eb8646803f001400982730bea282c00a890b03f60e6c02487de802318fc00840138052007c0148043000a00a400385f50fb20104063882d00b601d407f800d102e01ac2d183270076096402b874700261a22020c0290fb2001c416805b00ea03fc074800d102e00ec02b804f061a0c4c04780310a620702014c0290082) (ReplayFast.packedGroup 4 0x5680030026001c464800b001a006400787c7000a03040008827008a00f4457887b0baa0ca432387810f121b9c4a0875b03fd00060098003119200043f7800700160034002839b00290006009800300022322001c01b000e005c005800d0032003c0088005000617d400f80eb0a9226243c3871d0e8e002400e804500f61fa200ec0170006001c00c800f0022006c00f8549000a002c00680eb0bea26243c3871d0e8e002407f801d104218bc0518638803f03fc005804f00ba00ac66387d88007006c00380170016003400c800f01fe0044002838d0736000c017401b8002005e00b80110032003c003801b03ce20b4013825b03c2007c260822501aa008401a8549088e192c3c0878d0dce1a8c06c82a1010e093c038848b005a060404181c9011a022c0f640218036005c00880270112078200dc0170fea0a0c03d8011002e1fd41ca887104e6276c0148030802f001c00b882d0032003c10080a70509005e003801704310046008800100350046003801b002e046400c800f000a0084019887102b6001c00d8017023200640078021006621c41938201105a083c12d8285008e1d7c03e806903de01840fb80108043001c00d8017088e00845018119028a0012010c1e7079a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  intro h30 h43 h51 h56 h58 h60 h62 h63 h64 h92 h94 h114 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3965,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,Z1652,(R (R (R Z2800 u114 114) u120 120) u126 126)⟩,⟨⟨Z293,(R Z4062 u60 60),Z293,Z293⟩,Z992,(R u101 Z1936 101),Z3384⟩,⟨Z479,(R u56 Z1195 56),Z2234,Z3635⟩,⟨(R Z678 u30 30),(R Z1389 u92 92),(R Z2456 u64 64),Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,Z859,Z1712,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1023,(R u56 Z2028 56),Z3449⟩,⟨Z514,(R Z1232 u120 120),(R Z2274 u107 107),Z3713⟩,⟨Z705,Z1447,Z2487,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z883,Z1818,(R u121 Z3150 121)⟩,⟨⟨Z387,(R Z4126 u60 60),Z387,Z387⟩,(R Z1097 u30 30),(R u121 Z2096 121),Z3525⟩,⟨Z569,(R u121 Z1277 121),Z2342,Z3764⟩,⟨(R u71 Z746 71),Z1558,(R (R u51 Z2618 51) u59 59),Z3916⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u51 Z935 51),(R u37 Z1885 37),Z3318⟩,⟨Z453,(R u7 Z1146 7),(R Z2166 u122 122),Z3582⟩,⟨(R Z598 u92 92),Z1341,(R Z2379 u126 126),Z3826⟩,⟨Z777,Z1585,(R (R (R Z2696 u114 114) u115 115) u120 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R Z1656 u94 94),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4068,(R u71 Z319 71),(R u71 Z319 71)⟩,Z997,(R u101 Z1940 101),Z3397⟩,⟨Z483,Z1199,Z2260,Z3661⟩,⟨Z683,Z1393,(R Z2461 u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z868,Z1729,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z344 7),(R Z4098 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1047 u5 5),Z2033,Z3483⟩,⟨Z531,(R u57 Z1242 57),(R Z2299 u61 61),Z3719⟩,⟨(R u7 Z714 7),Z1487,(R u57 (R u51 Z2499 51) 57),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z892,Z1839,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4137 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1108,Z2122,Z3563⟩,⟨Z573,Z1302,(R u62 Z2348 62),Z3780⟩,⟨Z758,Z1564,(R u56 (R u51 Z2648 51) 56),Z3922⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,Z948,(R u101 Z1892 101),Z3324⟩,⟨Z457,(R u71 Z1167 71),(R (R u43 Z2191 43) u59 59),Z3591⟩,⟨(R Z621 u5 5),Z1349,(R u43 Z2383 43),Z3830⟩,⟨Z785,(R Z1604 u127 127),Z2748,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z828 1),(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4073 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1006,(R u101 (R u71 Z1988 71) 101),Z3432⟩,⟨Z488,Z1203,Z2264,Z3670⟩,⟨Z691,Z1399,Z2476,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,Z875,Z1749,Z3083⟩,⟨⟨(R u71 Z364 71),Z4107,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1053,(R Z2060 u120 120),Z3505⟩,⟨Z546,(R u57 Z1250 57),(R u101 Z2317 101),Z3733⟩,⟨(R u7 Z722 7),(R Z1496 u94 94),Z2557,Z3906⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,Z904,Z1859,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z424 65),(R Z1124 u94 94),(R Z2140 u58 58),Z3569⟩,⟨Z579,(R (R Z1313 u30 30) u58 58),Z2359,Z3786⟩,⟨Z768,(R u63 Z1569 63),(R u56 (R u51 Z2654 51) 56),(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z4047 u60 60),Z247,Z247⟩,(R Z969 u115 115),(R u101 (R Z1904 u69 69) 101),Z3333⟩,⟨Z467,Z1177,(R (R u43 Z2196 43) u59 59),Z3611⟩,⟨Z631,(R Z1366 u59 59),(R u63 (R u43 Z2394 43) 63),Z3837⟩,⟨Z794,Z1612,(R u62 Z2758 62),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R u65 Z847 65),(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z335 7),Z4084,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1019,Z2011,Z3439⟩,⟨Z496,Z1219,Z2268,Z3707⟩,⟨(R Z701 u94 94),Z1406,Z2482,Z3885⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,Z879,(R Z1761 u114 114),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4118,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,(R u57 Z2070 57),Z3512⟩,⟨Z551,(R u121 Z1270 121),(R u62 Z2335 62),Z3759⟩,⟨(R u71 Z736 71),Z1553,(R Z2566 u58 58),Z3912⟩⟩,⟨⟨⟨Z180,(R Z4028 u114 114),Z180,Z180⟩,(R u51 Z921 51),Z1866,(R (R (R Z3311 u120 120) u126 126) u127 127)⟩,⟨Z444,(R Z1128 u94 94),Z2148,Z3575⟩,⟨Z594,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2370,Z3792⟩,⟨Z773,Z1580,Z2663,Z3940⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4055,(R Z269 u5 5),(R Z269 u5 5)⟩,Z973,(R u101 Z1932 101),Z3341⟩,⟨Z473,Z1187,(R u43 Z2227 43),Z3616⟩,⟨(R Z647 u69 69),Z1385,Z2437,Z3854⟩,⟨Z798,(R Z1631 u64 64),(R u62 (R u56 Z2767 56) 62),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z804,(R (R Z1653 u92 92) u94 94),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R Z295 u69 69),Z4065,(R Z295 u69 69),(R Z295 u69 69)⟩,Z994,(R u101 Z1937 101),Z3385⟩,⟨Z480,Z1196,Z2236,Z3652⟩,⟨Z679,(R Z1390 u92 92),(R Z2458 u64 64),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1724,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z341 7),(R Z4091 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1030,Z2029,Z3458⟩,⟨Z520,(R Z1233 u120 120),(R u37 Z2278 37),Z3715⟩,⟨(R u7 Z707 7),(R (R Z1469 u30 30) u61 61),(R u57 (R u51 Z2490 51) 57),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4011 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z884,Z1819,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z4127 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1098 u30 30),(R u121 Z2100 121),Z3531⟩,⟨Z570,(R u121 Z1279 121),(R u62 Z2343 62),Z3775⟩,⟨(R u71 Z748 71),(R u63 Z1560 63),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3919⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,Z938,(R u37 (R Z1888 u5 5) 37),Z3319⟩,⟨Z454,(R u71 Z1158 71),(R Z2167 u122 122),Z3585⟩,⟨Z599,Z1343,(R Z2380 u126 126),Z3827⟩,⟨Z778,Z1590,Z2700,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z814 1),(R Z1657 u92 92),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4069,(R u71 Z320 71),(R u71 Z320 71)⟩,Z999,(R u101 Z1941 101),Z3412⟩,⟨Z484,(R u56 Z1200 56),Z2261,Z3663⟩,⟨Z685,Z1395,Z2473,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3993 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z869,Z1732,(R u121 Z2944 121)⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,(R Z1049 u5 5),Z2052,Z3488⟩,⟨(R Z541 u107 107),(R u57 Z1244 57),(R u101 Z2304 101),Z3721⟩,⟨(R u7 Z716 7),Z1489,(R u57 (R u51 Z2503 51) 57),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z895,Z1842,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨(R u1 Z404 1),(R Z4147 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1114,Z2128,Z3564⟩,⟨Z574,(R (R Z1310 u30 30) u58 58),(R u62 Z2349 62),Z3782⟩,⟨Z761,Z1565,(R u51 Z2650 51),Z3925⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,Z954,(R u101 Z1898 101),Z3325⟩,⟨Z459,(R u71 Z1169 71),(R (R u43 Z2193 43) u59 59),Z3593⟩,⟨(R Z625 u5 5),(R Z1363 u59 59),(R u63 Z2385 63),Z3832⟩,⟨Z787,(R Z1605 u127 127),Z2753,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3980,(R u65 Z32 65),(R u65 Z32 65)⟩,Z833,(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z330 71),(R Z4076 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1012,(R u101 (R u71 Z1997 71) 101),Z3433⟩,⟨Z490,Z1209,Z2265,Z3689⟩,⟨Z693,Z1400,Z2477,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4001,(R u65 Z69 65),(R u65 Z69 65)⟩,Z876,Z1753,Z3086⟩,⟨⟨(R u71 Z365 71),(R Z4108 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1054,(R Z2061 u120 120),Z3508⟩,⟨Z547,(R u57 Z1251 57),(R u101 Z2320 101),Z3746⟩,⟨(R u7 Z723 7),(R Z1497 u94 94),(R Z2562 u58 58),Z3908⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,Z907,Z1860,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z436,Z1125,(R Z2141 u58 58),Z3570⟩,⟨Z581,(R (R Z1314 u30 30) u58 58),Z2362,Z3787⟩,⟨Z770,(R u63 Z1571 63),(R u51 Z2657 51),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z261,Z4050,Z261,Z261⟩,Z970,Z1905,Z3335⟩,⟨Z469,Z1182,Z2223,Z3613⟩,⟨Z635,Z1378,(R u63 (R u43 Z2401 43) 63),Z3839⟩,⟨Z795,(R (R Z1628 u30 30) u64 64),(R u62 Z2762 62),(R Z3954 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z336 7),Z4085,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1020 u92 92),Z2022,Z3443⟩,⟨Z499,Z1220,Z2269,Z3708⟩,⟨(R Z702 u94 94),Z1408,Z2483,Z3886⟩⟩,⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z880,(R Z1763 u114 114),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u71 Z369 71),Z4119,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1072 u69 69),(R u57 Z2074 57),Z3515⟩,⟨Z552,(R u121 Z1271 121),(R u62 Z2339 62),Z3760⟩,⟨(R u71 Z739 71),Z1555,(R Z2567 u58 58),Z3913⟩⟩,⟨⟨⟨Z181,(R Z4031 u60 60),Z181,Z181⟩,Z922,Z1868,(R (R (R Z3312 u120 120) u126 126) u127 127)⟩,⟨Z446,(R u7 Z1135 7),Z2152,Z3577⟩,⟨(R Z595 u92 92),(R (R Z1338 u92 92) u122 122),Z2373,Z3801⟩,⟨Z774,Z1581,(R u56 Z2666 56),Z3941⟩⟩,⟨⟨⟨Z284,Z4056,Z284,Z284⟩,Z975,(R u101 Z1933 101),Z3351⟩,⟨Z476,(R u56 Z1189 56),(R u43 Z2228 43),Z3618⟩,⟨(R Z651 u69 69),Z1386,Z2439,Z3861⟩,⟨Z800,(R (R Z1632 u30 30) u64 64),(R u62 (R u56 Z2768 56) 62),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R (R Z1654 u92 92) u94 94),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R Z296 u69 69),Z4066,(R Z296 u69 69),(R Z296 u69 69)⟩,Z995,(R u101 Z1938 101),Z3386⟩,⟨Z481,(R u56 Z1197 56),Z2238,Z3653⟩,⟨Z680,(R Z1391 u92 92),(R Z2459 u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3989,(R u65 Z62 65),(R u65 Z62 65)⟩,Z865,Z1726,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z342 7),(R Z4092 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1044 u5 5),(R u56 Z2030 56),Z3469⟩,⟨Z522,Z1235,(R u37 Z2285 37),Z3716⟩,⟨(R u7 Z710 7),(R (R Z1470 u30 30) u61 61),(R u57 Z2493 57),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4014 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z887,Z1822,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4133,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1102 u30 30),(R u121 Z2109 121),Z3534⟩,⟨Z571,(R u121 Z1280 121),(R u62 Z2345 62),Z3776⟩,⟨(R u71 Z749 71),(R u63 Z1562 63),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3920⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,Z944,(R u101 Z1890 101),Z3321⟩,⟨Z455,(R u71 Z1161 71),(R Z2168 u122 122),Z3587⟩,⟨Z602,Z1346,(R Z2381 u126 126),Z3828⟩,⟨Z780,Z1591,(R u37 Z2710 37),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),(R (R Z1658 u92 92) u94 94),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4070,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,(R u37 (R u7 Z1962 7) 37),Z3424⟩,⟨Z485,(R u56 Z1201 56),Z2262,Z3665⟩,⟨Z687,Z1396,Z2474,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z871,Z1734,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z361 71),Z4104,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1050,Z2055,Z3500⟩,⟨(R Z544 u107 107),(R u57 Z1245 57),(R u101 Z2310 101),Z3722⟩,⟨(R u7 Z719 7),(R Z1494 u94 94),(R u121 Z2532 121),Z3904⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,Z901,Z1856,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4150 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,Z2135,Z3566⟩,⟨Z576,(R (R Z1311 u30 30) u58 58),Z2351,Z3783⟩,⟨Z764,(R u63 Z1566 63),(R u51 Z2651 51),Z3926⟩⟩,⟨⟨⟨Z190,Z4043,Z190,Z190⟩,(R Z966 u115 115),(R u101 Z1899 101),Z3328⟩,⟨Z460,(R u71 Z1172 71),(R (R u43 Z2194 43) u59 59),Z3596⟩,⟨Z626,(R Z1364 u59 59),(R u63 (R u43 Z2388 43) 63),Z3833⟩,⟨Z790,Z1606,(R u56 Z2754 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3981,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4079,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1999 71) 101),Z3434⟩,⟨Z491,Z1210,Z2266,Z3691⟩,⟨(R Z699 u94 94),Z1402,Z2480,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,Z877,Z1756,Z3095⟩,⟨⟨(R u71 Z366 71),(R Z4111 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,Z2064,Z3509⟩,⟨Z548,(R u121 Z1265 121),Z2329,Z3756⟩,⟨(R u7 Z725 7),(R Z1498 u94 94),(R Z2563 u58 58),Z3909⟩⟩,⟨⟨⟨Z164,Z4025,Z164,Z164⟩,Z917,Z1863,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z440,(R Z1126 u94 94),(R Z2142 u58 58),Z3572⟩,⟨Z583,Z1322,Z2366,Z3789⟩,⟨Z771,(R u63 Z1572 63),(R u56 Z2659 56),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z264,Z4052,Z264,Z264⟩,Z971,(R u37 Z1906 37),Z3337⟩,⟨Z470,Z1184,(R u43 Z2224 43),Z3614⟩,⟨Z637,Z1379,(R (R Z2434 u107 107) u127 127),Z3840⟩,⟨Z796,(R (R Z1629 u30 30) u64 64),(R u62 (R u56 Z2764 56) 62),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3985,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z851 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z337 7),Z4086,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1021 u92 92),(R u56 Z2023 56),Z3445⟩,⟨(R u43 Z503 43),Z1222,(R Z2270 u107 107),Z3710⟩,⟨(R Z703 u94 94),Z1411,Z2484,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z881,(R u51 (R u43 Z1773 43) 51),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z370 71),(R Z4120 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1076,(R u57 (R u43 Z2076 43) 57),Z3519⟩,⟨Z558,(R u121 Z1274 121),Z2340,Z3762⟩,⟨(R u71 Z742 71),Z1556,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3914⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,(R u51 Z926 51),Z1869,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨Z450,(R u7 Z1137 7),Z2156,Z3578⟩,⟨(R Z596 u92 92),(R (R Z1339 u94 94) u122 122),(R Z2376 u126 126),Z3806⟩,⟨Z775,Z1582,Z2693,Z3942⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,Z976,(R u101 Z1934 101),Z3372⟩,⟨Z477,(R u56 Z1191 56),(R u43 Z2230 43),Z3619⟩,⟨Z652,Z1387,Z2440,Z3866⟩,⟨Z801,Z1641,(R u62 Z2770 62),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,(R (R Z1655 u92 92) u94 94),(R u56 Z2875 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4067,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z996,(R u101 Z1939 101),Z3390⟩,⟨Z482,(R u56 Z1198 56),Z2241,Z3658⟩,⟨Z682,(R Z1392 u92 92),(R Z2460 u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z866,Z1728,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z343 7),(R Z4097 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1046 u5 5),(R u56 Z2031 56),Z3470⟩,⟨Z525,(R u57 Z1239 57),(R u37 Z2291 37),Z3718⟩,⟨(R u7 Z713 7),(R (R Z1472 u30 30) u61 61),(R u57 Z2497 57),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z891,Z1825,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4134 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1103,Z2117,Z3545⟩,⟨Z572,Z1288,(R u62 Z2346 62),Z3778⟩,⟨(R u71 Z751 71),(R u63 Z1563 63),Z2647,Z3921⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,Z945,(R u101 Z1891 101),Z3322⟩,⟨Z456,(R u71 Z1163 71),(R Z2169 u122 122),Z3589⟩,⟨Z606,Z1347,Z2382,Z3829⟩,⟨Z782,(R Z1603 u127 127),(R (R Z2722 u55 55) u61 61),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z827 1),Z1659,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4072,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1002,(R u37 (R u7 Z1973 7) 37),Z3427⟩,⟨Z486,(R u56 Z1202 56),Z2263,Z3666⟩,⟨Z689,Z1397,Z2475,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,Z873,Z1735,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z362 71),Z4105,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1051,(R Z2058 u120 120),Z3501⟩,⟨(R Z545 u107 107),(R u57 Z1248 57),(R u101 Z2311 101),Z3724⟩,⟨(R u7 Z720 7),(R Z1495 u94 94),Z2551,Z3905⟩⟩,⟨⟨⟨Z155,Z4022,Z155,Z155⟩,Z902,Z1858,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4155 u60 60) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1123 u94 94),(R Z2138 u58 58),Z3568⟩,⟨Z577,(R Z1312 u58 58),Z2356,Z3784⟩,⟨Z765,(R u63 Z1568 63),(R u56 (R u51 Z2653 51) 56),(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z191,(R Z4044 u114 114),Z191,Z191⟩,(R Z968 u115 115),(R u101 Z1901 101),Z3331⟩,⟨Z462,(R u71 Z1175 71),(R (R u43 Z2195 43) u59 59),Z3610⟩,⟨Z628,(R Z1365 u59 59),(R u63 Z2392 63),Z3835⟩,⟨Z791,Z1611,(R u62 (R u56 Z2755 56) 62),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57)⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,(R Z1018 u92 92),(R u101 (R u71 Z2000 71) 101),Z3437⟩,⟨Z493,Z1213,Z2267,Z3696⟩,⟨Z700,Z1405,Z2481,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,Z878,(R Z1759 u114 114),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,(R u57 (R u43 Z2067 43) 57),Z3510⟩,⟨Z549,(R u121 Z1268 121),(R u62 Z2332 62),Z3758⟩,⟨(R u71 Z733 71),Z1499,(R Z2565 u58 58),Z3910⟩⟩,⟨⟨⟨Z179,Z4027,Z179,Z179⟩,Z919,Z1865,Z3309⟩,⟨Z443,(R Z1127 u94 94),(R Z2143 u58 58),Z3574⟩,⟨(R Z593 u92 92),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2368,Z3791⟩,⟨Z772,Z1574,(R u56 Z2660 56),Z3939⟩⟩,⟨⟨⟨Z267,Z4053,Z267,Z267⟩,Z972,(R u37 Z1913 37),Z3339⟩,⟨Z472,(R u56 Z1186 56),(R u43 Z2225 43),Z3615⟩,⟨Z644,Z1384,Z2435,Z3841⟩,⟨Z797,(R (R Z1630 u30 30) u64 64),(R u56 Z2766 56),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3986,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1022 u92 92),(R u56 Z2025 56),Z3447⟩,⟨(R u43 Z509 43),Z1225,(R Z2271 u107 107),Z3712⟩,⟨(R Z704 u94 94),(R Z1418 u60 60),Z2486,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z882,(R (R Z1817 u107 107) u115 115),(R u121 Z3149 121)⟩,⟨⟨Z386,(R Z4121 u114 114),Z386,Z386⟩,Z1077,(R u57 (R u43 Z2080 43) 57),Z3524⟩,⟨Z568,(R u121 Z1276 121),(R u62 Z2341 62),Z3763⟩,⟨(R u71 Z745 71),(R u63 Z1557 63),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3915⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,(R u51 Z932 51),Z1870,Z3317⟩,⟨Z452,(R u7 Z1141 7),(R Z2164 u122 122),Z3579⟩,⟨(R Z597 u92 92),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2378 u126 126),Z3823⟩,⟨Z776,Z1584,(R (R (R Z2694 u114 114) u115 115) u120 120),Z3943⟩⟩,⟨⟨⟨Z290,(R Z4059 u114 114),Z290,Z290⟩,Z981,(R u101 Z1935 101),Z3382⟩,⟨Z478,Z1193,(R u43 Z2232 43),Z3620⟩,⟨(R Z675 u30 30),(R Z1388 u92 92),Z2450,Z3868⟩,⟨Z802,Z1642,(R u62 Z2771 62),Z3964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
