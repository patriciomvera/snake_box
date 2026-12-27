import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2459454 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 1044949476249731208) (lf 8855504637150434525356)) (node (node (lf 647215) (lf 12214255640) (lf 647215) (lf 647215)) (lf 7449468967) (lf 6241820693) (lf 1876149)) (node (node (lf 84023517546408279781031942) (lf 138550545711156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 9298154428528259072156) (lf 3285391)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 130857454854342) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 1044931881714614408) (lf 5436448837) (lf 140203907735783)) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (lf 62126769446957) (lf 794711) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 139650191573046) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665325) (lf 9371950412022486253726) (lf 3293455)) (node (node (lf 87046200935750735069642768) (lf 16107044943) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1153027620231053472) (lf 15638257893) (lf 3342663))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (lf 12953460881) (lf 14967087323) (lf 14093884496544902398014)) (node (node (lf 10478164982626875817996) (lf 13087801408) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 9298010295745849426076) (lf 1153045214564941984) (lf 3178785)) (node (node (lf 2886000675) (lf 138552827412566) (lf 2886000675) (lf 2886000675)) (lf 117111747322053) (lf 130857723322538) (lf 3490135))) (node (node (node (lf 86321394720901) (lf 14362402902) (lf 86321394720901) (lf 86321394720901)) (lf 103915460010125) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 83418980732527781374738436) (lf 138550008840236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387137825643986964) (lf 123709890978005) (lf 141304358772929)) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (lf 106115691405471) (lf 59930430971973) (lf 3391789)) (node (node (lf 12148056227) (lf 139654889193596) (lf 12148056227) (lf 12148056227)) (lf 127008023060679) (lf 139104396091627) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (lf 15503515811) (lf 745551) (lf 1957999)) (node (node (lf 1433745) (lf 1597464) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 1761367) (lf 974951)) (node (node (lf 963857191810515078) (lf 12214362166) (lf 963857191810515078) (lf 963857191810515078)) (lf 11585104749883086422042) (lf 69825364451415) (lf 3416479)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 175926223028256) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1400875) (lf 7315497029) (lf 140203773485231)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 696393) (lf 8255266875)) (node (node (lf 120409073885339) (lf 109963645616186) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 53332555735073) (lf 3277079)) (node (node (lf 106113677893777) (lf 17046683727) (lf 106113677893777) (lf 106113677893777)) (lf 581699) (lf 132506789388489) (lf 3244363))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 59926403964965) (lf 778319) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 1810525) (lf 141304358756543)) (node (node (lf 88521223397517) (lf 117660629778496) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244511) (lf 6913040483) (lf 3326241)) (node (node (lf 11476983971) (lf 131956428636256) (lf 11476983971) (lf 11476983971)) (lf 117111478853765) (lf 68726792478821) (lf 3244383))) (node (node (node (lf 95118293049477) (lf 15301927012) (lf 95118293049477) (lf 95118293049477)) (lf 8707655931444491223180) (lf 123709085524113) (lf 974947)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 139103053766813) (lf 141303419248833)) (node (node (lf 6375612447) (lf 15301640259) (lf 6375612447) (lf 6375612447)) (lf 140200686117047) (lf 13134568226422340206660) (lf 3211569)) (node (lf 12148121765) (lf 1646665) (lf 139104127639725) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 927837191354318982) (lf 14227767320) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14899929286) (lf 8523800663)) (node (node (lf 2214797335) (lf 13893025846) (lf 2214797335) (lf 2214797335)) (lf 104466222637210) (lf 123710025195679) (lf 3547567)) (node (node (lf 35736342749209) (lf 14227767375) (lf 35736342749209) (lf 35736342749209)) (lf 106115691421873) (lf 7047274597) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (lf 96218878664867) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 14027202705) (lf 13892812828) (lf 14027202705) (lf 14027202705)) (lf 16174686383) (lf 794649) (lf 208915598884972)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 123710025212065) (lf 3522841)) (node (node (lf 864779649745649808) (lf 126458065109076) (lf 864779649745649808) (lf 864779649745649808)) (lf 1630403) (lf 1925227) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 1597447) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11068532859376786292748) (lf 1827023) (lf 132507192107185)) (node (node (lf 29139004497941) (lf 11543371820) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 68725718605853) (lf 140754602934462)) (node (node (lf 121508719730843) (lf 131954281152576) (lf 121508719730843) (lf 121508719730843)) (lf 69823350956087) (lf 6913024035) (lf 3227943)) (node (node (lf 55528357404707) (lf 131956697071716) (lf 55528357404707) (lf 55528357404707)) (lf 125908377182341) (lf 62129722662957) (lf 3342687))) (node (node (node (lf 918820095555379332) (lf 16107233392) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719403) (lf 8855378520966094717072) (lf 1007667)) (node (node (lf 810733704834072708) (lf 12080242740) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437512780695877238806) (lf 139103322218701) (lf 1157564758318907584)) (node (node (lf 4228112407) (lf 16107044931) (lf 4228112407) (lf 4228112407)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3391797)) (node (lf 15369412773) (lf 114912455614661) (lf 139104396091597) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879637129) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 3288473609) (lf 15435874328) (lf 3288473609) (lf 3288473609)) (lf 35737416622125) (lf 122060220711062) (lf 25233899624)) (node (node (lf 32437673631771) (lf 125356540198966) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 140202699612375) (lf 3162383)) (node (node (lf 53330676293661) (lf 15033172047) (lf 53330676293661) (lf 53330676293661)) (lf 869299194305052832) (lf 7047258185) (lf 3178821))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 15906480325) (lf 62129856946225)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 6241869907) (lf 2089087)) (node (node (lf 18143888236565) (lf 131953878499386) (lf 18143888236565) (lf 18143888236565)) (lf 103915996946589) (lf 141302345474257) (lf 3277083)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 55530236715013) (lf 7449960491) (lf 3342675))) (node (node (node (lf 13490069641) (lf 1105999) (lf 13490069641) (lf 13490069641)) (lf 95119232770189) (lf 62128917192777) (lf 132507057856721)) (node (node (lf 29139004465157) (lf 123156845821996) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 68725718556749) (lf 141304359002337)) (node (node (lf 8117414157133615939732) (lf 13423370312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705583) (lf 57731139264549) (lf 3195179)) (node (node (lf 55528357404677) (lf 138553901154406) (lf 55528357404677) (lf 55528357404677)) (lf 1630279) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 385041) (lf 17046757502) (lf 385041) (lf 385041)) (lf 3154468903) (lf 102157552558725185994768402) (lf 2072805)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 12752183462) (lf 139103053717661) (lf 3195139)) (node (node (lf 10805829783) (lf 17046683715) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 125905692565637) (lf 1044949476249747652) (lf 130307497500845) (lf 3457393))))) (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 10846928735012479320070) (lf 647245) (lf 9298240007368015970476)) (node (node (lf 9961593105864873607174) (lf 12482723864) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 5704818709) (lf 1745077)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 11585104751532957909034) (lf 9298167940976408625308) (lf 3293443)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 130857454854310) (lf 3359035))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 127554490237064) (lf 6241787981) (lf 132507192058031)) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (lf 62126769446929) (lf 712777) (lf 8523833451)) (node (node (lf 102815008792731) (lf 105565599039546) (lf 102815008792731) (lf 102815008792731)) (lf 103916399665309) (lf 1843297) (lf 3326223)) (node (node (lf 106113677910173) (lf 16107823216) (lf 106113677910173) (lf 106113677910173)) (lf 1153027620096835744) (lf 132506789404873) (lf 3490121))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 1417261) (lf 8707854109071898083468) (lf 13577312605488510992432)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (lf 16174817457) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 10478164980977407000588) (lf 109964048269376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1564735) (lf 9445746397716005126304) (lf 3211553)) (node (node (lf 6644129827) (lf 139652339056726) (lf 6644129827) (lf 6644129827)) (lf 125907840344261) (lf 1941613) (lf 3178845))) (node (node (node (lf 95117487743109) (lf 15033171975) (lf 95117487743109) (lf 95117487743109)) (lf 130303739076749) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 99516339626131) (lf 139649520484396) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 139103322218715) (lf 141304224686305)) (node (node (lf 2214846491) (lf 14362894422) (lf 2214846491) (lf 2214846491)) (lf 140200686117051) (lf 59930430971941) (lf 3440941)) (node (lf 15369281699) (lf 7896134315035445444742) (lf 132507057873069) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 12282355879) (lf 876623) (lf 62129856929895)) (node (node (lf 1302663) (lf 13422362648) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 6376054807) (lf 974935)) (node (node (lf 963870386419851398) (lf 13087719478) (lf 963870386419851398) (lf 963870386419851398)) (lf 103916399583387) (lf 105784551419033653416149022) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441187619047604256) (lf 130857387475110) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 58827831894059) (lf 5167947789) (lf 140203773452463)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 696345) (lf 2072701)) (node (node (lf 102815008776339) (lf 12482895930) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3408153)) (node (node (lf 123705863938193) (lf 117661971955796) (lf 123705863938193) (lf 123705863938193)) (lf 680003) (lf 16175145189) (lf 3260747))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 26941055082509) (lf 909391) (lf 132507192107241)) (node (node (lf 29138736029715) (lf 11543273516) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 68725987057755) (lf 140203773386943)) (node (node (lf 103914654638235) (lf 123158187999296) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956091) (lf 7181475939) (lf 3178789)) (node (node (lf 93469629776035) (lf 138553498501216) (lf 93469629776035) (lf 93469629776035)) (lf 125907571875973) (lf 68726792478765) (lf 3277151))) (node (node (node (lf 112711552835717) (lf 15435874311) (lf 112711552835717) (lf 112711552835717)) (lf 8707709976289488486540) (lf 132505178546321) (lf 974899)) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (lf 11437260579116744491030) (lf 123709890928845) (lf 1157564759124345056)) (node (node (lf 2080595991) (lf 15302418532) (lf 2080595991) (lf 2080595991)) (lf 140200686117039) (lf 13134568226422340206628) (lf 3244337)) (node (lf 11611185285) (lf 5436416069) (lf 139104396091621) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 1679555) (lf 69826438291503)) (node (node (lf 1187857) (lf 14362001432) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14899929238) (lf 8523800631)) (node (node (lf 2214797333) (lf 116560447045686) (lf 2214797333) (lf 2214797333)) (lf 855787295844155546) (lf 140202833862871) (lf 3383707)) (node (node (lf 53330676293663) (lf 14228774996) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421857) (lf 7584161895) (lf 3473729))) (node (node (node (lf 13221601413) (lf 196615) (lf 13221601413) (lf 13221601413)) (lf 102816082665643) (lf 14832771277) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 598041) (lf 208915598884956)) (node (node (lf 981886983952629915) (lf 123157785346106) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557073053) (lf 141302345490641) (lf 3162395)) (node (node (lf 1008894837821505680) (lf 131955623329876) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1613893) (lf 7449976939) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 1105987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11068532859376786243596) (lf 1958095) (lf 132507192074417)) (node (node (lf 46731190542357) (lf 13892943916) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 68725987057749) (lf 1153061708313116862)) (node (node (lf 88521223348365) (lf 138551351017536) (lf 88521223348365) (lf 88521223348365)) (lf 69823350956079) (lf 106993846205060452603936802) (lf 3309863)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 7822338331541218279556) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 918828891648401540) (lf 16912449543) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 5839167571) (lf 811059)) (node (node (lf 954848892909928580) (lf 13893009460) (lf 954848892909928580) (lf 954848892909928580)) (lf 11437512784544503480342) (lf 123709890863261) (lf 1157563658807279808)) (node (node (lf 6375596055) (lf 16107724912) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 1062977070777794724) (lf 3424565)) (node (lf 15369281669) (lf 110514274869385) (lf 139104396091565) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 15637733513) (lf 1925315) (lf 132507192090855)) (node (node (lf 3288604689) (lf 16107044888) (lf 3288604689) (lf 3288604689)) (lf 62125695688749) (lf 5839167561) (lf 8523849851)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 106115557187757) (lf 140202699612319) (lf 3211535)) (node (node (lf 35736342700049) (lf 15301640271) (lf 35736342700049) (lf 35736342700049)) (lf 1153027620231151792) (lf 7584161865) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 11543085063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167055019) (lf 13758931085) (lf 62129856913489)) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (lf 106114751766673) (lf 6241869851) (lf 69826438225983)) (node (node (lf 51129505521691) (lf 138550948364346) (lf 51129505521691) (lf 51129505521691)) (lf 139100905971869) (lf 141302345474209) (lf 3326235)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 55531042086981) (lf 16040960235) (lf 3391829))) (node (node (node (lf 900799099506311300) (lf 14227767303) (lf 900799099506311300) (lf 900799099506311300)) (lf 130303739125925) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 46731190509573) (lf 125355869110316) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 68725718556701) (lf 141304359002305)) (node (node (lf 8117414157133615939724) (lf 1597519) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705567) (lf 59930162520133) (lf 3244331)) (node (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 56630687899719) (lf 68726792233005) (lf 3424613))) (node (node (node (lf 647185) (lf 10469212184) (lf 647185) (lf 647185)) (lf 4228243499) (lf 1744981) (lf 2072789)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 12752183446) (lf 139103053652125) (lf 3227907)) (node (node (lf 12819112095) (lf 17047249022) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 108203214782563847118798886) (lf 3359031)) (node (lf 8412526040113556504708) (lf 936859236700815496) (lf 139104127393965) (lf 3482023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 745549) (lf 9298226494919463764140)) (node (node (lf 1187975) (lf 12885426200) (lf 1187975) (lf 1187975)) (lf 12819243183) (lf 12544200348022960848916) (lf 138553767657652)) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 11585104751532957909018) (lf 1826911) (lf 3326211)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 35738356162593) (lf 1071984270166769830) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 127555161342088) (lf 7315529805) (lf 140203907735727)) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (lf 11215908654132681342992) (lf 712729) (lf 8523833435)) (node (node (lf 120407194837147) (lf 12482797626) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021045) (lf 6510338141) (lf 3178773)) (node (node (lf 123705863954589) (lf 16912449615) (lf 123705863954589) (lf 123705863954589)) (lf 1597507) (lf 16175145191) (lf 3162443))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 26941055131685) (lf 663631) (lf 13577312605488510795824)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 16174686353) (lf 14967070875) (lf 14093884494345342271550)) (node (node (lf 10478164982626875768844) (lf 13893107776) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356244535) (lf 1153045214564843680) (lf 3244321)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (lf 112713432342661) (lf 62129722712165) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 132505178579089) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 169328347742228) (lf 123709890977949) (lf 141304224686273)) (node (node (lf 2214846487) (lf 15033172035) (lf 2214846487) (lf 2214846487)) (lf 106115691372719) (lf 57731139018789) (lf 3522861)) (node (lf 99517413499043) (lf 8486430125394151096454) (lf 139104127639781) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 15503581351) (lf 745539) (lf 69826572574827)) (node (node (lf 1433759) (lf 647192) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 52232641372183) (lf 974903)) (node (node (lf 18143619768341) (lf 109963377180726) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 123710025195735) (lf 3490053)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 1441187619047604256) (lf 1908841) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 794697) (lf 68727732019293)) (node (node (lf 120409073901723) (lf 13893058618) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138605) (lf 123710025212113) (lf 3424537)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (lf 811075) (lf 15638241481) (lf 3293515))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 59926672416805) (lf 1712335) (lf 141303419363565)) (node (node (lf 29139004465171) (lf 13087637548) (lf 29139004465171) (lf 29139004465171)) (lf 3557187619) (lf 68725718605909) (lf 140754603065566)) (node (node (lf 121506572230805) (lf 125357211287616) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211759) (lf 6778806307) (lf 3227941)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 117111747289221) (lf 68727060930661) (lf 3293535))) (node (node (node (lf 112711552966797) (lf 15436144742) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 132506252353681) (lf 1007715)) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (lf 11437512784544503578662) (lf 139103322218709) (lf 1157564759124345024)) (node (node (lf 4228112411) (lf 15435874371) (lf 4228112411) (lf 4228112411)) (lf 140200686117023) (lf 13134550210374361710628) (lf 3326257)) (node (lf 15369347237) (lf 57729796874309) (lf 132507057823949) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 2214731789) (lf 15033171992) (lf 2214731789) (lf 2214731789)) (lf 8781505959783715651750) (lf 14430027926) (lf 7986798647)) (node (node (lf 10330320810210796666888) (lf 117659958689846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366643761306) (lf 123710025162911) (lf 3211529)) (node (node (lf 35736342732825) (lf 14362001487) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744829) (lf 7047274569) (lf 3522881))) (node (node (node (lf 11074183301) (lf 1105944) (lf 11074183301) (lf 11074183301)) (lf 102815948431523) (lf 15906513101) (lf 62129856946281)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 1794139) (lf 208915598770268)) (node (node (lf 981886983952621714) (lf 125356808634426) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 123710025113761) (lf 3195163)) (node (node (lf 1008911880453079184) (lf 138552693194836) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 55530505183301) (lf 7315742763) (lf 3342673))) (node (node (node (lf 9731907717) (lf 13422362631) (lf 9731907717) (lf 9731907717)) (lf 103915728511147) (lf 1712209) (lf 141303419363505)) (node (node (lf 29138736029701) (lf 116559775957036) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 68725987057741) (lf 140203706269886)) (node (node (lf 6936696433977169445004) (lf 139650862661696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956063) (lf 1876069) (lf 3326247)) (node (node (lf 29140078338053) (lf 139653278580836) (lf 29140078338053) (lf 29140078338053)) (lf 8412634141899923931268) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 918828892453707908) (lf 16912539772) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 6107619411) (lf 679987)) (node (node (lf 954862087049461892) (lf 116560312827956) (lf 954862087049461892) (lf 954862087049461892)) (lf 105015642742935) (lf 139103322218653) (lf 3162371)) (node (node (lf 6375858207) (lf 16912449603) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 1892455) (lf 3473717)) (node (lf 99517413499013) (lf 128107132035269) (lf 132507057627309) (lf 3408241)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 96768164659336) (lf 1925339) (lf 140203907735787)) (node (node (lf 5436088337) (lf 16912449560) (lf 5436088337) (lf 5436088337)) (lf 62126769446959) (lf 712789) (lf 8389615723)) (node (node (lf 50031738724379) (lf 131953610063926) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187741) (lf 140202699579551) (lf 3244303)) (node (node (lf 53330676293657) (lf 15302516836) (lf 53330676293657) (lf 53330676293657)) (lf 1153027620231151776) (lf 13282160193960349040712) (lf 3211591))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 15906611405) (lf 62129856913457)) (node (node (lf 5570207763) (lf 131951865233436) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 6376087635) (lf 14093884496544902529118)) (node (node (lf 51129237069845) (lf 139650460008506) (lf 51129237069845) (lf 51129237069845)) (lf 139100905906333) (lf 1153045214564942032) (lf 3391773)) (node (node (lf 3422855203) (lf 126458199326806) (lf 3422855203) (lf 3422855203)) (lf 55531042021381) (lf 15906726059) (lf 3424597))) (node (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (lf 103915460059277) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (lf 169328347856932) (lf 68725718491165) (lf 141304358904033)) (node (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691405495) (lf 59930162520101) (lf 3309867)) (node (node (lf 10773348923200854310916) (lf 138554572243056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 3457381))) (node (node (node (lf 385055) (lf 11543085080) (lf 385055) (lf 385055)) (lf 7449468971) (lf 5704933445) (lf 2072757)) (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 12282282134) (lf 9298167940976811344076) (lf 3252619)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 7084410014100092207262) (lf 108203214755541699262988326) (lf 3408183)) (node (lf 1368103) (lf 8560226109437932765320) (lf 9298240007368016167116) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 12282290339) (lf 876621) (lf 9298240007367613317292)) (node (node (lf 1302673) (lf 548888) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 120960574849172) (lf 1040503)) (node (node (lf 819742003734659206) (lf 105565330604086) (lf 819742003734659206) (lf 819742003734659206)) (lf 11585104751532957843482) (lf 69825498701911) (lf 3350935)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 175926223028272) (lf 127558852591782) (lf 3440955))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 127555161325704) (lf 6241755205) (lf 140203773485287)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 11216124826914795126800) (lf 794709) (lf 8523833403)) (node (node (lf 102814874558611) (lf 13087752250) (lf 102814874558611) (lf 102814874558611)) (lf 103916399599773) (lf 6510321697) (lf 3211543)) (node (node (lf 123708011454623) (lf 16913129596) (lf 123708011454623) (lf 123708011454623)) (lf 565315) (lf 15638257865) (lf 3195211))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 59926672416811) (lf 647239) (lf 13577312605488242360368)) (node (node (lf 84672462880915) (lf 102266124582956) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607889) (lf 122060556427418) (lf 115457101795695841518534718)) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244527) (lf 1153045214430625952) (lf 3277089)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (lf 125908377215173) (lf 68727060930667) (lf 3211615))) (node (node (node (lf 112711552868493) (lf 15301640199) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486564) (lf 132506252353737) (lf 1007735)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 103366241058964) (lf 121510733455517) (lf 141304224555201)) (node (node (lf 4228128799) (lf 15033983072) (lf 4228128799) (lf 4228128799)) (lf 106115691372703) (lf 59930162274341) (lf 3178801)) (node (lf 125905692565667) (lf 8486466157489704943750) (lf 130307900350637) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 15503646887) (lf 876635) (lf 69826572574823)) (node (node (lf 1695903) (lf 1695768) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 103367511432038389123694614) (lf 8523800679)) (node (node (lf 1677910037) (lf 12214460470) (lf 1677910037) (lf 1677910037)) (lf 104466222637226) (lf 140202833862875) (lf 3514795)) (node (node (lf 35736342749213) (lf 139651399532616) (lf 35736342749213) (lf 35736342749213)) (lf 175926222913568) (lf 62129454243941) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318601250) (lf 6241755149) (lf 9372026984762365821102)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 6510157849) (lf 1711436586065690716)) (node (node (lf 120409073868947) (lf 116560715481146) (lf 120409073868947) (lf 120409073868947)) (lf 106115557138589) (lf 141302345490653) (lf 3490073)) (node (node (lf 123708011454609) (lf 125358553464916) (lf 123708011454609) (lf 123708011454609)) (lf 1614019) (lf 16175145161) (lf 3342667))) (node (node (node (lf 1122313) (lf 548871) (lf 1122313) (lf 1122313)) (lf 11068532859376786292772) (lf 1695943) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 109962706092076) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 51133398294557) (lf 140754603065534)) (node (node (lf 121506572230797) (lf 126456722931776) (lf 121506572230797) (lf 121506572230797)) (lf 35738356211743) (lf 7181492323) (lf 3211559)) (node (node (lf 29140078338083) (lf 126459138850916) (lf 29140078338083) (lf 29140078338083)) (lf 125907840311429) (lf 62129722662989) (lf 3318163))) (node (node (node (lf 774704907479523460) (lf 16107044871) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 1007699)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (lf 11437512784544503578646) (lf 123709890928797) (lf 1157564759124213952)) (node (node (lf 6375596059) (lf 15436636262) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 13134568224772871192612) (lf 3375413)) (node (lf 12148056197) (lf 99135754491495030974873608) (lf 132507057823917) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 1925325) (lf 110621361578709332567638062)) (node (node (lf 3288473613) (lf 15301640216) (lf 3288473613) (lf 3288473613)) (lf 1450033) (lf 122060220711062) (lf 7986667575)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 140202833862815) (lf 3244301)) (node (node (lf 35736342732817) (lf 14362992726) (lf 35736342732817) (lf 35736342732817)) (lf 141300197744801) (lf 7584161893) (lf 3547567))) (node (node (node (lf 13221666949) (lf 10469212167) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 14832738501) (lf 62129856946257)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 141302345490593) (lf 3244315)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (lf 55531042054213) (lf 7449960547) (lf 3227987))) (node (node (node (lf 13490004101) (lf 13422878792) (lf 13490004101) (lf 13490004101)) (lf 130304007577771) (lf 62128917192781) (lf 141303419347177)) (node (node (lf 46732801155093) (lf 117659287601196) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 8117288054694580748428) (lf 13422362691) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705591) (lf 59930430972003) (lf 3162411)) (node (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (lf 8412670172895966150788) (lf 68726792429645) (lf 3342691))) (node (node (node (lf 253969) (lf 17046683655) (lf 253969) (lf 253969)) (lf 7449485359) (lf 5839151123) (lf 13651140118577370775602)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 121510330736797) (lf 3187075)) (node (node (lf 10805829787) (lf 16913031292) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 61029942616103) (lf 3506485)) (node (lf 125906229502117) (lf 114912455598217) (lf 139104127590605) (lf 3441009)))) (node (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 127555161342116) (lf 1053962173398220994) (lf 132507192090799)) (node (node (lf 5436219409) (lf 17046683672) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 5839167513) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3260687)) (node (node (lf 53330676293649) (lf 15435874383) (lf 53330676293649) (lf 53330676293649)) (lf 9445602264933595480224) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 14832738445) (lf 62129722695729)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 6376087579) (lf 14093884496544902529086)) (node (node (lf 10477894764999764770828) (lf 12885450816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3522845)) (node (node (lf 6644080675) (lf 131955757547606) (lf 6644080675) (lf 6644080675)) (lf 97926090784102505085681668) (lf 16040943787) (lf 3490133))) (node (node (node (lf 9887797112474236461060) (lf 14362001415) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130303739125901) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 46732801122309) (lf 131952938975276) (lf 46732801122309) (lf 46732801122309)) (lf 169328347856916) (lf 105180088500219139439820828) (lf 141304358904001)) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691405487) (lf 55531981545509) (lf 3326251)) (node (node (lf 11611185315) (lf 139654083887216) (lf 11611185315) (lf 11611185315)) (lf 98531217821735768159698950) (lf 132507057873125) (lf 3539301))) (node (node (node (lf 647199) (lf 12080021528) (lf 647199) (lf 647199)) (lf 4228243495) (lf 6241820741) (lf 1876181)) (node (node (lf 84023517438318590189256710) (lf 131953475846196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 9298167940976811344028) (lf 3260675)) (node (node (lf 10671579287) (lf 13893173320) (lf 10671579287) (lf 10671579287)) (lf 9371810785588483047582) (lf 108203214782563847118569510) (lf 3424567)) (node (lf 56628540137507) (lf 1044949476249747592) (lf 9298240007368016167084) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2459454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bfe349835705dd2bf633886b295f72bb40488af982460dc41884aed84662bb2572c23315c92bde33d889095eb0f8424c4af3894e2252578c7a708212bbe190831095db0dbc1874aeb86ea0ddc0484ae98a261b42573c35712a92b96091809095c7077c10e4ae1846a0c52383c7070f5d2a9e1af8aa695bf05dc564c311062a05ec5644add8552024256dc37305f52b661b782f695af0d0c17d4ad58cf622fa569ca5b10312b461b5836d01212b3e1ae82fa959b08d41334acb857207b41134ac98516024239ec81d0e792b1e54482e4958b170c32f4ac3857217cc3324ac18a7a151c0be81b0957f19e44ee4abd8c421b3a3b8c2e50e131c243b84a5f87c21252384c70914bd2ab634d85d90d612a5654a8aac95771e541c74ab98d421aca55bc4850cde1aca55ac36905f52ace24e889295631fec4104aaf85920b82556c5490b2215b2555c3690d9d2aa63448a7a954f0d840484aa5850a05ec0484aa3855e082c1124aa18cea121239fc7110e7d2a7e33f88d4953b0abc04847d9903a1f620e2c227044a07140fd4a9b86c60c4254cc3630da12a5e23386e90cc92a563ec870910122a12549c513092528de385880b0d311e563ca8a370d312a462cb8698951f0f842c34a8d82421c9c39ac8170e691d8640e87608ec71d8c3b940e781ce031a3b1c80d0ec52a2e54582b505722542545c8c90586237a524ca490fb12a26501878e8eb3205c3ac4a878a22131a542c5910d31257e4af801895071a0c43f4a8188ce0ffa53fc68110fd29f633f898694f7164c34c4a7990ba264c0484a7793a619ec4d74a7588ce151a3edc80d0fb5249e4938849003129ce161865c94e319f443f4a6f8cfa29b634189b494d70b0c3314a69904e1afa533c183026129961ab86c094c7020c208871b102e1e9a530ca29071d1f4e3ea87d294bf1e3c1c74a5d943e1fd23c0c7110f01296e414882694b320344054a578b42160a52ac17f018a041a529c5050d792946416877f901a1dfa51fc20f0b0d28f60c084c6946717bc15f826f014a1992513c4f309ca107a4ffc7110ef125fe3b8881d0e551ffe33b86b30ffe1c4e414881881f703ec3668621131216444c3885712fe25641f2867f0922260424e89828d2b136c359413d8ffe19da07dca3f144e2634366813d121a03ec3684245894a260a07dc62113121a5442b897f12b20f941a18699100e1c4c3bd80fb12860d8c49482d105de03dc51e888a81f7189431089890d2a1a64404870910360d0c07d82450d2a201c389877b05da07f4405870b0f22202438487d90c6625f442a838713fe0a5c10f81cd03e2261c2a48a32949b170c3f0c4c90d69091642b897f048903ee30486211312189434a8699100e1c4c404870910361f84319885712fe16ac4c385490af215ec10080fb048b19c4168892906ee09140484a2b80ca09ba122c6b3048a28aa07dc80b0e161e4440387130ef60d0c34a897d12ae21541778a4d01f60e241c383dd02ca026c3d08a4f81061c1c3914a4d868625f442a89ff8d2a201c389877b05de202c3858791071205944ff4a4b8ee2292638488090d31291e0eb82dc947f28fc4774a458392085a521c1a7035e0242520c2c3043d28fe09e86cd0c421b444bf88570686243416489890d2a25641f2888b0d32201c389877b05de03dc51ec0f90932260a51dc77b0e2628e64038698946f1c444094a3586061ac41238386827b289c4c686cd0c422624312813d0da128ce2ec856a9463283c40f4a2f85960b7a516c38914531e3c50fc81d10350916264885712fe134c26d8985115e27ec4f9413d86d2250c1b989290d4225fc42b837b01220d0c344813d130e287c47782cb0d32201c404880b0e261c2438587830ee2206c3c8830506060b7435886b307120e1c09d8229048a07345144a1f8d322024384881b0d62170c50f49f388da150a09ec36912861a241b989290d4225fc42b837b012204f4477869910121c2440d86b10d66170c2ec88cf13e628ae3418980827b1a841a182cb0d32201c404880b0e261c2438587830ee2206c3c8830506060b7416f86b10d660e1c11481cd03ae04f4514c5c3052e233c457806504d1289e36686210cf6260442b897f12b20f9424e84911305289641487e094471e34510c8290ef5287e0f885ab058a089c0558664943b202c40687909437001404186f9102e1c6a37ec0050df71bf437d4a198eea285e3fd87dc942b0b2416f4a138e221e523ddc81d0f75284600284110df620143d44a0f8e161dca506c6a10d6103ee2ec85490b221a6440388090e261c243bd87d9103615ac2b486b10d6a07640e886710d3a1a7c21382ef082203ec3d78705800a1c1c3824a0b8d62282634c8a07903620744044a059012280e40e877094030ae432e49ff900e202c389870b0ef61e4417683870712080404d89fd81060a9c3b3c719102a1d9a4fbc327061a09aa4f9c4d3130a136c45784c913e61b7442b897f13ee27ec4fe8517012211b42a349fd8dba1b424fdc1ab034a02424fcc333035a0e7a4fbc6dd13eb189436749f390ae25fc1bc837b01220afc35984c909b6134c45789850dba06ac23685430d9619824f8c591041e26224f7c5a5041e089220dc41b003127b625084b1112527ae4d584a1135927a648d85931239279e4f289cf0b2627424f2c5970b22275a4f1c2a1070d) (ReplayFast.packedGroup 6 0x2f7c255888313f31274255889310f603745e486e106c62ba221fc43f103712ac440443f856a10fc2558834887f06b427284c908f61aac21f8be717ca2fa44fc86e1093a12ac44d889f1126220c34d8ab906ae206a5f4c34315a21274255889b113e224c441869b1572206e40c881b1052207441388090d7e1a64304860f0b1a2da444c4be78956223a5f2c4e5035a10fc1998aa7073110fe2348059087d2f8e31386ce975b1a345eb8921108a24445d64b9981ba2e625f0c451089a15125efcab91036209440e879710121de458980dd145d2f762648ab9127a2f6e34d86b28e3f1fbc38f4a27944e2e6a490c6871241140e253850297b3130c1884bd78d161a3448a4bd594a22e125e9c06502a9289e5138bd0979312ac44f88810d360b245cc4bbd8bea19825d7cbaf177910fe059843f00ca1402513c6e917920af423385af0cca178c5e980dd01ae2224513887a97a7119c37486650b86132435a84ab104a2f065e0888087af0ebc1eb4bd1895621f25e7c31b06c60e7a5e6c5a30c42198a5e5c1370a012f2615e85af17412f1e02c80b2978b18742f1866097871a3434c881317831e5c3bc8a1497570d0c187480b8d32202c406881f0d692bce0f68572853712ac5d5829b110a2ea45798687113d2bce121889f15e6119c37484c90d361acc40c8829104e223c41a88890d560b642d782c30cc62ef430484e509861afc1a183a10736290c1a0828d062d2efe10582f88ee71a6c3b94bbd8cc6199421e85bb083d0a6e255889b09560a6c5d444fd8b26166c4c444978c121afa14dc49d09922eac24b86ab08f60a6c25389b90b4e0f845dd84fd16a7130424847b5841e167c44b429b87d2175435a881b103a1fd440c8829104e127425385d510c626644e689c70d360a6a391c68716a5125e5d584ab0a460fa426485d50d6a206c40e87f5103220a4413877b113e20cc446869b0d0e1274449829b1132169c1f08bbd01ee125c5b4429b8d0e183c2c986bd0d7e19043218175013e0a6c04187230f161f443da850b080a116a5dec5a707c2161c0fe820f16e222025ddc43708660fe224bc49714a718245294bb986ce0d940484bad8dc2144c5d68544976f0c744524baf875e0ec41fc4bab973612ac5d58baf110a20d444783690da214c428b83a1176b0b0454e4bb386f20dec0484bb188d215125d5cb9b09562eac5d7c6e111092eae5d58b9b0a5a12ac254844d110a20d44458bad88d22b443684bab97562e6c25584c9110a226c44085d505921ad440d8825093a20743cb889310121de428982df0a8a03740d68b1297572e6c2558ba717561b7441a888f17622ebc1b58bac975f223c41a8bae9763144c5594baf85861b745d7853107412ebe36e86d30c4a1b745d6ca430a892eae2338ba98952222a5d3c4ab11092e9625489429747119c28985449737129c5cd4ba188a611343314b9f8bb217544e84b9d841a18ac2c14b9b89562252281c49d137113fe281841509fd2e663b982de972f03dc2494b9585860e82581c84901211dce3b98b030d652e4e07b850509252e462df823e971f077c11a8264971b077c104823503952abe0e681df03d62abc00c80c9024e05625c5c20d0c46160a5c4c2c5170f01641124b858d361b025c1c8150dea00123cdc8050f352e06310858096ff0b24068897e96fb029c015805a96f71a845bcc4d70d651ebe3d7841096ef129444f4b75894a270a4bfc2df12fe04525b9c5bb0cc52dc616482f096df034416f4b6d89de121a5b5c7dd0ad52da61f0858096cf0b2416e4ab18d621d9e52e86488d2f03e434b82ee85570aec1558090854b0a943b380828fbb2ac43ee4b658b9a1ac2396c80d0e591cc64c784b3113d1c4638887308e371c6c0414b638a9215e25b0ca1905c52d7e1a183a096bb020c3d888150e312d6e2fd8b4e96b311843324b5782060bf2490c68d12411ea63d4841096ab06541c44b538d12276a5a8c0c902bd1f1610382f88f571f14380c4110e021eaa5a7c06d04dd2d3614481c904811cbe3ea872e8b3f0f842cf858696970a842ea86a1068a2d263588b4794520e1a5a2c04100860bc25a1c56b168319b43584b3f940a0b7259ec0d705c92ca61ae83109633030c26181308e4b05f40fcc0ad0121038600280e10dea205439241e783f2079c00c4b1396322c4c4578599117212a433f88b296272c645898b28965f1874596c5e10cb52ca645b858d116222b45978b39116a0f8459688bd08ce0fe459d8b29083e186c2c04b2987822ca259dc50d09212cb62cb8b2c9673129443d4b378d362b5259ac351070d2cce10485828e271c4c3c14b3194622c1a597c8bb0b222cb645c8b2b8cfe2ca64598b27895621ea592c2b101212c8e33f88b896431884107858296332c6458988b696332c6434c4b1f8b5e1992163c2c70566024258ec46b01212c6e236854496332c5446086890d1622ec45a851310f612cc4578b1787c2124258ac6870d311e96056828701211bde37b87a508212c4e258887a96230b2c16e4b0f8a9215aa586c8170df12c2e1f385a707c52c2618884c50da92c1e34d86b0960b28c43584b03901a207a362c183098a147a361c6c50cce1b0a580c6a706052ade0328afa8f7f286416e47bd93661b8c4d647778c4a0ac4331470f901a1ef2385c7730eee1c2c387881f0f7e2ada571c2b515c5)) (q (ReplayFast.packedGroup 6 0x20e43f147d790d21f5a3eac8790fa91f3e41e87ce8f9b215c3e647c1889e2b2a3c5c8590f8100f601e878a876301341d843a590a60e9220fc04b13d50f9e22783e687c7113c1f143e5889e0f921efc44707bd0f7622383dc87bf0ea41ef43dd87520f7200bc017083d0036006841e802b005420f401992e6006240ac967003120364bb8018900b222400c480392160062400c94100311fee47680188ff3258c00c47ef92de00623f1c8ad00311f5e4b580188fab25ec00c47cf919a00623e6c95900311f064ad80188f17214400c4419883200621d8c3b100310e961d280188827104c00c43af875e00623b6c78b0ed91d7e3c5875e8eab1e2c3aa473b8f161cea208c7cf0821020e3e78082800b1f3c00247b98f9e1f3237fc7ef0dfd11e640284788f6f20143f14751900a1d423a6c8050e991e7e402879e8f2f205c57846f9902e1be2386c8150e191d5e40a87568e67205439947658f2e1d9233bc80d0ced1c7640e871c8f0b20743c240298faa00a23d6c7d50f811e8e3ea87a28e431fec3fc4677900619da38ec8010ced154e3eb855288f31edc23c47198f7211e2208c7ad0821020e39080828e1b1c6404147038e3a020a014c70d0051001638180048dff1bfc0024adf97422eba3d3c44b0f4d2ade1938ab6811f023c56f4a858d122a12586c5af17112bce2d08af296171b5c5974aff8b222c3a565c3b1161529161688afe93e316ac56546198b3227c2101c04304050816021820488f30eac23c4553875a154a30bc44b0c2d1176222845c8c2b112c30a450b889618621dfc4490a15014e1d383be807f00fc0294051807e01421efc04507bd0f7602283dc88b7111422d41018082040207fc04101fd1e962d28b8a8e4b0dcc36a445388a61e92238c4510e490f4e1d783d280b7011c02d444d889a11c2237c44d08dd04260248108820f0124083410b8092042a4f5c289148918b6229862c842f012c10b45038a0627aa28fc4510a3d0f561d783d48c5f114c317452188a214821f3c3b107cd0f8e1d883e28c63114c31843e587620f92581c28d172129560238b7c829b053458c46c588a21b123bcc04914a910fe3708bce83cf079c21f877895cb11a40484aaf86d21b841d047798ef2136c58149f98a2615023bccb13114e204c5ef879709021de4517443f974e0c6c21f81e7174e12ac5cd887b09b627e238fc71f010520a60028b0d0e4d1e0e26d8b988ef7182436a41e797ce079c5d38333053611ec16c878307320ccc1b283670ef62ee23c1c1e7174e0ccc21fc35d0731079e5f3881b059210fc5cd8ba706660a6c0f3839f0dc21ba4255889b113e220c34d8357183630642e185cd145e225c3b781ed1052099c3c1822916010fce1f985868df31be400241e7866611ec16c81e715a20db41b5877b80ca056c0af80c3026a03d420e800b03d630720f3c34305921a3419981370d560e8c37481e700ca12a4255888b1066221c44d889f11062fa434d8c1b18321334517877b0ede1a64534c8290c6a29a221fcb9b174e0ccc14d847b05b210fc1cf86e10dd224845f98aaf12162b9460781eb03be096400c812706252fce23d86990956222444d8ae50b2e2fca557c2d908f60a6c5d3843f0666204c3cb8779155e005400680f502be056403281230122307e119830e983b09041324aaf85b22abc572443f866610fc5534c1b86ae0b2c35086b1104a1e5c3bc8a2f183303242408159182f2ae408b8825060a1e263cb878883cf056c0af8c170302030c1c081350516105420e841904ca079c2fe4c1782b609ac0c0828b070130561828c138ede30464148782954b02b45524add856e2b72605c6730ad52f7608182fa95cb302c5ee8ae4887f019421f8c0f82be056c01a812701e91bd600281dd0dea20543a54c0d8a26119c29e4bdd864e2f72572c32715ca057c0ad82650252049c2de80f5083e00ac21a80b298170c9c133826f046a01a400c8c09824e0c4209ec8290279301e15f82ad012130162df8240980308d41874bdd84be0c3a572c32702b62b94132477b8d420b24403881310521e5c3bd87830ef20bbc1818305145e0b740dd80bf02d6037c37dc11f000a1bec39b47a7882218543d388170fd52c6e52d8806887f0c9c0ad830d04c90a6e14d843f17a113fe2828490887f10fc6008ba7056a13fa413c49d0956224a29dc10505f513fe2648b03104e1aac23d84ff063614ea581cbdf17fd14ee1cc853b0735209e1ae836906861aac23d84ff09922f7440c8829104e301434d86870d7e2e142828b03163612a424e84ab1116224c44d860f162e226258dc1af0dd22c6a581c36706ca0d745ef8b02980b2f7c49e4c038c4a1982600c43f17362e9c15a8c00960724b45814c01866606b41cc8343066606b42648c0105961a8455c8819104a20a43cb87830ef20c1451781170192035c0aa8065111e20d45dc4c0186ba2ffe255888297fb197429c865e97f70c9c5fcc237061d2fde30e86ce97eb1a6c58a8a070d5d2fce0f6889695f70c9c57d4bf1815200ea5f7c5ef0ae52fb62dd86ce887f10fc5f5c4a90956222a5f2c4a912191d262e186608e0f1044383874897931b7c310865c8e831d040414bad8c12162a3a0c719102a1d02513c5ef15e510fe14d8ba7144e2e6c5d6843f17a12eb6264866b0cce1a345d68b99035a229221fc4c9087e) (ReplayFast.packedGroup 6 0x3464498849d1a05346649683e11a160fe459d83ff124e016421b8ac099a3156c49d86690ce61a6440989ff05be0374681455b8cda346435885570ab6334268cc6690ce6209440f89ff14b20b742ac869899a3152449b867319f2204c40489ff0fb2287c16e855d19a12b0e3718ac29a2f074c0ed88650df2345606682de9a270b74339856c9a23074c37e4d0f83ae0a9a686c26f04ca178c1204cff835233fa685c61b16d1342630d85829a0f0ae45a74d058b3e24c2681c67b125d34062cb893899ff068c0484cfd8dd2119c3314b1d979a33c458e4cfb86d20e741cd8cc908a5334666886b099f31a64343893d0d1624c467a89330a2612441f08cf7925212cc4414cf58962220a679c5130dba1b32678c6210d9a06243674cef925a13ac270892699db16bc3314ceb83720b72674c69d0b961ac2673c5cd160d339646385d9126928ae15185d31455338e25b87aa99c3061c0834cdf8782249a66ec7d90ad12df634985870b0207f43048b7d1099336e2658cd98d3e1aca66bc5d30d69335635986b1085a132c3d44cd3870e0e3c64d834d033e298a668c66d0ad1333e17282dd01aa2192666c71b0e061be443280cb05bd332e60582dc999305e417d4cb38352068c5dc8cb28ecf1d9c35a4cc78b921ea2662c1cd05c9330e1a9835514c532fe2e38cbe99830a745158a63197f1a74358460d8c2218345314cbd83d601a413782650b7a090265dca1f160d32e62c7868f0c1e2d8a65bcb0706a228b265ac3fb076615a2659c2ab073532c624a8491030e03040834caf97ce19b42bc4cad944a15e2143c6650cb60a1c3184cab871a288c4284c798ba2190a54ecca918f22ee40d18a9d073532a60d48ca785820e8a652c0d711d9328e0eb82e4994304f43b74c9f862e0c3c18e8130993b19dc40f4c9b869e064c1c44c9988c2110a64bc289192d0b860ed82e0992f072411f4b25858a2c9264ac2c906a20bba649c4670801324652582de95cb15042a3851715c911de33886be88eb11d423b8a10977b08f40e542d385a60b5437c42bf857e11945de4c8f8a261242646ca610d69322e19983a28c5318a43674a5d960e29743214c898d360d4434986c0990f1c843244c85942e208435845078d22141c35e4c838d6229743204c81857a0cb41d14c7f860a02fc63ec303060a16d439dc11f0e761eba63dc10314bd31e65dc839c98ef0d0c3694c758c121af2639c98507c226e2638c3e1170131be2828b8498d30d24634838898db1d643f5861498d703a4071881698d3058c1824c6784ee1e9a632c61d0d99318e3ac871a98c308c41334c5f86ae1afa3f3c5dd08221f9a62ec19b071d316e4e889c50dba275262cc4b313011eae3d584de98af05ac1824c55916e038c074881498a713642e986ae98a32d144214c4f888a112c3204c4d933625a44338a6298970da45744c49943a0e1a60cc3a318320e72623c2d105dd31160cd8702988706441c44c4180da110a2e7c5cf0f2d30fe1b482f8987b0b5c37e4b5d8c8619241408b5d08b5269e4d38017001a00544064c3b8a0a1b024c9c50508aa14fa41ec993107926762fb899c9873118c2a14b918be617ec4d145f78bd617dc4d1c9a3002e003400a8018933b27444ce85f1002e00345c84c3785962cba61ac68d11c930ce43287a88eb71d6c1174c3185960c12617c199071130b607180e9100930ae222844b0c8d30a60c883490711309e3e383be905320a40804c2582ce05a43604c238896112435e4c2187560eb409e4c1d8d4e0d6430886be98370d2c3604be986962fa260cc367058d303e307868f0d7903d606180f48b8b18342e2864297e72a2416e483d801a20f25c5c34b16a92e2630486ce95e30e8c1ce8367055525164a28b888f6328bc1a587b09223003457847098e1228ba3d8ca8907111bde1a983550e05117622e86f70f6123ce4798b8a833b06740ca88b69007244400b800d002a200a5f4c6a717cf1a3c30786be924f00344934bdf830206242634baf866a2e862f986b69733234c46f85f1161f00345874b91802a1f5a5c5c017002a00343fd4b89802e0054006880096fb294435f4b2f81ae0b7a58cc5b90ebb00143ae822c961f005400b87ce924f005c00a892695e3005c00a87e2907b005c41e4acb8d260bb2543c32700ca0992515c29d0b8e298a4f5c327145525ee34d88071026202452d8a13143e2e141c483870d6605a425b83bf013625de52787d092e70ad41cc496f87a200e42fe826e92d704c408281830925259e5fc801492c7121c061831092bf201425287f892b7245c4acc4b11101250640a84b11009242e4f689b9094a2252476c2c910a20b7c501877c919b24342598880848b2334122888a919b128c259889291132224456c89509662612444c4b110f312b4445487586e60c5a438c3c108be13ac221486984be096c01d4865859a0b3c37e421b84360be242ec373061d216602a80b290af04b42708a8690a71ad435884d109ba1a743d4485185920bba426c2c905d9211609784189083264c11a8237001a20f600a8816907300cc038481d97061bf43a587a90bae0772047c945046e00344a28235046e0054400408b8116023a00cc871003120564328814901b21d44064805906a2012401c8451005200642688008ff721043fd481790ba257a3fcc8610ff11fbe43687ee8fc7))) (q (q (ReplayFast.packedGroup 6 0x2e3e2a68b1495bb004456e8b8e9b1309ac13285c3039a15aa6c3c4ef0a7d2b8611a801115c20c9c0368065002e2a9c575831503022bec1bf828f0526098c2e045718b9a15c26c2c3571595360e5018a1f15fa0b7a6c0c0d910c92b86193812915c135fe1b1830e9aeb0d7c1894d679ace35d26bec23104c935ee33184350cb935e650b8afe84930b2c4038813101230444ff8a1f06120b7412486b099ef283c67b4d778252056a6bac2c307461ba44ad4d7385860e7a6b8c5e10d6d35be034826e9adb1b0414186bc9ad30d7c6b44d6b8d0623926b4c23b061d359e0d6895a9acb220425589129ac708cc1324d6182520c426afc5bd061d35760d4806102bd356e4ea8351123135662eb8d5789aa1ad26aac69b10222c1c35985d70996298a6a9c5ed0bbe269a3a0c741034135461a186d09a9f0c9c1884c958d2632526a6c6250cb934a62fa85e3134d342e094815c998308dc2f1861b0b8132f62de831696bb04a4263496f80862d72303c3cd12dd17fe2ff84170c0d30ae1518cc096bb30ac5ae496f806625ba659c3a71a512f861998cb28c1b112c3064ae597c22b9238ac3a70e2911d60058cbc87570eac23a41e38b42078a683c68d0d3133be1bd8cc898d717d46834b6f85962dba1e5c5ad07952ebe36f8cee973317dc5cc408b810e022a5c8c5a31a152c3e0768c6a8bef17a45c845e58bca17da496c6e5175d234e4698b0e924f24b44934839887620e23e0c04d0f810f9e02683e687cb01341f24d4b864e057c0ac8069024e1f526a4c2370629351e05783fe9a8b28c435a4d4389c213ac00b456d8772076c2b64c9f867a17a435b423f862e05fc64f41c786be0c540e3823e9a83027404d86449a73083c69c42c185822de269fc35d05f134f608184929a77083c547c5a7151d34e62d085869a6f012402684949a6b17544e94aa39546082c1578d35005a087a1f1c04d07c534d6044805b154534ce5dc853b012134c6105836f05f113ee27d86b699b3075c2e88cd89a5f0e6c1ce82af19fd34b6193812702b934ae4088cd49a530ed41dc8a10830b0bf40c282f89a4f0dcc3674b618ba2075c5b08cd89a4b199c3584d238092012c17e4cdf84160de417c4c858b9a321466f4d21843e00b411243cb80ae0f2c1fe4d1f839e1bf268ec5d5160d33f61ae831d05f60be41058cfd058202440bf8b2894a70f845b48a530921184e34783530c261afa68ac4390cc929762c785cd14b9340e4a482a111ad34064a382a111a933f618e8cff073133e64158a1f0d5d33de40f8aac99eb0d741cd4cef86d627d266fc5cd19b315242c7856a99a3170c3324cc78b7618c25ffc49f12912de602c8226952f067c1c28303037609c450d422b8f5208ac38142e398160b8a111c02f07ad02a610f80a90445244606e80d1112107ce34d8b7883c707cc0f183b10b0d22c6458891083f305dc0fc45898b4e0f842c4428f85160a3c0e54849802a005c1d88c8f0ff1204634e85c90d611cf6064872f8766121a01fc03f19e91cae5b58aac807f00fc491872f10221b9c395892d10921cf434c48118e5e00fc4918555125a212449d88110b1a16642c88597125224dc49c84670dd20b0c54b8cfd17fe186c3118605148610f42a34bff924624b4424858d0b3216442cb8929126e24e423386e9152e33f42f186231486079c4978cef0a8d204666886988e5f211c492892b102620244ff8a1f0e5e24ec50381d303b6204416f80cd0dfa214c2eb85c90f522e0e2688cd8902319c457e88651021281e17282dd019a036433882cd15fa1bf4408c6b109a21374663479983ae176416e86710d611cf62c685990b22165c49489371272119c1618cfd152e186c31185f1124e290c27185468e5f220c2558d028e571a2c346868712622414625893c8e2b2e0c3cc80528a9b281c58340518c560dac367403f807e2ffc497403f9106347401f893719ee169c38a80510f2229642a647158d161a1c498893d0ab70f84647405181a200fc49b8cf70b4e014416f8a031012153634c8cdf1a01014667c81d7007e24dc0ca8389071e09d414b834301a233dc2d381db039a211c49282c9059e219448287370ed6083c17f822101ee013c08a872b0e5e1cf4408855b0d32165c153403f99f2076c0e98cf707d20144423892512561a242c88699100e204c5128a1313fe1c4439f854d110603440ca82df071e0b3c43283ef0df21cdc38a855b007e33340b881148a9b1a2434c8813142615341c34cf99a2a33e467b858d0b22165c49b89391106337c68ec4b11265337e66f8d1b894a24c266fc467125a0f8468583f91676337a68cc6210b05345668c82e499f3280c525880919a31a2467c89368f471d44381455f819a1bf22adc077032e025c09f8145097604822a6c6890d32201c4098a25142627fc1c4818f032e0fbc38186fd10ca34521f7c27704e615ea1efc20f05f1014642389250ce619a42a4854d19a2156c49485990d32204c4088a1313fe1e8c16f82dd019a034406c855f0df21e7438a83df00a2065c04c838e87bf0fbc25183de8ab7152449b85a70ab633d667a8932957b1b5c55e455b9a3624e4233855a9a3719a433985970d32204c4ff82df1a330344441455b8a9224dc2ad893b070604dc68c4cd188aa156c49d8549126e0e0c09b8cd10b1a16642cb8929127233d44998d198dc6) (ReplayFast.packedGroup 6 0x152c1a38c6304592a260c781970e051b166c082dc8d2301a440b466b9ada1e9c35e466995122c42333cd2315f5162e10a8ad88adb315c63f43fd82061b1406343eb805a00e41fe43b5936e1a444d5411982321a242c5889882331a342c588811c3e37ec7148513076a37b42c5811911350ed63708e068233162c442820f1bf638a470f8513151e222c4198887111a19a4333866b0b3638b444b8e33113a173467d8819104a207c2548c1113fe1f6c44882df05ba15b42b480c903a60ecc1da83eb090e2ac464184ef0546182443d86d50e4a0462719c58b041e38a45478e31911638be33d8e2a9c5b162c1078e29151e222c33f8e2b89522242714c68b0b16224a6fdc68d1bf6162c4404e159c2a1b42713c4ad1301064e05c81929c4b2e6c4484dfb8b161a2c6fd88929c47238419988be9093003400b8848823300fc1a181189c3f1a1c2c5889e9c3711ac5e64e158a3a02425b5cb6b0d61384e10782f6940316945004e118a321b32700c3430711212600a880484570d3414e8386823b003400a80170fad046e00688488233199c33583050606046c08e81190dfa08aa6ffc65b016302c432e47078e0e06823bdc77b0c89319e1098586952f02445d9853a8327064c54b4c4b8cba14cc32f4c3f852e197a490c5b318cd1f0650f8bda8e471464368458b9bfe162c344868d0e461b843e08e011896246a3e0c68d0b161c8c6ff86e11242144c70387c0924330fc5eb47238d161a1c4908e130e45381e1b486d08b17162c3448e070b161a24346891b1bfe1c8c7008513092234dc24983e5020a384436e85af08ce2c9429e84e115bd38462c58dff0d1219ec4ec8e11139e19a433589d713ce33ec2e68825103e27fc3ed82df0ad2032406883b316da22ea708c58b0d12383e33f8e068b17162c4908dff0d1a2f5c3e0c51309220f84466458b8b16083c707458b8d16386c33f847b1c2a3844107858b1a761f0430486211bf2386470e8e1f0cd2199c3358cfb0b9a12cc412881f190621544ff87db05be0b742b480d50196074c21087148f8338541078e110cfe162c69d8dff19e61f0470fc4b313151f067088e15041e19fc2c58dff0a261b541a187c10cd6387c67d8825142627fc1c48e2182260b7a70fce15041e384433f858b1a76387625989868f8334ec70c458b8d1637fc334866b138226ec2c58621137e165c67d85cd104a207c4ff87db14b20b7c2b480c901a20ecc5b68b128b17162c3e085829c37252469d84b312853866259898c9a8713846a14e178b4a18842c24e158d0e1a2c709c9c3041e2a3c3984e11841e19ec707ce0f151e31662558c589c1f1a2c706c4ab1355382e33d84ab136d38261b98ae89c0f12ac4d84e05895626b2701c337153933f652385d91609012e67e804b1a7d3806344868b137930fe1078c3e9bff1a246f8868d12b637f64858dfb9a7622226fccdf913a216644c54df98b36165c4c34df782b205740bc80a30369350e2758d43001a00541d884909beb003400a80170ff137ce00a800d002e20526f8c4b1138d37be00a8017075d377627b8ddc9bdb18846794b4396860b726f5c3f90cca196c026845298e3168c6384de9802e1f326f3c3c901d6121a67dc66716c92aae67d8aaa95cb27ec5724be197c22bc26f2c9ad09ea22ca6f1c3b31b1d378633c89b49bbf0d0c5744d8f8992121a670cce10921113e2278d8e976b113c5da4d43889e350a56ec44f15b907e622781f89a5f113c6974849889e212267ec44f19f934ce2278d32953b113c54e4be1889e2f8258ec44f163933fe2278cfe95e3113c5784b25889e2c9260cc44f18310036227800c802b113c00a4967889e259a155c44f0555005e22780169773113c5dc4aa5889e2a925d9c44f17652bae2278aea95a3113c5684c07889e301a163c44f058d2ade2278ab69487113c5214ac9889e2b2257dc44f15f52a9e2278aa68123113c04849fb889e27ea362c6c50925377607583cd090d376e397856e9bb3074c40e4dd783d60884017802b090d089605580b104491dce3b982dc9bab168c23383f897e72fcc1c74dd3878e121a6e8c679135d373e1a583889b9b0a846e5c345070d09060058240833f067c151838e9b931de41884dc7819603543824dc58b9a370e2cb8b8e9b830ad40f34dbf86860c426dec63f070d36ee6088a13143e0c141c38c690d6612ec6154db98b2e341a6dbc05b043936d638e855103b9286e0dc8a1a9b6703a4034815c9b630eec2b44daf8ba636b626e86b49b5717345c74da984f61d726d3c5d50d61071e0e383109b033604172488f89ea0cac35b444f889e223a6d2c1d31421368e1df86bc9b430d0c1c34d6f83d635ba6c2c1eb006209ba4cbc1e905cd11461688d84889f113c22889968abf157c3d44d9f816e0bc26cec29f14c529262c88a4895970b241a88aca9af335e43ba47bf8f7e15aa6ccc5911b31366e35c837e9b331a240eb8a4994922bfa6cbcb3514522c1a6cac54d0d31265e2528491132d28ee1688a3b1b09364e2c88d918d12282a6c7c31d19522a9c697445988b219026c6c38714522ab2179ca8914290bae179866b05d52d0e3ba8a0f142e207c5a14ae18536251a56ec327046a2b8456e8123062913fe5128a5b1972303c1ec84fe97272e4c3604a1d943a341a6c5c5cd17e92b861938ae118012cfe68382c9167d)) (q (ReplayFast.packedGroup 6 0xe1c04d8eac899f36f431984ce932718cc7658ed30c663b2c735887b06562e6c27a85230f762c5433e8993100e204c43f82a114b6284c4ff887d15da2b7471b4ea98c1212a44458589104d367614c8d9c98c7046463142498d420922528c69314a110ce21984350d6d393608c8e4c9c7f1a4c71f4e7f9a4639fa51dc69314753a761938ea89c6711147194a5186ae294256cc32715b1352e56e8d4a9957046465548ed823223b2748c3271d3929263448a48994b04646524d77865635da736c3291cd9381e02c8e0683cb0c840f24acd864e2b326d9c3391b65214608c8850909b04644264e678a46399a6a9c32d132d34a62f98d288bd717ac6a94e35887638d24c9c87b0d32204c509880f0e42201c52d8b9b09ea0e340c68e910c1e191c4c986c29c6f278c43e887b111a20cc1c3838905460a740c687411c6e3094064867105bd39ae6de84cf9d961eec2674a71895223ba267c6991026284c446883305d22e6c291838707120a8c14e818f0e06133c53847bb86a222043dd834b11051eee3dd8ecb1cd63b4e2cb8e929cd720cc34c880f0e42204c509834306aa0d4c5cd852310f60cac6048d6115f239ac43e8aed18022fec4028849000e07ac2fd8091056e2d3a735c88d05420e3c71986470c92182430785d11cd53b0e33c88fa9d3f033c714c2cf05bd1eee1a888811da61eec1518197071e3b0c3c847bb906622341aa835306a22e6c29186f71b7a133e419888d0e3e1f2c3a8888701ba1a644038813101227fc3dd82df1d3e345c33a82cd093a121410184cf0f6a0efc7144ed394e23b2a759c4f11d653b46024810501213b3e1518ecd832e0e3a74fc6c51d3e0b7a765c4ab0c693a6e40388131442284c4ff8c950712285474d8b66995f12a44c646358c6a2272246c6c3195e19c435282ef091a0efa764c5510e3918d631a8c5292f71a6c4038a5b0d7e204c5098b9b0a4612741c3827712f5314e255889a8c6b1a6c62986349d8b0aa40484c5389560d4444083551d8a314c58385cd0f6939ae44c8e6b112d314e5ed84cd197e1a6c6298b9b0a46183c2c98699100e289452d83a91846303c3cb87c71d8f12741df4ec5903e3b0e52c8ea78d3236f62c985970f6918d67348ea70d6218d46de4ea79032209452d8a130d7e18f41c34b4785422d1c68e4e698d361a644038a5b0d7e1a644098a131d4e282a71bce371cd107be0f7887e985b21fc43d887d03d230b23dac4a91132209c3da888a8c6b1e343c88a5b14b21afc31a86989d532b747544ec1893a26fa75fca3710593af625a83be9d7704441c44eb98c7e2c1a75bc5f90bce23ca75ac7970e9e0812743c1911d0d397650989ff070e0e24151829d1cb937a600a800d1bd13ace27188489d6306ac5644eaf8b862c1a756c1690e813aae5b4898c988b06446224ea982b2057c093806900313a9e31c83869d4b0c0c751c1c104090eb61d383ad0ad13a86189823313f6056a74ec1271d3a056274fc02710c93a7627284f315993a6e0b28a1a9d3316bc5928b790416087a5bcc5af164a2de40484e978c46024263cc2a118f13a562e18afe9c83065c7204a818b5e2a021d4c3a9075a15e2749c679112d3a4674888989d1f3a3c4134e918952222c2d38a3f07c2209a747c18516ae2c9473b821e9d1b13343594e8b81860c5a52ec60f14b93a262ea88bc806f00ac01b8c9283df220c190887c83c307a40f081ef0f9d3a1e0cd871a9bef049c6fb80c69d0b00cc1e94e838bde1992562c60915893a062c88599113234ec4454c2d85ce2b746164e7f830a2c9410e4e7d875a0e9c2b789689cf70a343184e7989d22d7273bc1e103de2012306c5d30c1939d613f857a9ce7182432f4d9d99d2367223cc86508f204f2619ca1f19d230ca71dc4db1c7530ce5018d8305be13346194e718f36014a737c10f142939b62f4823704cd35de2748d769cd7083c52b4e6995b2057c03488049ccf12c47124e65948e17646a24c9b993633a46ce8cd29437008c42880b7070e0e24426809b04e6286a731c68311f139862ec8cb69cbf19fc4e24e5d831e345a657c60f144a296c6574e5b83be08241104e598712059467d4cf799ee291a72bc67f1375345e38d87031a2e1b1272ac2c90f052d8e2c88b629ca7112c22486c29ca319f44724d638552358a727ca31142939365108a5b17262142723c30f1c8e0c52725c67911b50bae52f83e105d538a63078e289c931b0c36086a50c192e8619e8ba09c8f06040984a518d4e114452886c09c8b178441e4acd824e352400a447784e609dc23b82ec83cb07945664e4385e60e22720c29f071938fe52d8a2107c22bd4175c0f705d52eb614082ec85d70bac17781fd0ce22eb435f4e3d81ba285271dca2d17b538e6020804305d538de09181589c6b00cc1ea4e33813a1d02716c2cd059e0382631c6a118c538a65128a5b0af619b46074e1f8b9a282a703c5af1c0d318e1658c628f7f19c433687be9c0f11ac1ff4193902627fc5178193162110a621487148cd319a46e74dfb8fd6185a6c0c1b90af935b615482b7012133ee1c4838701360a643a04ca18df21d3c1014c7f83c207bc40b419380460b2c1a586a7100e204c6088a13060a373c0c9838698c7328458843db87b622ba62bc29f071d2b66007812717a60242558c197149d2a3e01f89348a97304409e83050612) (ReplayFast.packedGroup 6 0x22043da80db10fe1e0c5618e9f059a075437c86fd0e362a2462b402180422242447c6870b2e0a8462486988f8319f447a46958d0e165c73440218042225a31ac1d7158511de47e83e111ed0b4e50a876f141e288452d87911ca638e434383870712065c0c7847713f9008616986350041011e34d869480430274712852310662234440889b00421b8c023887b09ea2e8443e867d10fe075c5b3876f141e28843c88e5910a1011e7128021013a226c3438383026e011c409888f0f8221fa447c67d0041011e37186990b2216644138899111e222a010c89d0d0e20cc443888d004221ec4bd809d11361a1c34c858d0b221664413889911162e441f084671c0e2cec6ea8a811092011c279843918ce1e3452d8c6f1c7d319e1c48387031a0a5c29f865f0a2a3a5a010c69b013a1a1c34a897b10321a642c88083004130b60938eb09587037417246358c6a1a1c04e82d31c4a148c419888d112e226c371867d10fe2b0c403881314b6284c4ff87c110f613d45d0887d03ae33ec1c482dd0ce230923e0ce2512221f02561c6991d02209a31ac6870c6a0b4c7128833111a225c44e85650d3216342c88599104e22644458c7b07c2119c1ff8dd518ce011c02b83ae8acb1a1c4bd42d391221a1c04e82d306960d0c7128383112e220c44d867d0dc621fc2b2887b122212a444587c110261a642c888271132223e1f08b911d6630b23e0c09d113612a4445846713fe0b940eb85af158621f22b2c6e30656223c6b085f1109213d46b843c58f822022169ce25078a0d2c1a18891112e220c44e82d310fe37dc2b2887d10f613cc2db42d386a22204254888b104e1a1c31a82d310f6139427988491722036c44c43c5878a225a2b2c69b0d0e1a5426d80dd0ac90f166568687112218d444e834b11060d0c6d8887f1bee21f471b887b0b6e2b74193806d0d4a0f14402800f1c87049c7504e378d361a1c488869509b615963c18825103e19d44ff870f14b20b9424285650d3137de2ec8aad03ae209440f89ff0fb6291c1728673090615ba6d8c3511b610b4e44e869b0d0e1a5440f8a590d3216441694db19102036c1694d8d894626aa682cc230f2e309c3354cad9752224206dc2d901b53146656880692ef19cc2b747cb92ee1f2a620c0d1142930b62338e07158130760648a14893312645e0c779098d24865838bdb085a12dc4904b93960e2f6c6748ac7885a1eaa538c5db0b961eba3e5caad03ae363441282990f96284c62146a383ae1a8a4bbc35306aa2ab40eb88250f96284c4ff838f199e31121dbc7b10596046434d878d18420eda2a7c54f0af11ec60ca80d10f610ede165834b02321a6c3c6878f1822296c5018a1f060a2e145178b07157205bc25f80cb076d242606888ec8fff06540688e428fe703ac0af47cb955a0a7c412870313fe333a3ddc1d303b6075c5018a1f05be2c1c4088b83059e20723aac0e501d620523a1c19501a22b1c1c4472b81ca0062383ca5b14421a9c5c98a448d870a7462246a588c617d462046a38bb21caa323cadd161d184671a83d5087209a22e7c0e105c917162b18b068b6f0c9c5fd8d611091133e07280eb100912366fb847389ee139c56643b7885a31f2169c6870c6a226469185a5041e3a3a0a1c5950b22261a022c045008615f206dc89d0d02225c34d888d10661a1c2c886991b2220244bd85d9143e0d2c0f78695185a220a041c2d11442304452d845116021afc14085b9084a18543aa87f280431a6c5cd8523013a38ec26d8695031e065c40c8825103e296c509873f0e1e1afc3608b3504ee1c7c041871b0f961ce43f88615081e16dc1df84730ffe0b54169812101b612140108142813b12ac04e438d8246056a175c1270fdd0276343809c81fb24dc49a8d051251027626786331d9602743c88a591b723a4a04ec4cf173618cc76587bb0a4619e444b8db90b2e201c4048a2114b61f6433e887f10a22b2c0fe809d05460a74175817301fa1b0436188930cda18243078639113215a42c483b711150bae52d8597111a20cc0418a4f0e3e1d4c3e88729091a0814001849d01fd02762678b9b0c663b2c3dd82eb0cf2225c6dc8807144219f443f8acb03fa203c3908a5b144a165c443888d0a460e342e286a3013a226432380790c22068435f86430e861a942e74647906638cc75486468d470594612867105dd109616886a71d4a1142175c6330f763b2c212878d0f1e1e445108a5b1406296424e86990952164c267867d1c7a23dc47782eb11f9133e2678880884b133c31987bb084a03741c38389031e1a8c5e088308d470a7415180dd099e2e6c29186330f76394c351863d0d861afc33886a505be1dbc24e8a21077e31444bb46a381ba133c31987bb1d962c5440989ff142a24244218e5d0cf22462212c4cf0c661eec76583870712063c351882d14b21a6433e84248d4718cc765829d05462e6c728867d084a23ac58a8807101228843ec8e390cf223ec35186c10d86392433686391b611a8e2828523162a201c7298a211c72293c3e8848d11fa1a8c28488f71c7e29c2351ce53149e1f44763448d9442183c2468be6884b165c761409d9ca6183c5f386470c860ea436186a30d4a109404e81690e0d264e19583291141133e5cd85230c661eec4c984cf1d4e220c353888d1066201c4098a5b142630743608dbd8712)))) (q (q (q (ReplayFast.packedGroup 6 0x214526411b9012287c674881313fe1a841248ab916de1ac425d85db0f55021608d84ab136a235417a88f5010a0cfa24cc5ed0cc9021608c8e09125e1a8404289b30baa282c2c9859b136234ec4c040859c1224bc2898c65093224444598aa106f20dec53c808513e512667348a3085eb046c2558d2305ea0cfe25889ac85eb12ac4da8cdf152e021c19f892f0d4223541c1851305ea26cc3688d010baa0d0c5a4411b895626d424c84b111ea26b452684ab122623541c1811b136634042ad8ddf0219046e255891305921a3408d892f0d420d1451a8e6b1d760bba19fc3730da21b3c5ee82f90a322cec66b42f589560e0c5268cdf0a262a5c63282c51c1227cc19f8d3d18fe0b9c079802b15d2087417a8a9293e706ac6198e5313e5126625589b511aa0e0c48984b1135a12646808b4b125e156c0c6819511660c8c52684ab0a262ba45cc837714f22ec462c455b8956244c1c78791094a316452c89ab0ab6341c2c989b0893312ac4d68913136a23544d98cf3125e1a841688345146a1a5c4d585131bda31947358b55071222cc0c68c39174620f41f284e5093139ae3c78a1f0d6639a62648c0d18b133ce25589b3135a26d408d8a4d894a26aa08dc4890956144c5748cf306860dd41bb8a79010a0b14236811b116606541c4878f143e316429e8a4d18dd39660688a3080770c9c0f580691ac6001c1e684f70076057c0458090891b0c9c2464d0b89ce342a729c4e5107911d62e689ae836b06d404482b708e92b962d7846709de2b92728c5af03da0f1c5f74e4981523b1410f4e43868a2dec5148c2e9c2f083c70b4a31957228c45174e39815e06c266ac4f709ce37ca3b0c7a90d3e33523adc8651c7110be2ea84ab191a0e3c721878f05061d845018a1f0d6232fc338869f05be0b743d580d50196073c21786fd0eb60942721cc8d071e1e3c3c98a1f0e421ac465f86450d3e38fe21187aa9c77075c5b34e3985be032c2804e37871235b43c78a031cdd37de0dc86f485e739bc42842538f1e280c6ea410d9446278c08682f2845f33a42ea86b50d622ff4217825104a606ec1174dd596ce073c6ea4a358d421df45108785143e1e3451a4dd596ce07546664a239446278a69ac2a118f234d43214db18d0626ca572c77715c935b61c48a2394462142688c1db1a2134b60ae80a302b12e661ba830f051a1b5202ac5f71732178446f403b80aa07ac01d4cd790ea0c3c191813093eb024457589f498df11ac58f499d85920b2c48244998a3212622f2c5e5133a17844e84c6782f60df228dc51b0da1303636e8c0c97471b745d14c5d86e60be216bc2d7023d28b651686b0987313cc61c411b93f627cc2728c330c3a046a62bc933068a245a625c58d0b22166475589d8989316fc146862c8e130a8c3844c3f950228425fec69f0d3a2ff2127c995049d30ce4fd84f313e5308e0fb826697fb298c6158c5c97432c945e34a67898a299a584c6090e492b363928b0914cd093e4b0885f14c5017e26c8acc803f0944127801f00bd2cee2df8c9687db01e414186450c860fb422d4acd8bb61ad2561ca811022298c26c85d70d692a8636e8ae89513136466b4a818d3e3a3253fcc230d3626922b2c2810d7d04b609688b0899b05740ac806515910f3e696806d1599058600c80071ada35ba0a8c43b1d09036e56e87ee808f011c04ec6790041011e010809d1136011c43e85ef1c4a1a1c4468887106622740a885650952222c23388270d32163434d855503da0ae45f7823b0cbe0f0c509860907121afc0c6882b143e2c1c5ed84c9099a136429f87e70a1a16c442440479c4a027444d8687111a221c419889d02a21594254888b08ce1a642c688350042011c0b08b250476036c53f423b8d3620944188b07158a1afa06dc69b0d0e284c4ff8389047620ac61240479c4a027444d86870a46011c4468833113a0544254888b08ce209c24e887b004233ec50980da82a3011c43d889d013a226c446888710661a1c0108e2506860d2c1aa8883079e21f4340887f093a209c254888b08ce036c4ff81511d3e0a7c37b897b8a021ed606f81d505c9036e2d5869b106a22344438523104a20c45838bdb19d2036c2e185db099213343cb853f0f8e06941df8b250d4b39cc35e41519c4a027444d86871066221c446889d06960d541a98021008e21ec1a1888306a222041e7887d0d0221fc254888b08ce209c2d5869b106a148c50989ff071e08ec0c687411056024c06d81510a7e358457c84f310922c9404885df0c3e2ff2280c6fd10ca073c16e43cf906a0c9c56e85b709e61a9403683cf1c86104a11dca1f160e2f6c2ed848105ca0754619415188ce21ec69b80db0a7e124c27284f302a23b44424823b062d036e2d585050a1a145435e8b250c12312c2f685df1091011e44e869b013a226c34380211c4a011c2548819104a222c52d8a1308ce16a4280887d0bde036c35f83870c1230fa06dc09d11362274254888b0b52011c40f870f09b61a6c2aa8351110207b43da8bef01b60ecc43f80dd15421e0a280c09d1136008444e86870952222c2d48e2508ce011c4128a131032296c24e81370d36223441985550a4625ec71d8b850d7e0e1c720818d031e141430482970532293c29f865f0fa210f475e850092f72274023882513fe284c34d888d110e20cc1a8835506a6) (ReplayFast.packedGroup 6 0x2f5444e48718d0e182c169887f10e237f4440835115821a642c6867b113a1a6c5be4ac186a21a1c446888710663a6a438c88907c2242a169c6830c1501be0eb860b090e19ec1d98861113900de30585991116165c44d84671692163409b838305b220d41e084871926032401b80f100b2030456087a50b060244326887100de090c16988811c2605ec0c4853e85a70d441694b498b1a182c27084eb10922c8444b85971a12226a590c67f0c17011c448435b86be307a0b7c35b060a05bc360454f8c16153a574cb83070e0e240c78c2a95cb0b2c5234aa1954e357a54bc32719fe08cc6ba497783320e3a2b8c5970ae121862ec8aad104a207c4ff87db12ee0b72067c809143e204c4ff8807112a0e0c446888710661e6454b887d1106033c3388afd094e34ac26b889110ca21ec00d8add091a2012067c833110e202450f8807102627fc54b88830f3221f4408888d05ba0b7c0e681db03a6218434f869b113e033c508881d1aad033e0648809143e204c509888d110e20cc05a80cf019a224443d832715ba201401d80691a16003411b885d04da099444085c3052e355c66948619a561ac443086fc952f046416586a1094e2c445178b7b0d62076c0e980e110c31574430423d847a0c3a50ec4b111090d662e68a1c84fb0d64181827d0d7d2a4e2d28d18946b04645484a1d8232165c3df8a0a93f3105420e860493d312944a4448d81ca123212ec31704ba0c423fec5ab1d051dee2d28b2087fb0ff448547598b221f5a232c4b111310e1635986b50d423392084c1790211094e3508699100e204c6dd8808821b1a844038813101230445098a1f060631a41c3810d0d6108be35086991416201c4098c1114260c0c6348387021b09c412389fc820f05cc42840fd84a6021407e8107023235aa083c8c50d06239425889170dba247415085d5119a129448a8c8f07c227a434c8a0b102619c450989ff1c420e3a07ec0fd13f203f4129808512161b74341810c81fb021412980fd020e12c446c410791a2232c41d86dd191e237c25988cf07c223742c98d071026202450987d9143e156c115867f11b62d942e6854917fa1ad4213856881fb021434682530d720e0c07e86f30c661a0c258888911f2041c50188090d3219fc4e2859118e237c2083ce3b0cfe316a07ec4890dba323c259868301fa288c47f88ef054211dc1c38593143903f634184b3191e0d0c1a2834d069e1dec07e81950336044c08385d5070a204c40489ff0eca287c50a883f11e223ac38d8759142608ba1c2c18d191e144c244868d0d322c4c2c98d8708aa0e143fe89ff142a11dc47741078d1a119207ec51309261de407b84890d1a0e3c3c6878f0f221e4c5108a03143e29643908699146a17546dc85930d62323433884c905e21b540fe860901fa191422a853f02f2041c0098b03062d28d647f8e3b12b719fc4e8477b869e0d3434682a1053e1196232898b14060f8440486990ec719fc4f3438586860e143bd446590de25c44d08dd511fd094e12984650962272a232c25312b6094c232890a8ab70d3c621446584a6021454984650962236447c89651332218c4e482a10ab61d8c3c7867f140638ec4e244658962222447c8465144738dc088811311d911962d78d3706861b3c368861d0c4a146428e80911be6016423283c10801218605e813c84a7021412988e1123e2a4c48082f50a26046c24989dd01ee377c511433f9a5a2b2217ac4a51381094e04282f5152627e419f842f021b28d4252819b03220e0c42f89bf1a0626544b088f70ab604343b1834d04a50cfe19f842e8eb71d6c0ea8cce867f0cfc0ca84a510c222d45728244867f129443088f7048a119c2d78ae5116a03443ff8a15069a0d3c5078791103e0e3c6748297053e334419f4a938d06021251aca351026284c1c782a114f312944df4a35894a26fc33f8db9137527e625288d693e70d3414c8386885f129448a433f8d621ad434f833f0847129445a433f894a137412742f582361a0c17a88c51186377c289849301ee1ffc6b688a1031a13bc4fc42f585ea0cfc0c6819513f213242778e890d690cfe1c186830a26124c07b8d37067e0a842ea8c8d099227e42118ae90d9a0a4c4fd433f923a23fc6ef8d6c85eb209450982f509de0cfa17ac9f9031a0bd2211c513092627e429e81791c710cfe412881f14262964589819505eb377c1c4411b8a26323c6328d43181a37b41f24085895626d4042833f09560bd448986dd149a12ac46a89b30baa0e0c680852312ba2644289842f11ea04644f988131012203c08d8a13143e1c84497838f19d21ac435a8725032a1a7c30487ab084619124f9c69918b2164c69d89b0885f144c46a89b30baa0e0c6808d231a7a337c54b8087085e1ac4350892f06e61c941ef87c50c5a2c0c20e8cd6885f209440f8a1314b20e1c1a183df155226c217ac4ab11aa257442d8991070612c44d686dd136634045a584a513560bd447a855b0ec61e3c5018a151222044c087842f19551d8e5a5822b13c60e3c743834f03361d646ea8763045d156e4128a1313fe0e3c0898a1485eb12ac2ea851305ea1b541a1838718b21e4452c8d070b1a164c5b489b085eb12ac4ae885b1322182417a88131012203c5098a1f0e4208ac1c786b10d6a19140c8842317f90bd62558db904931a044d740858956)) (q (ReplayFast.packedGroup 6 0x26c462f88fd113211944e388dd0ec6032406888bb035a13bc4f289b1113211944e38c5f10da129425984870a8e15044de8989078e0f241fa83f70a2a2ed40e247639362317c47e889908ca271c08c876305be19ae3b78a03094a296c40489bd0d321f1448d867b0cfe19aa3e2c58d113212944de84b31312279423289c710da2e5449b8aaf176a29d4521836504162f743e28d210fdd2abe44c84a5137a11944e381050a2a324a53ac465138e317c47e811910da0e845578bb913b611a43538a74972b27944d88465138e21b433f835d1a62279c5218b948ec727944d88c5f11fa19c416482cb123624dc1ae8cf307420e74161831f13ae1d8c4ec4cf398be23f416589370592246c23289c710da34c4521476398be23f408c86330baa1d8c5054c9198be23f416f8a0f103e33ca4f2c9b108ca271c37486e713b21b844ed89e5192137563538ac096331a9c58c4dbb948e075c2e88c0a9aeb17346ba4da986ba0c3a6a2cd451c79362e40487d90ad219b45054d8783d6358a6bac6b5103e296454842eb864e0baa6b6c501087535ae68887a885770e8c1ce82bb154d036e07580e501b50bae56e81590fe60baa6abcad11c29020e1ab80829a8704644038ba30d31331e23580890b5e198c6638c6e99eb0c7c67a4d3799fe2a5c119814904d5348e165830888f3046423c4a199012287c4098a131431340e34f84cb0d5d29963538a6499e72d946484ce589b6362a66bc68d141533461d1839d06ce2ed262fc6831363317c4d84cab8bb2282a649c4a5092626f2648c67f139d31b635087a3102518fe350834505a21e8c41286b30d6210b413c877d14421e143c6830506060e2425d85b50a4e04ec3d542798d421a3434c87a3104a1ac4359842d068a0b4417681110f1a30441828303097609e40e085b51d6904461a282d10d1a0bb417786a10d621acc2168dcb071209cc31f809b0222059429389fd0e822e0c6ce47a3868a0b443468a130f021e246e5838905da0c0c634827301361e8c7514713860a1c4c3584b5f98da08b23f9c0690fe519ae29188fd139e276423d848916be276c34d82c90d1a267c4b689e5142a155c319876f141e288452d881f10222c1c5c185d70cd634140ba817305dd2d7e3468a151406202434c89e70dba046a2abc69b05921a3450a876f141e280c40f880910221ac45ed86990bae155c5af87aa98ff12944de49e593ae27946d54c71864e2a5c0ad40478956011a62fc4ab1131310e33982de8a531a6440787211012287c2ea8cbf14161ad4324869f0a5238fa61fc5df0bda003261cc4b90e3930ce6888cce8d871bdc1c486c3070d0cfe093833e96db0f1c5b64c2d95721a841658119197e2ff450585d30f5612ec1848da906092ff60658e2897ab3a7c61f4b99902627fc1658b2f16d7202450f88070d420b2c08c8ab910221ac421687ab0aba2d7e25c813c96931ad42ec86b30d3a2e0c08c856303b6074c34c881d101203346c1443b99d2017c54087a887af3a441938c2c806700cc21d83d696870b2c599c1191921133609484cc806f00dc44c4b1984fa008c58083050d7e16e40dd80b90eb92b0613e802306ae29142288b010d7e02dc0dc8b1894eb151428285150d822ed45af4a19845636bc4fd834f15d127ee65f8b831b5e298c6158ecc92130f241e08dee90af03e4484484583fa213241ac1190d1623da3dfccd914322b92383cb430f7e19cc5b546c586ae1c1a32ac6090b8b1a9c62f42558622095418b45b784862a2c6b7458b8baa1ad22afc69d0b921aba1f9c30f18921b3a130c46b0cc5055e1a5892080df2b7443e40378c1619ec56088710d0e227434d803709921acc40f8a590d32083c5a4403785a621fc56088710c1620d42af858d041e00dc43d858b090e161c2c18b990cfe0fcc1e083f1112e165c44d861b0c4621244fd806f1b0e29d443e84c50caa05640ab82610441162e305855f1732182c438855f0b1a00dc43d84cf16661824064889d05a621fc34d8687106a19fc44b85971136188c23389fb1b0e141435e8831105627fc50f85c505c900de560860b10e2157c107858d113a0b4c43f8835111a221c41981371642225c2cc8597006e222c44d8d09109216dc25a8825103e27fc3ed86c50f7607340eb887d0572375c110805907e603240788a2f0182220c2c5885701210fce1f984868f770b9416e80c90ce6376a362c5630b92175c36287a88b6f182c438889d05a621fc2af8ac1041e16345908897006e166444585971136342442484670d361a1c41a888d110e20cc58385c3155a158c43e8a0705721dbc4ff865f1bae296c11d86090d7a0d2c2828883098e2e34422455f913a0b4c43f869b0c161a1c446888710661a645058813101227fc50f8bdb085a16dc43d8b831696287c503881103b6074c2af87ba8b6f221c2ba860b113a24841a588830686202450f88350cfe225c556887d064e16dc56e8c091bba104a490c69b0d0e201c409880914b6284c50f8b850d7e0e1c583863912412b06560888106a21a1c446888710660b4c74d887e95832b045d8c2d310fd2b0634386991102182c56088930cf60b24305889d17622e8c5a54bb186a21a1c5108a5b05de122c5c24ba38ede20642e282dc9583182c56083e11733222c2cc8b4b8cfe225a560c60b11020d443438495092203dc33d8505192a) (ReplayFast.packedGroup 6 0x268a11fcd7f087e08fc12b82330ff510fe2fb89b2847f1a042ff4049800e26cc4a88363009222f4604823f13ba0a6c2208c01003201a46388123055610fc2fbc4a7139110fe0d6843e8883001c1b184a713921b840d68bed073e180c220843502b6150c0c18bb4847f001c1b186db0e4e35fc1468cff073901264a88363047e247409b85c31c7a283c40f87cf13ba3b0436d836300920bac28c85f68f9f136c35a4759927225441b1823f123a170c18c831f063a23fc4ee88bd0eb226cc26d8d448eb3254449c831f063619fc2ff430b902620244ff8a1f16ce285442981d5019a140211fc9510f9e0c2c20e823f19790c2e18f831b0c06105411f875910e908fe185885d047e2b6a42ec0c515b51f3e4a8885d0f9e095c57687fb10531f544e447fb800e290c21f47d58962226a3e7c85d1abe1d6664b8d3e88eb11d44d944fd808220a220dc907114a359c48e43a58cf613f201ec03d155e203201ec4ab102e00f434187fa807b12cc3e6803d023212ac40b83b112be2bd433f87d50d362f6c2488819103e141452d8a590d7a1a64304858d0eb2253a01ec007124e0b6425588170f1600f41d283af099212cc4a0895f15ea121c3e6867f15e61f5406480f10fae1f2c3e7841b141e207c4088ac6924f1a7c08c84ab102e249c3598819103e296c52c86990966257c57a858d0cfe1f343ea8759133d249e00384ab102e1e2c01e83a5075e132426884b31282257c57a87e3090e19fc3e68af30faa03243eb87cb0f9e106c50188091639106e00384130832106c517892715f62adc0d582b708d22f1a563c0070992205c3c583a5075e12c457a84870faa03c45838137158d2c7608c86990966257c2c887cd139e2bca58bc81117fa1e6457e86b30d6a0b74007869f1bb12bd61d88941191e257a579c3b1157b338424a4aaf900a12ac33d8816953318941b586d28aeb15d46634a938aea39ea438c5751891036e43880da87e715d41f9477b8ef6036a53aca9301b5297e68c80da94af2c5c06d4a539c2e036a51fcd3901b5280672d80da93df295c06d43df87be036a4f3ce1b01b5279650080da93b7384c06d49d997c6036a4ebcded01b5273e69d80da938f330406d49bd95ea036a4d8cb8d01b5267e52980da8b13162406d41e383c6036a028c05101b50a1e2ba828693132df406d496d963a036a4a7cb6901b524de5c880da9237342406d48fd957a036a46eccf101b522ee63d80da913331cc06d486d9792036a3d2c7a501b521ae5ce80da90c32bcc06d47ef979a036a3eeca3f01b51f165c080da8b3f167c06d47bb94be036a108c21101b5085610a80da841b083406d42098412036a109c21301b50f861f080da8c47188c06d462b8c56036a313c62701b5186e30d80da841f083c06d45a58b4a036a2d0c5a101b5169e2d380da8b47168c06d441f8aea107a316c5750c59085e2ba82168b0b161406d45838b06036a2c3c58701b516062c080da8ed315d44f346218c42036a1f3c57507cd18c62ba863087cb15d41f2476393de036a393c3630d9d19ae18c8a9a88f30b2452381d71af10b8615a839e809b05941c440498db62a62008c1bf08f1003e06a82e0800f013400880070092003c24a895e89fb205c255809c88cb164c6c843f78fba2d921face9f1ad90f5e0eb8860876f20445c18a1516ce03640668b4903a6137450842eb8d9e1b441758b03061d0bae0098a6706210ab6409880913fe1f646dd41c5855a35320b8cbb5073d046e3508da681b7317c47e88990232267c4b6886b07ea276406d863307ee273c4f38a3506b21734409880903b6074c50589ff0fb2287c336869f0d3a2ff42b486b5084e284206dc89901b6383c4e740db93ae0fd44ec89b108ca271c44c80db0d36046a06dc9d7076e24dc0e2894f07ea276462f88fd136211944e388990232267c4b6886b02e2170c2eb85d90b92237415c80db11760654113876f141e296c3c8881f07120e3c3598b83096609d42648797094a26243b489bd054e303403b8d0513b5089e06885c90bae04645fe82df05ca0b340ed856314221a642688d831011036e23289c710da13bc06d8add064e0bac6b7833f0fdd05c61db8937038a253c1fa89d918be23f44d88465138e226408c896d10da21ac3588a0b104a207c2c68599142627fc38887db13122ff425284fd039a076c0e981d70df2237439382b9044e013c02b81711176036c56e83d70fdd05c65fe80d1032a28541c4811502e2040227ecc5f11fa226423289c705ca1eec06884ef11750ede1fa89d918be23f416586a1076e0fdc67e89ce87ef383c44c411b8236276a1dbc3f513b21a8462f88fd059626c423289c7113204641db89d71922032406888bb07ee1a6427e8b6d13cd0fde62f88fd11320b2c3508c9101a222ec06a80c908f611944e38119133e25b443588071026202460889ff143e2c4435886b316ca32fc2e989cf0f562db425c84fd0e3a06fc61643b7838a253c1fa89d9136211944e383b713b6226408dc6dd023631fa1dbc6a118be23f416588990232267c4b6886b02ae383c1db834b0d32273c6148dcf070e1a545d1819b13fa304452d827c87eb19ec4d841c593ca11944e3886d038a0ad41fa893706360e8c1cd81af154d0fd662f88fd113211944e389e5038a0ad41fa88bb01a226c408c866b16dd0fd60d68c8a838b))) (q (q (ReplayFast.packedGroup 6 0x13616481190d322cfc599880710262884509804d05dd06d65b381d3004620441db80e10d6a13645ea419d8d421e8c13c863f104a1df43598a03090228ba0aec1190952166434c881316d61232088c1110d3104961c18005139626644b284ab135a067409b8b0d138a04940ef81e903d6205447c81b5023224cc0ae8b1709661a644c2890b0b2222ea092c19d095626b41c180051132272415c8b69064e06d4635812496d312ac4d6819d0d0623e408c8b0d138a04dc4e5899912ca24cc0ae8b170d32242c4448b258b22273a58bc813173212364ff8b10836b001456e848d1029057648b8c5714450496002806901d635bc13285bd19aa37cc3f9815d1a1604940da4899961a27144e584ab135a26644b2886311120fa473188538b2e17342558119146a0d6450588131012076c0e9866d13fe1f6450f856917fa2c5c213871484db08dc2f3826c833b12ac4d689cb116e2c9447c819d10c625944cc8e5f0fbb034408c85910d322ccc409867113fe089c505419d916e2c9447c80d11396067400282431332259443187dd122e1ffc50a890b11120d3c1a68a0f0f22207c3dd838f13f603dc4fe809916fd1f7642987dd094a12cc44c4b498d361a242c88caa964b12ac5924b0d89562a1a520c1fd148129d61048a7490a7169c444456b8b2e1a6450588090cda1f6450f85690ad61ad46d78853004e136c7384005800a2ac647c8a5397362c9246cc00b00260b9c34180f28e5321c436a46a38b4e267a2b2c5910a921a8a1fac5d903ae16443834005800a245c46c89cb07ea242c4448b9b135a15943ba8a17112a397c4e5899912ca218c2ec81d715fe1bfc1f0894b14a61f2c4e64565912a272c4cc896510c615944e4867f138a17640eb8ae505ca24cc06888b70096252c3e58a49139a0f8452945658aca272a37fc20f161a249c1ef45038506185a002c5ff0cfe23640028503138a272c1a185d903ae0b245238479141e207c3c88775142e26644b2886319d21ac467b8e650cda1a7c4e6856f1662109c23f86df0f5e1eac4a5834f069a3674558838e8a07272c46c83f593920fd428145659cbe0fd60eb8358800b272c46c811905920fd4177884d000a11e4281c0ff138912265d7809088f3176423c40ff97362a1a03ec11914f500160fe81190aca00145b38a0310121a642cb859b00fa2712002c1fd0592075c0ea81cf138a0014599859b00fb26142cf8502800b259443180b70dfe00143948753040a01f405b810f01fe1224281c67f0a0515960fe82c9139625944e48a75139a159450782df021e22522b2c69b0232207c41685650f4f046434d8b850d7e33a45ed8b07096e10b43d343f58efa280c50f88d90592291c4e282dd03aa0fd2598c6210d9d0fd64e5899912ca218c1fa8a878cfe26b23aac8b702e206a41b0835f063a2b74032875502aa2b64186881503d62a1a3aac8b715ba272c0b881a9070631543aa88f903ce26b2592c68313592c7631086cc9397272c33d85fe8a37180c28d8090855f0c7c67a835d16520e7415781f88e7b292c39e8a94949704642c88a4b19452c6e2a481190d32201c4098a25142627fc5788d17068e0fbc1c34af18692063c1c4437d8c4216941be4a1b939e245a1bec6cf0d9a19746ff81890db60a143fd837c9053325c18a475982e20c422ffcb9b135910fe30781190b8a0f4658d8a7a84b70e641888123028d01360268a1a81df0834048406195ba2bc400c80e51d39012602489390cf6254403089df13ba1a6c07785c30d0619fc47f85ff0bfa046420a843d08720bcc00c83d1062a0c4412d8171141616341608df887a3030c24342f3802608d456e8e4681df19ec4ef889b1abe0d0c2de8da9123a27742e180ef04af1a0c47f40ef960e20644128a2113fe0bca030c95101de018433d85c31b5224744ee868311fe095c00483d1087e13bc414443f9aba2a821e8c41d1c8d095e58e89de80c303bc4a8867b061e1a0c47f817106ba095c45e80eb00c23574685843d1345095e48e875913bd03be33d895104ae16f41e8835d087e03ba1e8c3d1087217f2077c48713be277434d85bd0b8600ac077889b11fe0464505858d0966262c33f8401086a17f212bc25712392c765988c1c84af095c4ef475993ba170c1648b07104a27fc16f860781a2226a12bc9dd0d261a6c2de85c30d0619fc47f85ff0592095c3038b07141620946fc89ff00ae0b7c06488688093254449c875900921b844144007800e334257dc0071c050aee00382ba95eb001c5f04af3800e355a578c0071a6d0cfe003833e9543001c55044cd800e133254bc007152d2426003890895d7001c6e049f5800e27d2568c0071c912b260038ba0958f001c5bc4ab7800e3a62555c0071555113e003844e83f3001c0fc4aa7800e34ba552c0071a652a760038a9c92db001c4b64a43800e33fa4b1c00715e1257e0038b249283001c60c42ab800e0aaa1d7c007075d106600384188827001c20941e7800e079a493c007177121760038aa48ff7001c5d946db800e2baa301c00715a117de0038c0688a7001c22942c7800e0b1a238c007156d11060038470847f001c5644171800e2a9a048c0070121051e0038bb4809325441b186d1000e25441b1804915362fb42628183134610f421c8963090e299c0a381708093254402488ff0cfa08fa21fc43d17b2) (ReplayFast.packedGroup 6 0x12279c4f3000913c6278800488bf117c00246dd8dba0012277c4ef000906ae0d5800489eb13d400246e98dd20012276c4ed00091b8e37180048db31b6400246e18dc200120d6c1ad00091b9e37380048d2f186c59640cf8dae1b8c0674655802e0054006878a8c7f2234255867b1321183633d80208bff0f842c3451b8232313c218ca370fed0d7e1af859b02321a644078721189e12a44c883fd8cfe266c2e6867b13490d7e256800507d205cc4d085a506be26a44eb83e30f890d7e2548991023219ec53f882d14b21a642cc867f13350aa658282dc833b285416e802303b905ce0b98549033a266a0b9c119033a266c2c881730367289451c419d911a19fc255899082e7111c225857881b734044d940cf800a12c4067889d0cf63892067c11902e6067444f80db1c4a19fc44b80cf15090676258800482e7287400241259ad61f9a07fc4b103e6227a05ac4270d69029618d82bb0346290c155835f0735020e636819c809f0adc1548090800b02d445b89cb009e24cc350899912ca00144e4888907d203fc4e285cd08ca15ac485868d1435001602789330366073400281e911f22c443ba8a17014a2714041812512961b7c15a8895096626140b98c6f1d2a279a0d9c1b3010e022456388ac86b7028c68641b3810604944a581738dbe242c5d78af282ab0ad4196839a815727fc5b740a5810604944a586df009e001415a81ed0bde16ac5f787fd038a1974218861d1be6146c05280ab04d22d341104083816a22dc4e5804f12661a8452988f901060b2c4e28783150d020e52988f902aa18cc4e680b5116e272c02789331332259443181b3122e1a4c16886a102e6020c6a141b38bfe1a0c47c8155139a013c49980b5116e04944a589cb1332259443181730b22166437f898482e70b2c34386a114162ccc58a85d70b9203640668813101227fc50f8b11170636920aac9cd016a22dc02789331392294c47c8155104a27fc51780d1112905564e580b5116e013c49986a105961e0c4d68ce71cbd013e5588125129602d40aa804f06ba05cc66481b282e704944a5800506360ad41ae839b07be2fe405a88b70112029c051889501a205cc4e686df156a2a6c31680c5159905ce4e58119000a04944a582b50d561ae437589f1138a164458a8d951026170c4ff8cc504dd05b618d835a809f055448b80b5116e22540688a1514062024164818d166612ac444890b0b1a26b41fe87bb07c203dc0bc897f0366013c6a34155824a252c002831b016a22dc15a89cb12ca218c0b98bcf073e22544e6834306ba05c40688917012605b40aa89c882e704944a5800506360ad40b9839887fb001403e8591139239444e2426387c232c20b9c0b5116e0014092894b056a272c355834306c60d740b889cd0dd605b648b82c91396046444a80d1142a2ccc4ff858d111211ac11d41558d36046450a88ed0ede283c52d881f0d821afc5c186b102e6183205ac005024a252c15a8137066602d449981550eaa0e620aac00515ba0ccc5218a97024e05246c38814816b0014092894b066602d455380050c7e2254092894b066602d454e891705a20d0c4e5816d02aa23e40e68b110ede288434b89b902320bbc07b8775142e296c0f689c5056a12cc1ac8985139216bc131826b0b8617d42f18aff07fa37cc4de85191399098e002806504c6180c32e8655139918fe4e5816d02aa23e408c8343024a252c0028333016a2a7448b82d1112a0ad413385c3141a20644128a2113fe0bbc0878a2e87fb046416886a11b2a350c2cb80838b22020a0b6c1251296001419980b5056a0a2c52183a2816b22540028125129602d447c8d5301da38120aac005024a252c19982b503d2354c09b8c5502aa0e6434089c504ca072c03281fd0412081c3018591122e28ec4e641558666290c0a98d7c816b2254002812512960ad44e582cb016a1e1c6088a0f10322cbc5178a0d135a03240aa83fc816b0014092894b056a02d40b68155872e05520b6c2cb139604643508895000a04944a5833312ca218c0b68a0d1032209440f89ff14b22cbc5fe8a2f162226b406a81cd0cfe27140e987051416222451a85910ab2242c25289c9126e04f46358df3096a1c620b6c89502da035c4d683fd9cbe0b2c4e58119112a04dc00281251296090c4cc896510c617342eb85c913921b7c4e68d4314b60ff448b83df0b222c5c34c43fd823218fc6718a6482db02d4002812512960ccc15a8399000a04944a58333056a170c6b78137148606a41fe89c502da20540ef8c6087fb07b41338289043e08742d6805a82db272c44a899912ca17344e486df139a12ac2ab83fd122d02d616589cb0d422254002812512960ccc09b82b5133225940648a2f1462283c40f8a0d0b8610b46b787130ee6054c137826b03be07b41148815138a0c0c69180b50b9205b425d873a8ee70014092894b066625ca389c42d0b860b2c4e586a1000a0ccc09b899912ca0d0c1818305045216d425d826b0f5615b40328ca5124e245a0aac2cb13961a841a180050666090c4b2886302aa01943018927139a245c31f84c902b2045c0c08713060a02442e187870516283c13381cd162118fe16586a102322ae45188773103228846088a5b1581055616586a102be05542648c16824b049444a448d9a5a08fc0ac448186e60fca1dbc2b9043d)) (q (ReplayFast.packedGroup 6 0x20f212ac04f06ee1b540c182548d232d9c3ba8a0f142e207c5a0856e8c5f0c6c15d839b035e05c21b8c1191a221574167813d017a0b7a0fccadd064e2c3c24682a7079e205c0fa8db300d2048c1b881f904de099421c823310d2029c04841f990ba307c0fc4371864e20f44208bfb10ba0992153cadd02b2057c093869082d30464121885b12ba05a44d78021054e365434c88071026296c4ff837117fa089c1a8834b186622cc489892f146e1bda153c169004226bc304858d0b3216444c084a5129e26aa0b4c3830c121aac08c89b30d7217bc0b48bdb103e2964317869882d31554304869b0232090c4d9895d02d21a5421685b30b7e177426887e50fd222cc3b68a530d8220c45098389070e026c13b82a694a7216c1a8834b06a60d54489892f0e1a28de04986668d2b17bc1c186ab02321ae46ca862f8b1a0ae432f865d0dde119c2c241698d36216c4ae86bb096e16fc5168b0702d220945098387013609dc4c245bf885a16cc3f343718d36284c1c38389013609dc6128984814326cc51b836f06e2024434386b9168e23540278a4f041e028434a89ae814307b42d089ef044218bc2df85bb014209a2527c69b07a30f445f34a3b8d0223d251bc687146e28e653d83de946f1a6c4038a5b17ce0f7a19dc33b11651236094848c9457138c278848e944f119c2d183e110c6031c2a383ff1776088a431c6e9035e069c4314a1d8e62270c4ef807f87c212442d1807e9437135450cc0530f361ea2508c6dd052e17dc1c3851718ed14a61c781670baa20244078a1f0e423494321852905062732503cb4311e91d8637e870280f701ec3b0412580f60492041c07b0105013603d804c836b01ec0da415d80f60572088c07b0221281603d8b1690a701ec42947dd80f61f722b5c07b0ad527f603d8b1a844f01ec113455780f6155a3d1c07b0f451b0e03d86c293f701ec50c427980f609e24f8c07b18d914a603d8528861701ec18549e780f62f5221dc07b0875275e03d8b9888bb01ec22e422f80f608ba086c07b0219273603d89fa939701ec574425380f6094a3e5c07b0f95272603d8a70938b01ec50849b980f62b0a4d6c07b172526a603d8e5c934b01ec66149a180f63a1a4cdc07b1889266603d8dbc932b01ec68b499180f636724c2c07b13f925fe03d8c9a92fb01ec67d454b80f6152a0c9c07b03251d0603d8740854b01ec152496580f635524a5c07b1a5524ce03d8cb2925701ec503491780f630aa487c07b1999242e03d8cd28adb01ec2b643ab80f60eaa47cc07b18f91bde03d86f691e301ec53147e780f61f9a3d5c07b0f55104603d84108e0301ec380479780f61e5a3d7c07b0f5d234603d8a4e8e3f01ec38f471b80f61c6a386c07b0e191ea603d87a88e0701ec381481d80f62072456c07b1455035e488887b01ae22ca446c4630a8d1f1e51f820f16ae0f8a3d6c20f13dd1e2e0c685468cab201c58a463f92222c4c50288b3165e21ea2c2c9810a3712cc448448f928a005400b800d07490fee23483fa889317dc13744478a261242218c2c11115102e03d87c90f8e1e7c3cb83dd0a9d10260d3809088071a0401043fd954a249c5df435f88d206bc002424f865a2aaa10cc5130a7905ce220853c818f0f841fc407b80f622b44c8407b911a12c403d80c70dd210c2063c07b018e26a436e8430818f18fc03d86b90dda08642c6863f0d0e29fc41787ad1056287c41889ff14b6269422484470d0623c41af8173160e25f45ed84c90cfe266c5568ba30ac6234433a82c905960b9415c890f1256032410789b1138e121c6eb878b121217fc0978995018e03dc24742198c7e1a1c75f8a7e80f718fc4d2867f1336146c03d868311e20d7c0b983fd12fa268423385a304321fbc33289a90b861a6c53f882b143e1ac210cc2b911a201ec31f89a512be145c4d48aad15a629fa040c6630432161203fc4670a1a0f8449b890907f101ee20584090806020403f807b0d0e1a2c12789a88a37146c0b988f88a3718fc4d284310896146c2d184670a7a001426484e10caa2b7c49b861b10ba265432d86d30d16170c4d4869b19f229fa28dc97d06be23e2225c46309d614f2222c46d0c0510c621889a087fb102c2048403010201fc03d83fd0a36165c33f8c4c886318fc4d2844b088a19fc341899b11e217342cb81190862190247cc68311e102be2a080af0a7923b62898c64916f119c332424f8a26093a456c4ab1119226610485fe912b144c36648898a7a151c0be81af10c7024416388158c46198a3fbc6931ba915ae2e6856a884b0d5c21243ed84ea0fb23e2c69b195509f6353827c82df1a9c0b7478387062baa3b9c04319411d560438ac88b8b1a4c2e2473b8d262992389c6df15311bce2d58a268dd713b46f240cf8dca033a291c5230dd51bbe29186ee8de3148c37845458a461bca237c52308dd147e291851e800b1514002453f8a7e00122a1c543000915062a080048a7b14f400245478a8e00120d7c1af000906960d28004834f069c002450d8a1a0012272c4e50009138e271800489c3138400245398a720012236c46d000914d629a800488d311a4002446788ce0012298c531000914b629680048a2b145400245378a6e0012299c5330009145e28b80048a231444002450f8a1e0012289c513000914be297800488c7118c00244eb89d6) (q (ReplayFast.packedGroup 6 0x29412181f7029a26da0fbc947069618f20a6c2b9029a36442ca898102f7399c45b414d8c422792038c24f014a053403889b282a709bc13380a302f501c615e832d03d2354c1378c810062028c0a98070829b0ad4196839b07460d0c05282e70cfa26d4196805d125e1a843588819103e30443ed81f70146180c0bd8219029907de137826b039a07dc11489af18160c0a186c68d122505ee0bd8a70849f0174497867d136a1a8412786b1103e29640c2c2e71a0e244c23281e9041e061456885a70b090b9e2cb8248849f02944d9835b05ce163412742e780ba24bc33e89b50d4226cc05282e7061a19921adc4611c4e118a173c2b91365093e124859913020ae45ac40a594de1a0405242199b8626da052c0a5136626bc02e892f0d4208644db86870b2e282a10cc24f087a10d417389ab1cce0862173c4a51121093e02e892f0d4202944d986ab02c626bc41e85bb0b2e1b3412789ab0d16282a127ce670a25058e20a841d0bf902960528913150e12d44d7805d125e1a840b189b7049e251c17388b30672265c5878d9314e90b9e02e892f150e12d4052891302c626dc35086b1104a284c54382e711210c366c885a485cf12c45aa850f1aa1058e02e892f02c604dc5838825142609744a38b8b0041097615c81e9065a25040aa88d9124e0d941ad416380ba24bc12188b303c2251c1a5816283c30ce457a40a5935e02944db8e67150e18cc02e892f10b6143c58e859114ca08bc4a386290a6902964488a870d1a26bc2a68699094a3164560859113560f845a9405d80ba251c44880a5057a12c4317414d984626ba052c9b300ba251c5378681014a11d4459814d136e26bc537859717ea135c02e894702aa01744a38361055618ba02eca6f029a26dc340802104ba01740f0814d136e1a0412e89c7004226bc190859903d20ae44c082e7116607e46358aab10790b9e34d8195096222dc2e18a2d196e0d0c1ef891284bb26bc4d9859704b907860a689b703c226cc2c98a6f0d02097623a8b8e83c329bc0a689b70d0226bc010859100bb2c54409880914261cfc50f832103d20ae417388b3032a07845aa826f0686017412e8117132e032409f42e783f207d62648bda83c3170c2f98b07136905360a686d1064207840a68b1d0d120d0c36d8363128e07d445981e905ce0e243c88a590d3216342c88a33135d0b9e0ca889083eb1b6c03281f906ee0c840f48449155622420f0c14d0642090c4d986d106860ddc1ba86db06c60dcc4a389130d0226bc6dc8813142607d44598add00ca191c1c48387031a0a5c2958ad9061a078413241f5936605343688681135e165c537885b12ba0d8c1b98947122627ec683414d864205341da837f095e143c1798aef0db614ac45981f51a4e244c18a823305ce29bc3e989470d021cca1bfc14d05ce29bc3e98947064226dc0f48681062a2bbc010823303120dfc0508ac718b11f4e1908dbe876b29bc1738947095e14c40fc88b3031a053428283210d020c54577823f04660d0c1c4878d14b60ed434989b703ea0dcc39989128d271a1c5c243b58a0a143c28689b7076a2e122afc5f70cc114ae5878bd2895f12c4448445d89620082173ca6f05ce055221bc1a7035e0242173c14d0cd626dc1ae89130d2605c4049818905560d0c282832112ba1a6c15d86810c5e02940c689af1122147c5c288b3096a20ac41784d7143e1f4c357855f0a5612bc2e685d708b905360c184c5029a0c844cb414d829a030c0fc813083eb1b2c0f48321062213141878237107a060c119809100ce30041738131102e07e458781f5086e2fc2173c3210622030c1734449950e1122508c9fb1b7107d619081f9181210f440b81f504dd1cce4d787330b2e16442cc8255136625b44c047338d1a216c4ae8699102627ec50989b3185e28445438a9689d312d41c189b30e660d2c3d88163116626d427483068e6726cc4db8a9d0e6626cc4d78e6711aa12cc4c0846705721ff254ec621163a384454e850e8e6726cc258885b12ba2b0427184e5136a1f744594307936a19e40108733060e2b062528c59096226ac233878b8a1a14f2399c9b50cf2008435b8a6f11ea1e2c45987b10e6624bc19488d48f1719e401089af06560cf449788d50966075c25889810cd2119c3c5473391ea19e44d7802103ae065406884b10ee2316414b88b6860f17c472242d786a2288a0b1c69b0d0e251c4ae863d160e1acc21681630f1a296c5c286bf0b6614943d54163885a1a6c343885b12ba0e241c3809b02c61afc61285b304ee23c20b1c42d10621e2429384df0f561f0c2da8733060e0c0c0b182d68c7b1a6c343894710b62064412881f14b6284c52c86bf07120e1c34c8c25013609dc31e8984956b19f44da4ab194de23d2555c4b109c92a7625089aa9537118c2368091107a187c2f0865c953311b40024a9788da1982314c1af0dd2001229ac5350dd2180c233898114a6363229ac6030c52024428b86e90a6a0012314c2bd0dd21894389850f150e1984231862910792a1e2fa85e3107914d615e86e9034e024431287130a1e14d45e286610bea20f2117c2d10d1a1a641a288131426372c1c4809b045d2a16289800494ff28245bd4a7185160242532c6dd14c7193c36648b78b5e22da529c5130da128de02c822090d3145c36587e992be198a34ac5df0bda) (ReplayFast.packedGroup 6 0x22dc34a84e515810c961a2804c840f16144af88911cce129423381a5040e26aa186c05d11ea24bc192878f14060c32192c13b00ba23d44978119064a283c501881f10121a642ca8591130226bc19d829706b60a7c46a85ef02f50cee4bb8387071e119c1a5818d067600144db851712bd0d6e4978af10c66216c4ae829706760e241a389850cf226d455c8b8309ba264219dc18d0332119c45b80050a8e130434a432580ba23d4186c911145d04ee09d830d1bc226ba186c9b3125e017447a813b136a164c42d895d064a27f41868e670dd50c9602e88f502320a8c55d819b11210c3602e88f5125e04644d98a7b102627fc58881d711aa074c2a48807027626d416585931666008c407872110121f645098c1110b625744fe88b3067a327c35b85c30bf615a441e84b5061a1aa41928bfd11210c9607089c51852243c210829d0c910c36165811918d21c7405e86fb0df2348c182827b0e3504ee02e88f5125e0b2c4d985931666046453d881313fe2c440118809143e284c4038c1110b62574350811b157228345b28c69085a094c1a3813b054622b438684b90e9636d209dc92f10b626cc2c9805d11ea0b2c08c895d14f6202450f8a0d157210b412983470276204c509880718221a846348cbf166627fc588802315762244733819b0f56243c25c8ec885cf1a644098a130a520e1a12eca4d1121088e0d5809081e713cc41e407182e20c3a02ec68100ba235403880f314de1aac12e8947010226dc0428890810326bc3438021155a1a6c3e288190b1a166452d89810962119c25289ab07c2031c1ff8081044618245dd86bd0a0a14f212eca6f01e626bc038805d11aa224412e89b70d0e1f142cc89810962289c526425d94de03cc038805d05861aac73385a510da18846bd86630c0a11b430189d8849f169447e8b1d11ba143c434895f1535092627184f11079086e0d382078a2a00120c1c4670a260d7c3898409000903ce0c18947043601c428d89810b5e26bc2c885490d121a644038a2501e6199433185c30c1229242bd81cd1481060e0c1889100ba081a10dc183112201c402e82c3128e081e33e80848307060c4db41c9858a15d20c1c9af0b221a2402e88d50d32202450f8aad14dd03ce28d898100e2399c23340db8b5e1dda050c5af05862b7a038c9af00ba23544d985d10b2e01c449780a101b626dc5c78a6e81170e6c1ce808b028d036e4d9891301e6165c02e88d50ba2036c4a3866b06c61b441cd8183028d036e4d9891300ba235415080da81e7216c4ae832506460c644da88b31422251a06dcd071026203c50987210c8636845c440a586320d8c0a640a1936601740508071125e26bc2cb88d5014a26dc58a8809143e2ab455a40a586e612041ef40a180e224bc4d7805d064a0c8c18c89b5128e036c052834306e602844db40a593660f7c52e89b71a4e2b6c368887110ea031453340719cce03cc4d989af00ba23541038071066226d4350811b103e165c2e88a0b03920c32038c0f3136626bc02e88d5128e036c0528070840f03cc4d989af00ba23541a18207128e036c4478071936e224402e88d500e20cec04242079366165c02e88d50ba20cc44da8207171e26da103c6a10b2e17441b48cd7122503ce4d78e6701e60534103836d0c06051c0d783a2840f017446a820714dd001e49381af000d086616886a7084a0c143a984bf0f720efa103c9b3136e165c0f0c5d1171d05361cd839d034e051a079c9af1366017446a894701b605346e6838712260d0c0e4881f01e507262cb8a590d321a241ef414d80ba23543c78a1f01e7046c53740a58696223a038c597032a12941c789ab0f221e4c52c8721162a31e44db860911290176537807100ba029407981e10d02097423a40f3928e01c40a680f3014a06160f4820f0b4a0eda079c0710b8607a40c280a50d0211d415c826f132e36140e489810b2a1a2434c88131426224410388b301e62d540608ad6840f07a45878065040e36da0e4c185014a01c42e1805d03d21a0423a82b90b5e2adc133865d043e02340e48c04830b06144d98219043612bc233421b843206144d980710b86086a114c37b0a2e1b4210dc2b9163d08660c289b3067222cc34480a500e2170c4c085950d32201c4098a25142608640f482b90ffa22443328661135e2d543048549068615ec10d81fd1cfd086602e892f0d421a244c085950d32202450f86b309920ce44598813142629fc0c289b3014a11b402e892f11222e2c5aa89b70686337c17d809119de061c2a0418580e218cc0a6413b8d1229ec40988091426287c57889cd068e272a052c0710b860174497824310b62574489868d014a04ec19c832d1166251c72181531b960a5c0c289fb14f5061642d89b3045e16342ca866508ce26020a9c3450d1a0b44350878d0f1e1e446088a1f14b20c0c5c186b314f6341c2da842d0b221f9a09dc91300e20534052813b0b22092209dc63300ba24bc42d813b045e251a09dc155057a07a403885c302a63202052c07100ba24bc42d895d0276251c19680710b8602920a6c68108e904ee16886a1068a27c413c87a30efa288441287850f1a1acc1818305071210b425d85b50a4e04ec3d540a583d2055415a8153074501c602e892f0cfa26d435086b1103e29640388185136501c602e892f0cfa26d435080710d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc0bc8009002607ec10e8ab700b51e161d0839b035a0d023a9c17f098d1cce10785a707be1cae1b38927028e2e1a394c50f09c6150a378c48707662a52354c795071118de33d89008c530dcc187831114ce1ca21fbc58f0a92173435083f70ad1183633d89c083270b2c1a586a70d0e201c4098c1114b6284c0c986c104fa266209cc81313fe284c4038c111b9e12fc09c8a2e897f1a9c1a58c30849b128446b41bd85962d820dac67b131905862518df480a7128c3fc403b807618dc4ee403b98a626cc4b8886f02c218344e881bd102620244ff8a1f00a61e64338869b0d42237c0da82dd05be277c49c891d039a03241b9803b117a135c20486b4837b18340b081190d32128431489be80a721bc4b881610c1a27442568c5312961acc358879b09aa014c0de8563199e226a0dec1190d32201c4048371097d014e012805282c3314c4d9867f049a314c4d981bd117a13bc44d811912e221bc4e8876907ea1a6446f81b510262024502891d13fe287c49c8bfd1866204456e8160849b314c4d981bd117a13bc44d811912e221bc3788813101227fc50f8bfd0b6a27445028c3310221e6449c88df036a26c448e8161849a170c2eb87a9096a0584075872a82c30c9c74e83cf034a0582126c6b10ce2199c16f81ab01923a720dec89b18a626cc08c897110de03440ca86a90de2204c4048a1313fe1c4450f8b55071e31045fe82e505be0d0c48e81bd0ce2276c35880f7044e093408a801d0de91bc634c84a5137e19fc31446a99136314c4d9897110de1f744ad463d82321a6440989ff1256076c0e9863c8877204c40489ff013b287c04e843a8c93294c36680af0c92150234ac469012119ae36686d10c931fec36d829318cd158623485468a9b0a7c14c8702836b17f433f856111be0b244b8886f0d1a27442a686991012287c19289390c6e277450a82dd009a03240e681d303b60d0c0da89b3007622f431ec409076900ee56e832718120064034803b1a16268c11b82650626048c02741b585920b740ed81d3142a20442558a811d3e06d231bc67b0bf91536314854d137d18a62c687691bf20f843dd8491030e17fc4a78291012201641ff87d508d115863ea8a0310121a3434c854d137e1dbc52d8a210c520d4464a8acb01ee158431b86bf0d362afa31bc1fd0b1a18242bb85828c53280c404868d0d3215344df876f1442277c289860d0b1a1da42cf8df88c1b19fc2fecc53136516d633f89b28b3f17fc4de857583fa03dc21245618ed21eec6fc454d894a226a29ac4670a8d14ae3748d728a5319e4306452786a22482267c4670cb501be441887b00de133a018c1590062056a22cc60908b1146e4038a5b14421a6c343835115961afc490857700990536373814c89d30b0c27486e9073513a63748006886b176421a44bf8fb2344a24bc6e914e512061078d3e8893118c1e942fb818a0bea21ac1d70e0d109608c8b70884311b40d58546876f033c37840ff8d5603fa1dac1190d32282c40486710cda1a7434f87d9143e2ccc2b486b50f9e033421389330e2903fe4f0897910ee108447183b508120edc07f89b6883b204c40489ff143e24aa204c5d70b92173408c85630d32202450f8b83024a0b3c0668b32876b278408c897910ee0ed40e9841d131e15ac20489de883b04642cc869914162024338866d0d3a1a7c3ec8b330ad20334499440993c2090c204841d113d10860eb85d90769107625589b71ca227542c884ab136e12c403f8b748813238c08c897910ee1a6440989ff113e12ac06889b705be394433889d5044e282a0dac81d03690ede08c80dd09b6360c17288090e16158434c40ff86b204641db8a0f1406207c40486990b22227c07f84a514390ed61da83b785ca034444f43b58e0e16644c78a4906b2277c507881f0f9e1ad44db84d700fe2ddc4e1437f8276240a0a6c007029904ee09d84ab113d0d863748c8086b7115431b8cb4867716bc2338400861b1694107891a848f1e5c6fd42078cfe26da09dc683136d0096013802505c9027674f897a81030174497813b010202744db889100ba23d41038913068a288a103c0811366017447a885b12ba083c10388131012284c4ff8a1f18522c445fe81cd048e2dbc1a1834713b20c1c4d785a1147e378465f8a0d1572170c2e984b10ae61eac25a8a53107a0f0c1f143078232165c688899b0e06093e1518aba848f017447a881313fe2ff45888a1310b625740b486a1070e0e246f0829d133634444d74207946a316425289af0b3e26aa0b4c2cb100e204c6088a1313fe0c0c1c38389162228bc5fe82710376266c01186fc813b26cc49788f50596046442d895d06961a9c4488a23122602744d7888f0b2e28d450388071026304452d89ff16322c4204ec09d0b36260451f83e11499027608c885b12ba2c5402688071226296c24b87ac8103399c02e88f510b6257404e89b5010226dc041877b1225020604e89b50d4218cc02e88f50232216c4ae834b0106244c10386bf0c1205a43d6808111a9081e1a586a1059620c44158a130f12287c1c38dcf160231a4506809b04e2091c4c2409d80ba23d4355824f136e0c1c37587b1013905ee4af866082770c3409d8207135e16442c289af1122017447a892f02321a6440989ff15ca235415c863309d22a1c0bd42079166081c2c288911cce) (ReplayFast.packedGroup 6 0x39d213fc27f04050df646e86210b4a0df40a3865c84470694111444988ce1122058c0b108dd1a8e351894285c7204c40489ff0fb20b8a3aac4b111151b5e2588896851327a4442425b85120d7412d46a38966221234ac4ef035a03ac0ac8d5d024635a4048465588ce02821d5ce4d0ca90e562898a5306be180a02ac0551039022e18c808a80ab01543aa40ab886e15042a385170d29015644788ad0756238c05588c50d1a1aac33f88db00aa1a645e188090192287c1ca85cd08fe378c35a439591be21f425884a50dae235a02ac39500a90eae44787d30d3602ac46282c90d1a232c41d8d4314b60eac46b85950b22166435188ce8b2b350c34d8b151b2a204c40485c90bae27fc50f82dd17b60dc42ae8c390f510eae34d86ab01562314164868d1076128402a8b151b2a204c40485c90bae27fc16e81db03a615741d5871c80ab155402a88c90b1a165c2c8859911be233c37482c308ce22dc43189f9014214d202ac0ab118a1a344c788e110da236c02a88e306a21a6c2ca87550592350c5108a5b1c9a21445c2848b11ad165602a882f11c501561ca80550b2911fe54885cd0b2e362a02ac47f11aa01543d688cf10da236c05588c50d1a144c36b84910daa237c1ec83e10c122a442cb854918a111fe02a886d11b6263c47080ab118a1a3424e88d714a61b7446f8279952217342cb880914161f6450f866d0d6a11fc2b44055931e23843d688cf04f221b446d8055118e02ac462868d0db60e540d584690d92132427784e509e62354469849d11ae09346ba88de8d93151c364853e8daf119c36b4279872a20743d688cf0b2a20ec05588c510da236c4c788e11196228450888df0d1a119c03f85910d32204c50986d711c60d4413c46d78dba144c126844b11b214f22cac8d7094a21f213ccb5510f9093636e88ec8457143c5ae41c1869a2eb20a9c4b10db1020e4ff8a1313523b3c115834f1329015605588c501061e4452c80551b72236c41d88cb017e19e4470405582a620ec46580ab118a020c05f88e1068a0b44346878d14420bb452d8c110706237c0e088e30dae188458e827900aa143c708824c83830b442e2827d160216e40e08b5e84f31b5c1be416b90ba00120a9c0ab118a020c41d88cb017e2384346879114b21a642c88e4a817f1a341a282d10f1a2884177879114b21e3c50f8c110d4209e418286b10d6605ac05f8153097610b447c422f8d420d14168868d045e282c2e9825281071e5405588c5068a263c4708389031a232c41d8083064a16442ca859311b6233c46f867f11aa011c253849d11c61b742338a8511ad26662558020931f19ec40e497b8dce1ada4bbc6270da925062868bc1092524ce1e28b1491b3138446947f78fee2c42461c69d0d3e1ea216ac2d51b3d027e321809f0c81102e20583be9133141429f47a388ce00123c9c6e9073a1e4c1cd40ab97a202aa3c9c1a7058d0a266d48a43051234fa02dc08700b513fe5b284ff103102ae3c988990f4602ac45641c98b4a198a055c8e301560d7446386a70686046439583d111be072446c472b841e169c39547a391aa1e8c44748ad8f5a233a3d1c8ad118621f43d180ab07062a2c46f887d0b8612c4487c6e9116d23f637481ad09de14d2461c8ad1186163447e88c7141a20944ff8b11039a237c0558383151621f410f84b104160bda47ec8df01560e0c545887d096234c417b48d981560e5427448c39132238c08c8d94915b226447180ab023228e44038809101e296c50f8721115a238454f88db0b2e173450688c709021a6c05583831076293c3078c0f02ea0a96321864104ea027e04f82a4915b19ec46a475d97fa1d7244cc0ab10fa0da425284b111ae1b8452947ef8dbe1c4c21b85428fbb15242bd83ef04fe0e1a30bc2770c2d1ee636e87ee8677119c32f4277850609dc1c340ab90da236c5e888d510fa02ac3ca88cb107612c425284b311ae233c3dc833b0a1a2d7424888a107c219ec3ee88e08f7312cc46784a511ae12c408c88cb107613bc27688a111c215ac46f87dd00fd0cee3dc887d17a22354259886d11b602ac3ca82e9119620ec19d88df10a6223a19dc4b3119e129446b84b111aa232c41d807f06760ecc3ce488f8cf623823cec5490b2212cc25281190d322a54403881303b6074c51289ff17fa1be43ce874f07ba21d62bc88750af90cee25288d711aa12c425988cf00fe15242c884670b5e232408c88cb1076121c19d83f90cf6015c1ec88e10d321f7440388131012228451289ff0fb203942be8429007a07f40e68bbc8f732f4446a887d094a235c25988cf096221b446d879502320ba4465883b11a619ec48484eb08be2384243885301921ee44e788df100e204c40485910a9216bc51289ff0fb22ccc1fc8bfd08520b341ec81db0df215e42be874f10eb0a04101486d97a22a7a434cbfd0ee60b34675482f808e2352214c2dd1a26332c16682cf004a10a2055c0ab103b2f4446a40ab90fa19ec05547d38cfe236a055c8e10966233c4638795119619fc46d84b10f72204c0558a048f731e5408c86990b2212944e788d68a1314243d547ad896621f23d1c4b3119d1e6e2d388988f2b2f443c9c8d50eab1a0c461446b8dba2cc21cac4b110f90bde3748437074107264938395039107ee235875482130e641cd8523086d002617b83a10212)) (q (ReplayFast.packedGroup 6 0x8ac44f8b15100e296c0418885055e21ec0d683370a82151c35b85050a1a10cc234873b038e18045508882855f043444d8679112e165c115889f162a204c4ff867b1c7a2242115c083110a19ec448882709520e5444541c789ea327c35b85fb1091020e086889b0cf2225c2cb8833110e00dc6dc8325113e204c44189ff010638ec43d899300aa13d464f86b70bf608ac42441bd90fe19e444b867b112206f44428037113e071c086889b0b2e046434c881313fe20243ec8dbb00aa00dc44f8833110e0d0c3fd837906e626a4441887b16860cf427a822300ca2d420e3ca53104d06f6086889b0cf2225c33d8891029a2bec157833510f6220c02a8911037a0f7c254872b1115044623385a310c50436371810d113e00dc44281110cfa21fc49680550cf2225c0eb81c7063e220c08c8ae50ede1dd452d8a171c6200dc44282c30d4e119c2d7890f0cc6170c3048aff10c61bfc2a186c71101071e33d889109361b8c08886b7021a227c01b88850cfa21fc49680550cf2225c0eb85c3038e2bfc3ef89ff029a38ec44041c78dc6044435b85f10cf62244086889f006e22144968d711092169416184e90f4a218c1cf8543031212a426280910702222c0e38829146d044623885e1021a227c01b88850dc60b0c45b84ed19590436086830309da11c4448824d1616224c233811086071b8c18185f10bc22124287853d0be21784424850f0dc6298a181c67b11220c0c24dc46717510c0e371810d0cca257c28b86d110ba150a086c6e3021a05ee2f0861d0b823194367828b0a2e02444af8a96821b0c0c0bd867b021a22420bdc6e30a26143c28b8893109217c40bd8653116e128c445417b88c605ea181c4ed112211c412688930b5e044624d888a821b12a4470888a817f0b441a286a1017e0e246e5809b021a04441818c6904e309c44c241118d1a1e1c608877f103204422e7c20f0b4e02a2238c4e309e2212215fc2bf00a9102636e851316390fae2d1894e844b0894445811910fe1a0c71542258d121a1c44f868b11260f84107879b0b4e23141128b5701520fac40243b998120ddc56c42d38bc217c424742c5900e296c34d861306a624820c9c2c508da197a09cc139032500de294889d0c162d2c01b8833110e164416988811a0e146c5d842d393b2226c4ed85d900aa0ae42eb80370b22182c23d86871066221c16983e90d0621fc34c859510260b3c16689ff0772009438a43b990661a1c44380370b22165416588830bb201542e78a95081211c443d42d393b2226c4ed85d900aa0ae401b85910aaa0ee41698e351762173e2ec80550b8616443438833110e165454a82cb039a1024441826f064e21ea169c0370b22276c30583b90bb21a1c419888705a621fc34c8595152a202416582db0812360c0378d8e8773222c305847b0d0e20cc443856707720b4c43f86990b2a204c20e82cf059a27fc2e749db806e16445c749d9806e164c294889d164236ac44b49a38b261a1c5c78b15149e174c2e38807102620241a9835514b6284c50f89cd181e2f6c25b87aa8bdf17bc02a4995903e27324c8c4a11169263e3448b628c93144c324497d81d603943eb431b95ba13bc3f987d701ca0f3a15ec2bd06360e7a363c50506ae1b1a2b6c4cb141e207c3b78c1114420b2434d83571572283452284d50ad90aa62ea82a891f3005c0068015076123be255889691db383444945758f7615d42c341ed83da0152321c5d50c8523ae1c3829f19d225f44688b83139236b43d748e387120e3c1a7899091c3119c36e853c91bf0f9422348d99012287c4098a13100e296c34683510d3636543498b3517b60e2461285db096e264227fc4ff10fd235e47d859911dd13fe25588f50cf612cc47784a511ee12c423b88e909fe240c46ac6e1072913fe25588f511c2240423b88e9095623d425288f7096623bc25888d711aa13fc47f86e908ce086c1638b8f0b86243a27fc69b09fd235625884a511ee12ac47a84b311de235c480869b0d0e01fc70f88fe907f37243dd462f8c5e015223bc90108ee240c34384b1094a23dc25588f5096623bc41f867f11f6235c34c8809143e201c52d869b11d6235402a8d950b8617242eb85cd11fe1acc23382b90b5e1eac32f84b718e9235e2c888d691ab1a1c46c483f88ee240c25588f511aa238223bc4ab11ea129447b84b311de12c4289849108ee20fc451819511bd238633f88fa91bf23bc41f88a30d12144c48088eb0cfe23ec2c8856b0d5223fc1a186dd0da120fe344851309220f6448088eb107e13bc33f88fb0b22152434c88071012289450f85790c12236c46e88e70d4208bc5b288e511fe1fec36e86d291bb1b6c36a48db835611a429f48d996921f1446bc07f0b2e23fa46ac9010d361a1c25988ef095623d425288f7096223ac0ca856b11fe119c03f85af0b22364434c8abb0d52170c2e485d7100e202414b835514b6287c32f8b830c121e5c61386bc91a72fbc02a48cf895621fa465c2bd00a9232618d8054918f13242a0419989ae0662462c7fb05f106660cc8c8c850b0a1436748ad88ce168c063488f866a0152436c86d117e1a8444788b891431a0c451488f96ca207c52c8b1290fb1a0c459486d90f619ec25588b290772dbc547482f8fa6053240ec0d119451f4e33d8e668f5b0c6c19a893a8f2b1764506446f8506) (ReplayFast.packedGroup 6 0x20243ce8671143e159c358484189da012c6b0848c88370e0c164899d176e106a417c94b1ab2230a414c575061608dc13447dd913a1dae25589b48d9313bc11186c88e9f222c25589808df30734137463d8b221a6440487d90a9215a435a8a0b084e230a1f7c1190b221a644098a130a920fba30bc1d303b615242c881190d32201c51280451026284c16788650df21dac3f6874f0a060fbe1c386a907de026c68745038a0609fc2bd40bb8232164434c8809143e20442a48807144a011440989ff14260fd459f8a49152a0b9416e85d7074e009416680bb10ca279c31e87ed01c2185c3ee88690af5123600b848c8d1722bc25188b4864f16442cb81850031053e34584ed029e048c2ba83268ffb23bc4d7448d802a003401e8804877312341e740558772015218dc31b00a90af615e80548f0b3adc02a424384861e123d6c7ad00a90026121800884ab095402a41f983f201522afc55f00a9191e3238054854f0a9c02a43cf879e01520c2c18500a90216121808484db09b402a42f385e60152027c04f00a905560aa80548ff7218402a47f3940201523efc9b100a907160e280548fab271c02a42e185c201523c3c7f300a90aee15d80548f072d6c02a42eb84860baa3bfcd4f00a905b60b68054899b133402a438584860e123a4c7fd00a903f612180fc8e57265c02a46f39ac60152239c47300a91b1e37980548d17352402a46679ade0152329c2431675184630880548c3f39b402a460b95ba0152303cd5300a918166eb80548bfb34a402a45fb993e01522fccd8900a917de6a580548beb300402a45f392c601522f4c84100a9023e04780548bcf259c02a45e392e60152155c2ab00a916de4f5805483cf079c02a45b5979e01522bfc243160515d62fb80548aaf2fe402a44ed97f6015222fcb4f00a9113e5768054872b2b8c02a43618cce0152032c06500a9018e031805484bf097c02a425984b20152118c23100a901d61218074846f08dc02a43418bd2015219cc5e700a90cce121860480d301a402a4235846a015215ac2b500a909a6134805484d709ac02a406d80da0152035c06b00a9019e0338054865b17e402a43298bf60152133c26700a909be1378054864f27dc02a432184860d02185c5e300a90ae62fa8054856f17cc02a425b8652015212bc32100a907ae0f5805483bf077c02a41e9856e01520f2c2b900a904960f4805480c30ccc02a404b864e0152024c33900a900c619680548033226c024889b0096018401889510902247400c88bd0d0623fc0688bc3142a12cc252858d0ede262c4df8a2107c215d2030c0611135043e185869880c31a2400c88bd12e221bc03089dd021e27443b484ed11fe03440f282570b2a365458a8361059e175c2e48809024a13446c14257809613b447f803b12a212c44ef86e106c6294c53c41e583ae328c5cf8d78821f12ac2da407383ca0152030c67b0091012e3ea804b00e6247444d85fd003222f42bf88ff01a2043c33f8060821f2d0c49c40738bfa095c00c88bd0c0e226c03989df00961b8425984a513160e544df407392720b4400c88bd05be1dbc52d8a2106ae1144522885701ee26fc259898b0f762ccc2bb85c480c337e43b4873280972544018c03b0061006644d801912a200ec25585b680330064018c57f11fd006644d801913ba0cdc3ea81ad0dce13d45538ca907460ad40a384b3030206244c5815b0062150c22f80728033226c2588019089e24e462980610706277c0d6855700aa2a2c645401998a626cc03086ab13be148c27781ad003203240258939063a096c74e891d00aa0b2430f404b8032032403086ab0a4606b462989b309de277c34d889b07060b2c2ab80551516012c1998399123a05641a18117060a043c3c3877f1489155e165861f1365012e1c1805515160ccc1cc815f00ca249a00cc0610d56148c0d68c53136613bc4ef869b11360e0c343804b00aa2a2c19983990fe60d0c00c8939145e155c3b784b3124e296c4c58c3b11b5012e03086ab0a46314c4d989df0aae012c49c82cb0c3d155e4d9806113be04dc4b8891d0aae256a030c89b009211ec0308951007616de6d888fe80c3018444d84b109de1b843058a7880c3226c2bf88ff0076254425881ac809312ac4d9401987060c741808049003211cc030401995ba16dc00c461f99ee256a305c5130a8118065cf8b068aff226c276c4ab1b61126e47f803b12a111c63c1805485030f9424a423384660152123c28105062132083c175020d01ee25384ad08e2076c2c881190d32202450f87d90a92204403d86b50ad2340c1d68a1a80f7164408c86991012287c25384ad096211c440881db03a60b244038a21168a204c4ff8a25094217342eb888701c2165403d82d50f3e0dc410083dd0d3e091c4c74471859204642c88699100e28845a2843390121f6440989ff08510d8608c8591083a1a62132c26500a9080e3cf875107ba080c2bf43458a26124a07cc87b01f222d219ec34515cd0cd61b08054864b017447a4303876624242b4861f0e910abe18f882e84571f4c04141c78542165c55d41bd924e0e6a041c1bd0cfa020a0dec6d90dce227c086c0371109020e43f810d113619ec33c8891112e165c0de88810456227c58a881313fe071c0418826838f224427a8e3d10f5020e717888b021a226c33c88970b2e))) (q (q (ReplayFast.packedGroup 6 0x42456d80c50c5101463bc8b2b11722c4c4048a1f102627fc59388b3096201443cc8ad480a3018c45e807b165621b445388b9162620243ec8807144a2c9c45982b5119201444608b39116a124c24a84c514ce0f642f380c3197213ac33d87bb090e22fc1d98e3508721be42b8405180c601ec37083f300a1018e5898809143e021c460820510d21a6c35885c30306229c1408b2711661a0c45180bb061e08dc2fa831100f605b4465810704de04ac3f1806300d604b404841078306229c1408205164e22cc34188a3017617d418886331626204c4ff807b039a07ac16e87e305f6106a05dc087118221a40c188a70d0e01ec0b880bb0a0a041c37481af1531041e0c188a700f605c40498b13100e28841ae88a5010e230443486870176041c41b869b14b60d0c35f8247165622e44048a1f11562592140c869165622e45898809143e204c4ff8b2711661e6445042058306229c04388c1165622e45898809143e01ec18f88c9155a22fa0c1c869164e22cc41b88ab1626204c4ff8809143e2cac45c80871182228407cc68705962c4450685630b29021e07c899100f61b7c59388b303060814344828105d622bc5fb872311620b44046808715e508160c1807b0dbe18847088205041e2cc4452868d05d72c4c4038a2100f60d0c1b18369114e311c4524281895a03e20c1c0f7092601ec36f80f703062fdc1618b271166146428e88b105a20a0431085a51af50b462d7890908c21ddc200805901210a0607b8280830701ec16186df1626201c510834306c6180c1b488a7114a0b4434682ed03fa124c28c86cb03060a04102c07b058616946bd891b1161060e2d7826081f32c4c4038a2100f60814452868d03060d0c1b188a705a20bbc07b834501f1060e43d81830a26108a06dc6df08ce036c05080aa830701ec36f8b2b11722c4c4038a250e261b4c21b86090c42263c0c188b50f460f6a102c07b040a0da466f82f6840b0b0c03d4183888e060c1f240bb9626201c52d807b06860d8c5c288c080a31b84175805106f901ee05d807b165622e41028d990b6a228a05dc07b165622e459388b30bb22b5203dc5b5165622e410285490b221a2445488ab11462c4c4038813101228944ff8a1f0f3a21a43bd8811017620bc66d8d590ea21ebc3cb876d0fd61a2c5ed8afd0d6a0b742e681d307de01ec281468b906e22ac5898809165622e450f882f0fb2204c4ff8807040a164459384c90d161ab4256837108511a2e59588b9162620243ec82050a92164459388b30e5e15a205dcb2b1172228c5898809143e21a4408879d0fb208142a48591164e22ac37880bb0ad21ad421387aa8177228c3ce88690de22cac45c88a91626202450f8811100e28941028b271156170c2e685d7117a1eac3d78bdb0eda230405d83ef0dba0d0c529885d0d151bc63bd8b131012287c59588b9040a15243448b2711661a7c35984c909721c7416d86f090d32c9c56a88b28f3b2c9c45980c915aa1dee43d8205165622e42c88bc311562c4c40989ff05ca2ccc33888371b22159e2b3879c8e832c1c34d86bf0d2612dc2df452783222612097c1b9138904ae1878311046604bc09580910bce013c033826e8a131a242c982a105cd141e3a082d58eb61c0a102c5b51146081415bcb131012287c40989ff164e22cc33d867f117e1e6445c42058b6a228c5898809143e204c4ff880714b6046459388b31156081459588b90cf622fc40882dd16ce0d643388afd114a22f4358842d056e16342cc88af0ef6083c4e788c10b0622d430486bd0a0e142215bcb131012287c40989ff05ba2bf426482e501921f6459388b30e5e344a102cb2711662c8c43488c1040a149c2c685b511462c4c4048a1f102627fc4038a21115620dc2cb8599117a22bc0f282b7117e1ac433882df10de229408c886b14be25b40fe86dd05aa34444174869840a149c5898809143e2c9c4598b0715a9149e59388b30ac62c8a102c5b511462c9c459867b0cfe22fc45c820503b62294434886e840b16d445188a91626204c4ff8a150046202450f88071442046445588370a4e2cac02688c111720d0c1a681d310d222f42358205105d21be10781cd117a16940f2821e840b1d44688820505a921a65898809143e046459388ab0b9a2d94408847f0d6a1a7c21387ab095a286209cc13910c71a9c1a581688b6b2c9c43e437d86c61b8421b86d106fa16d2175c3630dc20baa1bec51705550ade06782b706f921861a788f090bb079445b4303997620aa07fc2071c162784181813b1206044c07f42078956081a1bfc61b092d0c0e181837e8933118c24c4617835a01840af45f78dd213842868541086e12441f287a4860712ac4db867f095626dc33d89e113aa0c0c07fc731096212ac4db84a5138601fc4ea8591023225e431980ff0d322f0c59988c11026202447e89ff143e255417288110c2d0c0e39884b1095626dc25289c300fe15242c8833f08ce046406480d1118223f427789550a6a14f424386991576088c2868809052e1f64181433f895626dc25289c30e6212c403f811912f218cc06786e913c2255442e80c901a219fc46089d509de16441fa80bb090e1a641e489d7127a17dc025860b067e0eba42ec4b10dd2255406789e10e6212ac4db84a5138601fc08c897910ee18cc33f89d50b2202ec34c8bc31666) (ReplayFast.packedGroup 6 0x124c03e881313fe284c4038a2510120b642c986890d5612cc25580c1128e216c4ae868510a60a0c142812f099206dc5998bc30ce6244c5848578836f034408980510712236c1a183610ef21dfa097ca1f197e2ff43598d830d6a2bf4336869f01aa174c16e812f0af90306258851309220f8434184ff00fa202406084c909de01440688d8281831a0c27f84b10a2612441f0807d102627fc4038a210cfe164c344849301ee2ff40db8d3d0182121c1d9847f10ce25a448c82c9142a2cfc17881ff04a106de25888d50a261a0c27f849107c201f440989ff100e289433f85930d12124c07b82d305a20adc0db894c85a71a0c27f868907b212c4338866d16660b742bc80c901a20734304848700a21b541e483af07e20a3c36442d187b21a242c9807d100e28942a78809143e204c38889ff056e1194359894d10ce25a449a85d305a21344028860b1bce0ec2168c4ab09621eac3d4819501a2333c5998115003a219215bc5971c3d06de34184ff023212c40db8447157a03fc1a58a4f139d06de16586a1060204641f08593155211945a188070b9a032461081b7090e0f241d842838d422aa44038a5b17d203fc40989ff144a11942ea85930d12129425584b10d5619fc476885b12ba144c340849108ee0f641418b11056715446c0428589560a120dbc1b709560a1425981190d32204c2558b4305060324433885b1ba62152143c6a1050b24bc33f8934850727fc5fe8b431622094606a86f484930e0c24d85970b2637e43cd8215894a26ea0d0c699094a165c4dd41998b2e19fc4e941738a2e0dec3694095810619ec62c809509c61b8c233878b0cf605ec04140d381a6034447a414b8a2228f2040c4a3137501e633d814b0dc601e407f80950cf219f4040894701062ffc33e86e300f203fc04a84e30cf2052c04088e9120e0b244a3850d02e6131c73c811712461a9c61b833d182902060108999010223d448983510ffe129402888ed0a1a39e20a5c67b0106052c0bdc4ab149905de2c685911029052e0b9809509c6143426386e30a8214f424882230296119c1f28623042a1adc32c858282e70254271850d098e1b8c2a08177015e06c206bc4670cc5025603c80ff012a0b4c33d807901fe025406b86e302f6123c23181730b4a19920b9c07901fe02540bd848f14561b8c158846302e622320bdc07901fe025433c80d702f606640d040d78cf219f4124807901fe025437182830bc219ec07d80d70d6e13d4028825105061784371885d0491035e371885d00f203fc07d86e30332021c47a832b01ae292a141c24908ce01e407f80950dc6123c2f885af050d09460cc894711ea00840688a4a849301e407f8095049219ec0d04249812a01e407f847b13322e920d0c94718b200820ccc4ab010503ee4a68999135d025637180950bc203ea0bdc6e308ce168c34b416782f620f204ac0950dc603ee16188b70106027633d8c58812b17c40b34079812a02742f880fb033201e437187ef088a1b420ccc09d0be202542718167802e003400a8aae813b01e43718167013a10dc2a381670dc601e404e84370e5219ec04a84f104920b0c45b817b895237a20b3c07908da180c37186d10a2e122204ec2b3180501e6371809d0cf6059c2788463111a05ec03c819902fa144c310809107ce381c3a784a311d9066631282850cc1059e04a81990cf6059c41e417b8dc605ea0ccc6e30a1e138c0bdc541015e19aa04ec5f1012a027407d867b11c2138c1248167802e003400a82b681f7144c2878df5093a19ec41e409d8be2025404e85130a1e37d42518de8813b0254371867b01f6128c25482490c9226aa04ac6e302f5021e040894680f31b8c2f884f10cc222341428440803f11ec02380ff023220cc443889d003e226c41384a90876027425385130e9e1a643c786dd11c2119c2c68005031a0e3c1c4829706861c8c56f401f913a17541508887106602743c787f5070e0e3c0b382eb104a27fc3b287b51d3e140438b80790332067c381827b0506007c22b864480f30bac41289ff0f6a221c4198e9f0a021ecc3a2881f0e1e1d94150809d0f1e0e1c1c781670fea175423d807903421c0c26d891104f6021c242825108560fb203cc2eb104a27fc3da888710663a7c28087ed0eca0a8404e878f071e1fd421d85d508f6011c03c8d41012a09442dc82d085d70a844198887013a1e3c1c3838f02ce1fd421d85d508f6011c65f86b515122a043e787010822134c3a387f1034201e46a082d19552142a04eca0301390ade1d8849d088e1fe2157c8e915c2254a140ccf7053626ba123c04f03d60992103c119186908160f586f281db03b4028418388e60ee209dc4670f7104b63be8a21143e1e344f9838916aa063c475412b87c218242c0409f88de05d404f410998821ffc507834f069a1e444ca406180c20142083c60b00a103fe44f8e0b0e62278444f80ff00320fa4083820713a9041e09d890312f221dc42940bb89de0142043c6750cde2c1416f407b822214d2035c1ad00a1018e2c885970c420062028cb271166228443d8063117a01ec595886d114e22e42cb8b27116601441a1836306ba23044528b39116a2cdc1d54051856e014403188bd00f62cac43688a711920c42028c063117a01ec595886d114e22e458988090fb2014424082af19b20be415a88c90416)) (q (ReplayFast.packedGroup 6 0xd5c522845102de09f42e2873b091615dc10c402b85921fdc517401b9116004e00d8943014a03fc2588c59002613bc02884c9013a263434184ff01a206dc5ed8e4f1199006e2588c590026029c2708de90cfe261c00d80ff02ee04ba00dc4b118b202744c680130992029c2708de909de014433f8bdb0036207c4868a5901b5006e1a88bdb14522d52009cc59025e02744c6801b01fe004c466868d18b20b24015867f12ae21544c381430b2900ae0538c590962004c122809d131a233400d80ff05ae250c01c8929128237a416480350056182c67b8a7c80730b2434686c51a8629f201ac4b118b202744c68013119a006c07f82d71286014406880ab0cfe2f0c583858d1bf2170c1bf402b863a19fc34a83d50f9a0394243401b80262334053824518b212c40528513088e124c4a183e50ef2131c6f489770d060d0c51184fe802702744c6824518b212c44ab8855002603fc22383e50d06102433f84ff1316214c4c3401398b204bc62c8a7d05b202744c6801b0016004c12280a718b212c42aa83d5090e032405680f109220f94109802b146a2c540ff898b0b1a08e46f4402b902620244ff8a1f145e1e643058928803702744c680a718b2255c42a86830cfe13fc4c3802b090e0f5400d80351bd205dc07f80db007220240288a1f01a22e0c0d64177813a263412284b112ae21541268853131500e605380351bd2316401584870cfe0f5401c8e3507661a0c27f8987013a26344ab885501b60f5c409880913fe287c07c88531252262c0258af9105100d662c802b090e19fc05383d5005e00e400d8e3507661a0c27f8119130e091404e898d096212d428684c70926124408b817f07ca00d4028812912521a8416582b71316102407f8d4319ee304430b84bf128500d608c809d131a0914258895710aa03442b5898b081203fc1eb81ad0aea2c542c68619044100ae62c868309fe046433f8987048a02744c680a70962255c42a80c9015a124c69e8491020a1f341f2801b006a00ac07580510ad6262c20480ff02ee37a425a81ad162a163430c895f044106b64098809083a27fc50f8d8303a62ff440884dd138905de04e898d12ae316434184ff0cfe261c08c856b061a262a056c0c918b21a0c27f81190cfe261c122809d131a029c25885050a26143407f8de90d36036c40388131012296c4ff8a1f0d8228bc3cc8343125213b411b8e8b12d60c5a053cc59036a05dc4a1823d18b20914258867f130e13ac4ab8855014e377434184ff10a6262c231844b0a7e1b7419f818d04461f2c16b890d1a7a12441d883e50c16084411889290396073433440a798b21a0c1228c590962029c22383e50cfe261c4ab885509fe214c204898a814f05dc4a18051048a316411e8493096219fc4c384eb01fe1a1c34d82b71316118c29f8179036202b405380a3035a0ae422183cd0d0613fc16b87b1121a24a42488d3d046a0ec20d6cc590cfe261c0bb89430d361a1c15b898b032a39845a48763121905de62c82450962029407f809d131a04bc33f84eb0d361a1c4c382b71316118c374821b0a8e0b1c0d68437035e01440bb80d117860ff4486423d98b206d462c812f0962091428980ff0d361a1c28a850518b219fc4c384eb0956255c42a82d910a61f2c16b823d131615d415c892908c608d412882830cbe182435e882b105a287c52c8b070ac62c52141c58d0b4a159c50542518f960ae434d868704a21af4304865f0b1a10cc34c4251882a20c441589ff143e24ac1728051019237741e78412846b215462c84b10cfe261c4ab84ff0f9613ac20a8013001608d4305805101e204c424383170c220d0c0e68742847b1a6c3438c1b0596296c6a14239930e222c4ab8855082a138428684c70bee1a0c2498d3d02fe250c3d284ff12be1f2c048860508da0f5420c853f090e29543f941ff8cfe036a0dbc88b096213842758de9099219fc1e280db962a050c1868df8815712cc41289ff18b21a0c27f8b6f01a224a450a84811219029625984b10dc2029428980ab18b2111c1f280db036e13842758de8836f1b8405785410c0610dc31586d281b7189c44a40ab89622354052c4a502f6183405581b7106a12940528931048a05ec25886a101b6143c33f88e113760adc4df40db836e036c27f40ab836e02ac27f41b78d0605ea06dc24502f612c433d84a5014a046449889c10d4219ec4e080db137e0adc72b40ab82f612c433d84a5014a270449884c909de396402840a589621b841b18a5302f609140528d7f03fe08f411c80ab09c206da052c4b1094a1b841b18a5302f6029427f84b311920c7402880d10dc20d8c52982450cf62704052883509fe1b4428b8e5712c2328c0eb856b0bb21dd44df8a17058e2bfc09d41ff9afe1b84393828d0afe0df20dbc4eb002d04be34184fe816b1a0c19240a58dc20292013c6890c6612cc255812f09fe1a0c340895d0ffa11d4548847f14920adc40480270d3e1a7450f80b5143104be25284b3096201f44038809144a296c50f81b701fe07fc09788de83ff1294259817b10be258433f8853137506de2c986890d360f443078b8f181e2f6c1d485d3096e05d4205412f80fa202450f8807144a164c34484ab0962144c24883d9025e175421a86b508ca1324338866d050e2ccc2bc80d10c12014446d88dc825f12c4289849107b2) (q (ReplayFast.packedGroup 6 0x5ce733809482d3096c1878315068606044d4804f00a2199c09383a4829f08dc2e0413d87060c0404386b9136a04f41db8ab0827b26d429489b507060c0404387bd06961a9c343895d10b619e44d785970d3205a43e0413b827626bc01b800f11ea0e0c04386b90d561bb4319892f06961a1c4ae885b017e244c19386990d52204c162819b0322284c4c2838682771aac01b8383010e24bc35381f70d661ae4376863306961a1c4ae85550e8220c450989ff0712044c5178a3a8067006419286dd01fe1a1c04a89b50d3600cc2e1864d0cae17bc4d780210d62207c52c869918b205ec2c8894e806723d400c83250dba03fc20188f504ae006419286dd01fe1a1c09d869918b205ec2c6846703ca049432f826f04ce08dc5498681006622b209dc01911ea04f402883250dba03fc4098a1316aa0d444898c59003202544da83250dba03fc34d88f51012287c2338681004204ec359413d84ae07e427284f3029e123209dc2571026284c26481f900a206545aa838f06860a5c2d78125030a155c32f8a9304cd032e4ae885b070624bc0438139013b1b7407f4063880a103c2ee402985aa2612007c4b1001e12ac25984a5035a004a007c11905b20e0c25884b3094a004c00785c30bb2175c2e685c90936119c06586990b1a164401488251062018c0f280ff0d3608ec5ed809d06aa12dc682409d88ce04ec32f8c7501fd00a608c80cb0d3216442c684ab09621294259801307060b6400785cd093600a40da84670b92175c2ec85c3142627fc5fe8c3305ca2c4411387a90192044c02884b5071e0a5c32f861b0c461234111809d09e605fa065c4ab023212c425284b300260e0c16c800f0b9a126c01481b50b92175c40388131012296c50989ff0fb2287c5fe8c3305ca0b742148afd0fda230c3d481130b2206dc25b838f0d7a0a5c09d80fe805306fc2c8854903660112007c4b10966004c25284ab001e00ec1ac859710a6075c5c7885b10be030407f400f81961294007869b0d4203fc204846b12620d0c1b98a231229003e25580cb094a12cc00981bf0c6604643588a0b104a284c4ff8bfd186600a403187ed01fe04f413b8615081e003a09ec6b1104a27fc0148bfd1866207c3ed87111426206452d88230196046435f86bd06a6003c25e81bb0279018e35580630dba04ec0f2895f02e603f20dfc85b00fe217a014c1190ce619b416e85591415003e509899b07120d0c4ff8bfd0196046416c84ab070600a416e800f03a61c1438c813d01fe06fc46181c3103e296451a849b096211aa0e1c1191ab21ad4235842708fe00ea0dfcc9d0d6104f608c869b027a350a014ca1313360e3c14b838913fe2ff438887ed0f92032c08c82d909560e0c33882b70d62282c24d8819103e208c2cc8a5b0fb612c4009813b01fe0d5437b83bf0132025c35e8615080e00a20ddc7ed17fa04642558405081e06dc35f835306aa1bdc4cd838f0132025c014c1bb03b60354012802883770b24166871509fa15bc16d8114836f09dc30a40cb823216442a48d910d3219c4403881310122ccc51289ff143e032c0228c330c7906d608c85630d32204c4ff8bfd1012287c4038a5b144a15742e485d70b8612cc00984670c66074c0ed81d7095612940d681e50b5e217432f86dd0c1203fc34d82c505ae1afc5ed86bd06aa1dcc25b857b1a0906b608c83a712ba258423f897100fe119c1fa85910d32201c4048a250fb207942d783a9158a0eb20bfc92f02df012c153415f83ba08b43ab874a823f144c07f403d9356244c1f08a3e802312c4206863310ce1ff40088935007a16346fc8769023e01440848919094a083c2ff89ba823f1ff40088935007a219c34f840d096a0b64319811f05422e7c3588825103e284c4ff8a5913c60e3c3ad817f03361bdc07f411f8ffa37e42778de7049225f41e787d6807b1a7c25a81190d32282c40485c30baa287c3598cdb17061324028860b009625f418d83cf034a057c3eb4011807a004408f403d836a00f407f87b100a100461a580ff0022207c52c84b102fd00461a580ff00220d1c20782cb0d42046443389690d66336c25d84b902de05fc4038813182204f44ff8309037e1d720bfc1190c661a6403e817e823f103c16586a116220aa43b78a0f1406304440f88090d6612ec25c8309060a318c13d81c3045a01f43af8552800700f409b896900062c4408f8a0f103e32fa01ec03d0ff9000e09b86a1023218cc4338969069603fc008816f0006201c0d6416f80221ff4165863301aa2ccc2528df9018226ea008c4ab023218cc4338969054212c428482e7094a37e40bb89ba80070d1c1a480030dea0774065874b0e9a1c344cd8708800730441a383490596000c0dd80110611047e25586a1162212c4507881f0d66283421687aa802312ac37d811f0e6e1ce439a871f13420a8c5f984a5002100f61c1803d02de246201ec11905b218cc4338969036a03fc09c8a4f0d3212c40d082491bf213bc45d8de7007906d635081190c66219c4b48169035b01f434c84b102ff06846fc81778a26295a0b7ca231299057e0278666816302c432d407385e60ad40b1807281e7057c02840f18dd2289a06dc81f1d5d01ee374807a813b0f0404e40ad8bca17ac4ee40ab81ba136c6c140a789ca03ca052c9ff0a0d027627b806d193100e62738050806b) (ReplayFast.packedGroup 6 0x1e5c3a880a70002036413f82df0ce219cc44886b10af611bc4d08639071d029e4ae885b10ca18fc5994063804203fc011802f12260dcc420402f818626d4042802300ee00cc01080ff12ba216c174806303da00bc00c8593155227ec5e1804d00a203241a1804b0c16302440b80690de609b411180a702dd00be0f685ab0dba17bc0f286c710ba071424c83d3001600bc10b8220818719e4019408780960142042ca3b0065008e03b80330aaa008407f895d10b60e0c49780870dba1b6400c89b514761a842c9868905962d0c284807d1b22201c40988090b8e174c6088a1313fe287c1298c6916222ae41a38023139a1eac25c84bb0e3a0c242a8815e80ef12bc2c2802101fe05dc12e4063806619e4031405586460142019c03300aa006401080ff1122399c04a808480ab00cc02a8063804203fc042889080ab26bc01987c1007b165c08c82ad0d3100de1728e2d05b900ce44889af006626d40bf89b5004203fc4ae885b003200dc12d84b10db20c9451a8813007a0d0c36d89a900a21bac0d685fb035601946bb883c807b008407f86d914a605ea01bc9b5004203fc1c18153010d00ce4d7802101fe0e0c355800f064a00cc00c84750a8a00dc49786a108ca31640bb817a806f1aac00783250706151400c88f504ae00dc18780551ac200f42f440558032003c47a802101fe257442d80511422244c12b83110e560f7c0618628807b13cc0fc4037801e23d412b802101fe257442d86db06e60dd41bb8913142201440fc86470c1606ac03284e509e601542f48247102d00ce4d7800f064a008407f84b10db9008609e8037135e00840078033070604f435586b9006e00844d7800f064a1bb43778687155a1f145a488190b1a166452d898108ce05ec06383e10f360ffc0178817117612444898505191100de03b8063027a00dc51d869b0d0e0f4416b803c80ef216c4ae813d006e018c34d83510962268c01ec4a5007a3162031c077006e12c40314077827a00dc51d869b06a60b5c2528c59122600f430988311056284c50f838716aa2c1c14b829900a2170c09d81ed0b6e0d82031c01910b6257409e80371476155403b812d1226032c0908063030a1e3c0b241858d361a1c50f86b30e8220c450981658712149c1c340638032216c4ae813d006e28ec2aa8077025a244c065812103ca07b42f7813b0b561a6c343834306aa018c468898500a21f442528195071e31643c6878f08ce296c50f865f170618246d1412190b6257409e8037147616ac34d868702ca0d0c1a583550dee24bc468875b0ede283c52d881f160e1acc2e189c9096e31640bd8b830d7a119c02886090cbe064c0904165947604f401b895d10b605943c781391975059642d895d027a00dc51d85ab0d0e0e241c38b550322141c14b89ff0476119c62c41398b96176c34d878d0f1e296c5018a1f0d261d6c35984b70f51032e00c8a3b027a00dc2aa869b0d0e257442d819b01960e24516878d0f1e296c5018a1f0d7e1a4c35985b3096e10b43a0875b0f51032e4898343069624bc0658051027217bc0f681e500c504e6028813d006e066c049895d0b561a6c343829f071e1e343c78c5902f6296c50f8467160e1acc4d685c3096e1af4304865f02430ac44af8ed10446048c28a818a819704f401b819b0126216c4ae8a3b05b21ae409b80d3094a316401e846701960a7c1c787710f1e07540e78a03143e360c5fe8b07170633a421689c4819716ac2f781ed03ca1b1c32f883904d208dc54940778032216c4ae813d006e28ec16c85550d361a1c34c8a0b02ca201c4098809019604e42e18a25142627fc39f8a1f17fa1acc014807703360e3c3548297053e025c1a181ed00c601440698b83166604fc25984a518b216fc1668121007a080c39b40639082012c22f40298d0e1a6c50586991012287c359842d102627fc0c283550dee1c34014875b0f861f9455d8063032a137a0c2c69b0d0e1a644048a1f0d66204c4ff8a13100e296c354874116aa06442834033870604f435586b9064a1bb431986ef006604ea0b2c69b0d0e1a644048a1f0d66201c52d835111b21d02096c69b0d0e0d4405b882510622c1c35986bf0d2610b43a085b3096e0594292812d0f55059634d868706a21afc164884d038215dc3d340b786a2284c4ff8781166a0e2450a8b6710a2213404d80b70046059413981b90ec106061a8869b0d0e2cd46cb8a690f1904f601b813d156a23d44da8181012a00643438de1135e165c51a81d70ba2071c08982e2827b04f402889b50302025400c868712ba216c33e85291ba223d40ca80d30b2e05a612781b4827b04f449789b504b6060404a80190d0e13d433c8dd103f2165c47a8699102627fc0d9816900da1e0c379804f04460e320b4c13d125e26d412d81810706025400c84f503f223d40c286871ba2165c34c8813142606dc305895d10b617a4247834102d106de09e892f1b4235820d6c32909f506164da813d125e378401089af146a204c4ff81850366216c4ae8297035a0a8c12d8783107a133406481b5946a204c4ff8a130d862ff468882e48367096c01081cd03be07ac1d281b300a2049c18a823304b2088c0ad41b385b2034c17241ad868208dc30f81df02d1061616c8de100420a5c09e892f136a0e0c51586eb0c3e034c66241819bc211720bfc4b10129))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4028419b89f201420ccc31d00a1064e19b805083230cbc02840e381c60142036c06d00a1062e27b8050825304a40284123824601420a4c14900a1049e0938050830b1ae429141838d720e020bfc6b90a3d05de35c863082df1ae429040ff8daa03fa0b4c6cd01fd059636880fe82bf1b3c07f41538da603fa09fc51701fd04f637080fe82770dd407f413986ee03fa090c36d01fd04561b580fe82270de407f410986f603fa082c62b01fd04061b180fe81fb0da407f40f18c4a03fa072c61d01fd036631080fe81971b2c07f40c786e603fa061c6df01fd030631d835a815b0b240ce40a580fe03c204cc3a71431025e34d86be811b0b0c487408591920aea03cc1e50e9101de2aa80ac8097223c71140138966004a023c9990001010e0238000807700044a3402992a6025400c4021922e242a00ec22300a10046275848c801f143c07f40038956000433f84ab000204641c1801d00a2000c008800f03ae00f401d84b109de01e425984a5131a270439e807e802312c400e8051095600042778011126a000c1c180430c6601e44e9802101fe316c02580fc80430084001807705320a7c14b8383008601e44e9863312d2219c00e84ab02321bdc34d80290eb616343b78a0f14b6207c4d68b0717b612dc2e184b30d7a261c304833a8043000c03b8299053e0a5c1c1804300f2274c4b48867003a046404283890322141c50189ff10120082042c077052e0e0c021807913a6000c08c879114262964010c699096600842c6898701fe119c11d40778706010c03c89d312d2219c0018077070e1e3c50f802101fe04e458340778706010c03c89d3002224d44b488670006007402884ab0232023403b875b0ede283c5018a5b103e2024042408d8706010c03c89d312d2000c00e84ab02321e343c7879114b6287c52c80858d3212cc25280210b1a261c4dd80ff1ab6119c4d68b0717b61a6c01384b70b86257c35240778c6612ac00084ef10ce0e3c0cd899b0dee27cc07f8c5b1232012e114842113e9010e252800313a20a844b48867003a12ac0008119137619ec4e982e71bf2010c04b80fe80872d1c68e809906a60d54412819b014900464b48867000612ac0008119004203fc431834b0d3200444e88b470cf60662008c003096212944dd84ab004203fc16b8919004e257c0088a76804f041428a8492804312944dd84b3130e12c425580010cf6025c4e94003896212ac0008003004e01da001c4ab000203fc00184b1004219ec00784ab00020464439897510c612cc51a8699094a263401d85910119008600e805109560004001800f096213bc013893b0096182c021818300422032001c4b1003a0144255800109de009c4e9800313a20794042801192d2219c07f811910c60d2c34c84b300261634233823b018627fc0898a2e8007007402884ab000213bc0088003010b24d4025860b12fa060c3eb802180d21e1c1028222803b12ac00080850042129400e40218956000433d808512d2219c0ca80d10956274c25884b3094a004c4dd809701fe00844128b0719d22e0c5ed842d0f521d6c507879107120e3c14f89a48043284c4ff8389071e0b945fe835503aa008204ccd1d0542298204bc00112d2219c06081770a122742042c00f032a12ac0008119010a129455d84b30962004c2cb8591004e00ec046c07f1381021600780d1095600041c184b30962129400980850542292c01d807f00f22702042c4b300261294258800f032a0344255800102320e0c042803b00f22704439897500ee01fc07f859105ae2ccc3548699059a0b3c13a8355102626144ff871101320b9408a81db09f90216258819501a212ac000802700ee021407f4027895619ec000401d9c3a26ec01389d10cf6274c258896910ce0654068811908ce01fc06080ff0d360b5c0f285af011a1dc41c7878d0f1e1e4452d8a03143e360c3968bfd05be2c1c5c182cd0b7e1bd435e801d0a0a2e5c08a408d81fe065406183550f621a6c09b8119070609d44c28093012e0264063882510622c1c5c18bdb03ea170c21685bf0fce197c35e85b10c62141404681b10a7d031e06889ff0e221cfc5fe8115028a04fc08084d11519030e08c8389142608ea013c67b13a625a44338109123212cc009867b13a60e0c01389ce810b0464007859712ea21cc0b440778cfe12cc2528013010a274c4dd80770183144c12686dd11c2112c053c4e10919021623d800f12ea21cc4e0844702ee0f642c880a713ba02145548807102620245128a1313fe1f644c78bfd085209dc31c8d1113360e3a053c513049a1b74470844b09c2269a042c5490b22003c4398975023227745548a4903a6076c4038813144a284c4ff898f0afa2ff413b87730ab60c1a03bc0c10075019e00084ab0046020a031c6d901fd010e07580e51019010606c80cd138900ce2318d14805f010402184251085008e25380008043347c2a640019cce00cc01080ff004600bc4898373000216ac36e8bf704521b444af850f093220f2000c02101fe008c0178913018626d403b895d10b600642848001082e018c105862d1a4e1c9412a85130a6e145c299809100ce02cc02c824480c7008c01789130042317407f4001810a030c4da80771552202450f8cbf102627fc5098807144a216c4ae85090b2600bc344806300a236bc5c189cb0f52) (ReplayFast.packedGroup 6 0x248a11cc3a1028e04fc0b24235844e06520f5c13f028d076608f8164832b0364061815e82df03f409e83a082d708cc187416793a6227433f876a828b12c444e404b8232274c34c881313fe05044398167009610cc59e889c8097254c0eb82b500960b2c164893b0f5a247c69f835d041622741cc84b1086d012e4a981d302321a6440989ff12ea21cc16f889d01a2371c3d081d70096046434c881313fe0b7c0a289b501920ad44038a5b144a3044510897510e605bc0ca80bb00d603cc1cc806502d506560eb804b056a07344c68119030a16bc10f81fd032a068c1cc834306ce213448f419583fa2634563820d0a9215f425083dc82df012c52d8c1112ea21cc1d1839b033a05ae1a18171163224ea0a2c4ab113905060a081451202000c44e409b85961a9c1a58a1313fe1e246e7838718d2291c580809b04e1051633d804682831a0c02340a186a2013203bc00d000a1984260816f0195005e04a8555001a005c4da807701b2011c4a984a9011a263203bc095002e15540068077008e254c37481eb047101de04a8017136a003404e81eb195d005e04a84eb09c2269c30d823b012a13ac27089a70c36003400b89530b4a125a00bc383012a1a1c27584e1134e186c2d2830d123e0d4400b8297070e1e4452c8699189605ac4e04017801a197429c865e801b132404a86330b86003400b814310e625d403b85fd13a608d40508953008e02ec0868195028201fc17a41418d0e164452486990d522aec0e881d910260d4c1aa829f04961cfc3818141028a02e437e40a1814208d604a8143131a059e259889c828700342e184c90d361abc40f8a59162a059c0a1867f0026006c2cc88968463004c0864167828602ec00685c309921a6c357881f14b22c5400b843d012a19fc05081670b222534109c10d03e3000c341847682cf01fc0b381c7929205ae252810c82cf01fc2e1848d061a04340ca84a5196e2452050c467002e1ba40504143801a170c264869b0d5e207c52c8b15002e10f40b586e90caa10f400680170b86132434d86af103e296458a816b070602545e58633046a059c2ef830b0286235c140830d083505ae01d84a9093a05ac4a18de90bbe011a0b5c58d08ce005402380fb128a25242c88936802b177c00a4017801a138400b86e902c307bc01d401789c2005c021c2290b09005e0d484e1098200342e18095002e0c9401d89b511222444583817b104a0d7c4ff8a1507fa244a00bc00d09c2010c04a81ef0956227414d823110fd00062558000801b02540b0816b09821384006800103e21f72006c09d02c200340b584c109c202540e38467055e005c002416b82c21944325800d08ce027456f416182c20034233809d0cc6119c04e81bf027e05ac0a941618b5e003200bc437022a084a00acc3f11f2005c00a83af07f100365f5843d001a177c11f823d11f2058211ec43d001a177c11f823d013a13840298d8c847b00342ef843d0c9e03c406c83e517d608f411fc98109c237a211ec5df087a08f40b0c1c502c108f604e84c109c200ec21b8004801b00343a7800d002638aa11cc2391319014e08f8168801b138421e823d061623e40068017002a37a40e2805281030f940e28080847b025421e83330b76027411e898d03120f940e284a3138108f62dd85c30fc2207c52c823b0d12050c34c423b813a0622109c6e90a62084c21b4239895226d211ac6e905b22fac05a4231838e088a114cc59175107c632786510b761934325843d0b86132435a8825142607c40c68e0102c907be255810c838f10f42dd80950452071c0f7803109d107c6254800509822b7c6f441ef8bde071c04a85bb0c9a10f42e184c90422138402e87fd174e1f742558047044a036435a85911411071e2f786510b76193432582d9087a025431981f104620a4411682110986138402e8d65174e1f7425580471066221c06c84a9017e1d3c44181ef038d08c60f8821e845b10dc19a42298d020cca0f8c1f1066604920c8c06b03220e8a113c121022a0242111c5af08ce1ba453541898b4a05a40af852d03121fa2110c683007508662d2820f043d084e0788152842312344a24177924e0d941c8846d02ee198a0c3c1870ea505ce33d817282ff1eec0bf8a56840b168c1304203823e124a0ffc11f0a8107e6032805081ef141407b89bc83ef019407941f58cca150c0d2857483d7168c26741dd818e057a0eac0bb090d073e06381b110e20c3a0d8c0c701fd05fe0c3817e82970b9416e80df059a2712047c05908d201940594057810e015c18883150516052c047806d035a06c4028414b8352131c0a58d9b001d015e0438123024e04a402782f31002015c0348205012206ac23480b283970f8413184910a5e14dc0ac41c7862a0c44145841f027202440278a36838b047c24841c3827e02420e0c541015e069404840338b5e119c048895f00b200cc20041bf92be33b20ddc30b0abd06e62d28580836f03c40af41b588ce14d42d7853d02fa003c4af8b73121106c60d5823e81f3204c40489ff143e03e209bc1370361056e09b832080eb04dc03a4131826e04c2099c137026501460ad805082b305640284049809201420d2c1a500a106ae0d58050836713d402841ad89e601420d4c4e500a1068e0d1805080cb0194028406980d20142075c0eb00a103a60748050833b)) (q (ReplayFast.packedGroup 6 0x28604380a081af1a6440989ff1d3e20243ec83ad1996202c5058d1109b2230a058c5cd0b2e2a4440487d9075a287c40989ff100e28840178e9f19960adc5448d111185018e00388850162044c031809d12a6006425580d70075044e08e867b023a02c40038953051204b400c80d78d06212c06d88e8816302c4003811d01ae018c04e89530286006206bc11d0176035c144811f0382044c0b24109821214ea06bc885000e241c0a780d700c602744a981570031035e08e867b029e04744838885000e254c0ab80d712a1055e346893f096615aa0a7c15700c602740a7801882af047433d811d120e02c4003814f12a204e44a980bb08f21a8c06c853508ce06940df414f800e02c44a9811d0287165c21a8138827712ac01d41398d0623a209bc597003100d608f8053006a0592075c67b007502c605889530cf60472058c11d0d0602c206bc12d13d102c6003884b127e23a405880db12a22a2c020809d0b1a16442cc80d901ae250a020c1190081036e2e6859706b2074c0ed83b4818f082c0ab40b1823a001c44280b112a2036c00940b1910a23a408c85cd1522202450f8a0d124602c42598057128502c608380870176113c06380b10622024409380650356200407580f2823b2e9c01d40418d320474404841d143e074c0ed8b831022271402082cf166503363468d071786047459f8809019a287c6888b8310221ea2053c2251106028e35082b68023119c008844b014e14f2008c00f0022028a08ec4dd0bae202a051c53508ce05f409b800f01460474072821112120ae4221412d823e080c225812d042213840c38541015e04da096c0e500a504760dd82bf042103ee041889c81b702ec04e853508ce06940d5853d0122003c07881bb0abe0ae44a240d5813a119c0028547027e003c0d6800d091a03942af40d1809202860a780b1012100d614981390121001e36b8006806704ec0db40098186081411a40078492274c0b580330d3600d406a8259000e12041ae80b704760b0c374822305ee0a4404483fd0011001e12c88970492274c01980d502d623ec003883b0142283c06d808c816f0d7446485e31a6210da050c9d1000e05ac47d8035112e034406a8119126a20ec1658a03166620243b489cf034100d6019824913a605ac47d80071232028401a80d5112e3104507881f042a2c1c2e1808c806b00cc48c80a102d623ec164824913a61a6c003811901aa225c0688c4117861dbc50784a51442304452d881f137600d458389350b86232404687691c9a0d0c41f40a18492274c0b588fb023225a4433894d01f6146c23d8699016e02840c088251d7100ce0198257129a04f4096808181fa2efc21b40338492274c48c8257129a04f408e808104a602341118467028616ec0788333086e00cc09f854284a7098448c411d84ae253409e824913a60984040808d0446050c18582b901e2047421b82528103095c4a68261022e02044c3426182d623ec1308a1514062024164811913a22ccc6fc8769112e033c0d04261800e05ac47d80d1112d09560a1853c847b04f4035812d81fa08e2003c6d7025a05ac47d8007112e000c4a6806b0ffa02ec11e86e9039508f60b588fb0492274c34d811913a2085440c881f14b629640d08b150476004c2c6899e842b092430089d2825b225c2588897025a1ff20e5c5350025045e16185a5022d04b60b588fb0006253405d806b027a08542a04117827a08f2050c12d014102160a78090800f1b5c0b588fb04aa2534030806b0bc602144d780bb0492274c003894d027a1a6c374806b00c205ac47d834304c224d416581cb1232045c49341cb912e274412489d30d3605ac47d82e9087e12944dd83ab1bf21eec3bc81ca84c301841308170810b2534035826c800f05ac47d8255129a018403582e1129a01840428007123103560098896810b05ac47d824913a625340358085126a09c44d780bb04ce0d0c35082cb12d2219c44b84a5137639342a0876f0a0a28bc16e8bfd14a203546fb4271929a09b612489d302d611c447d4267868609244e9816b11f61a841658061044e045e03281f901e6045c064830518260b7a042c94d00d60212130c06503f203cc094812701d60bcc3eb4085810a253212fc165073e04fc155425b800604640268d0715760d341a7880f1c66321a12cc94d04af05ac47d82558006225a129c00f0a8109461f08587129e26243298baa80a304a40fc805102e2097c189424b8252092c0ce8758842b047c10a424f823e167a126c22702c9092e0b6812903f2048a124c67b0ff9091e0188319070908fe161819080ef01dc2a3406d831601b407941238eb2048c048405b8306169c02d423d81b2198c2368234847727445cf8464837b17cc0d1819d055606f20e2c19d012106c60d78ca6804f009c55b416b8d061ff20abc11305f1015602a80c703620c3c32982f8816304e4058414f827605aa067c3e1038902c604381230621026e06788130162050404d886712d20c3405b89188163033c4a680b1047625244a984a10129033e067894d02321a642cc8943126e071a058c9370162033e001810c8137202450f8b070b86204c30d8aad029e026c4278157108d026e319809b124a02dc18689048163186c20b894d0476254c04a85e1019e1694058423b927e212c4048a1f102627fc07c87990faa) (ReplayFast.packedGroup 6 0x221c4198a0f1cca1e4440f84d5099627cc4bf4081800e002c002803d002213fa005c00b004303ac253800480170014258889d009a0014003800b0102166444585910041020e107858913d9008600c84a10042224a040c023003207942568083110e20cc04080411505020623d8a831066221c2e181190d32201c4098809086627fc50f81cd105e0dc435080811105020e23d8a8302321c1c34c880b1416076c40484d5099619b434e809919b90206043826f00ca0282005c04d000a002c00340118d06399a005c6330a8a008c23d8a831066221c2cb85cd02320104383869908fe282c6ba80110016076c407869f0d3a135444088830e42026422c81dc809b22142588004804303641f540118232165c54882b71aea013440988090d3e1a7426a834f1426287c010400b8e0e076c0e9811905961a845068819104a304450989ff18d2067c16f80e1017a02e42a54005800e004409e8005012a006404083310326223c18f803f001610dc1c9808b0f7e13fa005c0050cf60044041813d047204f4113800b02f5020e0418004810304f40d882270101022e082815e810304f4063815e80ef04f406081eb017d018e0fc80f501e5016609b8006800b0044002813d00c62274252805880c70044002813d044e018c4e084a501f5018e08f80a7113901660ec89c0801f0ad4031400b823e029a002c011000a002c040805902dd002e0028011027a002c00c82c305ee03c4059809302a5002e0028011027a001c005800f00ee022c0d381470486059409e811f104e1a0c02e408b800e165c0028011027a0e841ce8297028e056c09f81530c12190c3fa8a1f118e091a03bc155040e028c01f400f8b2e04f4045800f056a18ba005c13d001601660a3813f0181002e03583a0800b002c0088227035e04f454c8004807f00fc47340058016004411381af027a001c00c85970b9a02bc00284c908aa1ad441087210c8218240b4400f886a13fa005c011044e06bc0908147022a03f40808007027a047c00780cd026602c403b81b102b617642cb800b00b2335c21740598d42346a005c1af028e2acc02e810b01ce091473b83e908d201640058430816303340088227027a06c4065800f023e048407e81010686001c01880d101aa006423680b1057e06ec6fa885711e5035606a84fe81a30044113813d036200c407e8101000e034400c887f01ab2f5c051803e81a30484113813d08da0afc0dd8848819b0044113813d023e06bc066817b0176158400940cd8022089c09e8121028e047c0d78007019a01de00c846d00ed03360d88061028e06442cb843510fd031e1ce839b034e114a060c13d02c902fe0358199073d02ce07882228017151c059821d0b4e13ac10b800b00e902c6236800f01960afc0dd8802814f0d7c0094093823e0912031c06b00c20e7a029c11f027a0d7c1264035826a058c1374011806a19ec0318011006a00ce001812e802300d4541800700c600d444e80331102004401e843507ea00642c680d9041e160a008ca831066221c02980db008200642c88599013a0c34008888a80a7221c029830102ba029c445801901aa16bc23381e5013a0074078866280a702ec441806f010e028403280928067227401a847b00c600cc060812e806700d45418063113a20cc4438035000e031c00c80bf013a220c0588041025a164401980528163001c031889d110e20cc0638019013a02fc01a80bb00de02c442e81b5090d02c64198887113a018c00380c7017e220c0588034818f1a342e6859708fe0adc6ba8a1104b60134213869f0d3a0a8c14e886081830ba40038e3b0ede28840178a0f103e1e443ba8a1703ae17644f988110d6a1ac473e86910d3e109c3d588e30f2e065c0a1405380320f8c02980c101b206e2060c68d05d2164434c8807144200bc02084a312ad014e4b0885f13061664066403388ce03640298033031205a422085348163021c05d806f090e38d40508093835603ca01ac03b0956020c01a4055801e150a01ac063007612ac0038035003e03ec43f84a90e9e044c08f80c1044a34f406381091cee024455b809308d2173c02c801901620a842a485910956089407d84a90bb220cc443801d00aa14fc44184c90f2a1a841fb8767103e32141dd83bd08fa116c0e88677187a1eca060c4ab01f6176444080c100320274233811d000a14f414b818d09923232060c68d04f102c626d80070a921764150858f0b161d9c40c8825103e20845128a130fb61c842b48d350776182406080ff07b20d0c2be838b1c82063c4b7405381b2072201ac03b0956044c08f80fb006a00640f2809d009f0474114403580c600ec2558007022600d411280fb0c66014c0928109018e013c04880b100920074032872b04de099407480e302c616f44028849020e06b409a81f8816312ac07d82250b9a165c26d86b50452206440f80590b9e28943ed821d0a9215a40fe83b30afa0f641fd4053895620cc06b887e806b00ec25580fb1066221c08f88810d1a02c400c80bf013a220c01a805302ca024c30480d9068616442a48699100e20245128a1f0af6080406886a9031e26e2068c1ab01aa08a2058c4ab11021a34419888701f6165c0588a11045e21fc11480d11105050e0c7871a823b119c12a88b6822723b424e803a81a303440d581e9011d035e2cb85cd01ad))) (q (q (ReplayFast.packedGroup 6 0xad403580610dd200a4236806510b2018a018c017000600cc01d8045009a181c07180e90062205a01ac0030066224401f8005004a26d4022803b00d6005c030895d10b61a1c003892f006a23d404c80f9141a006458a84b3103214ac2c68591130205ec52d8343006d00d60018033112200fc01289b50076005c15a804500d6018442d8005008e013430381251366016407180e90732009c5fa88170412132401e828f043e00d402d403f8066000c01289b50076170c23a808d18b100960228003006600ec035801700c2001404a86e7036605344bd89b300b20c94007891306520d0458a883d100e092c2528bdf1442296c49789ab030610fc2e2873b0a1a0224012844d0a8500ce00281ef008a01ac00b80610066006446586e9074500d600b8049056a181c09285e301c6249c1b38065006a07e2019c033007d00c600b803100e50116025800300ae26d44ae885b008a001c02e88f5008216442cc80591302029412e405d800a012c0018057136a1a6c0228687000e017437482b71365015e02280170006012c44780950dce053402c8325122624445e1404b808a005c0258031007e136c03f84ab00ae005c15a80050d3600c434380070b9a127435788931032296c0428343073210dc0d7816d11060d5c1fe8880810b1a6c5f385a7006d01fe001822880af00643c9822d0526088a025c4ab000600fc11480450096006400b8007110e20cc43f847100821644088404b800e165c0028ce5000d0116002800302c100a60b882bc8007000c00380290006001c2cb86830c6e001433d804a8067001c014cdc50009009e00380050d0e2a444078721100e296c51285970b9a1a6c00b85490c1e293c04f8c0e800700a4002808500320254086809b0006009c10989e8804f0014086809503e201fc09c893f000e164400286870a922c544038a25008a005c02080f900ae248a001c005010a0434019801900520214002809b038e005c0018125004d000e002810d012a022c00184768117001c03f85910a9216bc23380050d0e005c0f2893f109623a402086990176201c07c8a2514b6248c043808b0686155c05183d90afa07f417f86050206041c1d8408b800a1a1c34d8017012e1b0430485050a7e0074105808a814712441fc850d121102860f2885d023a0ae4185850d0421026e00280850461022e1b782330529021600c86e9002e079400280290d361a1c042808d044604742e186090a0a0c0c35e4085810a1a0c009887e810b00a400c86e9000e004c44585991066221c0028017000e2c5402080f90176003c030806b110601bc0fb81708053006400281410052025444e8e19012a005c3748467011a00342fe853d0a1a0bd2027c09104660c4a01ec2090729005e002803d002e18cc02c81e1000d00f601e804f14da00fc027814480f712c4443404f8cfa00f601e84fe807f12ac07d403d800e00f400b40378d3604ac35f40258c121aec4228588802f0064012803f0dd2005c16c803701690136374823e807f005c11080378956009401f86e9002e0b6405a8025007e001c01b80050dd20b0c556881914b61a1c34d847b0952222c11186090d7a1414027403f821a001201bc01714de12ac07d80258962005c25386831121008652d8a210e7603dc522401789fe008400b8007000a075c01b8565155a209400c89ff16ce00940eb8b11103a00fc2408880806f005c0108005028200a400c80fb000e20742598775142e075c04a898d000e02342e1800d15fe01ea012c005000e159404d8aad104a27fc0eb83d70c6a0b941d9803b0192121c27584e10421008627f80170116006400381d7000a07cc41289ff16ce12b4258856512b20214010401789fe005c0268037000e001400c8aad104a27fc2b28a470836009437f8012804b20cc0124037800e0014556882513fe075c0868b3d07ae0b9401d83b301920752012c0070bb2075c0028aad103e1f6c73e882513fe0f5c1728025090600da026c005002e001c55684ad0962075c41289ff16ce159400c804d1102021637f888a802305fc0088a56802f0064042808b01f6001c00b8095000a05044a9807b1c31022e00c81730289021600c80050282021404a80fb12a61ba40358095095626d405d81ca810b001c2c88019000a075c0268a490b86012c0c986e50d6e066c733404d800a0086258810c802300e42628158800b0044002400b912203b4303400981fa0ad44648acf09022ca41cc8179039e13140628130800b0014258808b0042002c0028007009a135c43f8085003220cc44384ad111600242c88040810b04646ba404d811600840058007009a030c00c887f056a021404c8882810b01840808085073102663508119056d021603081a3033a0212049c0c9145e01ba045c0050962022c33d889c8117399c002400981b2232c004404d80c20ad402640218042004600880048043008427f408183460712010c081000e0084005800501160164049408b8116024e21a81448117166406c819502420b1c0048754810703641618008810305cc003803d003100860028011004101361cd83a3033a089a010c005000e008427f83f5028900863e98004801700840058005000e020400c804d028a00442ec808b0126020c6cc84fe8127220400188e48107036404184b110fe222c2cc8434811713fc0018e3b0592) (ReplayFast.packedGroup 6 0x196c0d481ad01ca2122004c00300122212006c09d006200fc23388b703ea04fc2ba400b800600e2004c0070275000e0018020800b01cc00c8015008d000e012800500520194001800700160034004801d09b604f45548809143e02ac55c887f11ce127c08081d911ed002600e85930c66224447a80d317862ccc48986710596119449785d50011003600c8003000e0074008801307ce0e0c006829b00ca119c019813d001602cc046804b086e00f403a854303f6070a006c03f00ca119c09e80b3011a0b0c21b800d00aa003a008c065136602cc21b80108027019402940038026000c00e85931265004e001869b00ca0064233803f17b6206452d8037003a1ba4347853d0a8e14140d382c718ea198a001c01d000e019400584c909b6224447a80d3000626cc2c98b8f16662f0c2ea82cb122602dc497400380ca119c374803f0026006c0bd878b0436000c16388b68027007401f80650dd2119c2a383f9034e0f9c1638deb0f1601dc001400b8052002c002400f916e01dc02288f2801701941c184ff001e004c005829b003a1a24035823d0d3600b400c85930baa183c6418b0708aa206452d88990d79002e0058013804e003e035800f0016005c0098018802f00741c185930baa2e3c09e804e80270e0c14d806b08ce1ba42a3400b803a1a2403580110032164c2ea8b8f1416202c00586710d421324599892f01920162008c08d08ce1ba40068546801f0074035803300322aa44038813101e28846088a2514b627fc3908471003a00bc03580330032164c3448383001e1a6c3078a4f0d7a0ea40ba80110b860a92008c07300d6003c0088035002e004c015403380620232016c01d0022023427486e9058601140bb83a0804f018400882b500e6087c160820b124e02042f14013803a004415a807302da004c0838217146d007600e8051003a009c0328040804f001c0b0801d803a009c107806300b62a8c1f18aa500d2012405440278e6600760128029004e13fc00e8005040e019401680071ac900b60168e3d00ba38f4507881f09b603745e1870b19d22e0c2c5805f095200cc1d387b70f510176507881f09b6037438587cf0766170c038402d80c6001c4ae885b0076045c00c802d0baa043c2cd8981122228543b78a21049e0972016c0070076017421b813d005a24bc4888891146213240ff817a808f00c40234027800a13fc00e802700de1a6c72a8be480df001c2c2402789fe0074103869b004e395440d4027800e244434d80631226224450a817b004e1dba016c4370059014600382290075007600e8021800e010a00ec06500420074020c0070076033c413401d80ca008402e801d00c6001c1c1813d010600140058019001e13fc02780411225013e14d81ff104d0106003892f1122046c0bd88191442093a007c13d056a003c04782268043008401cc00702c10086003806500d600e427f80211ac900e600380391ac90086031802100321ba4233808d001a2222010c0630082001434d84710baa12ac41386b11106008440c4041800e26d449788910d360d5c25289ab07c2262201cc065033200e40208063000a1a6c27f8251104d010600389b511ea1a6c031800704a2097201cc06b0706001c02882b500720104002804f00de079c41e404f833206a4027405d820a0172015c02f122600ac4974065800e399a028c06100e60ad413780650025013e0948051033a068c0b8804e808f011c0a8826e80bb083402e402d827a0404464825e802b00b400c4003802a000a002c00502cd01de24c800280e707b400140718ff6000a037c785000501b600280ac80d31f1c00140638b42000a02ec9ef0005016e51f800280b3374c001405780f2000a026c6c70005012e1e580028093078c001404791a6000a022c5df0005010619c8002807f16a4001403d8bda000a01cc32d000500d62b98002806700142ce40318bde000a016c5ab000500a63408002804b19e4001401b8786000a00bc3c7000500462d680028017040403b40078cfe000a002c5550007005c0018e67004a001400187d30006002c00384b1095a27b444e883311162c940204005804a19ec00180050d0e002c00380111102227441984a105921a6c25680411126350c00d858d0b22009e52d899e804b000c73380111505002e005800500220432005c00b002f01ec001400b8016004625880028017009457b800500221a3c0038549002e01841c18025006620cc44e8591001621fc15a8699004e03e4404889b110601bc3ec80290062068c0ce809102e208cc18981490bf100a615a8061061608dc135806500e100461158011002e0184001800500660ad410781bd030a1d8c10c830d07be00b40ef8029124e0e5c40282fd018a07e2008c0110cf600ce01288908023000c0028017004a002c448889d110221fc00880c900de024c2b68a308023000c2508893004a22440088878806300a4036803102b1004600b80610006001400885a70346067407785fe806304a44244029831600e44244025894e000a009c06102da048a001c003006600ec0228017000e224401280350062004c2cc8059130200a401bc00d0119004e01980031122009401a8031002e00ec05b803f000a26d4022806b10b6011c5fa84c9005226cc01387df006e004c131817a806f00ec03080f302b201a409388168053)) (q (ReplayFast.packedGroup 2 0x201c512881313fe202450f8cbf1512003454087a90f3e12741ee400d803a2a043d487510e9a3a7c0a582b313ce01b406f8c4310e900160018009000e019c01180010076233c00f800b0936003404e803100e601340f2801500ae0544002865d089209a404380e501e20902006c00b013a00c4233800d007e) (q (ReplayFast.packedGroup 1 0x233c07d801f000a127405588ed101201f4021849b013a0282002c0030012001c0338023000200ec467801f000a12a400e8689110e20cc07d859300fa) (ReplayFast.packedGroup 0 0x29003a000c004800b000e00ec00080670046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459454 : (runProg 6 (evenMask 217) (s2459454,get4 s2459454 0) p2459454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459454 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R Z1870 u108 108),Z2802⟩,⟨⟨(R u7 Z316 7),(R Z3943 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),(R u44 Z2130 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z519,Z4032,Z519,Z519⟩,Z1447,Z2380,Z3324⟩,⟨⟨(R u71 Z745 71),Z4105,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,(R (R Z2641 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1019 84),(R u37 Z1906 37),Z2837⟩,⟨⟨(R u71 Z361 71),Z3961,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1197,(R u60 (R u44 Z2229 44) 60),(R u57 Z3112 57)⟩,⟨⟨(R Z625 u5 5),Z4049,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1531,Z2434,Z3388⟩,⟨⟨Z780,Z4124,Z780,Z780⟩,(R Z1657 u92 92),(R u84 Z2677 84),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z415 65),Z3979,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1225 84),(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨⟨(R Z676 u30 30),Z4066,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1551,(R Z2484 u108 108),Z3469⟩,⟨⟨(R u1 Z823 1),Z4145,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1749,(R (R Z2748 u113 113) u125 125),Z3722⟩⟩,⟨⟨⟨Z284,Z3924,Z284,Z284⟩,Z1119,Z2049,Z2909⟩,⟨⟨Z462,Z4015,Z462,Z462⟩,(R (R Z1312 u28 28) u58 58),Z2356,Z3300⟩,⟨⟨Z705,Z4087,Z705,Z705⟩,Z1582,Z2553,Z3528⟩,⟨⟨(R u84 Z892 84),Z4167,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1799,Z2781,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z947 84),(R u37 Z1879 37),Z2806⟩,⟨⟨(R u71 Z321 71),(R Z3947 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2170,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z541 u76 76),Z4036,(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z1472 u30 30),Z2394,Z3331⟩,⟨⟨(R u71 Z751 71),Z4109,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2645 u123 123),Z3596⟩⟩,⟨⟨⟨Z61,Z3881,Z61,Z61⟩,Z1023,(R u37 Z1911 37),Z2847⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1209 84),(R u60 (R u44 Z2237 44) 60),(R u57 Z3123 57)⟩,⟨⟨Z635,Z4053,Z635,Z635⟩,Z1535,Z2450,Z3427⟩,⟨⟨Z798,Z4130,Z798,Z798⟩,(R u37 (R u1 Z1672 1) 37),Z2685,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1083,(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64)⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,(R u57 Z1239 57),Z2329,Z3247⟩,⟨⟨Z680,Z4071,Z680,Z680⟩,Z1556,(R u57 Z2490 57),Z3475⟩,⟨⟨(R u65 Z849 65),Z4149,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1753,Z2758,Z3753⟩⟩,⟨⟨⟨Z290,Z3928,Z290,Z290⟩,Z1125,Z2055,(R u57 Z2920 57)⟩,⟨⟨Z483,Z4019,Z483,Z483⟩,Z1341,Z2365,Z3310⟩,⟨⟨(R u7 Z714 7),Z4091,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1586,(R Z2562 u58 58),Z3546⟩,⟨(R u84 Z901 84),Z1818,Z2788,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3951 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z3011 57)⟩,⟨⟨(R u44 Z553 44),Z4040,(R u44 Z553 44),(R u44 Z553 44)⟩,(R (R Z1496 u89 89) u125 125),Z2412,Z3339⟩,⟨⟨Z764,Z4114,Z764,Z764⟩,Z1634,(R u60 Z2649 60),Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1050,(R u101 Z1932 101),Z2858⟩,⟨⟨(R u71 Z370 71),Z3970,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1215 84),(R u60 (R u44 Z2242 44) 60),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4057,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1539,Z2465,Z3439⟩,⟨⟨(R Z805 u76 76),Z4135,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2700,Z3689⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3912,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1100 u30 30),(R u101 (R u71 Z1999 71) 101),Z2889⟩,⟨⟨Z452,Z4006,Z452,Z452⟩,(R u57 Z1248 57),Z2339,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z688,Z4075,Z688,Z688⟩,Z1560,(R u57 Z2503 57),Z3501⟩,⟨⟨Z871,Z4154,Z871,Z871⟩,Z1758,Z2766,Z3757⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3932,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1132 7),Z2060,(R u57 Z2925 57)⟩,⟨⟨(R Z487 u76 76),Z4023,(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1365 u28 28),Z2369,(R Z3315 u124 124)⟩,⟨⟨(R u7 Z722 7),Z4095,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1591,(R Z2567 u58 58),Z3564⟩,⟨(R u84 Z905 84),Z1845,Z2793,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1002 84),(R u101 Z1898 101),Z2832⟩,⟨⟨(R u7 Z340 7),(R Z3955 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1184,(R (R Z2222 u105 105) u123 123),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z602,Z4044,Z602,Z602⟩,Z1527,Z2420,Z3382⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,(R Z1653 u92 92),(R u60 Z2661 60),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,(R u101 Z1937 101),Z2863⟩,⟨⟨(R u1 Z392 1),Z3974,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1221 84),(R u37 Z2281 37),Z3211⟩,⟨⟨Z653,Z4061,Z653,Z653⟩,Z1543,Z2475,Z3446⟩,⟨⟨(R u1 Z814 1),Z4140,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1728,(R u37 Z2716 37),Z3706⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3919,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1108,Z2028,Z2897⟩,⟨⟨Z457,Z4010,Z457,Z457⟩,Z1288,Z2346,Z3293⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,Z1568,Z2545,Z3519⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,Z1765,Z2771,Z3776⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3938,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1141 7),Z2086,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2374,Z3319⟩,⟨⟨(R u71 Z736 71),Z4101,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1597,Z2615,Z3570⟩,⟨Z909,(R Z1865 u108 108),Z2798,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z938 u20 20),(R u37 Z1873 37),Z2803⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3944 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),(R u44 Z2132 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z535,Z4033,Z535,Z535⟩,(R Z1469 u30 30),Z2381,Z3325⟩,⟨⟨(R u71 Z746 71),Z4106,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,(R (R Z2642 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1907 37),Z2839⟩,⟨⟨(R u71 Z362 71),Z3962,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1202,(R u60 (R u44 Z2231 44) 60),(R u57 Z3116 57)⟩,⟨⟨Z628,Z4050,Z628,Z628⟩,Z1532,Z2435,Z3390⟩,⟨⟨Z787,Z4125,Z787,Z787⟩,(R Z1658 u92 92),Z2679,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z1957,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3999,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1226 84),(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨⟨(R Z677 u30 30),Z4067,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1553,Z2485,Z3470⟩,⟨⟨(R u1 Z830 1),Z4146,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1750,Z2753,Z3742⟩⟩,⟨⟨⟨Z285,Z3925,Z285,Z285⟩,Z1121,Z2051,Z2910⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,(R (R Z1313 u30 30) u58 58),Z2358,Z3304⟩,⟨⟨(R u7 Z707 7),Z4088,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1583,Z2554,Z3530⟩,⟨(R u84 Z894 84),Z1813,Z2783,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z948 84),(R u37 Z1880 37),Z2807⟩,⟨⟨(R u71 Z327 71),(R Z3948 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R u44 Z2177 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z544 u76 76),Z4037,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1481,Z2404,Z3333⟩,⟨⟨Z754,Z4110,Z754,Z754⟩,(R (R Z1630 u30 30) u64 64),(R (R Z2646 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,(R u37 Z1912 37),Z2850⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,(R u60 (R u44 Z2239 44) 60),Z3158⟩,⟨⟨Z637,Z4054,Z637,Z637⟩,Z1536,(R Z2459 u64 64),Z3433⟩,⟨⟨Z799,Z4132,Z799,Z799⟩,(R u37 (R u1 Z1677 1) 37),(R u84 Z2686 84),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1088,(R u37 (R u7 Z1974 7) 37),Z2886⟩,⟨⟨Z443,Z4003,Z443,Z443⟩,(R u57 Z1242 57),Z2332,Z3257⟩,⟨⟨Z681,Z4072,Z681,Z681⟩,Z1557,(R u57 Z2493 57),Z3488⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4151,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1754,Z2762,Z3754⟩⟩,⟨⟨⟨Z292,Z3929,Z292,Z292⟩,Z1126,Z2056,(R u57 Z2922 57)⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,(R Z1362 u28 28),Z2366,(R Z3311 u124 124)⟩,⟨⟨(R u7 Z716 7),Z4092,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1588,(R Z2563 u58 58),Z3547⟩,⟨(R u84 Z902 84),(R u44 Z1829 44),Z2790,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R u101 Z1890 101),Z2824⟩,⟨⟨Z334,(R Z3952 u76 76),Z334,Z334⟩,(R u71 Z1175 71),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z3012 57)⟩,⟨⟨(R u44 Z559 44),Z4041,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1497 u125 125),Z2414,Z3341⟩,⟨⟨Z768,Z4115,Z768,Z768⟩,Z1635,(R u60 Z2652 60),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3895 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1051,(R u101 Z1933 101),Z2859⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,Z1217,(R u60 (R u44 Z2243 44) 60),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z649 u69 69),Z4058,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1540,Z2469,Z3441⟩,⟨⟨(R Z806 u76 76),Z4136,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1712,(R u37 Z2703 37),Z3691⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3913,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1102 u30 30),(R u101 (R u71 Z2000 71) 101),Z2892⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,(R u57 Z1250 57),Z2341,(R Z3262 u123 123)⟩,⟨⟨Z689,Z4077,Z689,Z689⟩,Z1562,Z2511,Z3505⟩,⟨⟨Z873,Z4156,Z873,Z873⟩,Z1760,Z2767,Z3762⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3935,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R Z488 u76 76),Z4024,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1366 u28 28),Z2370,(R Z3316 u124 124)⟩,⟨⟨(R u7 Z723 7),Z4096,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1592,(R Z2590 u113 113),Z3566⟩,⟨(R u84 Z906 84),Z1848,Z2794,Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R u84 Z1006 84),(R u101 Z1899 101),Z2833⟩,⟨⟨(R u7 Z342 7),(R Z3956 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1186,(R u44 Z2225 44),(R u57 Z3106 57)⟩,⟨⟨Z605,Z4045,Z605,Z605⟩,Z1528,Z2424,Z3384⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,(R Z1654 u92 92),(R u60 Z2664 60),Z3635⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,Z1064,(R u101 Z1938 101),Z2865⟩,⟨⟨(R u1 Z395 1),Z3975,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1222,(R u37 Z2285 37),Z3231⟩,⟨⟨Z656,Z4063,Z656,Z656⟩,Z1545,Z2477,Z3449⟩,⟨⟨(R u1 Z817 1),Z4141,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1729,(R u101 Z2729 101),Z3708⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3921,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1109,Z2033,Z2906⟩,⟨⟨Z458,Z4011,Z458,Z458⟩,Z1296,Z2348,Z3294⟩,⟨⟨Z702,Z4083,Z702,Z702⟩,Z1569,Z2547,Z3521⟩,⟨⟨Z884,Z4161,Z884,Z884⟩,Z1773,Z2773,Z3778⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3939 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),Z2117,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z509,Z4028,Z509,Z509⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2375,Z3321⟩,⟨⟨(R u71 Z739 71),Z4102,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1598,Z2616,Z3572⟩,⟨Z915,(R Z1866 u108 108),Z2799,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z940 u20 20),(R u37 Z1875 37),Z2804⟩,⟨⟨(R u71 Z319 71),(R Z3945 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1163 71),(R Z2142 u58 58),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,(R Z1470 u30 30),Z2382,Z3327⟩,⟨⟨(R u71 Z748 71),Z4107,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1614,(R Z2643 u113 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1908 37),Z2841⟩,⟨⟨(R u71 Z364 71),Z3963,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1203 u20 20),(R u60 (R u44 Z2233 44) 60),(R u57 Z3117 57)⟩,⟨⟨Z629,Z4051,Z629,Z629⟩,Z1533,(R u44 Z2436 44),Z3412⟩,⟨⟨Z788,Z4128,Z788,Z788⟩,Z1659,(R u84 Z2680 84),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1227 84),(R u101 Z2317 101),(R Z3236 u64 64)⟩,⟨⟨(R Z678 u30 30),Z4069,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1554,(R Z2486 u108 108),Z3471⟩,⟨⟨(R u65 Z840 65),Z4147,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1751,Z2754,Z3746⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,Z1123,Z2053,Z2911⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2359,Z3305⟩,⟨⟨(R u7 Z710 7),Z4089,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1584,Z2557,Z3534⟩,⟨Z895,Z1814,Z2784,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z950 84),(R u37 Z1882 37),Z2808⟩,⟨⟨(R u71 Z330 71),(R Z3949 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),Z2188,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z547,Z4038,Z547,Z547⟩,Z1487,Z2409,Z3336⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,(R (R Z1631 u28 28) u64 64),Z2647,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z2855⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1212,(R u60 (R u44 Z2240 44) 60),Z3166⟩,⟨⟨Z641,Z4055,Z641,Z641⟩,Z1537,Z2463,Z3434⟩,⟨⟨Z800,Z4133,Z800,Z800⟩,(R u37 (R u1 Z1678 1) 37),(R u84 Z2689 84),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1089,(R u101 (R u71 Z1988 71) 101),Z2887⟩,⟨⟨Z446,Z4004,Z446,Z446⟩,(R u57 Z1244 57),Z2335,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z685,Z4073,Z685,Z685⟩,Z1558,(R u57 Z2497 57),Z3491⟩,⟨⟨Z864,Z4152,Z864,Z864⟩,Z1756,Z2764,Z3755⟩⟩,⟨⟨⟨Z293,Z3930,Z293,Z293⟩,Z1127,Z2057,(R u57 Z2923 57)⟩,⟨⟨Z485,Z4021,Z485,Z485⟩,(R Z1363 u28 28),Z2367,(R Z3312 u124 124)⟩,⟨⟨(R u7 Z719 7),Z4093,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1589,(R Z2565 u58 58),Z3551⟩,⟨(R u84 Z903 84),Z1830,Z2791,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u101 Z1891 101),Z2829⟩,⟨⟨(R u7 Z336 7),(R Z3953 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1177,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z3014 57)⟩,⟨⟨(R Z567 u28 28),Z4042,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1498 u89 89) u125 125),Z2415,Z3352⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,Z1636,(R u60 Z2655 60),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3896 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1054,(R u101 Z1934 101),Z2860⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,(R u84 Z1219 84),Z2276,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4059,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1541,Z2470,Z3443⟩,⟨⟨(R Z809 u76 76),Z4138,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1724,(R u37 Z2710 37),Z3696⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3915,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1104,Z2011,Z2894⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,(R u57 Z1251 57),Z2343,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z699,Z4078,Z699,Z699⟩,Z1563,Z2541,Z3506⟩,⟨⟨Z881,Z4157,Z881,Z881⟩,Z1761,Z2768,Z3763⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3936,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R Z490 u76 76),Z4025,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1384,Z2371,Z3317⟩,⟨⟨(R u7 Z725 7),Z4099,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1594,Z2594,Z3568⟩,⟨Z907,Z1856,Z2795,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1901 101),Z2834⟩,⟨⟨(R u7 Z343 7),(R Z3958 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1191,(R u60 (R u44 Z2226 44) 60),(R u57 Z3110 57)⟩,⟨⟨Z609,Z4046,Z609,Z609⟩,Z1529,Z2427,Z3385⟩,⟨⟨Z777,Z4121,Z777,Z777⟩,(R Z1655 u92 92),(R Z2670 u20 20),Z3644⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z1067,(R u101 Z1939 101),Z2866⟩,⟨⟨(R u1 Z396 1),Z3976,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1223,(R u37 Z2287 37),(R Z3232 u64 64)⟩,⟨⟨Z659,Z4064,Z659,Z659⟩,Z1546,(R Z2482 u108 108),Z3452⟩,⟨⟨(R u1 Z819 1),Z4142,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1732,(R u101 Z2736 101),Z3710⟩⟩,⟨⟨⟨Z247,Z3922,Z247,Z247⟩,Z1110,Z2034,Z2907⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2349,Z3298⟩,⟨⟨Z703,Z4085,Z703,Z703⟩,Z1580,Z2548,Z3524⟩,⟨⟨(R Z887 u20 20),Z4163,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1787,Z2776,Z3780⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3941 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1145 7),(R u44 Z2119 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2376,Z3322⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1600,Z2618,Z3574⟩,⟨Z917,Z1867,Z2800,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z945 84),(R u37 Z1876 37),Z2805⟩,⟨⟨(R u71 Z320 71),(R Z3946 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R (R Z2165 u105 105) u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z540 u76 76),Z4035,(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1471 u30 30),Z2388,Z3328⟩,⟨⟨(R u71 Z749 71),Z4108,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2644 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1910 37),Z2843⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1205 u20 20),(R u60 (R u44 Z2235 44) 60),(R u57 Z3118 57)⟩,⟨⟨Z631,Z4052,Z631,Z631⟩,Z1534,(R u44 Z2448 44),Z3424⟩,⟨⟨Z794,Z4129,Z794,Z794⟩,(R u37 (R u1 Z1666 1) 37),(R u84 Z2683 84),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1080,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4001,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1228,(R (R Z2325 u105 105) u125 125),Z3237⟩,⟨⟨Z679,Z4070,Z679,Z679⟩,Z1555,(R Z2487 u108 108),Z3472⟩,⟨⟨(R u65 Z843 65),Z4148,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1752,Z2755,Z3752⟩⟩,⟨⟨⟨Z289,Z3927,Z289,Z289⟩,Z1124,Z2054,(R u57 Z2919 57)⟩,⟨⟨Z476,Z4018,Z476,Z476⟩,(R (R Z1335 u89 89) u92 92),Z2362,Z3306⟩,⟨⟨(R u7 Z713 7),Z4090,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1585,Z2560,Z3545⟩,⟨Z897,Z1817,Z2786,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z952 84),(R u37 Z1885 37),Z2811⟩,⟨⟨(R u71 Z331 71),(R Z3950 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),Z2196,(R u57 Z3010 57)⟩,⟨⟨(R u44 Z550 44),Z4039,(R u44 Z550 44),(R u44 Z550 44)⟩,(R (R Z1495 u89 89) u125 125),Z2411,Z3337⟩,⟨⟨Z761,Z4113,Z761,Z761⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2648,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1049 u5 5),(R u37 Z1914 37),Z2856⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1213 84),(R u44 Z2241 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z644,Z4056,Z644,Z644⟩,Z1538,Z2464,Z3437⟩,⟨⟨Z804,Z4134,Z804,Z804⟩,(R u101 (R u65 Z1692 65) 101),(R u84 Z2692 84),Z3670⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R Z1098 u30 30),(R u101 (R u71 Z1997 71) 101),Z2888⟩,⟨⟨Z450,Z4005,Z450,Z450⟩,(R u57 Z1245 57),Z2336,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z687,Z4074,Z687,Z687⟩,Z1559,(R u57 Z2499 57),Z3500⟩,⟨⟨Z869,Z4153,Z869,Z869⟩,Z1757,Z2765,Z3756⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3931,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1128,Z2059,(R u57 Z2924 57)⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,(R Z1364 u28 28),Z2368,(R Z3313 u124 124)⟩,⟨⟨(R u7 Z720 7),Z4094,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1590,(R Z2566 u58 58),Z3563⟩,⟨(R u84 Z904 84),Z1841,Z2792,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,(R u101 Z1892 101),Z2830⟩,⟨⟨(R u7 Z337 7),(R Z3954 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1182,(R (R Z2221 u108 108) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,(R (R Z1499 u89 89) u125 125),Z2418,Z3375⟩,⟨⟨Z772,Z4117,Z772,Z772⟩,Z1642,(R u60 Z2658 60),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R u101 Z1936 101),Z2862⟩,⟨⟨(R u1 Z389 1),Z3973,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1220 84),(R u37 Z2278 37),(R Z3208 u125 125)⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,Z1542,Z2471,Z3445⟩,⟨⟨Z811,Z4139,Z811,Z811⟩,Z1726,(R u37 Z2712 37),Z3701⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3916,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1106,Z2025,Z2896⟩,⟨⟨Z456,Z4009,Z456,Z456⟩,(R u57 Z1254 57),Z2345,Z3292⟩,⟨⟨Z700,Z4079,Z700,Z700⟩,Z1566,Z2542,Z3517⟩,⟨⟨Z882,Z4158,Z882,Z882⟩,Z1763,Z2770,Z3774⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3937,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z493,Z4026,Z493,Z493⟩,(R (R Z1388 u89 89) u92 92),Z2373,Z3318⟩,⟨⟨(R u71 Z733 71),Z4100,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,Z2601,Z3569⟩,⟨Z908,Z1857,Z2796,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R Z1904 u69 69) 101),Z2836⟩,⟨⟨(R u7 Z344 7),(R Z3959 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,(R u44 Z2227 44),(R u57 Z3111 57)⟩,⟨⟨(R Z621 u5 5),Z4048,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1530,Z2432,Z3386⟩,⟨⟨Z778,Z4122,Z778,Z778⟩,Z1656,Z2676,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),(R u101 Z1940 101),Z2872⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,(R u37 Z2291 37),(R Z3233 u64 64)⟩,⟨⟨(R Z673 u30 30),Z4065,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1550,(R Z2483 u108 108),Z3458⟩,⟨⟨(R u1 Z821 1),Z4143,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1734,(R u101 Z2742 101),Z3713⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3923,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1112,Z2048,Z2908⟩,⟨⟨Z460,Z4013,Z460,Z460⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2351,Z3299⟩,⟨⟨Z704,Z4086,Z704,Z704⟩,Z1581,Z2551,Z3525⟩,⟨⟨(R u84 Z891 84),Z4164,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1791,Z2780,Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3942 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1146 7),(R u44 Z2128 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z515,Z4030,Z515,Z515⟩,(R (R Z1393 u89 89) u123 123),Z2378,Z3323⟩,⟨⟨(R u71 Z742 71),Z4104,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1604,Z2619,Z3575⟩,⟨Z932,(R Z1869 u108 108),Z2801,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459454 ok2459454)
