import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087801408) (lf 155653) (lf 155653)) (lf 2751766563) (lf 6241755205) (lf 132507192107217)) (node (node (lf 918820095555379332) (lf 126458870415456) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 123709622509721) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 4026941476) (lf 53332488618016) (lf 3277149)) (node (lf 2214846487) (lf 1630403) (lf 128108541313192) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 688195) (lf 4630585349) (lf 4630585349)) (lf 94569275629700) (lf 778319) (lf 974899)) (node (lf 1433759) (lf 1062946280693858444) (lf 53332555816989) (lf 3244303)) (node (lf 2147688470) (lf 101167352037526) (lf 7181492323) (lf 3252619)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 7584194637) (lf 123155772080156))) (node (node (node (lf 581639) (lf 13422461000) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 132506252353741) (lf 7986798647)) (node (lf 10805715081) (lf 35737416605737) (lf 1826911) (lf 3227943)) (node (lf 7969822190145161576596) (lf 1581239) (lf 130857454854310) (lf 1597575)) (node (lf 53330676293649) (lf 119311039013063) (lf 62129856929839) (lf 126455112319016))) (node (node (node (lf 92918464454789) (lf 16107823216) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222823) (lf 5704925252) (lf 141304358887647)) (node (lf 86321931657349) (lf 97318390276241) (lf 140202833862815) (lf 3211591)) (node (lf 51131384569883) (lf 1581121) (lf 8121098345) (lf 983047)) (node (lf 123705863905425) (lf 876635) (lf 140203773485287) (lf 11543707692)))) (node (node (node (node (lf 1106053) (lf 12885590080) (lf 1106053) (lf 1106053)) (lf 3020234789) (lf 14832771277) (lf 132507057856689)) (node (node (lf 385041) (lf 131956831289446) (lf 385041) (lf 385041)) (lf 1417261) (lf 123159866687640) (lf 3252619)) (node (lf 100615985504407) (lf 491556) (lf 123709890961617) (lf 3277151)) (node (lf 6375596055) (lf 5704851525) (lf 8255283307) (lf 139648178307096))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 1827023) (lf 811091)) (node (lf 1187857) (lf 11879702695) (lf 53332555702301) (lf 3211543)) (node (lf 101715094462613) (lf 106115288604825) (lf 7315431461) (lf 10201653272)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 13429734148749316948012) (lf 139648446742556))) (node (node (node (lf 1630343) (lf 131954818023496) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 132506252353681) (lf 2105581)) (node (lf 14027071633) (lf 35737416572945) (lf 53332690001951) (lf 3244331)) (node (lf 1269787) (lf 12953510063) (lf 130857387475110) (lf 1105999)) (node (lf 106113677910173) (lf 128107668971721) (lf 69826438324327) (lf 100067101294636))) (node (node (node (lf 92919001391241) (lf 17047347326) (lf 92919001391241) (lf 92919001391241)) (lf 128105521225897) (lf 52232641372183) (lf 140754603065566)) (node (lf 85772108734596) (lf 132503030833297) (lf 9371954918371161129118) (lf 3162443)) (node (lf 86322065875085) (lf 4362469408) (lf 8121032745) (lf 85772107743256)) (node (lf 8265006124671624773776) (lf 1794253) (lf 9372026984762097385646) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 3020201989) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 647215) (lf 139654083887216) (lf 647215) (lf 647215)) (lf 130303739125901) (lf 6376104027) (lf 3326211)) (node (lf 118208171532435) (lf 64874877435942) (lf 8302034753247350751392) (lf 3178861)) (node (lf 1319071) (lf 5704818693) (lf 16040960235) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 16107044931) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 53331750395921) (lf 8523817079)) (node (lf 3288473609) (lf 16040452267) (lf 15101305051) (lf 3195163)) (node (lf 119307280507017) (lf 105565532782744) (lf 59380607778852) (lf 11275395112)) (node (lf 35736342732825) (lf 44535120437257) (lf 16175177933) (lf 11274838056))) (node (node (node (lf 40134925950981) (lf 1695828) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 5839167571) (lf 17181802716)) (node (lf 1812127763) (lf 91882494582086001678942224) (lf 105784551419033653416149022) (lf 3326257)) (node (lf 10671595675) (lf 1499311) (lf 7047274569) (lf 14362001415)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 110621361578709332567638062) (lf 109962706092076))) (node (node (node (lf 6198790635083801870468) (lf 16107044948) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 531476438915268630) (lf 141304358904033)) (node (lf 47830433718291) (lf 132504104607889) (lf 53332690051153) (lf 3342667)) (node (lf 121506572181645) (lf 17248559265) (lf 62129453998121) (lf 105563317338136)) (node (lf 6644097059) (lf 1794243) (lf 62129856946225) (lf 12214501430)))) (node (node (node (node (lf 1597603) (lf 13423370312) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 8707854109071898083468) (lf 9445818463007429755056)) (node (lf 1433745) (lf 792728653582860428) (lf 14967070875) (lf 3227913)) (node (lf 7895918115861830975622) (lf 531454995955236886) (lf 9445746396616225063072) (lf 3244399)) (node (lf 14966579355) (lf 112163408068740) (lf 1941613) (lf 10469629980))) (node (node (node (lf 1105927) (lf 17046683715) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 101553310987325458780586000) (lf 8523800679)) (node (lf 5436219409) (lf 35737416622125) (lf 123709890863261) (lf 3211553)) (node (lf 119309428072601) (lf 4362575901) (lf 4353927054535982596134) (lf 12214919222)) (node (lf 53330676293661) (lf 468418346611163144) (lf 1080994218401956012) (lf 13892911144))) (node (node (node (lf 79790579942186610048679940) (lf 15034081376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468396903785332744) (lf 5839151123) (lf 69827176611950)) (node (lf 10403094675) (lf 106114751783081) (lf 140202833862875) (lf 3326269)) (node (lf 10671579283) (lf 2089119) (lf 62129454243881) (lf 15435874311)) (node (lf 106113677893777) (lf 630851) (lf 132507192090799) (lf 117659287601196))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 1342097980676988962) (lf 122060287959190) (lf 17248821441)) (node (lf 30238650327059) (lf 417811) (lf 53332622934096) (lf 3342673)) (node (lf 990878240020267148) (lf 581699) (lf 128108608430249) (lf 10201194520)) (node (lf 11476983971) (lf 1679437) (lf 508967238281003056) (lf 131953610063926))))) (node (node (node (node (node (lf 286725) (lf 109964048269376) (lf 286725) (lf 286725)) (lf 3020202019) (lf 7315497029) (lf 132507192107185)) (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 15772000427) (lf 119311441666201) (lf 3195139)) (node (lf 84023517546408279781031942) (lf 491570) (lf 123710025212121) (lf 3162463)) (node (lf 6375612447) (lf 1613893) (lf 131957033337000) (lf 126454038577176))) (node (node (node (lf 4630814725) (lf 1597524) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 909391) (lf 1007715)) (node (lf 1695903) (lf 3288719399) (lf 51133398294557) (lf 3260687)) (node (lf 1677901832) (lf 106115288719529) (lf 6913024035) (lf 3187075)) (node (lf 18144022470681) (lf 98531217821735768159698950) (lf 7584194605) (lf 126454307012636))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 132506252353737) (lf 7986667575)) (node (lf 11879456905) (lf 62125695672361) (lf 53332690034775) (lf 3260711)) (node (lf 7969822186296669536392) (lf 1581231) (lf 1071984270166769830) (lf 13422362631)) (node (lf 87045020344130017658339344) (lf 128107668906183) (lf 69826572574823) (lf 131952670539816))) (node (node (node (lf 92919001325701) (lf 983119) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289447) (lf 50583239802948) (lf 17249067247)) (node (lf 85772108734610) (lf 132503030833321) (lf 140202699612375) (lf 3227975)) (node (lf 51131384602653) (lf 35738221944865) (lf 7584161865) (lf 1106040)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 131407411994799) (lf 139649520484396)))) (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 2751766533) (lf 15906513101) (lf 132507057660081)) (node (node (lf 647185) (lf 15436021862) (lf 647185) (lf 647185)) (lf 59927477723173) (lf 119311374549144) (lf 3260675)) (node (lf 118208171548823) (lf 1499191) (lf 123709890896033) (lf 3293535)) (node (lf 423355959239458838) (lf 46734143692805) (lf 7449960547) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 1958095) (lf 811059)) (node (lf 3288473613) (lf 1450159) (lf 51132995575837) (lf 3227927)) (node (lf 119307280507029) (lf 105565532897448) (lf 59380608024644) (lf 10469212167)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 16175177963) (lf 94569274638376))) (node (node (node (lf 1122313) (lf 13422755912) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 8855446076609906966728) (lf 2105565)) (node (lf 14027202705) (lf 62126769446953) (lf 69825498701855) (lf 3309867)) (node (lf 1270064574955225115) (lf 12953510047) (lf 1908841) (lf 1695879)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 69826438324271) (lf 105564659515436))) (node (node (node (lf 110511187435657) (lf 14362001492) (lf 110511187435657) (lf 110511187435657)) (lf 6789194545579406164104) (lf 531476438915366982) (lf 17249067249)) (node (lf 1237015) (lf 106114751733905) (lf 9371954918370892693662) (lf 3195211)) (node (lf 121506572230805) (lf 35738154827808) (lf 7047028777) (lf 92369177608216)) (node (lf 1335331) (lf 1925325) (lf 9372022478413690945710) (lf 109963377180726)))) (node (node (node (node (lf 1335431) (lf 12885884992) (lf 1335431) (lf 1335431)) (lf 368677) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 9961593105864873607174) (lf 17046683768) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577765) (lf 8255152219) (lf 3350935)) (node (lf 118209782145171) (lf 64874877435926) (lf 9445746397716005191840) (lf 3244397)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 15906726059) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 62128917192777) (lf 8121147495)) (node (lf 5435957257) (lf 1433767) (lf 123709890977949) (lf 3244315)) (node (lf 101715631349909) (lf 1400987) (lf 1892455) (lf 11543085063)) (node (lf 53328528777241) (lf 468418346611163204) (lf 16175177901) (lf 13087604776))) (node (node (node (lf 22541666230281) (lf 14362001487) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 6107603027) (lf 2089087)) (node (lf 3422740499) (lf 97318524526761) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 120407194837147) (lf 1499295) (lf 7047274537) (lf 14362402902)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 110621361574202983892762670) (lf 11543371820))) (node (node (node (lf 86321394720901) (lf 983124) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 122609976533143) (lf 141304358904001)) (node (lf 30238650343447) (lf 8855301943827497287824) (lf 53332690051105) (lf 3178833)) (node (lf 720662262378037388) (lf 1153027619828400288) (lf 66527500509225) (lf 10201096216)) (node (lf 3615787041520735256611) (lf 1925315) (lf 62129856716849) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 1695811) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569275629730) (lf 1695823) (lf 1007735)) (node (lf 1695889) (lf 1062946280693907620) (lf 122060556427418) (lf 3326217)) (node (lf 7896026205551422750854) (lf 12416639143) (lf 843875) (lf 3285391)) (node (lf 1302679) (lf 1630279) (lf 7584194667) (lf 13892812828))) (node (node (node (lf 73735) (lf 17047249022) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 101553901283135817486237712) (lf 8523800663)) (node (lf 9731940489) (lf 35737416622121) (lf 15101304989) (lf 3244321)) (node (lf 119309428007049) (lf 35738221912093) (lf 4353900032388126785574) (lf 12885426183)) (node (lf 35736342700049) (lf 468418346611146760) (lf 1957999) (lf 11274977320))) (node (node (node (lf 79791760533807327459983364) (lf 15435874383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277372936) (lf 51132995625029) (lf 69827176611934)) (node (lf 10403111059) (lf 132503030849705) (lf 123710025195679) (lf 3350935)) (node (lf 14698111123) (lf 17114259631) (lf 66527500755017) (lf 15436144742)) (node (lf 123705863938193) (lf 745551) (lf 140203907735783) (lf 123156845821996))) (node (node (node (lf 95118293049477) (lf 131955757547606) (lf 95118293049477) (lf 95118293049477)) (lf 11745468587) (lf 118761685827734) (lf 141303419248833)) (node (lf 47832446984211) (lf 3691405347) (lf 436900847076114464) (lf 3178845)) (node (lf 990879889489035404) (lf 680003) (lf 132506789159081) (lf 13892780056)) (node (lf 93469629776035) (lf 5436448837) (lf 508967238012370992) (lf 12214796342))))) (node (node (node (node (node (lf 286739) (lf 12885549120) (lf 286739) (lf 286739)) (lf 303139) (lf 7315628109) (lf 132507192074417)) (node (node (lf 918828892453707908) (lf 15033368672) (lf 918828892453707908) (lf 918828892453707908)) (lf 15771984035) (lf 123709622395033) (lf 3219847)) (node (lf 100615582834835) (lf 409636) (lf 123710025212113) (lf 3211615)) (node (lf 2080595991) (lf 46734412161093) (lf 1925227) (lf 131951596797976))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (lf 25841275035683) (lf 1712335) (lf 1007699)) (node (lf 1695919) (lf 7449485359) (lf 53332555767885) (lf 3293455)) (node (lf 17593863946248) (lf 106115288719513) (lf 6644342821) (lf 3219847)) (node (lf 35736342749213) (lf 127008023060679) (lf 62129722466349) (lf 131951865233436))) (node (node (node (lf 1237127) (lf 123158724870216) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 123709085524113) (lf 8523833451)) (node (lf 14026940553) (lf 35737416605713) (lf 69825498701915) (lf 3309863)) (node (lf 7969822190145161576584) (lf 1581215) (lf 127558852591782) (lf 13422878792)) (node (lf 87046200935750735069642768) (lf 128106595147913) (lf 62129856897071) (lf 11275272232))) (node (node (node (lf 110511187370117) (lf 1695864) (lf 110511187370117) (lf 110511187370117)) (lf 101716168335497) (lf 6174711876) (lf 17249067231)) (node (lf 83572884127876) (lf 106114751766673) (lf 140202699612319) (lf 3260743)) (node (lf 270233571774644236) (lf 4362567728) (lf 7584161833) (lf 17046683655)) (node (lf 123708011454609) (lf 1695949) (lf 8855513644349823500462) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (lf 335909) (lf 14832738501) (lf 141303419314353)) (node (node (lf 385055) (lf 139653412798566) (lf 385055) (lf 385055)) (lf 95119232770189) (lf 123159866572952) (lf 3285391)) (node (lf 118209782161559) (lf 30239992635415) (lf 123709622460577) (lf 3318163)) (node (lf 10805829787) (lf 5704884293) (lf 8255299691) (lf 94568469331996))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 1712209) (lf 679987)) (node (lf 5435957261) (lf 11745452199) (lf 12839366271999406604316) (lf 3277079)) (node (lf 119307817394327) (lf 105565532897432) (lf 59380608024612) (lf 10470088732)) (node (lf 53330676293663) (lf 1646665) (lf 132507057873069) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 139651399532616) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 17248919773)) (node (lf 7674638256168252833928) (lf 62126769446929) (lf 69825364451415) (lf 3178801)) (node (lf 1270064574955216914) (lf 17114341551) (lf 7584161895) (lf 688135)) (node (lf 106113677910169) (lf 7969930299079227113608) (lf 69826438291503) (lf 11543273516))) (node (node (node (lf 110512261177481) (lf 15033172052) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123428) (lf 531476438915366934) (lf 17249067233)) (node (lf 17044108140563) (lf 132504104607913) (lf 9371950412022486253726) (lf 3244363)) (node (lf 121506572230797) (lf 12953526449) (lf 66528037642313) (lf 94568200896536)) (node (lf 2617548835) (lf 1794255) (lf 1974385) (lf 12214460470)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 303109) (lf 14832738445) (lf 9445818464107209818288)) (node (lf 1187975) (lf 130304007577741) (lf 14967087323) (lf 3178761)) (node (lf 118209782210711) (lf 531454995955236886) (lf 9445746397716005126304) (lf 3309933)) (node (lf 10671579287) (lf 112713432342661) (lf 16040943787) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 983107) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 53331750363153) (lf 8121147479)) (node (lf 3288604689) (lf 1958063) (lf 14832853149) (lf 3326235)) (node (lf 101715094446217) (lf 1392794) (lf 61029808136231) (lf 11543830572)) (node (lf 35736342732817) (lf 3837283095438648967176) (lf 132507057627309) (lf 109962437656616))) (node (node (node (lf 40134926016521) (lf 14362992726) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128457) (lf 5704933395) (lf 69827243663455)) (node (lf 369322658980085779) (lf 106114751783085) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 10537361555) (lf 2089143) (lf 66528037642343) (lf 15033171975)) (node (lf 106113677893785) (lf 8560262142083443753096) (lf 132507192090855) (lf 13892943916))) (node (node (node (lf 95117487743109) (lf 17046683732) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034107016) (lf 122060287959238) (lf 17248952545)) (node (lf 47830836387863) (lf 450611) (lf 53332689952801) (lf 3211601)) (node (lf 990879889489084564) (lf 1597507) (lf 132506789404873) (lf 13087473688)) (node (lf 11208532131) (lf 1925339) (lf 62129722499121) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 1597519) (lf 1089541) (lf 1089541)) (lf 92370051022980) (lf 663631) (lf 974947)) (node (lf 1302663) (lf 1062946280693907596) (lf 1810525) (lf 3162383)) (node (lf 1253401) (lf 12416639127) (lf 876643) (lf 3309935)) (node (lf 14966579351) (lf 56630687899719) (lf 62129722712109) (lf 10469670940))) (node (node (node (lf 188423) (lf 13422420040) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 132505178579145) (lf 8523800631)) (node (lf 10805715085) (lf 62125695688745) (lf 14832738461) (lf 3326241)) (node (lf 6789122479188201341064) (lf 4094009373) (lf 131407143297191) (lf 12886007872)) (node (lf 53328528744465) (lf 119310502125765) (lf 62129856929895) (lf 117659019165736))) (node (node (node (lf 79791760605864921497911300) (lf 15436734566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277356552) (lf 50583239802948) (lf 69827176546398)) (node (lf 84672462880915) (lf 132504104607919) (lf 140202833862871) (lf 3178821)) (node (lf 981871590655615122) (lf 17114259615) (lf 66527500754985) (lf 16107044871)) (node (lf 123708011454621) (lf 876623) (lf 132507192058031) (lf 126455380754476))) (node (node (node (lf 112710479093893) (lf 14362280022) (lf 112710479093893) (lf 112710479093893)) (lf 129204361732267) (lf 122060220711062) (lf 1157564758318907584)) (node (lf 47832447049751) (lf 3691405331) (lf 53332622934048) (lf 3195229)) (node (lf 1302559) (lf 811075) (lf 131957033582792) (lf 10201235480)) (node (lf 1351717) (lf 6241787981) (lf 508966138500743216) (lf 139650191573046))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893107776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 14027432133) (lf 132507057856721)) (node (node (lf 253969) (lf 139653010145376) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 123159866687688) (lf 3227907)) (node (lf 118207768879251) (lf 4026941476) (lf 123710025179297) (lf 3244383)) (node (lf 6375596059) (lf 5167980613) (lf 7449976939) (lf 10201530392))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 1695943) (lf 1007667)) (node (lf 927837191354318982) (lf 7449468967) (lf 53332555767837) (lf 3326223)) (node (lf 2147688456) (lf 101717107875993) (lf 7046996005) (lf 10200743943)) (node (lf 53328528793629) (lf 7896134315035445444742) (lf 7315497005) (lf 10469965852))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 132505178546321) (lf 8523833435)) (node (lf 11879587985) (lf 62126769446957) (lf 69825498701911) (lf 3326247)) (node (lf 7969822190145161560200) (lf 2089153) (lf 1071984270166769830) (lf 1695751)) (node (lf 88521357631641) (lf 128107668906181) (lf 69826572574767) (lf 139649252048936))) (node (node (node (lf 110512261111941) (lf 17046683727) (lf 110512261111941) (lf 110512261111941)) (lf 128105521160357) (lf 1761367) (lf 17114718431)) (node (lf 85771907383428) (lf 132504104607917) (lf 8265145767599913156766) (lf 3342663)) (node (lf 414348759850500108) (lf 4362567712) (lf 8121032777) (lf 17046757502)) (node (lf 7084274890716363292816) (lf 1679555) (lf 9372026984762365821102) (lf 12214362166)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 2751766533) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 647199) (lf 16107110512) (lf 647199) (lf 647199)) (lf 130303739125925) (lf 1794139) (lf 3293443)) (node (lf 100615985488019) (lf 30239925518358) (lf 9445746397716005191888) (lf 3342687)) (node (lf 10805829783) (lf 46734412128261) (lf 4501501009324950700074) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 62128917192781) (lf 549504032302579762)) (node (lf 2214731785) (lf 1433771) (lf 12839352759550854397980) (lf 3326231)) (node (lf 101715094462601) (lf 101717040758936) (lf 57181181870116) (lf 11274616839)) (node (lf 18143888220177) (lf 44535120453701) (lf 15906726061) (lf 105564391079976))) (node (node (node (lf 40133852209157) (lf 688207) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 8855446076609906966672) (lf 1941725)) (node (lf 1204243) (lf 91880723694654925561987088) (lf 69825364418591) (lf 3309873)) (node (lf 87421711769747) (lf 17114341535) (lf 8121032807) (lf 1106004)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 13087637548))) (node (node (node (lf 110512261243017) (lf 15435874388) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 531472590289027094) (lf 17249067201)) (node (lf 30238247673875) (lf 132503030800529) (lf 1843297) (lf 3260747)) (node (lf 121506840682645) (lf 12953526433) (lf 66528037642281) (lf 100065759117336)) (node (lf 3422855203) (lf 1925327) (lf 62129856946257) (lf 13893025846)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 15906480269) (lf 9445818464106941382832)) (node (lf 1302673) (lf 130303739076749) (lf 14832853147) (lf 3211529)) (node (lf 6715326495144419672198) (lf 64874877337622) (lf 9445746397715736690848) (lf 3211631)) (node (lf 1302683) (lf 112163609419970) (lf 130857723322538) (lf 109961632350236))) (node (node (node (lf 7231862348606289805445) (lf 1597560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 62128917192721) (lf 8121147447)) (node (lf 5436088337) (lf 1450033) (lf 15101305037) (lf 3178785)) (node (lf 119309428007061) (lf 4362575917) (lf 4353927054535982596166) (lf 12214255623)) (node (lf 53328528777233) (lf 468414498119122952) (lf 15906480301) (lf 11274936360))) (node (node (node (lf 40134926082057) (lf 15033172047) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 6107619411) (lf 572024230805094494)) (node (lf 10134659219) (lf 132503030849709) (lf 123710025195735) (lf 3309885)) (node (lf 14698127515) (lf 2089135) (lf 62129454243913) (lf 15033491552)) (node (lf 123705863938201) (lf 647245) (lf 140203907735787) (lf 11543412780))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 999917878962077846) (lf 17248952513)) (node (lf 47832447000599) (lf 417827) (lf 53332555735073) (lf 3244369)) (node (lf 990879889489084556) (lf 565315) (lf 132506789404841) (lf 109961363914776)) (node (lf 11476967587) (lf 1053962173398220994) (lf 508967238281003088) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 94569074278532) (lf 647239) (lf 974931)) (node (lf 1433735) (lf 1062944631225090188) (lf 53332555817045) (lf 3211535)) (node (lf 18143619768329) (lf 12282290327) (lf 811043) (lf 3342703)) (node (lf 1826975) (lf 98530627489893313900199942) (lf 7315742765) (lf 117658213859356))) (node (node (node (lf 319495) (lf 13893173320) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 114912724066449) (lf 7986798679)) (node (lf 14026940557) (lf 62126769446959) (lf 1008927827197264028) (lf 3211559)) (node (lf 7969714099905612644488) (lf 1423172670715166748) (lf 130857454854342) (lf 1105987)) (node (lf 53330676293657) (lf 128106595147973) (lf 69826572574827) (lf 123156577386536))) (node (node (node (lf 84122371432581) (lf 16107044943) (lf 84122371432581) (lf 84122371432581)) (lf 92919941079177) (lf 6174711890) (lf 69826908110942)) (node (lf 86321931657363) (lf 106114751766697) (lf 123710025162911) (lf 3227973)) (node (lf 1286173) (lf 1144019870683611294) (lf 57731273269289) (lf 16107233392)) (node (lf 106113677861009) (lf 876611) (lf 140203907735727) (lf 131952938975276))) (node (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 11611234467) (lf 123709622509769) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 4094058533) (lf 53332622835744) (lf 3244381)) (node (lf 2214846491) (lf 1614019) (lf 131957033582760) (lf 117657945423896)) (node (lf 2751766563) (lf 7315529805) (lf 132507192107241) (lf 12885450816))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c51dc51b0a7128e622880f708d9271e1d289c6946f1ab4351c6a30125254e00389530d51235e1e7883e87c713441f188d70e091a0e3418006946b01841354a3385020a6a518c389076523ee06388fa945f18ac2964a2d8a5a28ae315830485af0ba416b80a6919301ac4644a298706117238bc28103f51bae1f185cf0dd61c9438b4a2786660a62512c413082a0a72511c011008a002402180e7027928860868476943f08343b54a1d8812104c30a469387c61a4c35e4a1b9436024a1d7c4f9075e11aa0e1c0930386286e34e87230d6d28662dd8610942f10a42128516942b012c09f46a38e361a8a509c4690a752676318899c94230bd44b84a0f8c6a18dc3f948c9888e2322506c07702e50e661bf839894170114021872d12561ca2504c5750bb6185a503c32906e5281617a88b094070e9423a4a0188a211724ffc19b01b927f603d8219053d27ee24a8474930318c44c0457393f615cc2ad87c093f71ed42ae884685b30bac16c49f986b60d7405349f7821a05124fac069019927ce21584250c2d27c6228846e93df188418149ed81d627ae260847893d3085c13f829893cf085c11e89e584fe07ea4f1c2410bba15024f0c2ef00da09ca4efc5db0aea150222bc457098611aa4edc07713b5277649f894513b7074c0bd467f8e4619fc00346df8e421b7a4ecc2a30bf1275e12189d580de09ca34cc7210d31274e2ed853e937726ec18146f18de20f8a4e8c20d0aca09724e7c435077123e619082b311f1273609389cb860a012c0fe826a93930e2423049c780de0f42291c5210a4622b24e2c62508bd270e07980ef116d270610688fe93330e244cc49bf88660eea4dec305137718b422f49b9898211f24dbc0f70c860c4a4dac39d0a750b5617282d5014d26ce16788ab9156024a34fc69f012526c61ce89af8a3614da4d6c2c106d526ae03f829e935310ec4d3c0930de61c8c34e49a58b6e25e24d1c45108bd26862198500933f044c190499d8c6e1ff2376c6ed07c5266e0d883669333146c2954997821a11ea4cac4f30241264e1c485630a6126461118256931f06fc090498d894e26124c5c53d079d2626297862908c1261e1c488e0930b0e2423249838366015c09349818c6622324bfc1fd060925f6176861892f715ec30c46ef8c6618dc446895b0ff91a361f1868d0ddd25e603f82a092ef17ec1d985bb073615224bac283053d23360e788cc92e7043419049718c8208b41884315807a00fc18a496f8aa608b412b4221866e0d9210dc21b001a088224bc0d9092e05724b6c19312d7031c05349698bae259e2d5860e92cb175429f496389ae11d24b0c2db014d257e121854492bb0e9429f447388e60f3216ec2f105ba029a374c447014d1a0634086e907c5256e086890e92b3170c263861a92af146c296495586260c4407d8233046222da4a9c7250d05254616684370bf9253e1d58579074d25362c882b50bcd252e2c3858b0a5506660cc849909d12526228846c8cbf0edc05983b28cbb0c0c31684608c37197c30d865c928f1884313865a928b01dc49f494390e219d4436492f85be24ba4a0c2d304d524ae242892a927f0d4c49ec351014d24ee15982729273170c2fb4937874a11f249ac6eb07c524ce2bc880e917b0d5c45e4931816202bc1b4492f842e09aa496c27f066924ae0eb813e8d271a4c37848fd868623f2494c4c70cb5245e19a8191122d249e16980a6924b12ec0eb89238886121428c49218af6247248fc34d069e029a48ec27303ea09d248dc48503ae051248cc8ff0ff5245e15780a691df0b8c4774915848609c2489c3390611240e2428483120621b2488c6ad0dcb1c6c372490f874a11ea486c19106e5242e11d832086930d241a580a69213146c2a7852e920f006c482c37f07020f42481c8e110ed240617a831091ff0bd418248fd868a029a47dc2ab11f3064405342d985b2029a47bc27504e607d410f48f587a60f44203839891e7078c09f48f1893a1942477c5b30c3123b61d285448d631c9435848eb91d60b7c171881091d71f2c17687de91d3129c23248e786520b7c13548239046006a472c3291025238e3a78851014d2386228846091bf19b440648dd890621f246dc2ed0c2d1b0e38d86c291b3024c1f1869f11af1c9437548d5894e06e427e48d3832a036c08b48d1898e13f2467c22d0a7123360f080a69197024c02e869d0e461a52353c0930d261a9a464c0770199231e1098300918b07e412648c383a2079405348c187061182458c20d06011a2622485148b131624344468580ee0a822c4c84b0cd2176c423863310821d1441f88190752177c2f682f50b12210c458847c8b130bd42a786330a36205c3a1845106260c4431780fb01fa08cc11886850b120c1410982150a52001c22e867f080a1a0445fc7110b511a163a2883f107a205c3a1852d042a001c34186850d3e024c05488bd86b2029a45dc51b1173082429648b7800e024c34187250d3d22d617a868986aa1faa343c0070d121a1a459c2f5060522c60758312915f0e34456c00707c61a1c39086ec91571a7439186cc91530ccc14e48a783b6072c05348a58cce1852451c577048609ca450c1f7050e0fce1f9801a913f08cc2e28538913b03f4264889b88da18b418944a9885e12a428048998ac2153c44448978ac21fe244ac2c706c9) (q (ReplayFast.packedGroup 6 0x1962593c41d084213e2592c37b06ee1172591c3150e6d1bce37984388403147c1004b218b7a14da58fcad711592c761888a4f06252c6e0dd868e96330134107825c962f01ec01b4b1584ba07b412d4aad953e2ab4589c5a10df92c460768120961f16842cd85290de21a44586c45508c1269e2fc85fd054e269c21c4b0b8b76165a584c4c10cb52c1e0df8366904f21444134b05841a0c2257dcafb0ca12c0e53085b110212c062d985b715ff218400c800f002e006a57ec63512912bee2cc8af9841a28b2100c2010a592bde0df8127009a2afc1b482bb04a60c144628947157a1a3a57ac1bf15bd2bce0db850094ff17f453f84370d3d2bc60dc836695df2aec22f8ad595ae2b52576c257003e096a575c49f09f9049601e803b02492ba63378679110d237e46f881495cf2b944488675110d2b96336866b11052b8e20e84230bf52b861fe83fb08c92b7e16583688daf001c36b4add883a108427f4adb90ce19bc4024ad9885e129427c4ad788be10042304ad58d1a1c042564ad395761a7435186fb0e12134422888e108be10042564ad18cf219dc4414acf82c6117a566cabb09a12b2e229862e95930dec1bb8460958f0aec1b24ac5958620543358810958719bc33b889095831c142684abf859206ec1b44abd835206240904abb88a6124422f4ab9898e040a55bc45108aa254e4a98102956b060c32d4ab38846108432b4ab18996196a53fc5fd0bf210bc53f4aaf8b8e1962556ca9f0a620e3437e4aa78f722a9a555c5bb0a812aa62d086ec954f003c00c80170e412a962e186390cad2a8e06c80e4954313fc2f9861a953f166c28e852c953b114c24f845e953717ec27a861a953316fc2cd85f8904f003c413434b86e60d2c16a4a61900e2982529c00f14a52a5e01e803b02452a561c1842d079d2a4e10383089523146c2a9852c951f10ec34086f282330c840cd80d702312a360df81b10f412a2e3f78019001e005c3e74a89894e117a543c2b304952a1610487d895070e242974a81893e12943784a7f8b7e1bf2494c63b125129f631c85c30cb129ee34786e3074129e6320822d0aa629de28d853a94eb0e244c44a73832e067c24d4a718b661942528c00f14a129be106830494db131426588d894d7014c0de812694d3015c2b8825c94cf115407780d494cb1f543ef85b114ab003c52a4a6388aa117a530c019002e003c3d94a5f8cea194252ec5a31325296e049871d0b9d296621788d894af13041cd847694ab005c00c871a94a7006400b8724904f00644134a4f8452293a528c019002e1fa2527c22712992936104825c949718f41884a498bc214fa523c5690f7d06560ca80db0235291603b8298948709bc09a826c947320a442b8755116d270e2f08596929f09fc10b823b03f511ce2398510926b01ac22380cc918b0bdc17c868690770b9447e4837841a1e2a419c2f5062520be0ad83f09057214413f8283001e209e00b874e904709ec13f870b014d207e14e82990b5a0064007821c8ddf120c37748198c8628e200dc75f003520063ab88188eeb1ca43ba47e98ec620023e7c7390fd11ece39e87ce8e9f1d3c41147958ea61eca396c75b0f291c9639687248e471d9c39147218e621c8238dc7350e351c363a2870c903b109c4a743f78e960fda36dc7490db50e06024838086eb1cfc1ba4741808e23121d5c42707550e9e21383a68753109c1d4470b8e961c2a1d1c41f07450e8620f83a0873f107c1cf43a386f20e8a1d0c37907410e7e1bc839e87ef1d041fb401980320fda007c00f07ed005e00b83f6803720cc00d48199056006a3bac7750035200641b801a8fd31fa400d47cf9002006a3d9c82700351e56417801a8e4b1e5400d47239076006a390c7b300351c6e3e7801a8e1b206400d470b903e006a36dc81d00350fc61f8801a87030e0400d437586ea006a1f3c3e700350dfe1bf801a8d231b6c34846d98db61b62368c6db0da11b1e36d86c68d7b1b6c35e46b58db61ad2357c6db0d5d1a6e36d869a81271c3404940078e1a001a381c70d0e151a2e38d868a8d831c8436046ab8e421aaa371c7210dc51bf639289348d071c9434146a58e4a1bf234ec7230d391a86391870281271a94049469d8d3a024a347c6a10125001e34780068d171a2c00346918d22001a4aac63f12a9253601e89c2913b190c44e46eb88461baa291c37d0a452416215894c8ddf18c437748f5920a23d245dc5531175232e01d88ca913f190444f49e18af627824bac5af12e925a633589689483153c4ab494f8702253a11cc03f047108d601f823481ff00f407f4237807e08da2e8c4230ba110ee20e843a8b9f108c2e745d38846174a26ac42109a9134621084d089a71084269439386ee0e4a02ec03b00b9016e01d805a80b300ec02c43a380820e8a1d0c04107410e7e020839e8873107421c4103807a040a080c03d0201278e2bb89e292db10a44b64071808601c2226c4250899113e212844e889710942254119808a046208dc0450235045e0228116918b0ab4462424b808e092a2f2c42b0bc909260238248849b011c12644e9885213a21cbc37f072d179e21585e68bd310ac2f444ed885213b2273c42909cd13ae21484ea87570e041d543a787020e9a2f5c42b0bd50ea61c083a8892f05ac24b419988520662469c04511a528fe22280a6947b) (ReplayFast.packedGroup 6 0x2d524d3cae3134d2b4e2108ad295df10845774b738c522dca584c61f16112fb631d8c7881d30fd40744bb388462eca52cc41d14b1132621084c89137190c44d4bd3807e2f4a5c4c64317112d763208bd8947f00f45ae4a17942e28fa536c42114d911ce23f84729673108464346dd86ee1b72374c66b0dd12ade01e8ab692b71e6459c48f998da23e22e2c48312b50af615e85c4936315344d84be98b6a2fa2533c2fd14cd28d61708a34933315444cc4a6595d22992580c57517d92ba62d78b0091bf2ba446f4ca18cee29c252ac7d514a929464328a50903b012440e43ab80920eaa1d4c0490751327e0bd817500f605543914c9190d2003c6484b5f890a2d7a590c45308aa1a445904c9d83f2092a590c6e70de20e7c59045598ab20b2c12b4c9b855e0d7a64cc49509d9325e28d85511505325614183348aaf10cc2ab83b2992710cc1d94c9190d2006400b87228be717d42f94c8f8a96150262bc5af0ca10a1e1a1833503ee0a1a0adc15b002a0fd462b8334991b056c00a83f519170cd41a18286946b086451a4ba98b322ea2644c47d078611e2476c2430af223b2643c4c7098a2d9a642c5790a81320e24e89849853081461443a780920e9a640c4bd0ca10186175806104e929de2a88a7698ff044c23e4c7d886a07042804c7b82aa05e24dac5510a3626d263cc4c7125218942354c7783360c8263ac19f08f931ce07589f098e3168c1098c5298df199c23e4c6d808a011c1904c6b85c20184634c21904e9319e22383ce98cb18e42e6865898c7129c27e4c61881e0e6262fc5bb0a85317640582c70fb1316e2e1861a98b31b443784c57855e0a1a62ac63d15621a7a629c51b0a9a14b251ec639147931462c885ea989f146c2a68538989b01bc13a4c4b80da09d22f9ca590be6163a624c54107861522623c247064131160a08025028900a60148398977315ac5dc4c4389da1442620c00b002a087261fc26d018609c206dc3f50b2a0cd406d815c94a721344c688748f371e6c5294c3d85960d9261dc6310cb5236e33b88da92d706344b54c3990ca16c42d58a508a8f15e41d2854696131894584849a986f0abc15981fa986b109c214847c9867005c00c83810f2a137423e84750902045a618c0d9093530be21584290cd128ce2d68a32985b083417c830498571184314852a985314a4587845308c1309e19f8300984b0bd4611c33d118d128625084c509f93086322862e983f090c1904c1d844609aa60dc22306212cee28e8b3a98330bac1a44c17867a305610983089827117c608c59911e1303e4de849d15f52f7625084c509f11ba65ee82dd069a1ba2606c383145614ba36ec67f0dba0e4a605c3391813129c4dd4915864e2452603c32702120512602c3271145063e0a3818f0285300e360868e98030a94151853897ff15dc4e94bfd86722fee1c4865c97f3090c193897297ef0ce41814bf58cea23ba5dfc215177d2fce180862b0a5d2fc6102868697df176c5ef41c983b207225f6c5d512b92fae2ea854097d30b8c4bc41c98392029a5f3c17502e6105404146e994122f743744a198b1e15ec50c4be5816202cc2fe4be383aa281a5f0c4a7137903a624a80e90cd12f7e26e86710cd12f762ed819f0cd12f6e05980af09fd054e0a9849a97b325c4116862b0a712f5e17a830097ab081418044d38e0a134a5e9c229044e22da5e8c19d022d2f3e26e847497970bd45e58364979b18f42a2822312012f2e188825106012f261648bc783820daa5e2c1a10279132626484c311b12f0e075832096b313045ac4bc18d1e2efe4628302977b28bc1804bbb918a18ba5dcc38916c52ede2b2820d04ad2ed60fe83088b8b15642e285fa9767171c2df88d89763155c1ce83b8975f15345d6c6391757170c4d74a3d8a9a28f24d8c63b0b8626c25d4c3830a552e9e2ed8548974b10cc27f4ba386720d9a5d0c4f50bf52e7e2f98a590c8a19625cec3690c3624a40d681c10b8e16fc32388d914fe296420284f8972319145c84b9b88a211aa5ccc94706212e5e15f83689553166c5544b9581a603fa5c9c5c314fa186c3228a6c9723191c46c4b698a5e012c5b44b8f918a0c125c6c04b056e09aa5c5c6470cad296621b8a58971303dc4db862d08d92a461068a90970f10cc2b885fa970b131c27c4b83837e0da2074c34d0bc9038e071800b01d12e060ec82eb06e51b5e36b833e96ff0ad42f24b7d913e25325bdc1b302412d665ac866896f306b41b34b77828a050c5bac1d301cd2dce30f845108aa14ec34186e1073d2db61568b6c96e308541824b6f8c7a20ca5b6c1f9050d2586177896096d706c40904b6987060f325b1c20d14562d8a5b3c39f16cb1b8c3764b63841a14ba5b0c5a10b3622b25afc44307a928fe289851909c228fa5a7c6270cb1167e2cf8b4e850b0a140fd4b5d81ea03c445b4b5b85f60bf43414b598b7614da5abc63b098e195a5aac465153a0e1446c4b538a562d46314845c8b17162c31742e585ca1a125a7c51d11712d362ec8614969706040c484fc969311543174b47854e0a9412b4b45854a1baa5a1c5250c5d2d0628e852a967f172429b4b3d8bae19a259dc6ed0a3e1a1a59cc72b0f262362557caaf11b12cde1238540966b0e4410789889667114c22e4b318dea10ea597c5cb0cb12cb60dd836a96570adc2fc4b298b7e))) (q (q (ReplayFast.packedGroup 6 0x214204dc22107da026c1f783e5054203d43cd80810672002c67740f584420a6c13f82a1098e01ec38581551252186c31286450c8e11b407580f50ef6037c06e40f590361d1c20d81bf01ea0da427e84ff054a0ff405c88d88e9708843a5842707da028c04d83ef08520f9463f8cf106721e6c67a829b10460a8267ac22110c2183417186510f72214424e8cf3841a26f2678c429084e31fc1108cef8e960fb4051809b07de0f941b28367056e06e414d82a10f36208e03d882299db2e7467487d499d7016c34c868e99d30cdc60a4bc7858a2f1a673c33719cb084c5eb4ce382aa0c7406e4ce183821a9a621c22d061d2e761108861084a10ac4038c430f720bb45ce4cbd843232f266fc21900560a8266ec20904ad310e42888070442218462187d5040e19dc66cc8f11379310e403822110c2109421582e7173b19dc30a4221973a08844308cd90faa08246214cd987da2ba2621cc4310c9335e11185489887152c2cc8c430b3215d466b49f38c6227ca621c83f10a22f9e1c48530973b21941108861173a19dc2cc84250856185c17387d50412335c213842b0a7d2e76432822107da2ba440385690b321f5410482c1148221744c88b9c84430fb457487b910c2310c43282210cee1f542cc866b17ce090c1098cd7948221725f3c0a501460d7a110c7d510c210942158221100e0bb430b857717cd088643088650faa166411049f3985e21a2110c213148221742bb89f3056e0882525c2f51495310e3ea8c4310c12f9e5f3885c985f19ac6174ccf842614b2658c3550fdd310e5f3885d0aee2e725f3c8650b32084c5204b37893a143a585c4bd096a00624f6c66f185d24f615a85e8925b31dc49e492783ea004c00680a702a22f9a18bc7c30ad2223a187c3170c420c3a48cc65b156a12445d982f39592208214fc7bb0ad221ca0facccf125a207c0fa42978c561874188429393da196a0fac27f00260a5c14e883b05260a7c0fa8812853f0a4c44741f584fe004c14b829d10760a7c10b82ab05e6032c19a819711f6003449681f503fa0054493817b0ca203943e2856512320d7c33e8b0b0bd2222c2cb851b003210641c1852e9617224c5858583166e15142dd83a7021a120423c84c10c352c2e24285c5188524661aa8918924f09fc14b829d053e085c15b81fd125a12ec25e80190b2e16ec3e28885124e2c2c4494c0d8cfe1a52585c56515372a6c1b4492786aa270c3fd896f11150a4e496881f052609fc0098297053a20ec14f821703fa24b466782ab0f860bcc2b480cb124e0d54448863119b9249e47f87f88527004c149827f117a0a5c1aa892d103e0a7c14e81fd0196158460680190b2e198c328849d11fe32c2149c92d04fe0a5c66b8ce10ade24b413f829716160a4c10b81fd19b217b44938cdf10e9249e670856f125a09fc14b82b716160a4c10b81fd19b217b40f5892705560bcc05480cb19c600642cb85bb0eca20e42b785ed0bf217ec2d08cb518ae19f427783050c560be4297839107121a0c37a843899c712f420c83831311249e670856f056e2c2c0fe892704ba0a4c10b8cd90bda0da449886f30b760a5c13f892d05560bcc0658597181a0062379cae3153e18c42fc8c790cb22a6c2d086230c8e14bc1bb83890d021bca670c92d04fe0a5c5858293042e07f466c85ed0f8e158466fc63105560bcc0658cdd981a00642cb85bb19b719643138304961724b413f8297103e0a7a493ccd90bda24b413f82970512205419a8197124e1ebc40f829d056e0aac17980cb0ac218c43ff880502be083454f8c0d00322c2c2fc86590b42189c32383010d1a1b5419f4c0d897a303420c4cd9802624b413f82971076335e40f829c924f004c4f482e1124d335614e82990b3207f42964cd3841a1f0a0cac9c10fed030e0cb88fb0556029c061813f028e0c740ca4ccf84fe0cd40cb8297002624b416b8ccf0b6933463df82cb110530de17a89b6852f09fc009892d00fe01dc00c88fd117a0cd40cb893f06be30dc15a82970b2d333e13f8013042e291419a8c37032e029a40fc5b70b5e00622dac29d0b6a207a666c17502f202f40414cc38012004c386492d82ae24b2614cb7118520c12645c7ef1916076439c88fc995f2ce429b4c8b995e32846618caf191605ec03c81750cee32fc0ab8a8a999708444624cc98ace32361c48c2a991732bc33b8cbf0ca216c454587fb0f92084c66182f10b32322c64680e517c61eb4663c56914593316109830499871ce43f788fc9983055c0bb4cbf8b56194265ec07b054132ee049871c995f19dc25d84bd195e12d45458cbb03fa083410987ad0f920bb414d82e50b2a1854308857b089932ee24e8cb0997312744dd4caf882632ba65bc1fd196b12744de4cb38b660a82655c27b0531322e33b800d1956322c328849d0f92084c658c9bd0fe1322e2d885ab1516055c6454caf896a32b62d58a8a995719dc2d982e7194201ec64084b5053a0a0c5454ca9841607fc3434ca78d361b9a50dca1b0389329632c85bf15dd328e4a3897093cb085c4f24c9b866a067c64d4aab84462aaa2d6c2830b5a17542cb4c8782ae126a63cc5610bf52e7e20e8b9e955f18f455749a7807e269a577cac915dd2dce1bd8b7296730de459c4ab786f62ada5cec4270856150a559c4c717392abe5598aae8be710742f94b55964a) (ReplayFast.packedGroup 6 0x18dc3198429051e27ce1aa87f6851f30bc31b842913e6047430f8bd118660cb43f287f106720cdc3c787c918f61ce4434807705c2279c2bc83a500da29246358275186a0a3c3e74c7b93921faa61ac4b5097a2a2a617cc2f111619043fd8c3386aa10a2617c429068e1884181842910e6204c1aa87fb0c8621f408e832d13e6187c19c83370f4e1f84617876310d201dc17089e70af201b41d28c6b04ea29243f48c19051f31ec0aa833501ae0a3c49b86650ca130be4e4884a94af03ac52b4c19896a12f45284c03980618cc31a8878980721f431f888a97a30d545074bcf8ac2159c4244bc1858e0daa214c4290c3e21d45e089c910992f062148893130227cc31a887f11da26725cec00f002e00643ca4b7d802e003c00c880096cf005c00c800f0e592d865dc8802940711fc5014b2d88fe0e945e74b158bb615d430749f3960618dc4f981ef06aa1eb2585c2cb06d52c0e3108a6f0f892bce00c870c95e320442d58b02942f16c421e860e93f315d44e949f3885207bc3e349dd808a012423d496b8ef6285a4b0c86d09761e724a2c88709761ea249fc5db0a8124b6109820d0f55249e2c28a58923f2f4423a405780ae2c2a48bc057125923f602b892685b3015c16c481f80ae207a2dac0570b69030e02b80c283eb015c0fa48fb80ae25aa47cc0571831233602b8c328393015c0e446e980ae1ba2461c05712c10d2e02b834a801f015c007401780ae005a16ac05705a920ee02b883a8033015c00c434980ae0d2245ec05711f5229e02b89f890d3015c45e42d780ae0b5a432c05711f1217602b89dc85bb015c16e485980ae251242ac0571199214602b88c2907f015c48b481b80ae247a403c057127d1fbe02b88fc814f015c053477b80ae229a3a3c7e50c82203a2abc19908f110ae03f8299144a00c40bd44298c6207bc3e2863d0ff618e4445863b10fa23b4213c84b0c3e272443940c5818a032c1394425818201c220dc39b076d07be10681ee87fb19f432843ef89fa0ff427f41ef8c420c1202bc86507de015c43240f5873a155a04dc303061218b4230802317820b34596405780ae026c2b088b30fde0d5443480f5100e0d9418181ef0c4e18ac32c85f10a55015e428809b10361d1c20d856100ae1184316862908a611541828b710a5608145b0405790a2109404d856110aa03d4403881b08360e241c68391107e27cc17f8525040a14a4578862f00ae217421387ef06aa21a4322864716ce2eba213c09b1036109c20d8429062603ac23b848308fe1dec42c895116f9015e02b842b0a8e088c12189010fdd2bc641f885500ae026c40d8747083610a42158b2110ba151c49b8223048603ac18787ee93e721441c8838d0136158440d8747083623fc1828a9f0fde189c46283550dda21a455d865a884b10944284895866e22524f6c2cd06d1109622880f5100e015c04d881b0e8e109c20d842508be2b5c230838303de0ce42b08389072220fc4f6886906aa1fbc17a88ff062626dc29282050a5203f407d877b0c5e1a2c03784930e020f3c256857912a2255442e49ed88a22b5c22f809b13da196c4948ca493db026c40d841b0c8a191c37e868d0dc21c04256895907422fb20f7c0f5100e026c40d8747083622cc181830906ca0d9c3f7862703de0be401182cd057e0d54343868f156a21a21f6c1c1059a0daa07ac0f507d91d2e21b8af281eb03d442a83410fde20cc0758c3481eb03d41a087ee81eb27b407a877b01ee20ca07ac67901ea1d2a4f6c09b084e10ac42c895910ba0d043f78cd7120126c636c833e9233007c46547b98d221b9a3a5c4250852078c28a405780ae1ee2379c39d08d5144603d817887df18c431b8cb110d1015e02b89c10fdd0fb64f6886880af015c1a0880687cb131c4a443e399520c2202bc9c10fde1d2c277886501360b2c2b7881b08360fb41f7842508520f941aa88690c6226c43bd8adf034206a40dd81b10f3612ec28888510de6215423f883f00ae096c58a89190cb217e42fd861b0c8a191c1ff83e29233026c3a3841b0b86171c60182388de7114443289c10fde26c43bd809b15be06c42b781bb03520d5443486310596206c3a3841b13e61684106845f18521bcc313891893e721944e087ef013615bc59a86310e9613bc165881b0e8e106c2fc82010b8e28fc5698948936310ac1aa88690e96026c12785ed084e2b7c4f98481090a215441f8583136214fc42e49f38342109421489f30a2203d442a49f3884e10a4510474b90ca026c165856f10b2206c3a3841b06aa21a4559874b10a9235e03d80e102f5218634c805a8fab131c46a422183f2092204dc8650136088443084250856184c3078677056e109c4f987d505c61ee429f885110ba15a4106890904ba0e0c1c4804b11ad297e115825a8fab201c19b87d493e7218421584250442183c33b88070c26208e15b836481372e7404d822110c219d41f683ef07ca2144052879b1046127419c89ba9047088452f8860814b12ec32840a386722bc204dc865173a33b404d87ef10c20884212842b0146185417189c10f71028e5ce886510c233b404d8361014a028c335835e8137026c3a5c859186a03ac086898f0ef5026e04d885910aa2184617886903fa1c2e263860d928e0c1204dc86113e62164617886904421d2c42a809b0c1a194407ac49d1346)) (q (ReplayFast.packedGroup 6 0x354a6aac5b707f9354e56f83691aa2131c494861b07de19143238b449aa307d443d8d031a9f201c00880090f2935266a58d4d1a92107c5f688529a9b0de45f688249a9700f402089f10ea135260e081ad19e61294279865b0c362e442b4820d168d2d96263892917da280427c86450c8e0e841fd8b649a8f0cdc3ec87cd0fa634ee263845108d60e843718d3a9a8b13f41f7849f0dfa19144944d3b88a224a454e8ad70c8a1bb20fdc1fb1a75350e34782bb06d135063d48c0b10e934ee69d87bb0f3a34fe10689129a7b0ce43ce4d3b98161e5c5dc878a9a6f01ec3a741fb83f61eec69b8d39866e2a4a69bc7bb1a6e34e408684869a73311c690835106a6344269bc353026e0d44688c84111c61f5c4ed84b5097a209c41585ad0b5e165c688887083f707ec69ac7c71a672ee442641fb848e121c0868ced06a607ec09b80df01c2311c636838107e213a423e41fb9a6607d410d81fa9a6704346898c6d027a201c02f80bb02e606640aa838108f9344e6718d130e1a2ee43904d138012201c0398d1302f6086c24e84b5097a193c00785ad05062f3c14e8597056e16ec54d8985109134c62d9829c80fb12f403e817a9a0b06b427e42479a0a091a697c2430aee1512696c327048625cc2434d05864e090c4b9888510fa224c26382431a0a186a3eac7bd0f761f543c54d2b98da201a694c12d1491349e06f80e10f29348606f80e10e9d091e4428893048e21f426388131a4234963d38d2391aa21ca690c247090e21f4442881311261f143b0883510c6348466b888f059615945594d218ec6347c3f088071a06348268fc2c106c934763b181f5100e1fa40e9807702aa05ca2b8c0eb1291091e0868483110a21cc4258247026e15c406f80e1188e1fa2123c8130906212c4398885048e15c64c687a6848f1f14106810d048e086c42587c5110a1d8c42e8c190b5a223c2c18570848f34743b1880703a607ec37787e883f7091c0fd82850666015a68ec763100e344e0e9805f00e634360bd8037097a0e5a02bc05702e933b609c8a4983a62192089c11301ba066463f49818226155c06e4263804e00d41e741ef84c618cc0f786370fee0d544c046ef82aa0372147c3b70cbe01620f7cd0d04c618dc3778a0f03de1eb4147876f14921fac131863719da1fc2524c483074a01bc2bc89c714920f4c2038a8b09c611d2687c2130fb534361aa86ee994f0ecc1dd83a3194e016203cc4bd00f205ea67bc00f00323472652c49d08bd327e0708978960712f40074a29893a28a24cec0e100be25e60e9813e8ddf098c31a8631051e26743c4887f021a25e41318631051e1e2431a887f0ad2083467b887507121bba555c7e3150707d464f4a099a06201a4bcca830f8d1bbe377884c884f111c504426384c60a3c3c3842712f21d8c1a6866115560d3c0f787c505b20dca555c263051e1e1c1b088e5160527be4e087fa92f3098c449863d06821fea458c1df069118e61788618884f098c213888b0c723292213c2630cde098c33c828f0f0e224c31d887d084e2214131828f0f0e224c31e87fb064a18ec43e810d0c3e0dc40a08c450642091c3f480df1a1a21ca330c1df039a029a131c28f1a1e1e1c3fd864310fa109c13189ee8c3b30643d3426384c6343c3fd864310fa1904445881311620ce419b87a70fc221cc33085b30c3a223a330cd1f0ca1098e68787fb0c8621f4147878704c6109e24184268c430e5452842639026098c3f083370c41098e4f78873116219245558d0f0ff6190c43e86411116204c147878706721e9c0fa8b871a4611ec23a8d13020e138c33087e914a21524131821912f1348e68787fb0c8621f4320888b074a212c676c38919d9188631088c68c3b18742cc85b70b5e29442718475074a212c2b183890a55347e5c38c189557347c42587c5155621ca690cc3d111d347e68787fb0c82222c321887d074a0a3c3c384831162199423a4d1d802e1dd268dc141028e042c03480a69a331d0c40b883d17e21a3a68bc2bf06c934560e980a69a27344c29f4ced8c3e11825c3c2831385233600788cc955708346764571859615c412b8aab170d344e33084749a2316ec5c34d0f86aa22c2686ca890f4d342e07080df0fd1342661c86149a0f2ab434f48a39186228a67dc32719f534162dd881c9a070ba4464c1d3119134063078cff8196184267ec763066e21743f046938d26071267dcc6d114d33e61d4899699ef18742974cf581c2017c0a34cf180d6307a677c06b014d307e0e98146970f0b2c5c348b19162224c31e87fa91630a3c45888930f0e18e431d8327111621f4121897295070c9c60f4a3180c631140a188bd006209aa458c8130f8a28c414787870c422a0c4584ced8c3a33b2541c76306720cdc3d387e110b2075c25d81f502ee05ec0aa80e10fd128c640987c5051e1e1c3108a3119ae22c2518c8930c761f1414787870c3a223c1068565146223744258a8310e5317e111839b18bd28c64478565110a0a3c3c388930c7621f40868639111621cc23d839b074a212c2198a3099db15ac5414cd78ec60ce419b87a70fc207d42d9880705d201dc342829d050630644ed80e1043932c606f87b2994b19bc4494c7b8cda19a240ec549103a1502619c5e10a9130be2d78a5097a316dc6438a5088530044004872c851f10a41a389ef185e) (ReplayFast.packedGroup 6 0x1cc54ac7a107c70ce44d483e3158e3122039c8870f7e22042ae875706a601cc1d58d390fb60d44403848719de340c4418cd10b8615fc2fd820d152a2422057c0af143501ce67180730fb5338e676848306a207d41258321026e338c18d880080e734e43df405780ae350402b80730f8e034c4468ceb090d35c625e8c9099d734e43f18767100e08ae1d688670eca04740548d0311220b2c56f81ad041a27445db8909004208ac675407380ae1f1c2418d3310e9015e02b80730faa01cc02b811d1ae135ee2638d4d12522fb430d86450c8e107c5598d6b037235e63d18d77873a1e5a6bacd3f0f3d35ce01e804108e135c624383ad1ada131c6b786af8f3a0ce43574d6f861635b46a58d571ad2249c4884d69883e0de422884c712b224a430d86450c8e17346b48d6a9adb1e7c605886a9ad7107c1b483ef151e0aec1ce86ea9ad306b40e08d6680e7015c24383ad01a60c2c08e807303ea35a43e087b70e5e1eec3de87ab098e11446b0846c9ad332946a58d4d135624a45f684c708a21914323841f0c362acc54781ad0382359c56385cd1a8d359e56b8b9080e7015c24380d30616047403987c10f6e1cbc3dd87bd08a2131c2368d610f5625643e18d03100e359600880090e41358e14185969ac30cdc5bc8d5b0d5a2de430d83670b9a0704351407386a6015c24383ad01a601cc1a88cef1a9a35846a884c712522fb46ac861b0c4a19143238041083e2acc54781a1035a070409e80df01c22b5c39685cd11b135864d58d61098e24a45f6813d0c8a191c020841f03422acc5474d6181be038469c871a951f0da41f784ff05922a3a677c04319dd26ae69c87d880e7034c1a98057090e04dc09c807306a228346a68d5117da131c020841f0c3616ec55989ab06660a0c0ba8173096a12f41fb885893570d4c19a815706a22ba42cb89ab014e217468184bd001e006a4d5c00907ee08744d54a0d8022055450680a69ab321bc47189591a0621c26a8c8790aba21e46a882cb0b862a6a039c139026e0d4c02b8ce306a201ca652cd390fad327638d807d14a901ce69c87d90fae1c6c2288009014e01cc652817a84371eec605878a80af015c19080d30566327424183a90435015e09c813701a6120c6ac87bb18161e2c02b8d590f76120c605878b026e034c1d4811302721c8418dc00907520d4c1a880a700e635840b9421b9ac20cd202bc3a903ea0c6c23e821b03320a1402b4d598906356469f8d5e9ac3066423e4d5f8f3a2ee43cb4d5d86721e326acc13701a6120c1d4813906a611f40cc84e91a7712d40ba4c47856a20725fcc4c715f92f164048bc3894e268a48ac80b098e091e12189290c4a2f0c23640d3922a203440a824701a62fe440584c7064e090c19089e581d62bf4404491581a6090c48a8d2d064e0c840988365056e2ed41354915922a034c4f28823090e0c9c121810d133e311c400836701c2018c5e249e58eae0c9c121833717f21f6c243832113ca201c2bc810518d62002696c32704860ce419b878d064227946368917020a28d4392491581a624546968823864e090c0378579104609ca48ac0d3064e090c19b89150ece1f8c19089e5100e041451a8722922b034c5fc83371a760c9c12184870fae2794190806f0af2041448a82190e9d34ee19382430a66121c1d6806f0af2351c13982d305c215140248c77014d1abe32d86a18c4e0c0a0fdc4a719e5034e0fd880903f6203440a87af0ffe201429980d30d420eb4241880b098e355c1d08d450dc11a860fd8b610f5d034e123880d102a14cc185811d16c20eb4241880b098e355c57e83a103021b9c35780ff01a629ba0fdc24703f61a844364c4986ce2a4e0d281b50d1d26a617c83028d431efc3508b0490c3251c18146a1910e1efc08e8339066e1e843ed81f506a226a43508807075a02a46818077110633442b789d1176e088c62485bb0bce17e42fd89750b42087421c801d10c21bda350c3390f420cdc3ed81f513521efc2438467021a33b440380770d420da415b8cd10b660a8445481fd196a05da350c3390f420cdc3ed81f51352201c05487551052215c08e86a1030605fc0c08ab5128e18943228647060a082c0ff8ad701aa22b2350c6a1038a196c35b86250c8a191c56b86809353004400488008d43071435b86a11599095e27e83ef093e1bf20fdc1fb09060eb412385330616047412b89271a822de43ea8ac7122221ac427874d0f3a131c0dc836b16160fbc27f82c9135124465bc8c0b12221e7a493c3390f3a1ea43c987991a761e7a12bc1fb04ae249c3e38a930fc61d9c4038d03187a2242493c483075a14cc5bc8d5910d620843a687bb098e2b1c1a98d390fae07d41a88d2111c6276c0548d03093a12d425e8a7b10e213e44138457124d35661238b7909060eb4299830b023a35643de8911898e355c57e83a11222356e07f80d306053566241853306ce35265638d4b075a06b40e08a7b1aae352461e8d509aaf131c5cd4a7b883e29ea6a4ca930fb1095e12381fb09060cdc6a487670f8e21fc43a87e3100e0d4468185690cfa224410682cb04ae088c62485e718ae354e24e89a29a93120c1d685331a921edc3d887bb1a761ef26a4c337048e120c6a4886b109e20843a687d706a60d444718d0310e22ace165856f156535262998247075a120c6a38d491a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x2604095813f034207a406380bd01920f541c1801d03ee23a43d341f7981615743c540d3821a14cc02b80d303ee015c4cb40d381a6015c4c0810d0a6611ec1d483bf078a04fc0d081e9018e02f401b83810a96302c3c580ab0f1a09fc28d8cd481a7015c086853301a6265c0fbc3a9078a04fc0c9847881a7152c02b8981021a14cc23d83a9078a04fc0d081e9018e02f400ec39b003a0e040fb8c0b06ce0cdc5d5878d1a621e9200ec01d17461e9a00ec01d03fa0d9c19b8bab01a5240e28d854f0a75059602b853319f20434089c1130256067c23c412b86a233ba089c10d027e071c0e9847b0092347a069c51b148214dc29d890915ba172401f8377071a16a43898711118a1a043238aca81570cdc4d64057815621d40558815110e034c02b8113111a0c9c60584870f52059409580e101be242c39143e5842e09ac115c2d305c2029a0b2c81500de0594082832704561c8c4a787e3066e22541b28891056e2482115c10900de1d9c193822b063e224463887e318d60864053823f04e10c7e084806f064e230c18f8272845715ec1e3889118e21f8c10c8b1682cb1d9c193813d06a2148a089c48310ea0ea4443810d064e302c3d48ceb021a044a098c0e101be1cb2096c23f04d5044e1938d291a5502ae115880d110a1d54414885701a6220402b811301d60434082812d026221dc243886d15fa133426783e50f420ce44d483030612240c31382f7004631943438a390d662a4c0a6836b015605921f2c54f101a0f94633c80d023a319a658c36706ca02d415c8a1a98cf057c3aa885706ce0d9405a8a1b0a3630021f2c757064e0cdc3ed894f100e01dc1708801019a0f246354113910a1d5441488571102093c185811310ee0f94243890310da114422f8ad711ee23243d083391352128c18183090c4e18ac17b802318ca278634386830dda1afc2e482350a9e14e2464c0e1119123de19383510eae08ec4a783530fb6029c44a89e111050f963ab8327090e01bc09e81a106a20f94291cd291a29044e3ab875510ae22041938483121621b41d488450ab6044c1a88353014e02a44dc845f08c22b5c1c588f70f420ce44d484a306ce0d941818523034a300417b8a3891ef319c464c0df1001044e193890b02262004031813d0342335c1f2cba30f4108ae06983e504561304263880b021a120c1d4847c84570f9411580eb021a20244058afd102508ae1f288c90f2223dc1154b319ab211aa47bccb1101123261f2880907ca034c40780571962202c243806f0e7a0c9c4ac881106a215ec6be83531186029c46488f684af19146b38b4b0302129412b8b3109fd35f603180e11a5204f468ac1c7014d32c606984830752015c4dc8cb115121e42658c32718da0d441a980a7121634a46338cb087cb0f9468a80eb021a21ac263846d1ab3189432d4d1587ca015c0698d15090621ac4378d41064e0d441a988e31a52348411d89e112b221c268ac3e51a2a350262cc65b06ce189419c8c590f3d3506051879c9a2b034c1d483e500ae34542434d2980d2074c09e4d15864e242c6908cd699c7071c68a4c6781c2335a1f2cce318ce03ac69483e511b934a602b8ce318ce0114082810901a6120c0758c5b025a24d262dcbf910f124d662d84c700de0c9c1a880a7126a21ec2aa85c3098e0c9c53e8a9b1a820adc62e822304d6253c10c879498b70c9c62d8d1f86a2029a62dcafd126a316c43d493580de15ec4618935123a09d4016879498cf338c02b80d309060eac037832718da0c8411d82b31a3e35b467684c711aa0d4c053895911c21e941c1857b18cd316626387930e561e6423689590cb6186c1b483ef1ac2191432385cd18b20b4268fc321056631b42418d29027a037c07087950e5a0d4c05389590e16084c00d8d030e35338e069805719c6121c08683a91a3e26e44e44d5189e6251a4dcc625137129b632c8c650b9229b26a0c6230caa14e268fcc0b0f2d33b660587a299c7121c08683a9064e338c675c0df01c231b4190823b07e211f41a984e899c7121c1d48cd7821a0c9c63683211a520acc09e806918ea029a668c39d1aad092e279836680af015c409805704962212543ca870641092e02b87c500ae092c4398c098bd230243d345e986721e9a125c24b00ae121c0698cd70bd2347c3f045e991161d8c40383511a0617a4548859919a20ff2125c05701a6092a4dcc9b90cb5092e125831b9a721f82125c10d19da120c0fa835104960c8409b831b1a39335e069888b066e335c3f0867d06a217a454885990ca233466b18c18838702dc0e14c49833205d25c7c37906f62094263846a952b2e44317422b978a202a02bc05704561836405880d102a131c3d7820d0c191abe406849f094a157439d87ff100a081c2cf890904c71bb41c88b8e84571ebc24180cb96c22022039c1c702e5015e0698057008a0434082812b025a01cc42b88290eaa1efc54a87bf075634e43ed880703ea01dc4ed880102e612d425e800f090e16bc4ba8d03115215fc065826280e701cc6a08057021a01cc0758d6d098e2bf4357407380ae043402280d300e61f1c69c87e3111a201c1158486960712d4581407380ae043407580730f7a131c57e87ba80e7015c084810d01d601cc069848706a235442638afd1ab101ce6528d3917f21f6202bc0d300ae215c41487550f7e) (ReplayFast.packedGroup 6 0x7402b8257077e131c1d58327028201bc23880eb02122bf4236862506a2238c4378aa5018621c2238ca4902890506263814110de261c4234141864e31b423880eb06a60d440538d7d028201a406f8b76877f21ac1938c6d077e0d4442183530712029c357806903a607d4693814684af0c9c54980df04ad22fe021814288e32bf4238839d1081030e2bd80c290bb35b42638d25098e1f54051879d15fa03ac185811d028a21940d080a918b11c2e48187d4877f0c9c037824b10f221ac1a88353014e074c1df81448d5f21e43ec8213121115c60fe821306a6230c3f080a70b661a122abc213131109166b680a304890efe075893484af0c9c0868a93132e242c07083808497041406f8142848b1e746bc8d568187111c1e9401d803a015c122401d8186202406187af135a030c409873d003a203c02b824b1016131c57e80eb100e267412b80df0f6607d446a892884af074c57e80eb027e01ac05d880302f612741d7424b8f5e17145b040c384961f1400e888b04ae1e9c06180e101be1fa469c81f50fc1095e12b85c50ae1095e439898d1095030e12587c5003a222c02b83bf0186347418d40c381861d8c69c8c3d0fc2223c42e85ad1831030e3b18cfd066e30643f082830b5e01ec19a80c31151092e2ab87bb0aae092c12b45578aae095c38586af1ad91f56676886e8e1725e4357c20d0e15155e0868057117d095e12b85570f7a131c3d887b7003a015c3dd8d57129203ac1a98351130e1ed41d08cef0dc204fc0d08d44875f11441d78a008aaf095c02b83bf0435095e12b8c0b0853213c3a6882107c5095e00e811d0aae095c233830b0f3a357c21483ad122110a66af83ad124d095e12b8556863b02a44034257803a1abc00e846708520d4c5c784c700ae0a241a8825701d6011457e88071a220c74678425786a20a241a982570faa0506636814084af344412b88e28fab131c3ea8043027e06841f780c706d22b7c494861b0c8a2d123eac1f5100e074c09f806b1a251abe2638d73061604746528d571292107c3578b79158e356c3568bc90d451abe2338bb91a8d10a61a9805710de316c07586af0fba07d41a88429100e074c4ce8a0d0e591abe02b8337015627ac6a485728aaf00742ab87a30f3e17146af455780ae155c1a98a9318da050408289ab1526201c5658c1e80e705440394557877e26ac18e835103ea0d4c2ab879500222834306c1d3100d155e0058009100e2b2c64f43bf86a6043423d83510092029c0e9813f0176155c0b9401d80ae0074122c80d048a1efc3aa882910ae0f8c3d08d39119207d43ed42458f7e1d5c3aa882910ae0f8c3d08d390fb607d4122880706a20d4c0e98a0d028e017c40042458eae201c1a8835303a62834400805f063a327a00ec3bf0c1a1abc1df801d0a66015c086847b0752043439e853306422a1c00a800d048a0d4c0538cef16ea0512357c3bf1026007402b8a931016131c4048a9310162bf40758920877f0efc3578a150f751abe02b8533003a1abc1df830b1a96047452687b70faa1ef407080df098e25243908d6103ea1eaa526c1f712f235d2357c10d08f631b4543832107520054006824506a6029c6778b76877f028c1df457190fa131c69143bf80ae00741df87bb0f3a32941a9835103ea238c0e986af028d0efe02b801d15260efc3b1887d06a6131c2b88141828605041a880c1014d0efe54983bf0f7a0d4c2638d5715fa0e7407587b50256050a1dfca930aba07dc6b683bf0282051c022810500962b2c3ec82c114992b2e40381f500be1e52549c10d1243050c0a080c110c9007600e8809003a21cc00e89210f7528e605c84fe924300744908a159a8234840fa8ca492430c744908057003a28541a880571aea2e3c2638d73098e14cc1a98d7b125225645f6861b19de19143238d6b034204fa50ac53306a20d4c23d83a919de04fc0d08d3d06cd248600e892093d70b0410380ab04ba068450a4113822633e2490c35300ae32940fa835111c6074c09f86af941a017c3a7401d803a248440987af0d5e26b60fd87908d5f038406f87b303ea1f2c10386af137922fe45f862714dd248600e89210497302c3c580e101be1c840fa87ab11aa0cdc32d824b1375248600e812900ae302c0fb89210f3e302c23c84c1128e20dc182492183ee0074094805701c2037c49089799a4e07d44d5492188f60e040fa88bf11ab189c4968304803b007440988d501d604345fc880a91ab007402b88d50f22129c5e1845f1016189445f48d58e7a14cc02b83d519f2200c668880a917f27ac32d43d586a60d44053825799de25e200ec01d098e114412b80eb08d9095e00e84c7023a095c69284c708ce355c46a839d1ade1e2a12bc01d00ae095c3b1835306a2029c0e9813f00d6334442543c5841a097212bc01d1aae0e7420f84c715fa35cc2338b8f08a2015c0fb87b506a60d44677892912b2186c09f85cd0342095c27f80b906d107de6ab84c71ae635a200ec01d063a1ef46b6835303ee0efe0d081d301561f640fa8d4e83ef1ef402b813f02562ee442141e993d623520b2c6e7073d034e1c68681117d031e2628aea803b0594604835301a60074086805708f60e6c60581f70f162eac3d283bf027e06840f480ab018e02f4659878c877f14cc086805708f604ac1d4401d8a66043402b847b0752)) (q (ReplayFast.packedGroup 6 0xebc30d82a7094a2a043758905174915fe15383108287063c00e832b019614443dd8b6f021203ac2da87b50c1a07d439080e100ca050a288c9c1031d07a60708510831f063c233801d0fe21eb40f485c50afd063e00e878f003a063c3f940d39482034c484418f803a1eb439c80cb065634e43e481f50afe04243e7806501c201ec0c78cf1028e029c0d0827b15be0da43fc82b71a61042606f81088aff15fc3d646c183fa25ba065c0cb101a1efc36087a10eaa20a442b83e285930b240da836892230b0419d836481971b040658910922b26f422f8455195124464048791094e244424189a3101524464018809043726343c840cb8d82032c10d4905835a338247bc03d007e0c3a46acb25104121e65e583391abd1b06360885d8f7e00743dcc9c10fe91c2e19b83088ddf242418f46c1803a032c36087bb075a120c3de814104ad1b0600e87ad106603ac3dd87af090e1ed42dac60d03ea16d4357c0e101be1c822dac1f507121f142b387af02121c84004807b1906276c0bd81790342071c0cc815706d2029c23e82b704f60e6c2da83b308661f0a306c7ab125a0cdc5eb455f803a0ede4e087e4838713f40e184f88213041c37740cb803a042440287ff0fca202450880cb075a120c4058d5707421b843718719076d042600e81090a66157c1d684830c1a1fc43a68821109e21ac43984c718762acc32286471202227454782290382091a306c4830b8917363dc83a08b8b0eb4299801d04ae27043f9455f803a157c2b9c9c10fe1157e00e89c10ae104be3228a8e825706441af4109803a04241d68483025607dc097886e83ef04bc12b412b825621e20f4c7f303ee1fda084c01d023a121c233857f0abe07a4084886e8abf15cc445855f109507a60848bb9108d000663e8b4b0d3e1a3c0f486ab000204022bfc7f10ae32ee43f544c3871a2804238c4050a6111be0ab8d3a87cb02dc50d422d845a15746518c43052e284a02bc22d12e2328c6218b5d05f60bf40c485cd02021aa435680570d050f562d78017001e1c321dfc0b514710ede2638929128e186c322864706221bf41148ad90b9d0c7e1c48531130a14bc202849f0c46147428f82970dda196415386c1046d0966188831301f62f4a12bc4671a9a355c494841f074219143238b650dc2129437e424b80f63432123cc3b128e186c3228b230846296a122c3910a5d07a65928a630d0505ae1c487d08283131c3d687bb0f8a30ec31383111aae04d629a861a825f131c6b98bed128e25c46b487f082570474095848311ba1fcc3de855d021104ae3f587b5109615cc084411387122422084c22d12e2310c5ae82970a760bf44a3803d084617341bc84cb02021aa43568b5b00af1a8c1648aec803b007443a801d0212044c40a888718161ea402b816a8227007440a88871126302c3d4810900ae223412b887f08a2044c025806f109a156c1ce846b077213c422f4113803a015c0848815110e302c3d483270496044c0708723129e33a43f14113864e051c0e98767100d042600e8815110e224c3e380570212044c43f812b1a6634e4025801d112620544438c0b0f521d9c02b87e30ad2083412c8223025e0c8409a83d4825721fc6998d3918161ea43b387e30ad208340fa812f02561c8c06f86ee825f0eb422885330ece219c41c80eb15fa11bc26183a10dc22ab450488908257038409f8351193e3452089c5c51a69042600e8893102a1f1c443888d1a721f8c2ae8c0b0f52015c084812f02262ee4025884d041a09641118c77025504be549814101c207d43914109803a20543e3888718161ea43b3805702122ee44268113026a04bc1ea411391261f1c4468bb9109a0eac40a8d390fc6302c3d48767041a24241c183d1141215fa084c88718161ea40a087c7110e302c3d48d390fc60434084872301c2044a0a0c0df1301042660581f50f51007600e8057028209143ab81e9076e21dc40681091a5a208c422898710d904261218757064e091c18f81091192228c1f28883112a1f6a1dbc2430eae0c9c03483210212311c053431f8eae0c9c0c7814703a6347a122c141048a1e844408885101a1d544148857003a093c185886d067226a44dd8303061212ac25186270c5618b417b8c6508c2008c4f0424580ae007412b814110ee2204442880d064e21b412284cf063e0edc2a78c66876f1d5c19b87db03ea201c4648cf0863f015c00e8141110a21b422888450ab60e7423780eb048e012c1c483b6848f1d5c193860d02890916193831f12922114075806f028623dc4644141803a0c9c02b814110261cf412281e91229091600e8057101e09144058247178a1e42123c4c7063e200c03789e5048d0c7e1ce8b30848f0c9c125890b028603843d94245864e015c086899704ae0ea43c8806f028a068423c88090982318a0a0c141048a015c00e832718da07a46b684c7003a0c9c123424580ae00740a0816b864e31b40f48243103a31dc15a80a700d2074c4518147120a179c1fe859502d60cd20f4c243064e04344cb899f121628c41c04141803a0c9c127805702820c7c3d3824510e604340f4431f91160c9c636825710fa256444783bf00de15ec18f8470877f0c9c4398959111e31b44258c9706a215c20a0c01d064e093c02b8141077e0916122806f10b90efe086899706420e6c111870a8283) (ReplayFast.packedGroup 6 0x1bbc67387da8ddf01bc0fb81f51192200410c807b12ea00dc1ca8b7d02ae12d40bc4247803a00043fa82f5101a032c1818339066e1e843ed81f703ea23244008063043201ec01b8397081e12f45f483fc83d31a3c0e1cbbf061104d60ab84b503d100060658921000204d440488730dde131c42788210e9a0074419891501d603f40e081b90f3a292c5f6861b0a6a0a9c12388950fae07dc0e146ef90d60bd45b780a301d61e740848933038707d43a78d210012018c10c807b133a04fc0d081c706d2029c15b8caa826b04d40e189208b1f17242c743af82ae12d424d431f8a9e26ba0e1c73b0ffe2014065824f023a24044198971098e2f0c6ab892901fa186c37783af0a6a191415388030a96070c54086c7063e07b411b49719066240439d87ff100a047420d894112e2129c53188ff11d2008c345497185ea1cec3ff880516e21a2c22a8a63161a23fc18185250c5e191419f86d91501250617a86eb83da0c12310c80f121e200a1e3c49f0c360a9c3754315893e023426586ea845b0da41e385008333131c18a8b98826b2484065822d01461e9c0cc887d106603f409a87e10196131c3b0883510c6248400e8a4b1aae196c30d85350c8a191c15384310c42127427c4135898e04d45258d570c3614d444585790aee212c4a4888e8c4318840fa81f70fd2018c10c80e100f600dc1cb890597d23552372c4cb1a091b3e1b48501054a05021e3c2a3028108be3458101045e28da116c9210002032c00e811d11ee2dbc525897701d606646a6822d062a1f646b681f503ee0f1c69387950dca018c10c807b093a04fc4ba81790342055c1b4800f056e269218ac97711ee131c48a8315113a355c30d81c1073a0a9c3678246833324845b780eb0002007423c819919351bae30d897715021bac36889050b860da41df82d08dd7129430d897715021bac48286b28dcb25dc5258b6f11ee2c945318b4b02021a2c356822f0d46148e0e08369017214021e3c21511fd0c5626382571aae186c4a385350621000649080cb003a000418a88090e9a2084427887316de292c05180eb04461e740fa81f71a421d3c031821900f600dc4ba852309060f1c1ca8915104e068423745238432018c03d80370012148c12543159242032c18a86e5090e202c3778d568dcb1cec3ff880505ea0474233848310060c141c48205042a2c34419868b8d221a2c34186ad020202340438b4b18aa191454043158002032c00e86e5090e0c5405187a70c4301bc0fa81f70fd2086403d8975183207a40ab80e10c4200da18ac0cb0dca121c1d6892105ea0c54000801d1a9a292c4bb822311fe08544a083c79ada0f1c0fa8d269283245412b889d038225521e3c06f1ada07d40fb8795043201ec01b8975078e0e541388b9d027211ba372c9210002032c00e84830dca20cc52580eb044622cc3b183390f4e07d40fb87e900c6086407089408a4704e4291839705a62692372c48308ce248400080cb003a302c5b78a4b01d6088c47f82150dca1e5c4b881f503ee038438646e594962dbc144824f023a2b24372845513911b964bb85670dc925de21184210c3525c63cb81f503ee330c38680630432250612581391282148a4acc37706fa14ba372c8f70dca023404384cb035a2d2c61d8ba506d2191416886d115011b9608086a90d5a1aac34186e5045e08c41d1868f1262273a000c92105ea000440489338fae23f619b83028003248417a8cc500011bbe26389010c360ebc29a8932875f131c480861b075e14d4407441b842623fa09ac4c7075e292c6ab861b0a6a222a000c9210196093c08e87cb0fc21f343e98a4b044604d4233848300021f440b585670dde07f410a88fd0fba106c2bb87df086625dc1668ca6883709c42a2804b083523f65b780eb0a660ea44dc8460826b121c3ec83ad098e355c09a825680031f2c3f08c0b0f1a24843e987330f9a04dc09c813b1496088c5b780cb049e0474233848302121f440b585670dde07f4102821500021f7447e87df0866329c49883ba91fb11bc4f1857704de2fac17788fd1939000623380eb0a6608cc1d4800108fa127462446ef8ace1bba4a4c21314b9248600e87f1003a1f9439c80cb181624843c787c903ea07dc3e7821901c201ec4ba8c3502f6276c0e38935814e249e1698caa924333a43f2485d8d062f1c34f422d866e2de41b2836705720b144dd84a509e62e4432d40cb8196217202bc55d045a015a149c293106517162e28334922b131c61d86270c4a19143238311113a11ac30d84ff054e14d4218ca590b9e1bac38f84310d4d21e630d865b0c8e2eca367c61b0cb6171c56c8b908d672a841b4460d88a2115408045c5832e05722dac10b08ed157e2d588268a2316dc20c43af9202355c62f861a83ef037c0aa8335050609ec095817302ea01fc25a801682cf16ac532414d82aa325400b40ad894e245422f86b30d1e11540db814d0a0202b40b340cb8196157c3d7418f969e0c420a0c0b901262e7c36782d08197028c0a0878b031e032c3ce801d14222dbc3d180eb10f20eb448781f70f3d034e28d854f098a24241c4838d075e196453e8a6d0b92034c0e082c506d10ebe3228655195d09161cd853a841f23d401a83d08287083c1224141831e00740a185110f6e1ec439787bb0f8a1ef4263814104ae30ec32286471202))) (q (q (ReplayFast.packedGroup 6 0x8341c288ca878f12d466043c191560b4218ac38d08c90506252842f0a01034e2658bb2818f2a74456404d800201343c38885160e0134000878710e622140638761106a218c06982f5106603bc47f89c116e20814348800715021b140a08645062219642e482368283191459740d3809a00043c38873110a031c25387a7066e1f843b187fb100e034c0fe820d0f8a0b840a08685098216cc44781bf0d65095602e80ed1819034e026888510e61d8c0008787037e1fec40380a90ec220d409380d3060a18b4117839108c108be31682f705f22724081c6830d2e0172069c04d110a21cc06384a702061e9a063c04d10e626ec026887306720cdc3d387e1018e0834069414180ee0b844ba868518322f42069c215040a00043c38885037e1d8441a8863153a298c22f89a308ca261434386830c4a21f41c1838d10961a5c37685851832034c3fd88330cb603ac2608c8708fa11e452883c100fe1442069c763100e02a402e8126818f01344de8872809b0004026878110521d5443680c706060c244dd862d15ae118401188c501a62a341b340d38dfe057c2568491128d031e00087811052215c19c83370f421f6c06380d303fa0bfc10a8205041a1efc0a0832d0fea292c5b78223033206ec4a682a70cb2186c312864515dd06660938b8d06d1050610687bf042a07f424e87571052215c403885901520b844ba86850b3216dc2d98b7d1106123c0ab856102ee30ac0d0845b080208bc09340d38eaa20a418286270c5a2b5c2308391118a1bfc25684910cb5031e53189bd08be268c232862508a6008c3aa882900021e0410286870e0e196c55e84d0809b013406383671aa20c0a063c001009a031c583877c818f26ec026c00105e6248419c804d01a61da43ce8799037e049c4c780c70282129412a82f5149623fc1b4893116e207b4151894c82831e744c780eb037e049c3cc86e5137a117c28084fd1346119400f862501660ec42608d6d0f2e232c49b8c650fa9034e02683370672000417989210282034c3be87bb0fae06fc0cc832d0fe20bd4525836904460adc4e64199909e12741a8835311c602a403b819907f20fbc18a84c103fa321c4ba8826833324540cc431588020fbc2388909098e159c437886b11da21020ccc4af0e021a34322865b0cb2132c2e586a281a70cdc0698a4b16de25dc0cc81bf024e0da449888ff0546007c12bc1ed129906665b780eb1496088c4bb800106160cb40cc82f50eda1dac3bf81f516e223fc0fe82050d16033c22a8b0d0eea14941c4862f0eee191403383c704e2130464440d3893e12940698255837e263c093822d060a08145b881bf15ba263c0938931045e18945588ab6845f2724230805d0a4a1a5c31786450df908b631682f705f2272423083910d061a5c354805d010e2ae45ed40d3893e129419b80010ef21dbc3b6876b03ea034c0fe82ff042a081411680cf08aa2c343ba85250a4e14a4004862f100e191405482e10d0a1bf42d98785062a1a7c15f8bb30bf108b63bc8b3b0d0e1bb432286590c5e16ec2e4858708b61e0c6158243191d034e3bc849f094a034c116862b16e22c3459d40d38ef20e24182877701a6251a116c52f1212159c12b87830eee23b43bf4141809a0cdc00082f312421b9448a81410616292c5b78523045a06fc3be8a63033208ba116c6e5164e08b2117c2f5164e2dc4117414180021b940a0876f04aa1fc20a0c001122a1b94593804d066e0bcc49083530c261df43dd87d7037e0d4428084fd11c6130417080770d56321c1b486cf028207f415f8ae90d091b3e0df86e5164e1b3c66d46ab897a12d4413882b0b5e0a72309c6e504aa00045318915164e1dac4de8215040a261422f84650d221a1c3bb862908a2149c1c686e70efe1bb41cf88ed167e1e0a069c4c701a61dfc476878287fb16bc14189fc84ab06fc093898f137a117c00f812f840a2ada026c33900020bcc490824f04aa1da43ce8799037e049c0638053009a04bc25288370ad228b41828627118a19642c386ec825f06fc3728a63025d095600082f302062704490876f0fda2bda097c9bd1952350a081c30b0002093c1988337020604bc3c388730ec61f840fa88071772212c0df824f131e049c075804b06422a1c5c182b7059609544478b630b6615d422383831316184a097c00105e6093c1988977122a0004097820d0ad211c419c84af07fa1c04265868d0c8a196a238c40108e10ff62b4820d12421c42097c569041a0004490849d066e129424f8bb900aa166437783fd099606b42f6812f0cb5040e00088d50f0e218c3b08763100e02a40df86e509fa350c26386ab185a040c4c748d5800224544908b2711aa2412490c03d131e1c9a48ac647098a196a482c001041a15a448289210a5e14c431483ff08ba2452490c38d07f624563be81bf0a0124162b4820d0dca000412783310e230cdc02a86ef98da201c05486ef0c8a161c32c46ef8d02236438882bb168e2a6c2d440558ad22be200ec05517a5000600088750dde000440a8887003a1ff417a8c0b0f522414181485d80de0e5401b420384062172482c815066e1f8c0fa81f70e46086403d8975026a324425e89048ddf007400087c713821ff2123c1a503d1032e10b823d04dd00060008247003a1fd417a880d01962fdc3d040cb8002203400e87f50196) (ReplayFast.packedGroup 6 0xc6c266c1f703ea11a668589ae871f096c09887fb0e6e25e218ec38f08c9063e19c88b2830f171c114818e830b061c0c289470625096e4bb8339026222cc3f38737048d07a61c685a116a5060e2e1846914f904c637c85ed063a07a412d8a09064e194c1b0889513d615844bb8183059a0afc34984cd129e0d4426784bb06a604c2267cd2d0f45133615b83270fba1ccc3e682430642245c075810d00d231741358afd099e07f42668d068d2725dc27785c30e221aba0c1c6f9063a07a412d8a09112a15841b481a1064e13bc2f68653016e284c25d8353030607d41a881318262090c3ea8c6d0642245c51a80df021a0fcc2f3881c82631d6c053813113b5060e19387dd04860c84075810d0fb2114457e8a9915dd02de4bb85c314fa17ec2fc87110c36191432383ff016e060c34949eb83d2225437c831d04b6282419384ef06ca0d9c15f81a112ee27ac50984bb143607d4511824310461f546368321122e28d406f810d0e1a0fc41f383f3130e2e72511c9770eb21b5636a886094370d9415f82cd06ce0c9c1b087dd0e66090c36a8a1b064206040868afd18b9284e193878d14461e8c4f3835106a6029c1218a35064204143924a098f4e12ec50989d7912a1f824bcc56f0449096e2f68a0904b507a62f681e88dab0d9c1b280b512f10c763c385610bda07a437c87730ef213bc4eb831d059a0afc35787830486292432286470ee61de436a4a4989de196432d85bb0be21c9c64687770a8e1dfc2678ad284070844101422f88a208ba123c339048d28e62b38be6938f19044e349b58af226d230fc40908161942101c337040508be30f8b20807700ec117429383de0a4a12cc64304b1255647b89548863108c21849b98c3e26e21f2c41d07c928c60048a30922f31b448b4a15801235f24e3c55317b118ee31d8d56936b120c4e347078c7e1c1a4acc04114f5030e03680c2920318fc4da483383de20ca156c1ef120108861568220863b1be43bc87730e4e13bc1b489590f06090c4f08659156a16ec2e385491436012418e495989de1abe4f08a7c84b707a437c89d7142a096c51c82250f1612ec0fa8d65100e1abc4ed4225841a25641124a398df207a44eb8a1504b622543d587cd044b0b2c1b489770df213bc1068bb713a224c418286270c560be455a8143044928563e287a70976284c3f083371879284e3b181f5100e342c4ed49d78df213bc39387790ed60b2c1b48a1f13a20c1449886270cb22ad42e38a1a83d30ce40f48a09142a284c1b282b7064e152c44c89d7179d28562b08786941315842b287c483d30ce40f48a09064e057c4bb836506ce0adc0d08a2306120c0c0fe862714fa19642f88351142a1d641a98243014e28de034826a942b24141234a13906a1d84431824694130ce4504897706ca096c16587b1048d282661e87c483d30ce41b28367059a0afc0d281e88e5f235c3e7425b807600fc39782cb0ade096a0f4c7270ef21dcc0f449fd8bf217ec1ff8438822b011408a80a68d77196c55e86ba93db06c45d149eb8b861a86350865888d3186c5d586270c8e0c4c23484d093cb06ec4f649e18c8a191c36a46bb8cb2196c2e38ad2844b02bc0e282250d0e1aea36ac6250da9273e0fa8921139b038406f801a924307d449040af807602ba4d7c17b00f61fa24d6c4b3190d091e1b28367059a0afc12346d78dae08da40fc017001e2bca1eac7d1103e0f524d5c4b70b6e19424c5c5b715152606258879a92f3060c50d497183522c6a499c445100d118e2928462924305d40bd815500f6006a482c37706fa14aa46ac77b02ed22be0aa8175096612e40a6410f821e053c06e48ab8af6230c62580a690b312044cb410b82160512361c069028d08d628d839d08a20c2c317885914ee319417b86ad0d8608d232ac6230caa2cc242cc45106162cc431789f1099e2e523eac9db1a551d5e2cc8a408cab195429b471186f20df429b470788a21bca381c06f0af62d7a37cc65306c2034a377c02308c91b962bb85ea8daf1c0c36246d595aa2712355c2a307811a6e25388e9024e008405943b18b621942116c5b714c1034e02680d30002203435588090ee21cec3ff83b10d360c0c459894709e60834116469b809a202435580d30762204440684a70f2207f439e873b0ffe00043b88205042a084c3e5833f0b661a2c36987e50d0e03bc41943b180021dc440689bb08ca298c011820d016606cc36a879081671194280812701662b841d8843b00ba1a6c37c46d580461cec3ff815f040a084c36b46cf8da60cfa238c205115d034e026880d00021aac40487710e761ffc54e8471094a1b3c18188b30c4e251c06984f314d608b6090822d024d1b3e026880d101200043b886ab08e212742f6867d0ca2166417f880d094e12944098a9d0ffe20141098561067e30ac36a852508b6308434640558b320152238ca9d0e761ffc402845f13461894405865b0cb229f426084cb0b8e16fc40784310a0206f45aa84711006048c07589368d57013440480010ee21aac40646b387222312069c65901a6196a355c73b0ffe26f418288ff0c4e18b417b82f9128e24a423084cb09e6049c090802112a51a2e40382e90d09184e025826e8b970c0c66583088a4707d43ab8b7d029a25d403d83f28a2316bc141829a88e3007c22f84650c4a114c32c85c71766)) (q (ReplayFast.packedGroup 6 0x8a435180930e121c54268825907b216a44824007809a18c427780070cb60ce40e24007809a18c42b488f7059225dc00286270c4619141898311028608a411385cf0e3e1c7435381a501f20da4003825106ee14ba0e2c04d0ad223dc1648977000a2b1c1b381a50d46024c34f87090e3a173c1ef83e10a3a13440a181c480af0134318805706f229e20e2cb5b04b1023600283e50ede1e1433a84cf0ed212ec5388ce70ed9014635783e500a2071411a84c3011a0cdc0b384430caa1e2c125878c811b001460a808d02cd130e33a804d071f0e24664859906eb194424e846485a326ac2888651014a260211ac04d000a18c419c891306060d941b389a917f608541098627036a06940468659054a34620e2c675041a34e44898bb902ce121432a878d06a216cc4d5865109621e6c1a9828319de171419a8011020a125c11a41678cea1e5c09887d0811b110c242867506ca0d9c15b81a11246145c25884c10c3616ec0b3861480a301341f280050d5e25dc27788310eba1ae43e183750f4a075c25d8051111207144d48823179e0e3c1c4808c838b0cdc3ef8921129e2732046c36506ce2fcc05a8205042a084c33f86b70d9a071404682d080a30f9400287a50f860c9c418804d12ee13bc318805100de246c075810d10f6114457e89e109862bba028c04d0a9e14cc00283e5071e0ea4028885910f50dd600287c30eba25dc19c836506ce164c1848303036a069441182130c4e0dd444446b98eba20c41f18d390f4a1f7c0eb84bb139d1abe0268631000a0f9427787270ef21e1433a84cf0ed212ec538876d066e1ab61098cb106ce0c043138ab4899f133c1f246a5802200243ba4693800a1fe419c8bfb0fd6110c19c87e70e6e1fb41f183090f5a084c2bd8bf50f91195633a89248be32484070801a8b272fec1c744cf800a1e1419c8bfb0eee110c3bc87730e4e0f8c184876b042615ec5fa876c87cb013431886f883070c44189823304622532026c3e510e60014447865306c207bc0c1804c87cb21cc002888f07ca194c1b081ef009a19d42218309041a084c3e287e10af623ba266c4c71711130e2e4865888e71f740fa814d0e590f960f7865306c2034c4398005111e060c5fd884a81a3034409043c38426244a1dac59306690e3e420800510910df623e88d309350dd653e8c6507810cc62908536863707bc06942cd844628f212dc2bf12e1092e2bd8bf4846b215409f4035806a0dfa0f8c0eb08f5060e33a833706721f843d381318b66029208fc059040a3032028c39d03de195411a401d80a2007208cc5b119590106020803f0a7502de363871e800b04c405b81ef0262001408e865306c21be43d3811913ae12ec3b181f5023e07c43f4807b03060b8416980a70ef608960a8817683e31d8c0aa8335055e0a0c3bd835f02ee22bc0cf807f186229420c1c763043201ec2888299054209ec2db877b078e294208fc4bb0ec6201c0ed807705c205dc0bd8155066603940188a4482331f1416583690f8a0b2c00289d1023e046441987fa82331be409887a7097600143e28d390fc2159416589d116c60e0c0d08bb70446012c5dc884b06c204741988763100e24cc03b817b064211cc08c413193da0012080c37706fa158429740b7800a2a5c56480050c6227944bb86f909de278435d40af88fe0ea2002c1ef0009022667783cc800b194c37c813104b60c6c2b081830df212ec08081d7071e194c098822509de0d8447b8977112a022416682bf05ea20cc52580eb044602bc05b81f703ea092c1ba8005031203f432d861b0f2a188c2dd85c30be214ac39683890a8e1c3205bc223106602dc0c480fd0cb6186c3ec86230b76170c2f887dd0a8e05ac29540b78f9a20cc17a897711ee0012057c7ab03ee07d446b872081131be4277825b071e060c44a897706d2060405780890b8e071432c85f90bf61ae435e86450c8e0ffc35286f1095a2c92057c5ed0df213bc12d86530262089405b838f030225dc47b810103ae0d841f280af0bf616ec4198a4b01d6088c0f883b503ee07d412583810a921cb2125c1d700c6038410c892b04950ed63ee881d0a92151c1cd87d102d60ed20f8c7ab0f820cac0fb81f50a8215243908583078631120c1c6530df204c412d831b0ac20e3c37c825b044a292c41982f509de060c16682bf04461e2c3c9872b0f3200140c480fd0cb6186c3cf86230b76170c2f887a30a56151c1c4879683070e3c37c825b044a1e2c52582230f261e64277836903022a6426784ef016e1e8c0c0872b0f320f9405785fb0b76152440e839b074a1e5c1c483b48203096c112876b071e194c37c8131063613bc2b082f51066292c11184cd059a0afc080818901fa196c30d877f0c4616ec2e185f10f0614ac2a383890eed04062b087730ef21c9c002c0930d4e1a8c362870f0d5a060c3068237000a07b40f8810109862a52266c38f0ca61be4098825b044a0c6c3b58a4b044615843b9877909de0da454c8181016e1e0c26684cf8112171c0e286590bf21ae43238b12899b1de439383e5015e17ec2dd85410a9215e41cd83b90eed0e3e32986f90262096c1b0878f0ede075c25d88950f9207dc0fa872e86370d843c387a703ae12ec26689d6844b096c09886f90ca60e3c18d856f11ee08920c0c181156a189c189431b86c21e1c3d381d70976) (ReplayFast.packedGroup 6 0x1740768189174a13fc2fa8c2b145a0084081c2050205017654e81250d3a1a7c1688695155a261c00f805c8d3319b425d84b91356315c545469383ea08ac56f82c90cda12ec05289ab18ae166425c8017001e1b6c419812711fe33240798918859304941648833024e0ab447f82f301e603bc0f6801f116d17a604d85f303321eaa128c12506d217a414482510ff220c442f869284a317a41b4866b00ae29c424e812708ca24c412889bd00421fd412980b284a311940938b25059220cc15688ff0ac603cc151801f04a11a4e4198127055a158c07989310d5517a604d85930b5217cc2f483370d1327043d545f3866e1f222f4c2c9049e026c09283690242049c0798931066e0f0415182ac8b5319ac05284b9066e0ef22c9c3370fbd02be07580f70f3e2fbc05743fd8bfa18dc6648c2b15c20ff22b1c2f503de130c10588fe89872afc58e4199855a23fc11181fd033112e626c89ac887f012423e8752815f13740574419897212cc1fb43fd934e0e4421c831116b61bd205ec179017a05d21decae914ca16ac3ef422b813617a411583bd0f8a2ee4425809b066e1f843b183fd110a2bd4447866b14e230641ac8869167a0b5c223868887fb137423f866d18f612ec15a896a877b026c2618339066e1e9c3f0822b03ea1d8c18a83fd097a16dc03f865110d21994170843f197a22a420c83bd07ce035c10843bd88f20ef423e44c39096130c4c3887c8987026c19c87a7066e1f84425883510c61d8418a83fd097a12b444784c306aa1fea261c56307120bd408a43fd83ea1d8c528814d07fa0fca08acc291855026e05a81151072219c3b28b050f8e130c04d8890898702d408a8b07046b221c5fd884d088615ec5fa8c150fc504561aa84c3022a283c2d48c37046a1f9c3f685f30136164a2f9c5a9186e1ce41b0811d065a0c0c1848b05130e22d40fe87ad06ae0d6445545a9822a134645987f289870454115c35509a104561158b07022a17cc4414115898613743368c7b0b760ad4349847f140611e42d48115088a2cdc4dd4693860618b44e488b48b5302bc0758045033620cc05387f7015216a2261c355098508ae583822b0cd626ec24e8309042629c43ed422b88ce13745f78bdf015e066c075804506aa08aa2d4c1ef0a9e1c4458283030612048c10a803a8457177c053867104562dac2d4468989c630e445246558fa216dc1ea4629888e25ea057c47d015e11e22f9c82910ae1d5404d45f191661fd22e5c7db108a084c4c945a991661e3a2c9c7f9186e21ea268c4d110f915c645987f886fb138c1be409b86ca0afc1b381a90135159603683ce89a330dc3fd422b8ef61a24259822b0bae2332267c5b71921130e45987fa895b19ac538442984262ef21f2c41f084207121efc4370a010f66229845e86f3159466e431589c60eba168c0930d961a8c384868f0d32049c54e82d109aa09e45d2800300b90b463518709153a049c56484d509fe2e94465802108c2189431485f28593215c152c1bf15b90966252831484a30e24465424b884208a211ac4671a9506d642981b484571dec25c86888453107c5cd8852844f230c11441c58c6a2e6a0dac8250ea22362098c7a90f421e943d18bef0f3d02d609881b5009a18c437c84ef000a0714115897706ca0d9c05a81a90496089c15c82f3152e08d2125c1b5000a20c43ae87df0b960ae434742278e66089a0e2c131036a013431886f909de001411582f303ee0c2418189bb0cba2a5c01188c508021bfc256848f15d2071211ac63113c22b4c32d4131836a04c44968308826306d402686310df20014144822b160a04c2115c1b5133508a603680cc842305e40ba8077107d06d619c81b5009a18c437c84ef000a0cdc1798a970262089c42f87a50fbe278425d81c504222ba20e2c7a503ea12ec27782f310be2784114833504f608ac00d80110ef605dc03f81c5029908ae004807b11a908a60fa815102aa006c004822b1979089e17984ef0c6219d40fb878d0fa612ec05289e1197e2994108c157038907de33a85b305c6194465b82d0838b123c179865b1612118422f8ad715de0e44256851d17761bfa0dac24f009a18c437c84ef000a0cdc1798a9700aa06d433a856919a62cd45b189bd060a28b41c688c50dfe1c4c25683e10b5106d60528651106e32d20d2c6590cb60a9c569416783ea1f22046c1f50e5901461088308800f0f94003877d00a21e740eb84bb02ce0cdc0464167800e01443ce83e5097613bc0b387d7034a21c44a18a70834b001c02883e50e9a213c2778365057e1b520b3c04d000e01443a6884f07ca13bc31886ac811b1f5c0fa8d2102f622bc69b4051800e014419c8c15109e1d344108247009a18c41b28367036a06941e082a50d410146214800780a200141f2865306c2023411381c5066e07dc33a8007097632fc3288a6502ae326c6434007838a0f941138653000a01440468007066e07dc09886750f1a16cc17189ab05a2130c10c816707321c0a0fbc33706c21e943ef81d7097607dc0fa85f082631f0c33a87ab02621e2a113c339038b22cc028808d000a0f943fc86930f1e195426187ea80af19d4098400787ca023400389c1000a1fe43c786550ae1001e1f2804d0c6215a44bb800509de2444164869311ee015c00386590c36189c31186450c8e0c4c18881430312))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c4078ce9145a1af40fe820d0ba2276c2fd87c0852b1f743e0829517c517362e6888c8d33065444c886f1816203c0d3834711191a4e34786d511b1069e25381ef032a22240f48a9d138a20b43ac8693034e06dc32e469383de0654444882d0eb2140427e8437099619765d986588bf701cc49a45838cba008c18440b1832a222444585830161038e037832904e902c635d80b1111a038c3d1828910de1d6c04685d10f06008440786990b25038e34980b1111a21bc35d875b0bf61e8c0718c0b101e0b7c194866f099d17ee058888d10de1aec36f85cd80420d1c40740b190de07bc0ca8889153a1aec277885b105a1d6432980d30b9a1b340a085fb0a02129c3d183410fee0bd405886df811a1e0a058c127185217f42fb80b11765098e42d882d0eb22a7c13189888bf707bc0ca888910de173436681410bf62a744168759086e13c45d989c50cb11b560a98a9e8d9b21bc0f785fb09e6117c31686cd060626f40d98a6309de1be435d8289105a1d6435646cd8d761e0c366808d0f451b3643785fb09e6117c3168465138a173454e86bb036e29bc0f784ef0df20a240ca888910b620b43ac86590b8e2ecc4d9840314fd17ee2e6886f032a222454e86bb105a1d6456c86cd0d8e06f43c1808d036e1e8a27bc4f70bf51b360ca888910de07bc56c85cd105a1d6427f843710f117360f7886f032a222454e86bb10b620b43ac84cb15b217343d1808d0f0606ac588865b128e191418286cb82a61bb22e6c4a70b991aee3ee86bd06821aea363cbb30c351af60ca88890fba225440746bb88361fda357c48313ed1a6607180d902a205a407282d50062289a128c83b06e5023606f80e101190656128880f0cee0652145c1c90d5e0dca0cac251101e1a643ad828b032a1fbc17881d90d730dcc35bc341065d0656128880f05161f043ad86b7064a065235bc4cf0d5f0bc43f746998f460a2c349c7c1041a2f84437468591fe1fda145c75b04a2203c34982ed0516211c1a3868b0fdd0a2e12886991116159c41687590d0a21bc1c481a9191a2c3414586ad82a61b3a355c329099d1a6634c88b30fed1a862b38bbc8d3309441a0880e8d27094433b880e8d17111c04c857b0c2e31443144685931a21ba31ac0770fdd0946277863503de0ce419b87a30fba16cc37c888d095a12d425e825116cd18d61b084ef03de17cc32980d28be717cc44645f5804221ba2f9c8b313e517a610987dc8ba31f743ad807710d104ee1e7813b0795068e07981a3024117360d384fc8b7b23e41b9448787560f3c24345b9841a1f022d4c327047628dc67d447382ae11ca2c9c1c902ed160e2f6889884b70d9c12d83648ac715d42ea86108a7701bc2bc8270818f15844de8215040a04541c68a63018d10460f7847512c6138c0004129826e04a423d402f805e10441cc44e581be03844e08720820f041c23d44cf86e6077c3f744c382ae0842214c223055908b611687ca87fb158421442af855e165a116c5af04590de60fe821311d609d21b1c31b10290cc614488eb19790b4636f86f68593111c30b425596fe0952163c5bd0661095e141883b053907261a181c884ab136463d425390ea00843c4422b87d20fd42dc41f788a22bf423580fb0b9906ee236846b01fa25620d8c2c306f106a61c485671311066602288be824b15142a485db0b0502d60c48832815f07843308000814b18d41ce855b0a75026e2118cbb0ba101762db8c2e80af03ac419403b90e6008605a80a510721d9c433809b06720cdc3d487e303ea224c010824f0ac61ff44038077007606fc5c18adf024e0adc448805504a61a2c4de88a9093a0844018821c807702d4052809b06721ea419b87e31126008455f883910ce1d944438057112208345dc8561166a2b7c1658305118a1bdc4b88b4713f9008605a80a501360cdc3f183390ece1f1c0928807033206fc05a809b014a0ce419b87e30f8e1ea43b38125100e0664449898f05c202a441c88670eca0da409380210d0a16642d988910ac230ac66482bf145a01741c880ae804320e40fe83050c5a00ec010846083330b843d4807703ea221c4a281db02ee0f1c0aa8723043232f44ba84ce824b029405a889301360cdc3f183391072219c3b287fd05ea06640d481bb037e0d8c44381f7024a22420ccc361023a0cb405a80a503321ff20a9c21517e104c62728152815f081412a40a586aa02d4115809b014a02bc0d881a9037606fc1b187930e561e643c78257186e0ab417a8233024a04c2057c0a5013602bc163833906d20afc4f282c90f1d0b1e057809b014a03b411582c70cd616cc328849d06721e4c3cc878f0f4218dc17a8b71098602ca163c3390f4902be052809b015e0da44f282bf0672095e3c987990f1e20cc17a82ad11fe2dc412b40af8136029419c878f0f4a02bc41940ed866e3572052c22b013603b40d481bb037e0d8c05287f51052215c3aa8337186e0bd42b188ff0fb621dc3df81fd062a148c5f48883024b30a416340a5813603b411581a9037606fc1b1866d014a166425c812507fa0b4434c43fd81360d8c0df81bb035217cc168c8f70ac224141fe412595d20492163c56107f9094614185d70b2d04962c985a9066e1f6a076c22b06c2047419680b506d2049412885ed15be279416382bf0bd21a4c3f387ed112e049c09086990fea) (ReplayFast.packedGroup 6 0x1cf433c8413008a23fc02481030e7a07740af8413012a002425d865102ea05ec20b81490106299c138404582be0124505873d0e5201143a987450e7a012466483890b32280424e86790ca1040e4598412808b010c022848111e50126009801100121d3c4008049020604a45e18753090626343a24049801200440098725020604a41058139026e0664009801100121ecc4008413020618dc00088ff03fa22cc19b871b009206b40e082f50e9e2a7409480470e7e1d24239875f16e211c43a284830a761d4c4aa808c8093011c021836900920adc13587308273082c009800900221c94094810304d204e40d084130026002400887b3008e010c21f8369056e11be074826a887f040c13481a1082618dc009800900221ecc00087310093104c024804714222b7c3ad8ba70ebd09a6209830b0206010c022813d0656104c009800900221ecc17a826911fa1cd2134c1030086011409e843f082618dc0008129012a0124023847309ca05ec017807f089e11bc1fb85af186614441418269090e31bc2cb44e5896a12f41fb897502da3252239c4ad17d20b8c25a851107ed10fe07484128417104c074820b0826040c1b689c10e610db6023804311cd082e209841b0e69040e20982f508e6004c352812900120044400820b091a0eb408142718e7e00e414486ac8207104c09388ff003e0484077873f007209c42608bdb1382040a138c045087d082e00986a509ca00240088801037e1cf40de84130c6e04a4023804311fe07f424682ad04161cc42e8827106da09ba2e8c4130e7e1d242bc808d0b732dc40c1420b88261cfc3a4820b149d139620984778c6e0c4a239c12908ce1222094c12913ba1d4a094c09f013a025447189a3002604a43528009002220044ee87530826027c04e809511c6206407b8994826703cc0d581208253004c00480111002104c31b8043008a1d3c099813f028a039c54e8129093a066419487b308e600020ccc41300261392094c0090022010c0228133027e0514009874f0092268c09487528267004c00880090e9e20040248043008a068409984fd0a02130421684770ea628041c183cd07121d12099c1330332104c009801100121d3c400863706161274253849f0e4a07543d98001065611ce2098013002200243a780950092010c45988ff066e07f438d84ad0ebe11c43a288f504d226941cc844f079911c639f874900720e246648b0d02a62aa2099c1a10826004c0088009008e010c073813311fe07540fe87b309ca09ac15b836888271ce41aa87670026004400483410f660b9600980090022069e3a780c78042001a056c095001219e44d58651054212ec040408d815a2204046880f0cf2031c3e0820d06821a12063c0c7011a203c19480ad1102078c3ad81a706e5098e19484cf034f0bac3f740b7816e174a046c263011a1e8c19c81a6811b1f7406380ad1102075c25d808d02f605d403f807b08e50ace65c865084c70cdc0d3c0c7023a001c2f940c790de069c05688810f06008440786791116031c13182b319421f7410988ff0fee0c8c32887c10b32331a159c0ad11021e0c010880f0cf2222c06381ef10b620b43ac8889113219442cc8a2d1856083410a820504260e3429287c10fba0c8c4d587f716ce0bd4459848f04aa223414a8187138a2ca214ac45b0c5e19144f088ad02c2299a131c1a7015a22043c18021101e19e444582630ca216642d785e91459098e33c8cbf1131069e056888110b620b43ac849d096e12c45b38585030f26f423283d914c6085423840c7911621bc06387c1041a061c0cac569137a304451640c790de031c0c3c7830042203c05686791101034e292845b0c5d031e3c18021101e222c06988891132031c16f87dd02fb168c2fa40c78f06008440780ad11021d6c0638373060a068442881fd024e0acc025826a81a702b4440875b05da0dcc1a18850818f0bd41a087f6815b02b417240b1918e084c2d18a2e815b02c424e8195111207bc42d882d0eb61d640d380c7097a105420987a310de0cf43ee89bd068e07f44468a9d05420b7c16a83410f8205f43fb81870159031e0d380c70f0602c424e875b01a60cf43ee834110de26f40fe85b906520b7c267864d05361d0413580690fdd034e05887a3096a2d9c0d387a30d761d6c2d780d304ad069e0638783016213bc0f7880f00020cdc19c87dd0f4612d425e85d116ce0d544ba87f701d307f447f40c7818e192c05840c785ca222c2fd80b1052a127443789bd03fa031c25e84150f460cf43ee82a105be16e2063c0b1093a21bc4de82ff052a0654444885b105a1d6444c80c70b0a098c5b387a301d2069c44645fb8c9e02c22fac21314590b96058849d137621ba14ac5f5101d098e05884bd096a2d9c2c2886f093a0654444885b105a1d6444589bd05fe031a058c0b11115034e3ad8634816321bc0ca8899052a098c34c87a303de13bc32980d303fa084c3ee820d0f820b7c4d280b10eb60b942d784c316cd0b9634c87a303de13bc32980d30eb60b943f74263832a222454e8989071a098a2e6c33707fb168c1fe42958b9a1e0c446819511121a643d180b10eb60a542d187dd13b621a214ac1951112226454e85cd0f06223434c87a3016230ac1c685fb03aa19bc0bd865104c6084c10682948bf717343c1888d032a226434c87a30162)) (q (ReplayFast.packedGroup 6 0x60008021063621d221cc337160d00060f78001000e1e221fdc2e105a6029a05ec0bd0d1605d21c9c57b18990b461fd839305a210e2361c1df0d85198e19489d48be309c408345c7808a19a229dc24d0b2d148e0cc867705da16ac126861088df171c0d7c9d90559066e0938123035e253208ac5ed15ca130a084c1ef022a203437c88870a4611bc08a86630f7e0424436880d00421e0419c83370f421f6c0fa88c903350426436880d00421e04328849d134621dc29d8339066e1e8408487da8a7707bc40686f9110e148e18182f506aa1fd2084c1f5096a12f4084852304322002261c0450332061a0cdc5af0b6e2df432784c2830f34043524115822a1efc1a087b8822b21b42378115030e14ea08bc19b022d172e5b68334830f0bb43aa882910ae23fc0fe82130fb632842d9849d0536061c23289c504ee14741c485291432211208ac71f08de21b444185cb068e1fd444288870be21d544148857022a27140f78b29030d045647f82f503de1d544148857093a19442b0821316e2081408a87db071a14942d785b7052a123c5be45cb86c2172a38fc46f0f02198c13187be8e3b1c3c38e466388de198c442471d864a0dcc17883488daf088c0244663849e291c436864b841a303a2dcc20d19b111be23789c10c96172c3fa446f8c962034237853b86821fd2237c7bf08de1e040f7886d0c96203456888df05ea22cc47f853b0096048c09380f301ee16e453e86590cb60c442e38acd03da1b5a2dcc82910ae189456789e08a771efc23781ef05ea192c60d886d110a23fc0fe82f50f7e203456888df0eaa20a442b853b04de16e40a48845185233222dcc86d0f020bd43aa882910ae30a42e1854b05ea07bc41488570bf217dc05c85b88a770b7c687446f8c96203456888df0a761c743fa82cd0e3e2034331846e8e3f2b4416f8c710fb511be406832908dd1c7632585cb8682203229dc53b0446082c15687f48a772034194886d06821fd4074853b0b960b7c38e45cb8fb6168c2e5471d865209ac331c0690c69192e436871f03de1be4573888700421e04442864b0ac21c943d080b10e3a1f6a058c3370161151633185448e4b00843c08339122622cc5fd81fd041a1fd442287bf064e082c29d471f90da07bc37c888715ce00843c087551052215c3258c710fb61c7412387a08e3b07d446489db0d491c5666988fe85ab094426781cd05a91c4e17589f48e23005413f81f50b8916f633089f50c69002600485bc84c70024131470f801222c2128c00904a10a2e004828a8d57002435545938012164a057c009015d095e00482568987002426141c980120722386c00919c500d60048034899f0024267421180120842113c009044d1c0e00488aa8cc3002433046ff8012346a2bec0090af90b6600482d88def002447d441980121062374c00911850d2e004834a8dbf002441742d580120b521bfc00906fd0fc600483f08dab002448343f380120fca366c00910750f9e00483e6869300241a446bd801222f235dc009114d1a96004886885af002416b42dd80120b7234cc00912d91a2e004883e8d0b002440d464d8012201a31ac0090fdd029e00480a68bf7002445045f3855209220b3c1670f1d17ae01e89528bd31f943c78c8b0ff117962658ab509f9178e010874e8acb15ec22385648ac7247c23d400980121d8a299c5330d1502362b1808c8bc32ffc0464125824a02322eecc85011914ee29d808c8bb724fc04645d5980a02322e9c9650119032e065808c8ba334bc04645ad8a66300a2c3cb2d011916065c3808c884f109c046457d914602322bccb15011915de619808c8aeb27e404645498a661d1a2a3c9b50119151640e808c8a8714cc49e454191da023229fc5ad011914f649b808c89cb279c04644b98a8e0232243cbcd011911ce4ae808c88e32c04046443f97d6023220cc6e90119104e4e1808c87ef278c04643ab92be02321d4c9d301190e964ef808c86db243c046424184820232172c53d011908f611e808c84e30e9404642698bba023212ac5e1011909362ea808c8487178c046420b848602320ccc577011905262bc808c827314cc2c041298aea0232081c5330bc902b6299824c813f1524046409d8a86023204ac541011901262a2808c808f14fc04640458bb60232021c533075500e629985ea802714cc2be40118a660ea2004c41300920bd401c8043008a0c0c009800900220cdc38d80470cda26ac25c83f6808b00e4022804785ca1d9a022c0430072104c02488b3002600240088337097619b462b871a808700e42098013001200440c787248073104c31b82f5009213bc04a804700861cfc3a4803900260024008873d02060114392833d11fe1c6c0fe86791356020410a89c1040a25d439883f706da0b7c137848f09621a94056854b194216643af874f191a30ac3a2838d0a4a15e40468255045e1d9c14a845e808b027c04e809511c6012425d815f082618dc02484ef008a1d2439f81490ece278409c812911fe004400480e50e7a077401c8833055a196c0f684c11576144c24084850ea61d1422888e101f60e2c58f4149868e1cf209cc01100121cf40098139068e1c8a09cc0490b0a1064094801100120114072873d03ba057c209863709de1cfc3a489e10cb216fc2c3875f124633243a241298e7a19e402440458092) (ReplayFast.packedGroup 6 0x194402a889285171d9c2fd8651102a1cb414580bd06de05a41e345fb80021d9c53887e3066e21d401087890ca216642d888931922056c0ab80bd190e0cd4070819f16da1ba41098bbd1482152c1fb85fb14851d9e25a8d708ebf16ac1fa83eb197e12741e287e305c607d40a68cbd0e4514ce010878917722134681864d0a7e28443fe43c594c6008441c8765066e0ff44638ce7130a014444882f70ffa213434183530d2e14cc3e382c1179215a402d83c48a671d7c299865f86a2029a28bc0010a2d17be1fb80a681370e7428d83890e0e27c448085371332197c1d98189054e252c2f7809a8ec71abc08680af10c91d7e0cc820b087d043e08280df1a52043c053453181c2037c391440787a6101c1e842e98b3221c443a85310ca21a94174834710110ba619b83390fae1e7417484bd096a01dc415829c8a6328143f842d18a620b442fe475b844602523acc55b073a14da3aac1db014d137e25884b7104d07460e884df021114ce177853284bb2da412e47538152060a0f2c34903ca002237dc2e312f51a2e16b86148cb707440f280a68abf1e744f68006842316c42af416f82ae04ac19b87d6825707d432d8753192a0cd4108827b02561bec03d817100ee01fc3a780a71056067c618412b8fe21df419a827b05ea0d8441081a10d1605bc09580a9095a20cc438836911fe0afc5b882050cf91bee1e386fb02ed1d4e0fa8d210423325410884b50df712f4413465b86a60d541a88c95014e01dc43a83610cb6209c2db84bd0ca205dc000851703b5196e318815f1042123c25a83c7190e06840ed84c10cb6186c27e83ef0b1a12bc34086fa8ea3110c1e944b383ba12cc28a40918af602423a4c06d04dd094612881e50c6902f60ab80bc8e8f12c425b84208e8b126427446438a8207940e886428e83224c43a82079122008456282070fc616cc2dc42078ad2081c1828cd90c56166445c4281850216bc14d46cb8b5e262a045c08b0d95066e045819a84b7022c12d429581160a52349c08b0d251cfe0458aa88e7b022c45641838116060a123c08b048d0076045801c8e73022c4f042038116080a1e0c08b07811cd60458b9087c7022c1f1422f811608ba398c08b18511cbe04589b28e53022c540471f81162e4a389c08b17a51bf60458a3e8de7022c58746f181162362340c08b0d011a36045868c8ddb022c37e46db81161bc2353c08b0d4d1a8e04586a28d3f022c34f40938116024a34ec08b0d391b0e04586ec8d1f022c347467d811625322c0c08b12a915d604588ca8847110428c40d9854a0362210ca61002e006400781a6883b121420bc445079905a60b4802b082e03940ad83b5002d0f963b680210f950f761cf82c687b711140f2810887af09c423f83ca8453144c064850e8117160404541b589ba2cf206cc4b70ca1024622186188117022c38f883c811f0b2c534408b884220144278021000e1084402886301b21edc42783dd0116024404783d707b60f940da886704e2108c20e85750452217a33dc4dd144119e61e983d1080e003a2b7c4dd0cd110861b08421084615bc30d8ada8adf15bc3944643814e0b7430bc2690c2d190624281e30a3115be43180d90f6e213c211841d0ade17dc2cc85b883ef190c0fb41838c82060a0ddc6430375061631e81848ceb18fc3794227812e089a338c3290d8517c624185f089df077c389400986460022057c099015d000633b8000891b13bc246448989de122225fc4ef097d145e277867c889b13bc226444f89de113a225c4ef089513a627784e889cf13bc27344eb89de13aa084c5170211145628a81088a27144c084450f8a1e042228cc519021107860f0810883cb079408441cb839604220e7c1cf021107460e8810889af135c08444b389660422258c4b10211078e0f181088a0f141c08444818902042223fc47f0211121624281088a17142c08445098a120422286c50d021111262248108888b1114084444388860422282c5050211137e26f810889c3138408444db89b6042226cc4d90211137626e81088883110408444b7896e0422336c6710211075e0eb810883b7076c08444bb89760422281c5030211150633d8108884f19d4084441f8cda04220eec1dd02110a9633c8108849709344b340018cd619d40004229859631e206cc41f021207bc38f883d0452092c3bc82a5100a160424485410fda0bd418282130fa60b7c06c424b8906092a114c71f107a07bc431841f02121b6c40282a50ef201bc2c0800108461074397842710be158405885f70fa616640a4842115ba06e43cc8cbd109e23d41388228884f19ac21386a48e5f108c20e82b718f2217c1ac86e88db7218c211841d0e5e1de406c82b705da31e442f40d98e3e20f42c08729083e042443185810842108c20e856109f22b742fb849d034206cc2cc85a30f321f4c31a8cbd09ca01dc36d817b01b2164a397c3610e5a217c2b08ae3056e1aac4bb8ada8e5b19dc17686aa8e53217c20c897710cd107e4bb841e8b0f09c4024441f909e218c210841f0b0e071442945878e3e20f443385810b0d1c9610589728e3f218c20f841d0ace0ecc1c4884e8b031604431424b8496213a37cc1630605160628d81ef0a9e107c211853686c716bc2c0400180020d8a18dc9a903de2dec0d98303024e0c24459862705ee007c55889290bd5))) (q (q (ReplayFast.packedGroup 6 0x1f5c01087e108061f243e687330fbe001c3f1866b05ea03b43e8816b0ace063c5b88b0d0f1a2ee40d487ab040a1a0c34b828f0736062c2cc86510d4a127425a84bd0152117452a805908a616141ff808a831726642f040ed8fbe1f5c01080070fc619ac1b083e508061f240c5872501da22ca0c5c4030f921f7c3eb8021000e1f8c3358c0b0f1a062c32886a5096a12f42238a550af225a42bd8a110f55062e20187c905ea1f5c5b88c0b0f1a1f7c01080070fc61f342d583bd062a055c3ec86a5113a0cd4054858116da0e920c2c0f3030a132c0c547258976075c32883bd09b2091430086688e330a94328471580ae04f2344c4030f922f8c34446bd8d9a0ca420187c90fc20bd43eb863717c60a9400087df10660c4447f86bd044607f43e8826b0ada10cc025816b07751c0612786cd88061a243e446bd88061f2407586890d5f075420187c90fc20ca4037814509061f6400187e30cde2e04342416382c604820efc1df05e20332339c5f90ce617da069c0d318550bf617e8b48832b08340ca468d8b3233622edc6770fbd06e62288485013223040dc44038682176a1ffc40307fe0eea339c0b90e5d199e339834d0cb61452332c2231476082a2edc5db07ca1f5a2edc7cb023a0d5400387e289c7052411e44d3833a13a21f8c4d709350e4e26d8514815f15ec05743218682204c0268355112509d61718392848b136425885148437176c0228129074e027a0dcc0a719de078420b8145073631ca082cad715761bb426940af80de12143a84031864e1a3405784830062004439240318d1a02bc24181070062043423e84c1033e06e43808105009a212c43988930f4e199433384e30489041634680af03720c9c4cf820b021a11f4260848300620c84430810483731a34086847d033e041c193890b03720fc41aa84e883731a34086810700620c9c13a8a15043606e43ce869d818e13ee1aa87a884eb1a34193823f12e5086e018821b0d19091625381b9134213ec447842d0dd23422057c0af0d1a0684018821b86420d9a057c68d021a0c9c0a2806f00d225cc11f820b015e029a083c68d021a0c9c2408973047e082c0198865014e14d4057c19f00222882019c06903c20512018c3410d1a00cc24080af064e043448581070f662024018880301c2086a019c3410d1a0c9c086890b020e1ecc0188a31041600444cb4031864e018c35780af0066151c241803103de043428d8063064e28c435e8191044608fc13a80a70a96032412283cc820f1a341a081ef064e267c111820b0d3a120c083839b1206204a34ec3410d1a02bc40480df0f220c9c4cf820b100600444cb898d090102be193810d12160d0405787b3133e2a4c105848300221a72057c10d064e018c09e81ef10ca0d54057469d864e2a4c240810d01ba31fc0cb83550e890c8634e810d06820c9c0f7835506a20c841a988150416029c03488090ec6004440189b913911a7619c8327021a0d4c1a880a700d20d540f780af027a1a743ce80c70f511a76193810d12161c0407081a70a61087e144821e8d1b0d541a0880b10fe031c435467b890219ea32fc353014d041634681050d9a33ec34e865e8e030c9c4b9823f021d197e32f80dc8d9b1a343198069020a0c9c1aa80af027a1a7606f887517fa1ea232fc1590cbd04b6169812c8d1b0d04401811d06aa001c426468180c631a2311c0c71081173e46e884a8b27188c29c453580de12140a2453380d2307227cc98d109110c6218887089db07840e780a68863031c21844cd890211b2218c89119d210c41aa87f8895f1114053446d84521a92235c4b709622bfa22cc4dd0d760b160f0844502110ae616282b90d1d10c63ef818f0f4a07d443880210f0a001c448842b0036038409a807b0862003c03e81d30d4910c64ba82190e2910ae06f86a506ae0d640e98a0c847b08f42c3440b890211e2202c191014d100628a85130886122a1dfc19f09d90e864d886da8717078c19482ed06e506de22c80fb08d9027637186c2803b05d401581768007133426384670c6e23dc5c7889b1252186c4a380fd01f6189432386450b760c442358223054e0e6c29a809d0862152c27c81b70d3a024c0dd87350d2a1b1420083bb003a01640018236836f131c31b89290c8e23dc2338b8f0c36191444d80fd128e0c44153862508d614d421884f909fe088c2dd839b013a152c07d83a117b606dc1dd84010d1a1b0c38084af0716250434343a1810e131c2338b8f1252186c1df86250c8e19142358431074213e437086e30dda1c6420285fd0b9d0efe26383be83cb0a940f243c58d021a5212bc39116a2050a012c1f5004a0fac1fa814d0e4601ec2d78256804b1d9c36683c50392009464881570b2601dc31a402583ea01fc0bb815502a21c8c018842b004a0a8413d840b019a029a1e2c76703922a0a02ac00100a90236641865080ab023402a8651190621d2046c0550b3216cc3f1821310ea28e444940558ebe1f1c046881500aa1de424e84bb10ea224c1e285330fc51d7e046881500aa1de425d88750ebe224a046c0550b5602343f1821319b221d2046c84d011a1d062238634811b01542d582e7011a17b437d86150f8e16ec3a089c70f121c743fe4779997e01522fdc815004221d2145c1d7090a146202ac0010ece29c402a87c705160ec464840558ece) (ReplayFast.packedGroup 6 0x12ec3cd434f8c66164a1a6c4430cda143a1a5c4ed02110c4e2d78d6286230d2c01a42fb8c7e0e745ac870685cf0b9c01a42978a360e241c6822e852b13145c5428b98fa10d424884fe850b06b40e0869e847b127c22e41f188ba1154229873c830f01140c341cb83961d520ddcbe500b106d667f844c83170a9c33e417d8ac205f20c2c5c3073e1b8c0c289390bf202e4217871e830b16742d28b3917161b0a0adc809083605061a087f08263168c516408b86421fea01ac7d70fc200d43e8808b0f9604c43ef8677071d04c620187c905ea00d43e887e10f9a1ccc030c731199100d601a87d90fae354c3f084030f9200d43ec80610006022c3e582a50ca61944098822b028230dc3b64141890a078c1df851282631f8401a87d908061f24030800301161f2c1528443026219043b64131880630dc3e44061806a1f643eb8d5300c2022c3e587e30cde100c3e482f5006a1f644db876d090a0d340c5406181161f2c3f1866f0fae00d43ec84030f920bd40a08bc30f1a26dc3b680610ca2056c098822b05ba1a220adc59901161f2c33783bd02b616ec2fc82b70d79056e334834f09cd01863eb80351aa61f6201ac0350fae120c3b6847f01161f2c20187c90f9a1ccc0ad878d00c205fe0d984a705ea26f40c289c116e208144748a9d14c602cc28086f30d0e149c21b846f0d1d056e0af80350906056c3b640d18e7a1b6c53386b501a205fc0a54061868e1f8a01ac7d7006a06d4328849d08ca01842948cd8836b1664030c7e10fae00d4030878d047a1db40f8851b0a9e100c3e486370a5a07f42958391071a1c043d581bb01161f2c3e6873305ea08141428a8908be06d425182950fc50a1620187c9075a022c3e6873316e608bc11182330fbe23ac0cd857b0c2508f601a808b0f96098c366415b8fc206ec045840302b61f22030c061047a1db2120c519088a18d211ec4030f921f84045815f0376056e3e6873305ea18dc189830501de1ab2030c08b0f96075403086cd06521abc29a406181d61f8420187c905ea11da01ac08b0f9600d433787e2806b022c3e585db0d9a0a1432982410bda0a2c01a827102b60db42698474806b090401a82710806158a01ac23d04e2022c3e585470be201bc194871b006a101c1e98061089d0a2e20187c90fc2155414542858fc2100c3e4854b050a0524145c5c30c6e29f43138bad0626295c30d428588061f243d58a1103e3100c3e4827103e220ca120c08b054a1f2a0fbc2410cc5050604587cb02821f820ddc40311661f220dac47f09ba0f6c3424185835606120c5c65b0a26146427084ae82cb17b4475857b0c2105062a7856108321f7a076c66d0369027e2c6858a81171f5c3f080ed0b3233240a083f9013e03b42cc808b0fc215844a884030f921f5c31b87cd0e66062c1f0851d02ca17e40dd858d0b820bf434941658fae1f84045856101da16640c58b4107222a7c3e8809f12a2100c3e4836107ca18dc3e6873305960afc3d582f5040a07dc341831301f603e41ef86a702ca0b1a0fbc08b05961eac15f818b0fa203b40a0840f013e16643f0856112a21f5c1b083e508061f2431b87330dc21a7c44e87d9073e0b1c2a3418b8fa203b40a0840f07f2027c2cc808b0fc215844a887d708061f241b083e50c6e1f3439981f705960afc3d582f516e2062c34f889d051e1f6418883130e52151c07c82310d2107de0a083f9013e03b42cc808b0fc215844a887d708061f2431b87cd0e6617e417a81bb0afe062c34f41bb835a0da20c5ca9d0dd9050604585ed01da08ac0a08a5482d711442b089510c6e0e341c8816b172e0afc2fc85fd054e13d418882fb03ed05ae26481ba828303b42c8808b0bda08ac04f84030f921f843eb8599000a1f8c1b083e50c920ed433483590d4a139c0c782ad10661e3411180eb02aa05044cc8a410fa207f42418285133a1c6a0a0c7e10ac215dc1cd82710fa205ac649409f88061f243f087d701da022c00287e30bda18dc3e6841f0456050452a85910d4a0bd45b882ad106602a41118669098213743ec8b9b01fa0e6c2c0809e828303b420187c90fc21f5c04580050fc6107c2cc836107ca12dc30f818f0f1a0a2c66487d081db1f5c04580050fc603b420f84030f92063c32884bb0f1903b620187c905ea03b404583610fae0f943f086370f9a1ccc2b08b71031622740d6828f0fb205041568833093e120c07580f906da11ec118839b058e1cf20c5c08b0fae00143f187e108061f2431b8c0b0ac20e9417a8b7101da0eb43e6873303160a5c34f86a70d621b9c15682310d060c5422a849f0e52052c16380d501f60e7a0c5c4030f92062c15643df88061f2458680fb0706151c3ec418b81161f5c00287e30fc2100c3e48561074a03b41b083e50446062c58689c111fe1eac0fe852900de17740a4826f0b762caa1d2c0a90d49062e3eb818b093e129420187c905ea1f845b8808b0ac203b43e68733074a1a4c2dd8b97057e13da0c5c22308061f2417a87d716e203b404587cd14c6062c38987ab0292161c4d187d8874b100c3e487cd04461c4c2ee87aa862b298c34186ef11fd0a5e44f8233052d0a3e5a58312831707041ef40ed8fa21f843eb8cc9011616842cd87d70712100c3e487e1000a1f8c3e6873305ea2dc45868c830ca2107c0d482050d221cf43948b328117)) (q (ReplayFast.packedGroup 6 0x47424a8635186e20cc314887f01d6007a11ac2350c222c1c40a4611916618161a087fc846b224c2f68875046a081c3e34235846a21d22f1c07b0539133e1b082f50bd10e3e258838e85e3133c17886348bbb0ba454845db8eee008442040ad815a09ca2e5c0f7061d170639b83410e7516de00d87c28b2300642c845b38fca1fc4010876e8b5f0e4414b45a5872226222cec39b04e218ec4054591802e003c2c845938c0a17fc14d45918bc61dd22c6c51b05f50c4e1168650806b0c4c01a42898d0200d2115c289045504b6096803484eb09d401a4025804a00d22c5c6cb006915fe3458034885710ac01a425184a200d22bbc6fb00690a061408034825704ac01a436386c600d216ac2d5006915c6388803487f70fec01a4169851205a2065c0cb0069139627280348a7f14fc01a4563934a00d22aac289199914d638b80348a57249c01a405d80ba00d2256c4ad0069149e64a80348a3b29c401a4511997a00d2234c469006913e62888034826b04d401a414d829a00d20fac1f5006913de66f803489eb315c01a44d3946600d2266c28916d9132e1448a84899320ac01a44c5994200d2257c94f00691246512803488ef27a401a42d785ae00d2235c9db00690f864ba803487af24bc01a43bd91de00d203bc077006901d603a803484fb09f401a4291852200d2146c28d00690b4e1698034810b0a240424283850600d2171c5af006901ee03d803484ff09fc01a42df85be00d2041c28901050a7614e803480ff01fc01a42e18b6e00d214dc29b00690a861508034843316cc01a4217843200d205ec217006902ce1708034805f0b8c01a4023896a02f200fc48d08f1006e1f0878500361e94127843110220d043fc8023036623fc093801f10e2129c0594023803610c440882a507ae21ec1f08785111e008c1a087f910e21e94017857111fe048419e81fd01d600d4475851108d619442cc83bd1992135c29e8848805f0684218881106821fe4438801b0f4a0bd42b886f9067a11944758635071200bc42443d787c21e14218881106821fe4438801b0f4a03dc2288121159e15c2017c3e10f0a008c0a4806d088a033401783d7136e21ea1f0c88f086220441a087f90046006c3d2826310e20a941f0887b11d20e0c2a384f88047006c3d2843110220d043fc887111660cf421884770f0a20441318491054a0d043fc801b0f4a129c47f88e908be008c27c81fd086223ac23b878510220ca43ae83ad00de09ac111820516e512464478431102211dc3c28263054a0d0400d87a50a96156c4248871094e15c44de833d03fa23ac071447788ee22444388021068e204223bc83110e2031c40883410ff211ce17a845d96e210de3a98634885f146c3ac43318902144a0e4c3910e79040e15a81028057012c093401b859e0d043fc82f5060a0d043fc82f5060610bc0fe836102be20c43ae828905be2694288833f15fe1b4c25a81530392033c0fa833112422ba400d802b078d0fde24e831481a31894322846115ae008c06841a58e720692198c1f50662006a167c4311021028619480a1039a1bfa13dc27b006909b6135826d00de004a153c2a705590a6614c8034852b1f9401887ae828b191459440d7828a035c0a341858a36170c31e8baf113e0a541cf81850dce1b8c368873f0bee17e421b82ce850f1a34520419f833e107c15287890483001c3b8419f8ee61df40e8876f05ea0a1c3b883f70f1209040cf877f08ba11440f783050e722d0c470445d8efa114417a8b7103de1c9c3b989a311660c144708ad70946058410285250c5e191439e841981f60352120c2f5097610643b48c23060a00d40fe8a1f05be14420cfc19f0eee11fc143877108ba1da40ee824088bb067c3bb847f050e1dc417a8c23006a19442db85af068633dc32d84d70a25067e3be838906ea067c3c287870ac20e242cc8c2a87ef0a1c1a38770850f067c3c287270ee6001c3c4824719ce1da401a84bb18ae19442db8cf709b2321a0e8c3410ee2001c1aa8788833f109c21a8789000e1dc40e88ca1006a19442cc82130efa1e1c0cf844314721dda0cfc42703a219443c384350f12001c3b88ca1006a084c2cc8a41084e074432885b10f0e1df421a8789000e1dc46508035042632fc67b859908ba066417683f70c8614540cf8a390932029c3bb82870b961d2222ec42703a219442d887870efa10d43c480070ee2328401a8213197e33dc2cc8a390eee04a4321851509b60b7435c41d188ba1df420c84350f12001c3b8842703a2092c291854b0252287c53a877683a31df43c3849d08e6268c3bf845d083216ac21a8789000e1dc42138a1f02261ddc23f81d105ba18542ec865b0d7111ce20c85ab0efa127421a8789000e1dc421382ed012226143bb445d88861ddc641877c886b109c21a845d083225a42828b3c88bb109c22785990b6216cc2d5803519ee13642e3851b0f0e153c667444f884e194221ac427086a32fc2138435089e19a42ff8650889f109c21a84d9076233da21ac49d0efa106407689a30efd10662588418885f084c01a4419896e33da201c66d09ba171a1ffc12908e50fe63418284863f18cc18f434b88860d2a1f2c4dd09990f86561800305490f7e221864087b712c425b8a50877f0064007801707010ed63bf802110d50e762638818815b2474056438f896e) (ReplayFast.packedGroup 6 0x237c131416b804a20e43b2824719ce043e0fa805a820f120c03440b7804a0c2c05b810700b6043c40a851719ce05ac2cc86510ece0a0c293859702a20d7c2a1824282d7009412780b70b6e158443a82f516e2041c02d810f102a339c3b2883903ea14c408e8059109a01bc0c581af153e0e0c520816b0a8e21fa0d7c383004a20e43b281fd0a52254408f81a5019e1c8c03d8036834b081417a81ef02a61a44341868f0dce1afc147889d055a1ca41cf82c7046d062e17a8b710ac22c344c482050d2230ac2cd85a10e5207c202cc561071206a44df8b0d040a054c341869700b20704145873f12a1043e083805b049e02dc2db856110ea062c4268389129226fc025810e8317041c02d802505ea01bc662810f83aa0ca401282ad0e2a088c1eb8530820f21d401282f5049e02dc2db8b710ac220e43b284a7178623a452988ff08be21fc1c18205052e151a05bc8750002015402d8c0b04c62052058c529023d009630280250bf61e22012c0250f8e224c05b87fd0682205443a8c0b00b601542db856101620c9c0fa835306a2193429883fb021e11ac391864f0a2102de43a87fd06a200943e38341102a07bc0108789064e041c2768987109a01e6242806f0a4100960128253004a1ff40c580b706c2016c10681f50c9a14c401181d300f211ac64884bb05c621d428b8cd8804b062c02d8815004a02de0c5805b1126015405b889083171ff45828339068220520c4c1dd00b502de16185a3041215a452085f90b4608240d88b470b3e080405b823880b7016c3ce411f854e06ba089c46f0e5e17f207fc57b059102ce14082610a6901a60a4806f09c617c436a405b80b61e3c03483410f2101a602d869d0f1d016e4e080690f16016c67380c70f5202cc07ec0010432130a059c4290f1601a467382f516e2016c06387a906c61e9407e854500d200843b4878b19ce0bd45b880ff0f2e01bc02d8149018e1ea41b187a501fa1e7c05986d7055902ce02d87a707360714260866905ca1a94059897f04dd041615f8ba1172d03fe02d80c70f520d8c3d280fd130e1e7a07ec05b018e1ea4010878b0ed20d843d387930e5603f43cb8389161a03fc20f838f07c903fe1c4856100420e9421981a9023e0eea07ec14900de120c1388411080e1e6a034c78b00d21e4205dc3830a8d01a617a87a700b61e4c39583470c6a0ab43d480a905d6088c18281fd00d20ca43b480f30f4a066413782130176086415040f3906603cc15681ed0c6e05140d2891501a22abc32c84a5063a062a034c7a700b61e4c3958c3f033205243d280610f2d016e22e87910042001c3d486a501fe11743c8805b00421da419b80b300d202a4082878f0f4e06243d2811311fe146c3d3854f113e0bd45b886330f261cac102822f071a0a5c317845f092620cc15d80fd01f21a0c39e86e107b90aee3d386330f261cac347895b0b021b8c1ee422f8a36153c61584610b4208ba089c3ad0226004c0fe81ff885209ba0c4c45d0f22008400387a901fe016c19b8001043200bc32886a5093a18a44c28796820b117434e879081ff11743c8802101fe1e3c00384fa81ff28443c5405b9166016a07ac02f0121016e3c9872b1352160c057868300b502be17b8bd480b711743c880210ed21e3c39587930f4e26a4057858301ea0eb402d878b00621aa41b381ad01fe2bf427989ba80b700842ae8bc9031219fc341869500b604141428366820b0aec52f40f588ba1e44057858313521e3c3c9872b0f2e041400087a507da10cc07a818916160af41fc40f58f2e10cc3d3855b08ba1e4401087690c661e4c3c580311aee03d45d88457058e0e141e28058820b1e5c3c7845d0f2200843b48105177200c43c5418983fe0bdc18041058f4e1e5c2ad845d0f22031c0c487a8815f1e9c22e8791018e1ea43c780210ed2107c057878b0aba04143cb80110cf61e7c0c4c2fb0c560c0a082c45d0f22031c3d4841f06ba00843b4848508b21e7c0218451020a0d6c0538cef088a105c5148518820b0d6c27640af8f4e11743c880c70f1e00843b48633064e00c42338043020a121403780af0f4a0ff40c484ed0a43301c0dc80a683132ed4096410588ba1e4401087690f1e00c422887a70f52107c31987930f2e35dc2a7867505f627c40c485210209133e2a083de88bb1e4c2d287a50cee184c13183410ed21e3c267845c8c2716943d286770f4e20dc14345a58b4a19bc3d485c30c26271c1a0878e8c27169433787a90f4e153c1528a3d044617b41b087930e561e2c1a0878f000606141d6838902262664219801303fa168c1dd82df0c2516963d386330c4a0d043c7863d189e08c42d282130c7d16963d3851b0a9e1e4c395852f1482169414b8c128c7f1e2c1a0878f0f4e098c3b486330c7a313c2a7851b113e20cc1b087930e5603cc18687310ce518f62e183470f5118ee192870f0621189612788370d1a2a42308c2b509d908d628c851509ae122a103c0f10241007e44985ed046a000402a87a906720cf440a82e7043213141a18875040e1f1c308801f012212c44268c91071214fc27c81fd1211007e11a800100aa1ea419c8815067a0b9c10c84c5068617b44498875040e1f1c308801f097d18461f5861f143a1b9430c401f846a01543d48339102a17b44498001067a086443a82070f8e0d043fe84c505ce)))) (q (q (q (ReplayFast.packedGroup 6 0x182430182190b32068415b81b101b6135c24d86f705b60aa404d88bb0129036e061833706d5030e08e880b0bea153c2b480950f5e088c10585cb0b65024600381af1011013e027842701b616ac32884bb00b6030c06d85ab084e024432884bb01ea0a0c29385c502b2310416b829a81b700ec00f804f084e10843a383b08187036c1e18808812300ec00f804f084e030c21085b100d6013c01d801f018610842d88090818700ec00f84270b5601ac048c0c710060e24213837480d7202400389ed12c21942027c427009e152c0618c3900d60bb404886191096110452885510a4501ae0618c39009e1f142a9856b109601ac07b40c3809e153c061804f0ad2159c3da806b154e16c406c40c3822a148c08c85b10032003c00b8381043217440614119822a148c176804f0a96109c04886190882159c40f41158a9e013a035c4270229013e0278119084e16ac3288125027e04841b98183033e04e4035418793461fca09cc509090a185430c8139049904fe08c805b182e0b9a06dc21319b101ae0908635068a112430a8619049a165406d8139066a01ac24b813e8307047435b4125884e0bb429181e501da067c09287f1104211ca092c2ed084e16ac328812106e6127408c805b024a185430c859504ce010c2c94125889218d2090c65b0a162d3208cc427097632fa08ac4430252092a048c2ed012103de06c8a50809f013c213865109be127467980f7009e036207bcaa7009e109c1768091103e194424e898509bd03b60f18a06809f086402780890187106c08c40898b62003c00c8017070208642cc85d1154e0824516404f84321664109895680870cf44dd403b868e109c0278121011212dc2208423030606940f081930d3213742dd804509da029c30c8043086a00ec061809b01da008407b40ed8ca617b41aa85dc81371ebc01087ba8077152c0eb851b0b5a194c01d873b1012026c405403b876a1d6401d40898242113c0768121024a071426e84e1084e14140448115030e011410d8aa70a9618542bf8223056e3372044c0ed024a013c5308591002e0064007837f070207142708505084e04840f08089103e209c26e822f173907862ef82ab0c2907160c184270b8e03b40928a51104e003c00c8017070229842c8804f0cd211d42ef81c50696088440f4183809e109c2364125809e109c09241218242013c21381251871048610c82130eae0482092c4d9096211b2090c2190b6203b421385ed0b8e100c26c8af10032003c00b83810752086c2f0854b0249013e2f6804f09b2048410c8ce915e10496553822305823372090c427009e140c32840f79012336410682130aee1eba027c0ed084e171c02784410892110c28486bb01ee12042c485ad0cd216ec2ef80a7032e126c528842f173903de21380f70b7619a207bc427009e14242e384430022110407680f71026298440185490a361d641be880a81ef109c2e3804f08860044284844101da16441be804f084e14242868400809f109c07686a5040207c428a81a103c2202421a8813084e171c2a7851b0c661ffc05483550b66048409380f7024a202c2dd847f0a72200c186804f0305080635284270b8e03b41008021033e121424081e10b12145412284b7038a08be52882218ab61632100c6a501da109c10081e109be1452100c0ed084e080426f865084031a9404c842701da16c410c8591048a072c02d833b06aa33943f841f1896212dc53040ed884e175c076866883af176c40140ed8b56175c2cb84e1084e175c2d581d70c2a1ba407681f104360d5411041f183e2127421385d70b56075c30a84e10dd2194c2f68355040217743dd4201934604920f8c427197d075e27085ab08920abc0534125884e15bc0f88843024a075a0f8c4270ade110c0f885ab12d215e430a854b0af6010c15b87bd0a3619a4270857f05ba132c40583b5090a09720f8c443084e15bc0e281f10cce0d344058485076907c622184270ade138426c8b9d0b62069430a848505ba0ed4405412589b21384213856f10fa0eb41d381f1173a16c4220860f0c2a15fc2b382b70dd2084c3de8139132204920f8c427197e16ac213856f09c2127428284bb0c2a15fc02d82dd10160cec4dd41d7884e19a20e2c4b1096e2e720d2c4270b6212dc30a842305561a62058c391071202c40d2411b8906046a0e0c3fb042e0a620dec2170a5500163f287f1000a1fe20d8c04d102506be1098a2b003e031c0d781b11006084c0e088ff037901a6241806f0af611c41388069082219e20e0c2130ad21a3429641bd818e1f9440887af052a0c9c0378467037a010c1058c770af906f60de854f0ba106f6297838306a20d4c2b280a683630e242b38556835f000400f85b7018e20441a089c10ff106060f780b503022e920cdc1d700b50426054863480ab0b7c1b940258a323264084401f9126009417a88390eca01543c4801f112221d40108305102a27040fe8213042a1f1c16f8061109a0d0c27c85e7086e0ab40a4875a8267068c08f819b17ca15d2091c13305ea0c145b880610e62081408f816b0cfa15d4091416b837a2f94093405580aa1f1c4e08024816f0cdc0ad4055816e093c0b585b715ce01541c5881480ab05ac12785b700aa016c0c7802482d702dc01288390eca06bc0b5824719ce016c4a281d70a622aaa0d7c0b7102a) (ReplayFast.packedGroup 6 0x13540a5841880e70a9c082405f80b616cc0b3842b0f9e0d5c070807b026a1a9438680730b16028c02f87ad06562ee409e8cf502361faa052c023006e01f42608c0b015e029415640af8002016c1b085b3015e1c2c25686690bae30d2057c05b0426083410c816708561eb435280a30f9d029601f8037098200042e380b5046623fc05280370ca60dec229845108aa1354101870507ee12b2052c0371166117c19b849d095901f617b86eb06c2008c605805b098202bc19b80a5059e0bdc0f582ad112e16cc2158357040a147c3e7870d0d4a07cc29680e100f604d403e809704ee16640078413038215643d640a5800212b42e386690bae30d411882ac8147025c1fd80a280eb0ccc36f80750381028e03a82170541023e1ab801e80c7001c01dc6a5003d00de063801e804733a4011402f803a0b3a011c361011e00bc01b82cf00c6016c3dd82cb0efa00ec00f842b03ea1d3c690802300f60d5c386807d104e0d541b183e10d821fc2031c361006e0b3c410874d048d00de01b805b0146007201bc08f0efa00ec00f80370a7e10ac0fa874f160612b201bc02f0f7617b401d801f152219ac1aa82e8805f21cc047877d0076007c1b080f70a9e146c0958121059e00bc05287f101fa07d43a78d2100c6085c03d8511175200da052c02f0a360c9c01881370e9e018c10b826b04ea088c05288408243023c3be8873024203da09cc355003d04de19380bd047616a463b83fa824304ac28d854f10421d34123805b03ea1d3c6908063042e01ec039803717520482095c03b003e04ac1aa87f0825700ec00f842b01fb063c02d40f7811e1df41b0812b01ee03f2095c361025603f607e82ce8257023c3be812b10421d3412384e500b61d3c690807b00c6085c03980370242103c1cb40f78076007c410874d048e03da095c36101fa0b3c01d801f10421d34123805b09ca3484215874f00f6085c0de807310ba1c340e0817302ae132207ec03b01fa007a055c4090895023e439803b003e1d3404785ed003a19ac10c81bf03de1a9432880a9093a13f426086690b8e16ec1aa854f0a3614e41b487f1119e08cc05a83c0811f00ec00f88210e9a0d84167808f083e1a94123805b12c204dc27a81db00ee0f1c413408f86c20b3c0df88210e9a0d9c1238adf06d2016c3dd82b703ea023c3a7807b042e0a642b1816f0991023e0aa812a807700ec19b804d06c204ec00e83fd059d00ee2af813b00761eec25d8139011e01fc2b1852b07f6072c112408f82760d8400e82cf015604fc0fa803b0f7620843a684c908420b8c047413f809a05bc1b2413b8abe01341b086530a2e001c21c813703ea06fc01d87bb160e05bc1b482b7029a10841f9821709f104de1708c80815700ec3dd8007009a02ac09c874d10420adc09b8563104e05bc0e1825a827307f405e8217034e244c02d8155066a09ec14681cb02ed04de171828309f202f404740ab856e0d843a3896109f20ce45da408f866a065c12383fb00b614440aa81a680a70a0c2cb403b8ca6001c410874d06c20f8c02d803b0a2e06fc05581f517060adc16582cf0a3a086425a84bd029a13242f1874e8077194c01d8c2d041a1d3400e84310596023c4e88b1900a60b442d083050c560bdc36e852e824b137400f412187f6144208cc1b50c1d045630085ff027503de215805a81eb05ec02d403b8ad200ec072c813068227ba04ac6770432024631a8083888e18e2035c56b1095013e25a805a8077007c2b4804c804b135c198401d80d600ec02784270962009426281dd0ca200742218515093205d40b48176803b109c02784b1004a077401d84c507d208d42248157003900ee027842709620094262836103c60f7c01d8481074e01ac0ad865101061664194813702ea126425986070c02011c45d89990f6901ae035805a8107009402784b1084e19441b982dd0c160e4a035c04f0962009460b84c48077109c02784b1004a078c26283e90a32144c2248499022a00760bb801d01050096012803b003e013c03587e5012a021620d821880d7001c063811d0fe227b461b805b076a135c1d74025804a02546748218804b009410c8094804b01ac404803b003e109c02784b1004a06c404883e90bda06bc2458095088616642fa854b01ee153c2b487af041603d426d84990a0e029c1138749005a087c042801501ca155207ac03b003e109c02784b1036220242f681af00d602542cc85f501220094245844301ee10040e58114804b109c02784b10a3a00ec00f81b1084e013c25880950b3203d4221850f004a045660b805a804b013c26d803b003e109c03581b1012203d42218025039617d407bc54b0a9e185a07ac0c31082036e2b385f48187031c6648802812b109c02784b10ca101ae02784d700d6067c086840a80d7013c25884d70936055c08e804f0962135c24d842700d6144c0c680c280d700ec213804f0962016c28e833d08fe007c0d880950b3201ac0638bfb1005030e289822903cd025600f82130d42188c4014091884e013c258851d0076007c213804f0962025408e81b1012219442cc86030c16182411a85190a2a11fc26d80c30dd2031c14f85f4812b067c01d801f0362109c02784b10bda001c40481af0a39024601d801f0362109c02784b10bda194410c80950122067a04ac427009e12c401d801f0ca2)) (q (ReplayFast.packedGroup 6 0x4a400783e9008e00643008017091201241fa8219099a0d041e78c610016045c23e84990669006600481290cee024200ac26907d219dc094801d04920cbc00a800d07320064041865100e212541e88489022e14f200cc6030c020dcc21283ce802f0f2c01483d2801f002409486770032003c00580650ba6005c21e85b1142e020c328804304d210341e780710e3a09240244065801204a433b806505ca285c1df85ab0121019600c800f001204a421f8085002d0066004867702520074032827100d610fc00c843d0b62063404186190c1e0b9c2dd83491846189c17a8b570fe501ae09481f905ca024c50b801880cb00240948047001204a433b85bb049a006421e85b1031a18641738027804e189c611402783de1962007c0090252009c032806b087e003c042c009025219dc2d8809080d71d04094801d0cee092c00785b1072a010c30c860f0be60b9438e8489079501960048677025200742388271001e10f42d8818d072a183c1e7804304d2012c0328587049207440d98126804f002409483f307020dfc3f483e7004e0ffc2c3826900d609242b28107014e045c63a406b825219dc2e88aa70ad202240418348804f0024094801d0cee2e740018a8b0e3a174424483cb07a2111c0384009804e0024042806b0b32036c10c406b8012009c03583e90cee02fc04c833d0566065a04cc4c5093a0b9c00e8677131a1eec021842d089a140406481b306e60ca43be40858cee0074439808b010a263405f406b8012009c0358677013202fc060898d003903064e08140817f013c3284099843216642fa40098cee210400487b500d6192a004c677004e210405f82ed033200742f6884b07d200240c88193094e030404c82b5089a236a060c361014e03041bc89bc8327059c2f740bf803a205c3a1832306521fac3bb817f009e23fc10984c48013210440b8743091e00241b987eb0652000c3bb848d108605fc14982ad11fe07b406840278cee009c29185ab017e21042dc87b4817f009c2d5824d0a4602fc3dd820d061202dc02940bf8cee009c2d5808c808706644be40278cee009c40f88410b6223c40c680430cee16c426282e7082a064a013c677003a02fc4138211031a065c26282e70922187c20a861904fe0a840cc87bb043a260c013877d03be18d20cbc821003a19dc19e8c2506361fc438e81d083270a840fe8cd8817f007433b819314a22ee4553819905da06a40fe821304320ef415080bf0899064e00e86770b6226340c6c1570ca1062e33b808c830704a41644103803a204203ac05f021601d4109831280eb048404780a700b212c400e83f50ca208ac081849b09ca01d20bdc3350932145405f847703821b7a02dc07700b505761fa8527032e057209fc47b033a04fa0a5c14b0f6505c60ab817a829f052c2934067829e052c0aa83fb0ae21ecc033807b037a029c0b88445019901fe03f82a08207040c00f417b809e29820bcc0e101be1eca0bbc11f014d057e0af84be81cf057c073408182be02020aec15f02b9016e0bb805a82eb05e402d417382ea016a0b8c1db00b505be25d805a82db071c02d407780ee016a0b4c17100b501ee03d805a81c3038402d416783b2016a0adc1d300b505660ea805a81bf037c02d407f80fe016a0abc4bd00b505560ab805a82a305b402d414f82a2016a0a6c14f00b5052e0aa805a827f194c274413b8ca613aa01cc653007104de32985e6803f19a400f413589c2007a095c255003d04861ac801e823f0d6c00f411b86ba007a085c347003d04162eb801e808b011400f40ff8cd6007a07ec6310cad02f616f85bc816702f405940f78ada26fa063c453047902c60038366814b0bbc07f40a3890a0b1204fc2ef0c51024e2d5853a810f006c18b406b8ad201aa011c0c7004501f6011880880e7008401140638396016a02cc4d9003d001e0038051804600840cf80370f0d001e19c805b066e047402c809700ee074c0fa83c700a20fac14182e307c2053414e81fd07e60adc1fd800701c2007c051836306aa12ec01b87fb12de1f12028c11d00a20cdc19c805b00b2074c03b83c700c612ec25e803714a1018e01183370672016c02c842b03a601dc1e381f5014611a425680e1006e10c41f3837f0702107c1f285610ca2349c2cc845108c20e2457c83d50e4201bc20e405f883e007a02cc11d00c50146003801e807f119c1d6806f0b9e239407182d9039a042a01bc051042600da01ec03d007e0c3c39b403780a201f4011803700e6302c1b0808700b2017c0f784fd05ea2c8c0d6802108be0ab4419860d03da0c54354405980e601f402880870046302c01b81ef00420d8424e849f094a12b4167805f05ea081410682150ac22c8c02c818b0a52149422d8951023e02c40db82ad106603e435380930de21b9c362809f073e14dc11b40879592008a028c07d004600dc0398c0b06c2014447f805e80a30cdc02889a906022f5c17b87e70e6e1a0c05286f5010e06b45e083ef09fe06a421d40b5953a0c144c486b30d85029619b8301118a0ae41b24073804600dc1aa807280fb008c1aa803680e7008c01b81ef18160d8403e80a5059e173402f82f516462b2403940a388d61a92039c023006e194c17a80b5181615840c58b7100e6028c4a880af8a5223fa051c2f50d1e1a7c35186870d620c543848455093e) (ReplayFast.packedGroup 6 0xd0400f82df008a01bc02688dd1786006c31a83c9010d0136003802310260114049801f05be01342f68bc310fa02640fe82cd04d9026603780070046204c0228093003e01346298599013202843388343014d026616a82df09ee039c1b880d68127204c00f8159109601bc0a3810f0069013602285b70f8a212c19082e70af6002c037801a807705242c3401f803e05f401d403f84e21e1c2338007009a204c46e803f00de083a047c1b30d35014600e85b68077305c01d401785fa1a0c39e86e10b92005a01dc007003e008c047803b020600741528050807715a4109859f00761d74418887104b202d2020c001032900ee020803b00150106003802310222c140008195016d00ee2b480070c62167c109851b1522242402085a706ee02d401d408f8b6e007404785b7000e007c20d8009000e008c3d7802d0fca00040cc81710ca2166403e83ab0b3a030a047c01f0b6e001c0118213011e106c1a085e8811f0004143807c810f01dc27740858292038a034c8c50d9d017e01e809080a7013c41340078216001a028c19510e1011619487c4807702dc184403791fe022a00fc41b0115006e49d80ac800f006c00f800700be084c01b8811004204c201bc07d01fe084c0d4880308361f941438045014a047c047401f810e006e045881319ce001a007c0691005001e02f800f003e001c01b801b031e022a00dc01b01fe08643288157009e00dc0288a50800f001c00f80870115001e00f800f006e007c00388350ec2091a003c03b003e003c01b88350ec20ab411880071a2e0bd40038b7113521a0c14280b080a3043c021c043029e0fca021c07b042e0f8201dc01f001e00dc00f8051021e014c30e803b006b038406f87e8803f0214007805f0086007c3b8801b11d60c2c19680350366049c47f804b03fa10a4135401f80362b1412780930fca0a54233801f178601f200fc2190ca205c4027801e81272b1400d821911d600d403e88e919b20e240fe880300de15ec0ff403584322b143288171020a00d2021c07d001e017c0498042812f129c5e18b7b11d226f45318b4b072208142f54093849e1cec3ff8813010a02462b081228087003c02f8043010b04e43f2405982b605b40534043902615843ff873b010a010c02bc4a708be119402b88fe80871dc4021810f02f1010e3b8824f0e761ffc40982f516e20224401810f00861ecc03d821710ba0f84530817100b1010e0a78042810b093c39d87ff10261dc417a8b710112200c04284a71786119405d880a810b02143b840898ac20e240d48b0d018e03dc10281530cfe1cfc34a81ba810b043c0bc804300a70b8c029406980d2202a02fc08500be1ebc043c037001d021602f87c480f30b840444075937a2a7c25280b480bf003c02f8139006e001c50287fa803f041400f811b09cd014e095805280e705c4328405f82720eda021c171007700ec021405982aa05d202bc2050b5d00ee0ad803a8063016c55180f4805f21f44d18872801f042c00740218ac2021a007c02f003a006c01880210b9a003a018c00f06421fec6738021827200bc00e801b001e01f4010819f00621204039816f000e22cc39b87e7048d00c6017800f00fa007400d8021033e00f401880850fce015c242824700be066c0b786510a2601642c54057930e1faa018c00709a100662768031064e01e2007c813005e007400d87ff0e7601f400781390b660bd403a80611016200c092847f00ae11e2007c1ef005e093c00787e5052a11442308389100612140378019039e301a00cc327037205da007c05f005e07bc409801d0036158403a880b024a120400780730b760ad40f8812b0a36024440180a3014e00641cd853681230eb4008847480eb00bc4d1849d00ea23fa017c02f0f5e001c45981390f5902261718aa6805f022469f802e811f046c053408980fa017c0ca881280e7017c092800f0c22144a017c02f00e6026c3b5407380e615a402f816f15f501ce017881300e6067a017c08f005e02243d7801d0b9a16da044c01d005e023c03e8209059e17342d18a390112200a017c02f00be05bc32882e305c22a9c02c8155093500be0478091000e30f401740918336017c0b786510b3208b403e8059041a144c51c84851005023e3e28813041a001c18440438242023c02180f4806703ac019408982de017c0cd84850a26146409a8445011e029a042c0071165020e027808080ff0b8403f408180d601b60b38634801b12c416f83430cb618d4539817b088a01b4006407189620d841a1865b00d608d431a81a3085a02a408940258962078c012406b82aa019602d863480930b9c269829b054209f40b4815100ee01ec05389ff07e5011e18881670691010e03b80a6805b008c021802d101604a400e85ab0002092c21688f11709010e2388023005b09341f58803003a16ac000811903321ebc5dc807c80530a7414d802d0101009e103873c8033120409a85b4802f0e7c18f401583ee1982007c125003d003614880cc8017042c004c009012e18d2004c01d0012002c138813b05ba006410c800f0cee18d40c185bb0c9e126c01381548017003c1f480090cee04a4024804704d20d040058015065209240068399022a024200ac00b0cee0bc2005c341001204a402382690092003c33b801505da002c132825f121a1c0a005c01d0012))) (q (q (ReplayFast.packedGroup 6 0x261400b402b804a001c318856114c62b2423283d903d20e441c48743004f006c4de4025893a0144008819f159200944e4862d152e0182012c011033e001c56485610032007c3a182a50e3200fc1a0865500e21faa008c0110ad2001c01382570032007c10689c1134629d418283410e6e061c31582f705f21f9c3f5852d0d22007415285990dce1fe401280d9073e2a2c5d785f102b9009e00884ab094615a400c820d13820c141a087370c560bdc17c87e7028614b439e801d0b361fe2008c027003200442a7800b0041004600f8019005600cc17a80070c6223fc4d181fd042a00f401c80450f621ef400e82a5004a00442db84b703d22a9c00d80cf02b9011619482df0c6a14cc15640278032007c0158027006500ae0f18325054a0c42013c0070c6212ac251849d0032007c185802705ea23fc459803d08a2261c5b88161159200ac26785b70832006a019c1e30f5a003e194800e804f127400f8033004e1ef2019c48100220ca431a8033106500461528025002100d616f808480571ed4013c2df054a1aaa00cc027000e008c39d87ff00fa18c401581030ac2006417a88ff16e200d40f4803914c6006a01cc0070c62191c22984630c5d00d6003802300fa009c015810300320bd45b888b311fe1cec3ff8631094612ac0b080350036115406a80eb01f6202c24080391992188201cc5291619006e102801b000d00d617a8561000e008c39d87ff00fa18c428d85c3113e00d422a82fd01aa191407c80fb0dda2b0430d40358a36081400f800702a61cf4364873f0c8a09e42c74019800e008c3d7807d0c62007c3f28295064e261c401806f00320b4c11f812d04e607f40a48039060900ae013800700461cec3ff807d0ad2083453a81031006121447f87e5060a18ac17b82f9028614b434386910e7e1b9c25189a310160e7c0868baf06d9009e00380230e761ffc03e86310482040c2f68561006a1ebc01f8cc9018628b46158215040a14941c681330fca0d44015820b0092128c22d8045008e0bfc567847f0c5e202c322802680931cec3ff8a6313460f6439e880b0b0a04dc25c4047800e008c03e87ff0e7609040818561007e28b410a82050056030c615838d0a4a18c4251845b008a0bfc0b1862f01d6191439e836d01e2202a022c07d071a001c011873b0ffe18c44d4801a805701f400380230ffe1cec12081030ac200fc5168215040a30ac06185c3147a00ac2d785f70bf200e423f845f01720a8c181880b0dfa058a01fc5a10b361cc431682f705f2117c23084a3039100ae00385610b862ebc1cd803906060c143988205185617dc2d78383085a2b3c01583cc8073189c53e40358ac22cd457c820d185a16842cd8731137a0bdc251873c805b2c4400dc1450e79005e00e8848802301e4328400f854a0152004c0f502e601ec0a540018b6e001c00a801f000201f43dd84c50cee002424e872d001e0044246801710d6000c46887f103420c8c188401793f604fc23a400f80fa007c01c40018b6e001c00a8023003e00043d78219002e003c0c587b4802f001c2db80090cee007c26282190ed6023c1438157009e07f40248aa6801f001c3d7801f098a127433b863b0f5a000c3de8483138a0a4a000c5b70002007c10c80168003003c00f8007004623ac00a85b7003600b401f808f0bd20c8c0008046805f007c0038645074100b600f88eb0b6e001c4018241043200040478165005e336200dc007005a0ca41a087eb00360022016c007003e200c3f2829504320004037857b064e131c0b285d504e616ec2a78223069e03f2007c0150b6e003c6648599002f0004046400f800e007c01188eb001e0bcc00b800b0616001c01e801f048200b410c800102fe01ca00bc2f5000e2dc4185803d000618c428d8035007e05fc1828259153a08140688016807f007c3bb80398af6025201ac30b000e00f400f880304820864000817f050e0594017c65102e207f42ca829a801f001c0018023005e002c007402f800e000c00f802311d61cb4017401b80de15ec00d402f8a9e146c00386310046007c401880b04320004037857b090605942dd831f0a720e6c111820f04dd005600a87c48053055c0294015800e008c409801f05be20d4439808b0052002c2db8015131a0bd44c2849d005e07f401a402f80fe13e40174035803e0c1c4c9833f0b361b6439440159096052404580150f0e21cc003839d10fa09c42434029800e00a42db801f0046204c04588730ec220d416f80350a9a015a01ac01f011623fc0fe807f09f21874017c08114a100a600f80070046204c00a82df0432131433b88f1005e00a4008848d006e27ec0fe82a1082a057c0248a508053001c01188130cee007c262821905be059404f8577087a00a430e80350bb2101402a4029803e001c0af802907ea0ac401c4035898a086416f861d016601242ec8595042e029c14e83f3022205340b480dc802b1f144398015007e263400383ad0046204c005801f02b2139431a8343006a01dc05e80ab01e900fe43980150712154400380231026007c1d68045007e16dc009843306820b7c00d804b077500fe00380230e5a204a00ac7c51096007c439804d000e008c40982df03de011408e806f02920a24331803f01960054045822310fa1fa417a831901d604f45e180de809b212c00380231026) (ReplayFast.packedGroup 5 0x25c00f8011002a002400680910f5a0b7c00385610046007451681fd00fe13e40418a8a8023005c0084015800e00343188009002a129c3a58b2500462a7412c89c50bca006418585c10cb9006600680150012001c31884a7138a179412c8a9d0e962c9401e865c802f07ec0044015802a0c2c003800d0012008c00f8011002e1ebc1208295130e2fe440180eb00de0c9c257835102f2016409e401786820052008c20d00210056003800d001215842f68023003e005401e80170ffe1ebc120800500060bd45b8880b0112200c0c2806f0292120c1388107041e1044203807b07c2108200bc015007a007c00b81fd00321eb416f84f900fe2a2c02781550ede05640324019842a002400680070c622a7412c8ac9004622cc00d802f161a149417e4017801200340038561153a09645648023003e2a7c4c486c30db60e4446286d9184d005600680090ac2083401e810100e90046004800d000e15840808a9d153e008c00f8989071a1b6c4d88308801b001c0118813068200244f7801480130024439800d0012001c01180e4801f01dc02d803106660702006c00f003e0024003802310261f1402e82df054a12c4006825106de18d41a2884b02f6261c19983f110f9003e00f8009000e008c40987c505be1c641ed84f903fa00da004c011001201f400f816f0e320b841718081104d0026008800f03360064003802302de007c004400f8032001c011800f04821ffc00880168033003c1528194802f08342b4801f166a0c141848a9700d1003e00780070046005c3f2801f002205bc08187af0e761ffc00c8351003a030c033805b0cbd007600f87310c5a11841c8852900d20c2200cc0070046003c00b87e500220d440314017800e008c00780170205002608781790011005e00385610046003c17a8b710e761ffc3988c2b00320e341ec8024801f01440088189003e003c0b7871900d601e2007c1e50022062400f800f0022007c0cf8017004e05bc00e4027800e2c940088635015200f407989bc802f1584008801f093a00741798017003100760c4871900d6162a00cc011000e18c451682f50e72034a00bc03d05ea1cc2008c0170022030400c40178032007c00887bb05be1d34003801d054a0794438802101da1fc43be88ff03fa13e426f87190b320b84413800d00e100460088cf3002215a400c849d15f2166438c401180a2005c008819f08ca0e442b081e907b22b2454b8025800e298c3188026802f014400b8011033e127400c80250682007c00c871905c60b8415287ad001a2a2a012ca97034630dc0038ac90956128c00c8631028a1bb43828acd021221e200bc0250056)) (q (ReplayFast.packedGroup 4 0x2bc1d94015800a01f400f848300de00d41388149041d004e002807d0efa0504004800f0366001c2508b7b000a1d3431882f5138223fc0778b7100260002008c0090866001c001801f0bee004408940138952006a008c5bf0021003e002807d000a20841a0800e80232f9400a400f800a15cc00287bb003e0014087800f008600a2007c01f00da004408e8635068a003a008c341000a1df4008800d0a9e0024003801f06c200143a687f1000627043dd8001147a0ca4396818504460eb431a801300ee031427740118682002c00680210012001c318801f000a1df43f88871000621ac17a80110f760b7c1948145122a0ab4111803b1082272c00ac00908660ee407b83a3070e0272008c573000b00440068005059e0024020800080230d0400480050002005c0028007004617a4004800513820002002c009002a00141858011094e2a244748b7b137a0e445a5812e8023001c00686310012158400a801f00220014179802500461ebc12c873b153a17b400e816b145a030c6158205042a149400c835117661b1c2fb86730cca17e42788c01009100961a080048033001c00686310012096454e8015035600b2002c011002a001c00680090bda008c00c87ff00be001200cc011002a003400482f30032017c39b40198022005400680090122) (ReplayFast.packedGroup 2 0x1a001400188210001000e01180068003001403e8141000a01f40098009000e007c00189c100021eec51e85ed05be0ca411180e904d9000e4e08009000a01f4009800b10e2001c001886b0f760054420843300421d34007818117ba004439f86e30746))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h26 h28 h44 h50 h64 h93 h94 h95 h122 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4066,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u50 Z868 50),(R u37 Z1910 37),Z2888⟩,⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,Z2256,Z3318⟩,⟨Z515,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2697 u114 114) u124 124),Z3953⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4085 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z916 u90 90) u114 114),(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨(R u71 Z330 71),(R Z1128 u94 94),Z2333,Z3385⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R Z1391 u89 89) u123 123),(R u57 Z2499 57),Z3854⟩,⟨Z758,Z1788,(R u50 Z2765 50),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4105 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,Z2051,(R u57 Z3014 57)⟩,⟨(R u71 Z365 71),Z1193,Z2382,Z3501⟩,⟨Z595,(R u95 (R u93 Z1580 93) 95),(R (R Z2642 u113 113) u123 123),Z3914⟩,⟨Z778,Z1849,Z2810,Z3994⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,Z1001,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3245⟩,⟨Z477,Z1220,Z2418,Z3644⟩,⟨Z662,Z1606,(R u50 Z2658 50),(R Z3933 u124 124)⟩,⟨Z802,(R u37 Z1885 37),Z2843,(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z877 50),(R u101 Z1933 101),Z2898⟩,⟨⟨(R u7 Z305 7),Z4158,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,(R (R Z2272 u106 106) u124 124),Z3322⟩,⟨Z525,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2472,Z3754⟩,⟨(R u7 Z723 7),(R u50 Z1726 50),(R u37 Z2708 37),Z3959⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4089,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨Z334,(R u71 Z1161 71),Z2344,Z3424⟩,⟨Z575,Z1437,(R u50 Z2560 50),Z3896⟩,⟨Z764,Z1814,(R Z2777 u62 62),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4110,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z2057,(R u126 (R u122 Z3195 122) 126)⟩,⟨(R u71 Z369 71),Z1199,Z2389,Z3521⟩,⟨Z599,(R u95 Z1584 95),(R (R Z2646 u113 113) u123 123),Z3919⟩,⟨Z787,Z1861,Z2817,Z4000⟩⟩,⟨⟨⟨Z184,Z4131,Z184,Z184⟩,Z1014,Z2188,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z492 u90 90) u106 106),Z1224,Z2432,Z3661⟩,⟨Z683,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u50 Z2662 50),Z3939⟩,⟨Z808,(R u101 Z1891 101),Z2857,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z881 26),(R u101 Z1938 101),Z2907⟩,⟨⟨(R u7 Z316 7),Z4164,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1112,(R u37 Z2278 37),Z3327⟩,⟨Z532,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2483,Z3810⟩,⟨(R u95 (R u71 Z739 71) 95),(R u50 Z1732 50),(R u101 Z2729 101),Z3965⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,Z2026,(R u57 Z3000 57)⟩,⟨(R u7 Z340 7),(R u71 Z1171 71),(R u126 Z2358 126),Z3443⟩,⟨Z581,(R (R Z1446 u90 90) u124 124),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3900⟩,⟨Z770,Z1831,(R u126 Z2793 126),Z3985⟩⟩,⟨⟨⟨Z157,(R Z4115 u106 106),Z157,Z157⟩,Z971,(R u57 Z2067 57),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨(R u1 Z398 1),Z1205,Z2404,Z3551⟩,⟨(R u93 Z628 93),(R u95 (R u93 Z1590 93) 95),(R u50 Z2650 50),Z3923⟩,⟨Z794,Z1868,Z2830,Z4005⟩⟩,⟨⟨⟨Z188,(R Z4136 u106 106),Z188,Z188⟩,Z1020,(R (R Z2195 u44 44) u171 171),Z3298⟩,⟨Z497,Z1228,Z2437,Z3670⟩,⟨Z696,(R u95 Z1642 95),Z2666,Z3945⟩,⟨(R u1 Z827 1),(R u101 Z1898 101),Z2863,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,Z1957,Z2911⟩,⟨(R u71 Z321 71),(R Z1123 u94 94),(R u101 Z2317 101),Z3353⟩,⟨Z541,(R (R Z1367 u31 31) u155 155),Z2487,Z3821⟩,⟨(R u71 Z746 71),(R (R Z1763 u106 106) u114 114),Z2753,Z3969⟩⟩,⟨⟨⟨Z88,Z4101,Z88,Z88⟩,Z943,Z2033,(R u57 Z3010 57)⟩,⟨(R u7 Z344 7),Z1184,Z2370,Z3470⟩,⟨Z591,(R u26 Z1512 26),(R Z2616 u179 179),Z3906⟩,⟨Z774,(R (R Z1843 u44 44) u164 164),(R Z2802 u114 114),Z3989⟩⟩,⟨⟨⟨Z162,Z4119,Z162,Z162⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2080 57),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u65 Z418 65),Z1213,Z2411,Z3604⟩,⟨(R u93 Z637 93),(R u95 (R u93 Z1595 93) 95),Z2654,Z3929⟩,⟨Z798,(R u37 Z1874 37),Z2836,Z4009⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,(R (R Z1044 u5 5) u29 29),(R (R Z2219 u105 105) u123 123),(R u126 Z3306 126)⟩,⟨Z505,(R u57 (R u26 Z1245 26) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3696⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1672 1) 37),Z2683,Z3949⟩,⟨(R u65 Z849 65),Z1905,(R (R Z2881 u64 64) u184 184),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4067,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z869 26),(R u37 Z1911 37),Z2889⟩,⟨⟨(R Z296 u69 69),Z4149,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1058 93),Z2258,Z3319⟩,⟨Z519,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2462,Z3750⟩,⟨(R u7 Z714 7),Z1712,(R (R Z2699 u114 114) u124 124),Z3955⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨(R u71 Z331 71),(R u7 Z1135 7),Z2336,Z3386⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1425,(R u57 Z2503 57),Z3866⟩,⟨Z759,Z1791,(R u50 Z2766 50),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,Z2054,(R u57 Z3015 57)⟩,⟨(R u71 Z366 71),Z1195,Z2383,Z3503⟩,⟨Z596,(R u95 (R u93 Z1581 93) 95),(R Z2643 u113 113),Z3915⟩,⟨Z779,Z1852,Z2811,Z3995⟩⟩,⟨⟨⟨Z181,(R Z4126 u124 124),Z181,Z181⟩,Z1003,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u95 Z3246 95)⟩,⟨(R (R Z489 u90 90) u106 106),Z1221,Z2420,Z3645⟩,⟨Z668,Z1620,(R u50 Z2659 50),(R Z3934 u124 124)⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z2845,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z878 26),(R u101 Z1934 101),Z2901⟩,⟨⟨(R u7 Z306 7),(R Z4159 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1094,(R (R Z2273 u106 106) u124 124),Z3323⟩,⟨Z526,Z1341,Z2476,Z3755⟩,⟨(R (R Z728 u31 31) u143 143),Z1727,(R u37 Z2712 37),Z3960⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨(R u7 Z337 7),(R u95 (R u71 Z1163 71) 95),Z2347,Z3425⟩,⟨Z576,(R (R Z1442 u90 90) u124 124),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3897⟩,⟨Z765,Z1817,(R u126 Z2781 126),Z3980⟩⟩,⟨⟨⟨Z141,(R Z4111 u124 124),Z141,Z141⟩,Z966,Z2058,(R u126 (R u122 Z3196 122) 126)⟩,⟨(R u71 Z370 71),Z1200,Z2392,Z3524⟩,⟨(R (R Z623 u5 5) u29 29),(R u95 Z1585 95),Z2647,Z3920⟩,⟨Z788,Z1865,Z2821,Z4002⟩⟩,⟨⟨⟨Z185,(R Z4132 u106 106),Z185,Z185⟩,Z1017,(R (R Z2191 u44 44) u171 171),(R u126 Z3292 126)⟩,⟨Z493,Z1225,Z2433,Z3663⟩,⟨Z685,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u50 Z2663 50),Z3940⟩,⟨Z811,(R u101 Z1892 101),Z2858,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4076 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 (R u26 Z882 26) 50),(R u101 Z1939 101),Z2908⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4166 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1115,(R u37 Z2284 37),Z3328⟩,⟨Z535,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2484,Z3813⟩,⟨(R u71 Z740 71),Z1734,(R u101 Z2736 101),Z3966⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,Z2028,(R u57 Z3001 57)⟩,⟨(R u7 Z341 7),(R u95 (R u71 Z1172 71) 95),Z2359,Z3445⟩,⟨Z584,(R u95 (R u93 Z1487 93) 95),Z2594,Z3901⟩,⟨Z771,(R (R Z1839 u44 44) u164 164),(R u126 Z2794 126),Z3986⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,Z982,(R u57 Z2070 57),Z3211⟩,⟨(R u1 Z401 1),Z1209,Z2406,Z3601⟩,⟨Z629,(R u95 (R u93 Z1591 93) 95),(R u50 Z2651 50),Z3924⟩,⟨Z795,Z1869,Z2832,Z4006⟩⟩,⟨⟨⟨Z284,(R (R Z4137 u106 106) u124 124),Z284,Z284⟩,Z1021,Z2214,Z3299⟩,⟨Z499,Z1233,Z2439,Z3689⟩,⟨(R Z699 u94 94),(R Z1658 u94 94),Z2667,Z3946⟩,⟨(R Z833 u145 145),(R u101 Z1899 101),Z2869,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4082,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z912 u90 90) u114 114),Z1958,(R u57 Z2919 57)⟩,⟨(R u71 Z322 71),(R Z1124 u94 94),(R (R Z2325 u105 105) u125 125),Z3359⟩,⟨Z545,(R u95 Z1372 95),(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨(R u95 (R u71 Z748 71) 95),Z1765,(R u50 Z2754 50),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,Z2034,(R u57 Z3011 57)⟩,⟨(R u71 Z361 71),Z1187,(R u126 Z2371 126),Z3471⟩,⟨Z592,Z1514,(R Z2618 u179 179),Z3909⟩,⟨Z775,(R (R Z1844 u44 44) u164 164),Z2806,(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z163,Z4122,Z163,Z163⟩,(R (R Z995 u28 28) u148 148),Z2122,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1215,Z2412,Z3613⟩,⟨(R u93 Z644 93),(R u95 Z1597 95),Z2655,Z3930⟩,⟨Z799,(R u37 Z1879 37),Z2837,Z4010⟩⟩,⟨⟨⟨Z290,Z4143,Z290,Z290⟩,(R u93 Z1051 93),(R (R Z2220 u105 105) u123 123),Z3310⟩,⟨Z509,(R u57 Z1250 57),(R (R Z2457 u44 44) u176 176),Z3742⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1677 1) 37),Z2692,Z3950⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),(R Z4047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4068,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u50 (R u26 Z873 26) 50),(R u37 Z1913 37),Z2892⟩,⟨⟨(R Z298 u69 69),(R Z4150 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u93 Z1067 93),Z2267,Z3320⟩,⟨Z522,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2463,Z3752⟩,⟨(R u7 Z716 7),Z1723,Z2700,Z3956⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4087,(R u65 Z63 65),(R u65 Z63 65)⟩,Z918,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨(R u71 Z332 71),(R u7 Z1139 7),Z2340,Z3388⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1426,(R u50 Z2551 50),Z3868⟩,⟨Z761,Z1799,Z2769,Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4107,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,Z2055,(R u57 Z3116 57)⟩,⟨(R u71 Z367 71),Z1196,Z2385,Z3505⟩,⟨Z597,(R u95 (R u93 Z1582 93) 95),(R (R Z2644 u113 113) u123 123),Z3916⟩,⟨Z780,Z1854,Z2813,(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z182,(R Z4127 u124 124),Z182,Z182⟩,Z1004,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u95 Z3247 95)⟩,⟨(R (R Z490 u90 90) u106 106),Z1222,Z2424,Z3647⟩,⟨(R (R Z673 u10 10) u142 142),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u50 Z2660 50),Z3937⟩,⟨Z804,(R u101 Z1889 101),Z2855,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 (R u26 Z879 26) 50),(R u101 Z1936 101),Z2903⟩,⟨⟨(R u7 Z314 7),Z4161,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1108,(R (R Z2275 u106 106) u124 124),Z3324⟩,⟨Z529,Z1355,Z2479,Z3756⟩,⟨(R u71 Z733 71),(R u50 Z1729 50),(R u37 Z2714 37),Z3961⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,Z2011,(R u57 Z2928 57)⟩,⟨(R u7 Z338 7),(R u71 Z1167 71),(R Z2353 u62 62),Z3427⟩,⟨Z579,(R (R Z1443 u90 90) u124 124),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3898⟩,⟨Z768,Z1818,Z2783,Z3982⟩⟩,⟨⟨⟨Z155,Z4113,Z155,Z155⟩,Z969,Z2059,(R u126 Z3198 126)⟩,⟨Z386,Z1202,Z2394,Z3545⟩,⟨(R (R Z625 u5 5) u29 29),(R u95 Z1588 95),(R u50 Z2648 50),(R Z3921 u106 106)⟩,⟨Z790,Z1866,Z2824,Z4003⟩⟩,⟨⟨⟨Z186,(R Z4133 u106 106),Z186,Z186⟩,Z1018,(R (R Z2193 u44 44) u171 171),(R u126 Z3293 126)⟩,⟨Z494,Z1226,Z2434,Z3665⟩,⟨Z687,(R u95 Z1637 95),Z2664,Z3941⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),Z2859,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 (R u26 Z884 26) 50),(R u101 Z1940 101),Z2909⟩,⟨(R u71 Z319 71),Z1118,(R u101 Z2304 101),Z3351⟩,⟨Z538,(R (R Z1365 u28 28) u155 155),Z2485,Z3816⟩,⟨(R u71 Z742 71),Z1751,(R u101 Z2742 101),Z3967⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4097 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,Z2029,(R u57 Z3002 57)⟩,⟨(R u7 Z342 7),(R u95 (R u71 Z1175 71) 95),(R u126 Z2365 126),Z3449⟩,⟨Z586,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2613,Z3902⟩,⟨Z772,(R Z1841 u164 164),Z2795,Z3987⟩⟩,⟨⟨⟨Z160,Z4117,Z160,Z160⟩,Z989,(R u57 Z2074 57),Z3225⟩,⟨(R (R Z410 u10 10) u137 137),Z1210,Z2408,Z3602⟩,⟨(R u93 Z631 93),(R u95 (R u93 Z1592 93) 95),Z2652,Z3925⟩,⟨Z796,Z1870,Z2833,Z4007⟩⟩,⟨⟨⟨Z285,(R Z4139 u106 106),Z285,Z285⟩,Z1022,(R (R Z2217 u105 105) u123 123),(R u126 Z3304 126)⟩,⟨Z500,(R u57 (R u26 Z1239 26) 57),Z2444,Z3690⟩,⟨(R Z701 u94 94),Z1659,Z2679,Z3947⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z2875,Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4083,Z35,Z35⟩,(R (R Z914 u90 90) u114 114),(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨(R u71 Z327 71),(R Z1126 u94 94),Z2329,Z3382⟩,⟨Z546,(R u95 Z1373 95),(R u57 (R u50 Z2493 50) 57),Z3824⟩,⟨(R u71 Z749 71),Z1773,Z2757,(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,Z2049,(R u57 Z3012 57)⟩,⟨(R u71 Z362 71),Z1189,(R u126 Z2375 126),Z3475⟩,⟨Z593,(R u26 Z1517 26),Z2639,Z3910⟩,⟨Z776,Z1846,Z2807,Z3991⟩⟩,⟨⟨⟨Z164,Z4123,Z164,Z164⟩,(R (R Z996 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R (R Z436 u89 89) u105 105),Z1217,Z2414,Z3632⟩,⟨(R Z647 u69 69),(R u95 Z1598 95),Z2656,Z3931⟩,⟨Z800,(R u37 Z1880 37),Z2839,Z4012⟩⟩,⟨⟨⟨Z291,(R Z4144 u124 124),Z291,Z291⟩,Z1053,(R (R Z2222 u105 105) u123 123),(R Z3315 u124 124)⟩,⟨Z512,(R u57 Z1251 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3743⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u114 114) u124 124),(R Z3951 u106 106)⟩,⟨Z864,(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z875 26),(R u101 Z1932 101),Z2897⟩,⟨⟨(R u7 Z304 7),Z4152,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),(R (R Z2270 u106 106) u124 124),Z3321⟩,⟨Z523,(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2468,Z3753⟩,⟨(R u7 Z720 7),(R u50 Z1724 50),(R u37 Z2703 37),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1148 7),Z2342,Z3390⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1428,(R u50 Z2557 50),Z3895⟩,⟨Z762,Z1813,(R u50 Z2772 50),(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4109,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,Z2056,(R u57 Z3117 57)⟩,⟨(R u71 Z368 71),Z1197,Z2388,Z3506⟩,⟨Z598,(R u95 (R u93 Z1583 93) 95),(R Z2645 u123 123),Z3918⟩,⟨Z785,Z1858,Z2815,Z3998⟩⟩,⟨⟨⟨Z183,Z4130,Z183,Z183⟩,Z1011,Z2170,(R u95 Z3257 95)⟩,⟨(R (R Z491 u90 90) u106 106),Z1223,Z2430,Z3651⟩,⟨(R (R Z674 u10 10) u142 142),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u50 Z2661 50),Z3938⟩,⟨Z805,(R u101 Z1890 101),Z2856,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z880 50),(R u101 Z1937 101),Z2906⟩,⟨⟨(R u7 Z315 7),(R Z4162 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1109,Z2276,Z3325⟩,⟨Z531,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2482,Z3757⟩,⟨(R u71 Z736 71),Z1730,(R Z2722 u181 181),Z3963⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,Z2025,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z339 7),(R u95 (R u71 Z1169 71) 95),(R Z2354 u62 62),Z3430⟩,⟨Z580,(R (R Z1444 u90 90) u124 124),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3899⟩,⟨Z769,Z1819,(R u126 Z2788 126),Z3984⟩⟩,⟨⟨⟨Z156,(R Z4114 u106 106),Z156,Z156⟩,Z970,Z2061,(R u126 (R u122 Z3201 122) 126)⟩,⟨Z387,Z1203,Z2401,Z3550⟩,⟨Z626,(R u95 Z1589 95),(R u50 Z2649 50),(R Z3922 u106 106)⟩,⟨Z791,Z1867,Z2829,Z4004⟩⟩,⟨⟨⟨Z187,(R Z4135 u106 106),Z187,Z187⟩,Z1019,(R (R Z2194 u44 44) u171 171),(R u126 Z3294 126)⟩,⟨Z496,Z1227,Z2435,Z3666⟩,⟨Z691,(R u95 Z1638 95),Z2665,Z3943⟩,⟨(R u1 Z819 1),(R u101 Z1896 101),Z2862,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u101 Z1941 101),Z2910⟩,⟨(R u71 Z320 71),Z1121,(R u101 Z2311 101),Z3352⟩,⟨Z540,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2486,Z3820⟩,⟨(R u95 (R u71 Z745 71) 95),(R (R Z1759 u106 106) u114 114),(R (R Z2748 u113 113) u125 125),Z3968⟩⟩,⟨⟨⟨Z87,(R Z4098 u124 124),Z87,Z87⟩,Z940,Z2031,(R u57 Z3003 57)⟩,⟨(R u7 Z343 7),Z1182,(R u126 Z2369 126),Z3469⟩,⟨Z588,(R u26 Z1511 26),(R Z2615 u179 179),Z3905⟩,⟨Z773,(R (R Z1842 u44 44) u164 164),(R u126 Z2799 126),Z3988⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z415 65),Z1212,Z2409,Z3603⟩,⟨(R u93 Z635 93),(R u95 (R u93 Z1594 93) 95),Z2653,Z3926⟩,⟨Z797,(R u37 Z1873 37),Z2834,(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1023,(R Z2218 u105 105),(R u126 Z3305 126)⟩,⟨Z503,(R u57 (R u26 Z1244 26) 57),Z2450,Z3691⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1666 1) 37),Z2680,Z3948⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z915 u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨(R u71 Z328 71),(R Z1127 u94 94),Z2330,Z3384⟩,⟨Z551,(R u95 Z1384 95),(R u57 (R u50 Z2497 50) 57),Z3825⟩,⟨(R u95 (R u71 Z751 71) 95),Z1787,(R u50 Z2760 50),Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,Z2050,(R u57 Z3013 57)⟩,⟨(R u71 Z364 71),Z1191,(R Z2377 u106 106),Z3500⟩,⟨Z594,(R (R Z1524 u29 29) u62 62),(R (R Z2641 u113 113) u123 123),Z3913⟩,⟨Z777,Z1847,Z2808,Z3992⟩⟩,⟨⟨⟨Z178,Z4124,Z178,Z178⟩,Z999,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z467,Z1219,Z2415,Z3635⟩,⟨Z652,(R u95 Z1604 95),Z2657,Z3932⟩,⟨Z801,(R u37 Z1883 37),Z2841,Z4013⟩⟩,⟨⟨⟨Z293,Z4146,Z293,Z293⟩,(R u93 Z1054 93),Z2254,Z3317⟩,⟨Z514,(R u26 Z1293 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3745⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u114 114) u124 124),Z3952⟩,⟨(R u26 Z866 26),(R u37 Z1908 37),Z2886,Z4065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
