import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 112713432342661) (lf 1062975421309026468)) (node (node (lf 1695889) (lf 13087752250) (lf 1695889) (lf 1695889)) (lf 1368201) (lf 7315529805) (lf 1067481769849749676)) (node (lf 117108525670547) (lf 35737416622125) (lf 1761367) (lf 17114816731)) (node (lf 1286173) (lf 138001528610971) (lf 69825364418591) (lf 3277083))) (node (node (node (lf 1409392645) (lf 10201194520) (lf 1409392645) (lf 1409392645)) (lf 6644097059) (lf 7896134315035445444742) (lf 9076870068535266394310)) (node (node (lf 2951695242168969035784) (lf 123158187999296) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129204227498147) (lf 1712335) (lf 9372022478413690945710)) (node (lf 2080579607) (lf 12953460881) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 87971467526284) (lf 69823350956063) (lf 9371950412022486253726) (lf 3244337))) (node (node (node (lf 1630343) (lf 116558702215196) (lf 1630343) (lf 1630343)) (lf 55528894275589) (lf 110514274869385) (lf 15638257865)) (node (node (lf 3025491222364862709779) (lf 117661166649416) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 486415151055323148) (lf 15101206673) (lf 1153051262549885104)) (node (lf 17593863946260) (lf 12550824099) (lf 6376104027) (lf 17248821441)) (node (lf 14966595743) (lf 864796144299262110) (lf 1153045214564909216) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 99517413499013) (lf 876623) (lf 15772442795)) (node (node (lf 15944596496389) (lf 17047347326) (lf 15944596496389) (lf 15944596496389)) (lf 3154468903) (lf 1744981) (lf 1859763)) (node (lf 10404368998033204142098) (lf 4228177943) (lf 6510321749) (lf 3244301)) (node (lf 35736342732817) (lf 1153027620231053472) (lf 15772442787) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 125908377247941) (lf 61029942616103)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 1908913) (lf 7315628109) (lf 69826438291503)) (node (lf 117108525703317) (lf 11879702701) (lf 51682885648454) (lf 8255283293)) (node (lf 414348759850500116) (lf 1126004372998078618) (lf 123710025195735) (lf 3178789))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 15235063971) (lf 44535120453701) (lf 9076870068535266164902)) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (lf 129205167055019) (lf 1712209) (lf 17248936145)) (node (lf 10256777031044749778962) (lf 1466419) (lf 119311441764505) (lf 140204578824415)) (node (lf 4228128799) (lf 69823216705583) (lf 53332555735073) (lf 3277119))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 11611185315) (lf 128107668906181) (lf 1908937)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (lf 130303739125901) (lf 6107603027) (lf 811091)) (node (lf 88520954929301) (lf 29140480991253) (lf 6376087635) (lf 3195139)) (node (lf 14966579351) (lf 1581121) (lf 1859683) (lf 3195219))) (node (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (lf 1368103) (lf 1679555) (lf 7315742765)) (node (node (lf 46730922074117) (lf 126458065109076) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 50583239802948) (lf 17114783959)) (node (lf 102815008792731) (lf 4161060886) (lf 6241820749) (lf 3260687)) (node (lf 53330676293657) (lf 1859779) (lf 59930162520133) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 2214731789) (lf 126456320278586) (lf 2214731789) (lf 2214731789)) (lf 58827831877675) (lf 13758931085) (lf 17114718443)) (node (lf 117108525670533) (lf 1450159) (lf 122610110881991) (lf 8188166236)) (node (lf 88521223397517) (lf 1564735) (lf 123710025162911) (lf 3326245))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (lf 8338730055520019054755) (lf 44535120437257) (lf 57731273498697)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430763) (lf 12396576851988690042896) (lf 17248919761)) (node (lf 711652314142883974) (lf 3557187603) (lf 123709622493337) (lf 9445881521099734106302)) (node (lf 6375596059) (lf 96114251527134608856825886) (lf 53332622835744) (lf 3342661))) (node (node (node (lf 10268778629) (lf 105564659515436) (lf 10268778629) (lf 10268778629)) (lf 125905692565667) (lf 8560226109437932765320) (lf 7315742763)) (node (node (lf 7748434236364146507923) (lf 14362992726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707655931444491223180) (lf 12470404365078758055954) (lf 2056439)) (node (lf 14563877013) (lf 29140413874196) (lf 16846151899) (lf 3285391)) (node (lf 18144022470681) (lf 35738289045536) (lf 7181492323) (lf 3277149))) (node (node (node (lf 253969) (lf 13893009460) (lf 253969) (lf 253969)) (lf 11745419427) (lf 1925327) (lf 13429720636300764741676)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 119311307530437) (lf 1040507)) (node (lf 120409073885339) (lf 1581209) (lf 1826911) (lf 3195157)) (node (lf 87046201075363972919820304) (lf 55530236715013) (lf 486445941139456068) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 2885984291) (lf 1468220762757857351) (lf 495453140528185382)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 96218878664867) (lf 663631) (lf 17114718383)) (node (lf 7822230218758660702340) (lf 1450157) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 720662262378037388) (lf 4362592303) (lf 140202699612319) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 13087506460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275619) (lf 468418346611163144) (lf 128108608659657)) (node (node (lf 3422724115) (lf 17047249022) (lf 3422724115) (lf 3422724115)) (lf 59926672416811) (lf 14027432081) (lf 1153052362330144944)) (node (lf 18143619768341) (lf 3959840787) (lf 977398781112287384) (lf 9408965512754617893054)) (node (lf 3468267126628559306774) (lf 140200686117039) (lf 123710025113761) (lf 3162443))) (node (node (node (lf 13490135177) (lf 13892943916) (lf 13490135177) (lf 13490135177)) (lf 15369347237) (lf 647245) (lf 7181459499)) (node (node (lf 46730922074131) (lf 15302516836) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 14698602707) (lf 2056419)) (node (lf 32437673631771) (lf 99517749035156) (lf 6510321755) (lf 3178761)) (node (lf 53330676293663) (lf 17248559295) (lf 15772459235) (lf 3277151))) (node (node (node (lf 1216014783430770704) (lf 125356405981236) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11879637157) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 83418980840616371454885892) (lf 139653010145376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452263) (lf 118761551708308) (lf 8523833435)) (node (lf 120409073868947) (lf 549473243359494170) (lf 69825498701911) (lf 3211543)) (node (lf 123705863954585) (lf 11953940565910847266820) (lf 130307497435301) (lf 12080701492))))) (node (node (node (node (node (lf 286739) (lf 1105999) (lf 286739) (lf 286739)) (lf 106113677893777) (lf 125908377215173) (lf 1062977070777794724)) (node (node (lf 1302663) (lf 109963645616186) (lf 1302663) (lf 1302663)) (lf 1908903) (lf 5436448781) (lf 1957999)) (node (lf 117110136283283) (lf 35737416605713) (lf 52232641470535) (lf 17114816699)) (node (lf 18143888236565) (lf 102816351084699) (lf 105784551419033653416149022) (lf 3326235))) (node (node (node (lf 2483200005) (lf 13892780056) (lf 2483200005) (lf 2483200005)) (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 9076870068535266394278)) (node (node (lf 9731940489) (lf 125357211287616) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 1695943) (lf 16040960209)) (node (lf 5838675991) (lf 1581233) (lf 9076798001593970114710) (lf 141304358985967)) (node (lf 1302559) (lf 4228341807) (lf 1843297) (lf 3326257))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 10773132750418740527108) (lf 128107668906183) (lf 15638241481)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 97318390292621) (lf 8265082710607389065360) (lf 1007715)) (node (lf 13745371906056) (lf 12550824083) (lf 6241869907) (lf 141304291655872)) (node (lf 10671579287) (lf 1144019871287689390) (lf 1153045214564843680) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 125906229502117) (lf 876635) (lf 9224444023324234498218)) (node (node (lf 29139004497941) (lf 117661971955796) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 51132995624981) (lf 1728691)) (node (lf 10404369013426501156891) (lf 4161159206) (lf 53332555767837) (lf 3162383)) (node (lf 53330676293661) (lf 1614019) (lf 8634112179769926238370) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 117111747289221) (lf 57731273252903)) (node (node (lf 1695919) (lf 117660227125306) (lf 1695919) (lf 1695919)) (lf 1044931881714614408) (lf 14027432133) (lf 13503516619794991923246)) (node (lf 117108257235077) (lf 106114751783085) (lf 51682885648406) (lf 8188166236)) (node (lf 414348759850500108) (lf 1126004372998013082) (lf 140202833862875) (lf 3195173))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 1597519) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 53331750395977) (lf 16040730801)) (node (lf 87421443301523) (lf 434227) (lf 123709622509769) (lf 140204310388959)) (node (lf 6375612447) (lf 69823216705567) (lf 53332622934096) (lf 3350935))) (node (node (node (lf 1188963496839159812) (lf 139648446742556) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12148056227) (lf 119310502109321) (lf 1925227)) (node (node (lf 10403111059) (lf 14227767375) (lf 10403111059) (lf 10403111059)) (lf 130303739076749) (lf 5704933395) (lf 811059)) (node (lf 10268893321) (lf 3557179428) (lf 8255168603) (lf 3227907)) (node (lf 14966841503) (lf 35738356162593) (lf 6913040483) (lf 3227987))) (node (node (node (lf 918820095555379332) (lf 13087703092) (lf 918820095555379332) (lf 918820095555379332)) (lf 6912532515) (lf 1794253) (lf 7315693645)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 50583239802900) (lf 16577781975)) (node (lf 120407194837147) (lf 1581237) (lf 6241820701) (lf 3293455)) (node (lf 53330676293649) (lf 1613893) (lf 59930162520101) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 8265006124671624741008) (lf 8412670172895966150788) (lf 495453140528414790)) (node (node (lf 3288473613) (lf 139650460008506) (lf 3288473613) (lf 3288473613)) (lf 10994736874783114616866) (lf 15906480269) (lf 16040943791)) (node (lf 117110136348821) (lf 12953460911) (lf 135804653084887) (lf 884828)) (node (lf 86322065875085) (lf 4362592315) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 468418346611163204) (lf 7047274569)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 14027432137) (lf 17248886993)) (node (lf 963857191877664902) (lf 483379) (lf 119311307448473) (lf 9445881521099733975230)) (node (lf 4228112407) (lf 106115691405487) (lf 53332488618016) (lf 3211591))) (node (node (node (lf 13490004101) (lf 13087637548) (lf 13490004101) (lf 13490004101)) (lf 125906229436579) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 1062946280693907596) (lf 14430150867) (lf 2023651)) (node (lf 14563877001) (lf 3557064724) (lf 14967070875) (lf 3293443)) (node (lf 35736342749213) (lf 4362469408) (lf 6913024035) (lf 3162463))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (lf 15503515811) (lf 1794243) (lf 15906726117)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 117112149942421) (lf 1007723)) (node (lf 102815008776339) (lf 12886376600) (lf 53332690034775) (lf 3227925)) (node (lf 88521357631641) (lf 55531042086981) (lf 486445941139456036) (lf 10201653272)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 3422855203) (lf 1468229558850879559) (lf 495452590436827174)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 647239) (lf 140203773485287)) (node (lf 1237015) (lf 106114751766673) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 87971467575444) (lf 4362592287) (lf 140202699579551) (lf 3309867))) (node (node (node (lf 1122439) (lf 109961632350236) (lf 1122439) (lf 1122439)) (lf 29140078338053) (lf 468418346611146760) (lf 15638257893)) (node (node (lf 5570207763) (lf 13422420040) (lf 5570207763) (lf 5570207763)) (lf 59926403964965) (lf 15101206729) (lf 1071986469257216176)) (node (lf 18143619768329) (lf 12550840499) (lf 1008925627905540248) (lf 17249067233)) (node (lf 10805829787) (lf 140200686117023) (lf 141302345441441) (lf 3195211))) (node (node (node (lf 7379382255801213173892) (lf 116559775957036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12148056197) (lf 745549) (lf 16040960235)) (node (node (lf 29139004465171) (lf 15435874383) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 14430134419) (lf 2056403)) (node (lf 32437539397651) (lf 4228276263) (lf 6241869909) (lf 3211529)) (node (lf 18143888220177) (lf 141300197744801) (lf 15369789603) (lf 3318163))) (node (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (lf 1368229) (lf 1679437) (lf 15906676909)) (node (node (lf 86321931657363) (lf 126459138850916) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 972894631594852500) (lf 8523833403)) (node (lf 837756402579759250) (lf 549471593488007194) (lf 53332690001951) (lf 3227927)) (node (lf 123708011454623) (lf 11953940565911115702276) (lf 1062977070778040516) (lf 12483354682))))) (node (node (node (node (node (lf 141839281831940) (lf 1695879) (lf 141839281831940) (lf 141839281831940)) (lf 123705863938193) (lf 117111478853765) (lf 1892455)) (node (node (lf 1433735) (lf 12482895930) (lf 1433735) (lf 1433735)) (lf 1450149) (lf 6241755205) (lf 69826438324327)) (node (lf 86321931657349) (lf 1369129474381430828) (lf 52232641470487) (lf 16846250171)) (node (lf 51129505521685) (lf 855786745484361882) (lf 105785658228184424664121374) (lf 3178785))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 11208532131) (lf 8486466157489704943750) (lf 8781695141208057757862)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 1827023) (lf 17248936169)) (node (lf 5838659603) (lf 1450129) (lf 123709622509781) (lf 141304358887647)) (node (lf 2214846491) (lf 4228341791) (lf 53332690051153) (lf 3211583))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 10773348923200854310916) (lf 119310502125705) (lf 1908965)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 130304007577771) (lf 1728595) (lf 1007699)) (node (lf 17593863946248) (lf 837768498751226002) (lf 8255152219) (lf 3162371)) (node (lf 12819095707) (lf 1144019871287689374) (lf 9445746397715736690848) (lf 3178833))) (node (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (lf 125905692565637) (lf 1486246157188972620) (lf 1941613)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 46734814781461) (lf 1126035161941164210)) (node (lf 10404369013426501148690) (lf 4161159190) (lf 6510321741) (lf 3211535)) (node (lf 35736342700049) (lf 1630403) (lf 1876069) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 125908377182341) (lf 61029808365639)) (node (node (lf 927837191354318982) (lf 123157785346106) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 15906513101) (lf 13503584176538449985582)) (node (lf 117110136316053) (lf 11879702701) (lf 47834259308566) (lf 999532)) (node (lf 414348759850450956) (lf 1126002723126591642) (lf 123710025195679) (lf 3227941))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (lf 12013854883) (lf 44535120453641) (lf 1908841)) (node (node (lf 14027071633) (lf 1695939) (lf 14027071633) (lf 14027071633)) (lf 837765199746654370) (lf 53331750395921) (lf 17248919785)) (node (lf 118207768879251) (lf 3959857203) (lf 123709622509721) (lf 140203773386943)) (node (lf 2080595991) (lf 8523341871) (lf 53332622934048) (lf 3178821))) (node (node (node (lf 1188989885118226436) (lf 98967589650476) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 15369281699) (lf 8560262142083443769540) (lf 7449976939)) (node (node (lf 14161207443) (lf 14228774996) (lf 14161207443) (lf 14161207443)) (lf 792728653582860428) (lf 6107619411) (lf 679987)) (node (lf 10805780629) (lf 3557179412) (lf 6376087579) (lf 3252619)) (node (lf 8191210140627843104918) (lf 4362584112) (lf 7181475939) (lf 3277139))) (node (node (node (lf 918828891648401540) (lf 109963242962996) (lf 918828891648401540) (lf 918828891648401540)) (lf 6912598055) (lf 1925325) (lf 7315693613)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 46734747664404) (lf 139654554501334)) (node (lf 102814874558611) (lf 12953493657) (lf 6241755165) (lf 3326223)) (node (lf 87045020344130017658339344) (lf 55530505183301) (lf 59930430971941) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 1630279) (lf 495453140528414758)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 10994736881380318609451) (lf 1062963875027648652) (lf 17114718439)) (node (lf 117110136283269) (lf 12953460909) (lf 122610110881943) (lf 2089087)) (node (lf 88521223348365) (lf 35738356244511) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 13221666949) (lf 102265050841116) (lf 13221666949) (lf 13221666949)) (lf 29140078338083) (lf 360328107062231048) (lf 7047258185)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 15101206733) (lf 15638077617)) (node (lf 963857191810515078) (lf 417827) (lf 123709622395033) (lf 9445881521099197104318)) (node (lf 6375596055) (lf 106115691405471) (lf 123710025179297) (lf 3227975))) (node (node (node (lf 10268844169) (lf 109962706092076) (lf 10268844169) (lf 10268844169)) (lf 12148121765) (lf 8560262142083443769480) (lf 8255299691)) (node (node (lf 15944596496403) (lf 15034081376) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280693858444) (lf 14698586323) (lf 2023635)) (node (lf 7969714099905612644488) (lf 12148170901) (lf 1126021967331868826) (lf 3326211)) (node (lf 35736342749209) (lf 12953575601) (lf 13060772241828668530722) (lf 3211615))) (node (node (node (lf 647199) (lf 117659824472116) (lf 647199) (lf 647199)) (lf 15503581351) (lf 1925315) (lf 15906726061)) (node (node (lf 83417800140907063963435012) (lf 125359358771296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 119311307415701) (lf 1007707)) (node (lf 120407194820755) (lf 1531963) (lf 69825498701915) (lf 3277077)) (node (lf 106113677910173) (lf 11953868503918762827780) (lf 468429893160960036) (lf 10470088732)))) (node (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 6644080675) (lf 1468229559387799623) (lf 131407143526599)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 129204361732267) (lf 778319) (lf 140203773485231)) (node (lf 1677910035) (lf 12953460909) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 87971467575436) (lf 8523358271) (lf 8265145767599913156766) (lf 3326251))) (node (node (node (lf 1237127) (lf 10469629980) (lf 1237127) (lf 1237127)) (lf 55528894341157) (lf 114912455614661) (lf 15638257865)) (node (node (lf 1812127763) (lf 13893173320) (lf 1812127763) (lf 1812127763)) (lf 26941055082509) (lf 123709085524113) (lf 1153052362329948336)) (node (lf 18143619751945) (lf 12148170915) (lf 1008925627771322520) (lf 17249067201)) (node (lf 10805829783) (lf 140200551866543) (lf 1153045214564909264) (lf 3244363))) (node (node (node (lf 9887797121270329483268) (lf 117659287601196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15369412773) (lf 876621) (lf 15906726059)) (node (node (lf 46731190509587) (lf 15436734566) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 14698569875) (lf 2056371)) (node (lf 50031738724379) (lf 4228276247) (lf 51133398294557) (lf 3326217)) (node (lf 35736342732825) (lf 17248559265) (lf 15772475619) (lf 3342687))) (node (node (node (lf 1302673) (lf 139650057355316) (lf 1302673) (lf 1302673)) (lf 1450151) (lf 5436448837) (lf 15906480301)) (node (node (lf 117108257235091) (lf 139653278580836) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 117112082825364) (lf 8255266875)) (node (lf 981871590655615122) (lf 4501284809600976371738) (lf 69825498701855) (lf 3195163)) (node (lf 88521223381137) (lf 117111747322053) (lf 1062977070778040484) (lf 12886007872))))) (node (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (lf 123708011454621) (lf 125907571875973) (lf 61029942616135)) (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 1908901) (lf 7315497029) (lf 69826438324271)) (node (lf 99516339658901) (lf 1369121227842879504) (lf 47834326425623) (lf 16846119099)) (node (lf 144131132739452940) (lf 1126004372998078634) (lf 105785658223678075989245982) (lf 3277089))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 1646665) (lf 9076843046387410583718)) (node (node (lf 14026940557) (lf 139650862661696) (lf 14026940557) (lf 14026940557)) (lf 129204361715875) (lf 1958095) (lf 16040927441)) (node (lf 5838725143) (lf 12953460881) (lf 119311441764553) (lf 141304358756543)) (node (lf 2214846487) (lf 8523341883) (lf 53332690051105) (lf 3244351))) (node (node (node (lf 40133852209157) (lf 125354795368476) (lf 40133852209157) (lf 40133852209157)) (lf 10773348927599370608644) (lf 119311039013061) (lf 15638241481)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 5839167571) (lf 1007667)) (node (lf 17593863929864) (lf 1482805) (lf 6241869851) (lf 3187075)) (node (lf 14966579355) (lf 1144019871287591070) (lf 1153045214162190496) (lf 3342673))) (node (node (node (lf 95118293049477) (lf 102266661453876) (lf 95118293049477) (lf 95118293049477)) (lf 125906229436549) (lf 1695949) (lf 7315742821)) (node (node (lf 29138736029701) (lf 125358553464916) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 51132995510293) (lf 17114783975)) (node (lf 87421711769747) (lf 3355754518) (lf 6510321693) (lf 3244303)) (node (lf 53328528744465) (lf 1728707) (lf 59930430972003) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 7822338331541218279556) (lf 61029808365607)) (node (node (lf 1187857) (lf 125356808634426) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 15906480325) (lf 16040943847)) (node (lf 99516339626117) (lf 12953460911) (lf 51682885550102) (lf 999516)) (node (lf 88521223397525) (lf 9224227823600260169882) (lf 140202833862871) (lf 3309861))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (lf 15235113123) (lf 57729796874309) (lf 7047274597)) (node (node (lf 14027202705) (lf 14228676692) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 53331750363153) (lf 15906709713)) (node (lf 118208171548823) (lf 3557187619) (lf 123709622493385) (lf 9445881521099734106334)) (node (lf 4228112411) (lf 8523341855) (lf 436900847076114464) (lf 3227973))) (node (node (node (lf 9731907717) (lf 102266124582956) (lf 9731907717) (lf 9731907717)) (lf 99517413499043) (lf 7969930299079227113608) (lf 7315742819)) (node (node (lf 12013756563) (lf 14362001487) (lf 12013756563) (lf 12013756563)) (lf 1062946280693907620) (lf 5839151123) (lf 67076786634802)) (node (lf 10268876937) (lf 29140413874196) (lf 14967070931) (lf 3260675)) (node (lf 1318945) (lf 4362584096) (lf 6778806307) (lf 3244381))) (node (node (node (lf 918828892453707908) (lf 12080242740) (lf 918828892453707908) (lf 918828892453707908)) (lf 1324114368627269666) (lf 1794255) (lf 7315497005)) (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 50583239688212) (lf 2056315)) (node (lf 120407060603027) (lf 1482905) (lf 105180088500219139439820828) (lf 3178773)) (node (lf 87046200935750735069642768) (lf 55531042054213) (lf 59930162274341) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 98966247473176) (lf 1597603) (lf 1597603)) (lf 2617548835) (lf 56630687899719) (lf 468430992672604198)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 1695823) (lf 16040911023)) (node (lf 6641530511650192507012) (lf 11879686289) (lf 122609976631495) (lf 69827243663423)) (node (lf 720662262378037388) (lf 69823350956091) (lf 122610245099679) (lf 3326247))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (lf 55528357404707) (lf 468414498119122952) (lf 15638257893)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 123709085556881) (lf 1153052362330144976)) (node (lf 1253401) (lf 417811) (lf 1008925627905638552) (lf 9445881518900173848766)) (node (lf 6375858207) (lf 140200686117051) (lf 141302345490641) (lf 3342663))) (node (node (node (lf 13490069641) (lf 11543371820) (lf 13490069641) (lf 13490069641)) (lf 11611185285) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 29138736029715) (lf 15301640271) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 14295916691) (lf 2023603)) (node (lf 1269787) (lf 12148056213) (lf 53332555817045) (lf 3350935)) (node (lf 53328528793625) (lf 12953575585) (lf 15504023779) (lf 3244383))) (node (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (lf 1035923583015338118) (lf 1925339) (lf 130307900350637)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 118761551708356) (lf 1007675)) (node (lf 120409073901723) (lf 549473243359494186) (lf 53332690034719) (lf 3326229)) (node (lf 123705863954589) (lf 11953940561512800755716) (lf 486445941139210276) (lf 11543830572)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 2886000675) (lf 127008023060679) (lf 135805726941383)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 909391) (lf 140203773452463)) (node (lf 47830433718291) (lf 11879686289) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 86321998758028) (lf 69823350956079) (lf 9371954918371161129118) (lf 3178801))) (node (node (node (lf 1368199) (lf 13892812828) (lf 1368199) (lf 1368199)) (lf 55528357404677) (lf 119310502125765) (lf 1908967)) (node (node (lf 5570224147) (lf 116561655005256) (lf 5570224147) (lf 5570224147)) (lf 59926672416805) (lf 14027399313) (lf 1153052362061512880)) (node (lf 144128933447761928) (lf 12148170899) (lf 1794139) (lf 141304358772929)) (node (lf 12819112095) (lf 140200551866527) (lf 1013431976446263456) (lf 3260747))) (node (node (node (lf 9887797121271134789636) (lf 123156845821996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15369281669) (lf 745551) (lf 16040943787)) (node (node (lf 46732801122323) (lf 17046683727) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 8043744303020015894674) (lf 1859795)) (node (lf 50031738707987) (lf 3422871575) (lf 6241869853) (lf 3178765)) (node (lf 53328528777241) (lf 141300197630113) (lf 15504007331) (lf 3309923))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 11879637129) (lf 6241787981) (lf 130307497500845)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 118761551593620) (lf 17114816747)) (node (lf 981886983952621714) (lf 105015911211163) (lf 69825364451415) (lf 3244315)) (node (lf 106113677893785) (lf 125907840344261) (lf 1044961022799544484) (lf 1597575))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd92480c40309ed 0xe6c481c50b0d9a 0x1432482c1270af6 0x11d400c49078246) (w 0x242611382af08eb 0x242e10281f70119 0x1e7a486c37f05a5 0x1e418387630fde)) (q (w 0x244618c86b8921f 0xa2a489c6f70e19 0x1d5c3aa40a98152 0xc9435f4915800a) (w 0x199438649178982 0x1d2c3f687bc9233 0xf0248dc00508ca 0xd3a48ec07d00fe))) (q (q (w 0xcac1a6491f8656 0x248e196834a9243 0x143a6c74d0e95 0x1d243f88764924b) (w 0x178a493c00500f2 0x78c1e742298452 0x24ae26e86e49253 0x170a496c06305a9)) (q (w 0x7a41e7492f8982 0xb4c11382b49263 0xcb41a6493385aa 0x19ec13185fc926b) (w 0x24e61f584ec926f 0xddc38682b90799 0x7ec106808c9277 0x24fe18e83e0927b)))) (q (q (q (w 0x9da4a0c2690515 0x8f41a549438456 0x251e119834a928b 0x23124a4c5670b59) (w 0x1d5c3b6494b8c8a 0x25363db876d80f2 0x253e30a86cb06cd 0x1d624a8c11306b1)) (q (w 0x1e402687630fde 0x2556021814492a7 0x131c4abc56b09d5 0x256e104808c92b3) (w 0x13e24aec56b0e1d 0x258607e895f89ae 0x1b024b1c4d30a31 0x19ec18f82d5014e))) (q (q (w 0x259e269851c92cb 0x16b24b4c5710e35 0x32c098496b8af2 0x18ec311496d8386) (w 0x19142fe496f8bae 0x25ce0ab837892e3 0xf324bac4d30a3d 0x13c42ff4977873a)) (q (w 0x1fc43dd49798dbe 0x25ee03c84650eca 0x5f24bec3a70e3d 0xc8c35f497f838e) (w 0x260e32188789303 0x1e624c2c3230d71 0x623ccc7810fce 0x342440c8810ff6))))) (q (q (q (q (w 0x3f400c498789ae 0x201c466808c9313 0x263636f84f69317 0x17d24c7c4030bf6) (w 0x624c8c5cb0c5e 0xdc443448af915e 0x21824cac36f1327 0x16342aa499784aa)) (q (w 0x266e2b184ee9333 0x267612c86470515 0x267e18c832310a1 0x14723bec7f10ef9) (w 0x131c27649a18dd2 0x176c4c484fa9347 0x82c0aa49898dbe 0x269e26a84f8934b))) (q (q (w 0x1152187c30f0119 0x2324d4c4a10946 0x2324d5c2ed037e 0x124c03549ad876a) (w 0xd8a249c2cd059e 0xf9422949af8656 0xa2a4d8c01907c6 0x100c2ff49b384e2)) (q (w 0x26de3688388936b 0x1c324dcc6f70e1d 0x147a4ddc6f10cda 0x21b24dec41f0dd6) (w 0x741a949bf8c92 0x270e1ce871c9383 0x17ea4e2c24f06b1 0xbcc04649c78bae)))) (q (q (q (w 0xd0c1a080189393 0x273614f82ce9397 0x273e1dc83bb0119 0x274625d85350b8d) (w 0x2324e9c6df09f1 0x6fc4e449d58612 0x1c7a4e4c389071a 0xecc4d649d78af2)) (q (w 0x1d5e3ab87c2935b 0x13e24ecc20102a9 0xa7c1c649db89a6 0x277e04b83d293bb) (w 0x14724f0c56109dd 0x5a404649e38db6 0x163c374873293cb 0xef41df808c93cf))) (q (q (w 0x27ae164819c93d3 0x27b6199839306f1 0x17f24f7c7bb08c9 0x100c2fd49f18bb6) (w 0x279614d89e493e7 0x27624fac6c70e1d 0xe9c1b249f78a6a 0x7fc10088a093f3)) (q (w 0x1a6418886be93f7 0x27fe363871e93fb 0x13b2500c6fb06ed 0x3ac501c34d0d9a) (w 0x10dc04c8432940b 0x2826263850a940f 0x282e0e385530b3d 0x283632686530be1)))))) (q (q (q (q (q (w 0x1082507c6f10e19 0x17ca508c4250c82 0x1ee42324a138b96 0x13042e247478e8e) (w 0x285e25f808c942b 0x1b02187c327061d 0x1b643984a198c92 0x287608584fa9437)) (q (w 0x287e33985d90bf5 0x17f2510c3110119 0x73c1e74a23849a 0x1a3c2ee8620944b) (w 0x28a6097851c944f 0x28ae12f840d0bfd 0x175c20186390bfd 0x28be26a84fc945b))) (q (q (w 0x62518c40909ed 0x1dba519c26504a2 0x1407b87450fde 0x1da43f387a88edf) (w 0x28de0758352946b 0x17cc51cc6c30e19 0x107c31c86269477 0x256a51ec5d70dd6)) (q (w 0x18ec511495b83f2 0x1b0c2f94a238bae 0x101c2ff4a3f8e22 0xff429384f69483) (w 0x1a416a4a438db6 0x291e1348616948b 0x1d4623287510f7d 0x102430047bf8fa2)))) (q (q (q (w 0x292e19186c09493 0x17f2526c0eb09d9 0x5fc0cd4a4f8c76 0x294e2d3814094a3) (w 0x13a252ac5cb0be1 0x7741e74a57898e 0x1ef63de846494b3 0xd6252dc3931261)) (q (w 0x131c2754a5d84c6 0x29861c983ce94bf 0x1b02531c1e307a5 0x4b40684a658966) (w 0x29a60e3817e94cf 0x13f4535c0d30699 0x29be2e5861294db 0x29aa3b2c76500f1))) (q (q (w 0x48c0a04a71865a 0x29d60ef85b294e7 0x29de18d830b0119 0xd9253cc4170c2d) (w 0x1b342754a7b8246 0x295253fc34f14fb 0x4744934a8187de 0xcac1a54a838242)) (q (w 0x2a1e36284ea950b 0x246a544c56109d5 0x62545c5d10ba6 0x51a546c10501f6) (w 0x1b8c1ac4a8f81d6 0x34c0a34a9189f6 0x147422285229527 0x2a562578438888b))))) (q (q (q (q (w 0x13da54bc0e30699 0xcac1b34a998daa 0x2a7633287129537 0x1afa54fc33b06b1) (w 0x1f0c2324aa18cb6 0x2a962b3870e9547 0x134c29d4aa78dee 0xd32554c4fd09fe)) (q (w 0x2aae0788a7d94fa 0x2ab637385df0dc9 0x2abe37386950c41 0x2ac607580f103d9) (w 0xd8a559c2db06c5 0x1fb43d74ab58722 0x1fbc3a280048f5f 0x18c0fe81a0956f))) (q (q (w 0x2aee378871e9573 0x2af626685730a11 0x34c55fc16d0335 0x92412b891f0032) (w 0xa7c1184ac18466 0x92414f82cc9587 0x12dc1518478958b 0x13c12b80b1059a)) (q (w 0x2b1e0318ac50032 0xaba564c25f0bf9 0x1764350465f8cbe 0x27d41a64acb8bae) (w 0x2b3e3fd808c959b 0x1c3a568c5d7155d 0x190c2fd4ad38de2 0x9d434f862295ab)))) (q (q (q (w 0x2b66263850c95af 0x1c3c56dc6c509d1 0x129c25086be95bb 0x2b862ec85fc95bf) (w 0x2b963228ae38ce6 0x1cd639b86d10e69 0x143239bc0550161 0x2ba62638ae7882e)) (q (w 0x1c72575c68312d1 0x180a576c3910d06 0x2bc61198aef8c8a 0x1472579c2691569) (w 0x13942fa4af5825a 0x17bc1a544e58d92 0x1c2a57bc71315ba 0xcac57b4af98d8a))) (q (q (w 0x2bee1c8838695ef 0x1cca57ec70508f1 0x1ba42c7852b13c6 0x2bfe078892093c7) (w 0xf82580c0570161 0x1a5435f4b03839e 0x27dc3f94b058c7a 0x27de01e803b0fea)) (q (w 0xf82583c3b707c1 0xf8c2094b098722 0x20444d688928827 0x1af2585c3911576) (w 0x18c0cb4b0d8cfa 0x2c46119891e961f 0xe161c586dd0709 0x286c557438b8536))))))) (q (q (q (q (q (q (w 0xd842864b138d2a 0x1da63f38768962b 0x28d61d88a3500f1 0xa7c1618a8d032d) (w 0x1e2a546c169070a 0x1b54290478b8fe2 0x1a6c398451b8a36 0x2c5e0758acc8a43)) (q (w 0x191457bcaf71145 0x19ec12c86029633 0x2c76375896e9637 0x1e163b187ef0f09) (w 0x5520f6c07903da 0x15c428d4b1f81a6 0x10a42844b219012 0x1e1403c4b238b56))) (q (q (w 0x1cf434a86b88f0b 0xd0432f8730964b 0x5a41c283890dae 0xedc189873d061e) (w 0x15fc4bd4b278e06 0x191446c4b298b02 0x2cb61db87349657 0x1b92597c6450d81)) (q (w 0x2c9c5834b31845a 0x2cd633d86029667 0x29fa59bc9b910fd 0x8cc1684b3981d6) (w 0x2cf634887309677 0x2cfe38282a3070d 0x2d0636f86db0cc5 0x11e2567c887159d)))) (q (q (q (w 0xdfc03482cf0cea 0x5440cd81a102e2 0x3ec55c41518b82 0xef42c5808d158e) (w 0x15c40e58abb114e 0x226c44a8ac102a2 0x27ec45083910ffa 0x11943ab879c82a3)) (q (w 0x86417086510526 0x1bdc1bb834b0e1a 0xb840a8887e85c3 0x15842ad856906c6) (w 0xe441958899056e 0x6741bf82cc85c3 0x1afc17d808c8eaf 0x1640cd84c302d2))) (q (q (w 0x226c58c828b029e 0xcac1b182690ffa 0x1d5c03480630722 0x21fc3fe88951582) (w 0x1af20a7c2e11372 0xbec378870b0cca 0x27a404684a9114e 0x73c0fe81bf0b66)) (q (w 0x22844dc887f029e 0x53e17087fd1136 0x53c2d18151166d 0x34c588414f85c2) (w 0x5460318ab90eae 0x183c452863f0c49 0x108426386cf0b92 0x1ff444d8895113e))))) (q (q (q (q (w 0x188a170c68304d2 0x1acc375851d0dbe 0x14b428d85bf0846 0x1ff444d889505c2) (w 0x16fa170c68304d2 0x1f8a55cc5350976 0x119434587bb0fe2 0x15c455c82e0958f)) (q (w 0x1bc455d871d05c3 0x54408d89e9114e 0x1ff444d836306ca 0x22840a783910656) (w 0xf0a55cc56113f6 0x1cec1e1c3c5010e 0x53c2b088a11572 0x1d0c0a889e8878b))) (q (q (w 0xb820a8c7fd1136 0xd9455d871d0236 0x229c378832b06c6 0x53c0a8873b0722) (w 0x7f44f4874282a3 0x1ff444d81510402 0x53e1e28b37029e 0x584002874d0efd)) (q (w 0x2f40d680f302a3 0xde449a834b0432 0x1bdc195836506ee 0xf1618b808c85c3) (w 0xb823a6c5611371 0x53a55cc9b90ab6 0x3420a7c2b7133e 0x5a407d812b09ba)))) (q (q (q (w 0x272c046801908f2 0x19c14d829f0546 0x2c4616a82cf148a 0x2c4258cc705070d) (w 0xe12588c2d500c6 0x19d423c817113d6 0x2b0458849eb8cfa 0x1ff444d889513d6)) (q (w 0x6744f282cc93d7 0xe1c0b88afc93cb 0x19c16489cb070a 0x2c4614f838695fb) (w 0x5b41668a3315ed 0x23414d83850322 0x27ec0fe81f30ac2 0x1ff444d889513d6))) (q (q (w 0xa343328b3a93d7 0x55c1bd870d0696 0xcac1a680d30332 0x18dc3014a338dee) (w 0x8cc20788a3114a 0x27442f58a8b0cca 0x1cec367870d0696 0x138c0348067114e)) (q (w 0x15a41d380f301be 0x2ae41a68a330ab6 0x226444a84e11372 0x228437b81810656) (w 0x27ac43f874d13f6 0x19640b0837a93a3 0x15a41708465074a 0x1eac3e186f70ab6)))))) (q (q (q (q (q (w 0x1d2c3f6877f0eaa 0xcac1a5821d000a 0xb8649a80df01e6 0x2a3432cc31f13a9) (w 0x226c3fe89d1112a 0x2ac0f989d48e97 0x226c3fe89d10e96 0x138c17086ce8e97)) (q (w 0x1bdc195834d1372 0x1cd23aac89905c3 0x1f0e2c985c30d56 0x53c3a5875510fd) (w 0x1a14137414f8302 0x1fc43ca87bb08ca 0x1d2e3eb87d50fda 0x85c2ad85690b06))) (q (q (w 0x1c1c1c4475585d2 0x6423c89cb02da 0xb5414f82a300ce 0x2c23ddc2cf148a) (w 0x46423c8029091a 0xb340b8816d0cba 0x272e4f281a1033a 0x2a224e8c06915f9)) (q (w 0x16f24eac56115f2 0x27962c784bb0a56 0x53e1a3814f06e5 0x53e0a78aff106d) (w 0xd2c10e864f1235 0x1bdc19686cf0e1a 0xd3407980df09c6 0x27ae2b4855b065a)))) (q (q (q (w 0x1ee43f787e10ce1 0x1fbc3c4467188ca 0x1d1600282450e8a 0x674019816d0231) (w 0x1d5e03187570342 0x1ee63dd89d11395 0x17ca3ddc6f10e15 0x19f416947e18d96)) (q (w 0x274636c86229397 0x26aa4fdc5db0461 0x158453f40ab8156 0x28ce322888e9357) (w 0x53a53fc3ef0865 0x15843854a8d86e2 0x2bf62b8873895ef 0x2aea59bc2a1059d))) (q (q (w 0x2cee1d78365036a 0x2d0e46f82e11125 0x66a5a2c7410b85 0x1d5c4d64b4781a6) (w 0xd1c56087b88eaf 0x2b063328af68f73 0x23414d86c5059e 0x13ac03181690466)) (q (w 0x3ac0d0819b1672 0x22cc40e81190ac2 0xd1c3dc8015001a 0x13841a3875709c2) (w 0x28ce51986b88f73 0x27aa5a4c2b50599 0x27ae3a689b911a6 0x19942f78aef111d))))) (q (q (q (q (w 0x8cc36283eb15ee 0x15844d58a8909de 0x27ac40c888d01d6 0x1ee6546814f0f72) (w 0x1d5c4f5c74107c1 0x2a340a784e1068e 0x199451947578f72 0x1d5427787bb07de)) (q (w 0x206444180eb123e 0x1a0c1958b3b0b46 0x14e42808ab9093e 0x15c42e085c30976) (w 0x2d0c378871d1576 0xf6419584e106c6 0x2d22519c3910302 0x46423b800b04ae))) (q (q (w 0x6740d080c502fe 0x273c1dd83b900c6 0x28ce27083471466 0x222a3a4c7490009) (w 0x9d417e4ab98246 0x28cc4f5814e85fb 0x1d5c3dc8a8d029e 0x1ee607589348eaf)) (q (w 0x30c29186d30c01 0x19c00c816d0336 0xb3c16a88d9053e 0x2bdc46886650bde) (w 0x131436284c707d6 0x12942b08a8909de 0x234611984a3115a 0x235425284a11689)))) (q (q (q (w 0xb84443891f11a2 0x53c0758181092e 0x1d5e3ab8a8d1046 0xd8c55d87550e39) (w 0x2c1a3aac39114f6 0x1da403c48d18e7a 0x28ce3a088448ed3 0x21143a0875507c1)) (q (w 0x1bc4195883d0ac2 0x17bc57788468eab 0x1eec277866507d6 0x23444258b3b0eaa) (w 0x247c119832b15fe 0x142a3aac81301d6 0x2d0e2638b3b8246 0x2d16375841f0c41))) (q (q (w 0x1d5c0a78a8d0ea9 0xb8441a414f95fe 0x1702170caff107a 0x2a1c38747558b1e) (w 0x22443198882951b 0x1d5c0a782e09693 0xb8601e896c829f 0x197a3abc4a51415)) (q (w 0xf94211465f85ea 0x1a8625386a08847 0x1092210c3e50841 0x12942ce442587ca) (w 0x168625285a08b3b 0x8a22f1c3e90bc5 0xf8c208422987d2 0x137e1f384de8823)))))))) (q (q (q (q (q (q (q (w 0x9da2cfc4a50b3d 0xbc44a14277807e 0x4ce01e81329287 0x4d2098c03d0261) (w 0x12842614135807a 0x16e01d805a8987 0x2b2a207c3e3081d 0x12742c2496d894e)) (q (w 0x160e24e85828b0b 0x1a2a2c3c49d0b0d 0x1264258468b893e 0x1a3624f868c8963) (w 0x27124fcc33313f1 0xf9450849c5867a 0x28463178a129417 0x2342509c6e715ad))) (q (q (w 0xfa44c448d1863a 0x2b1e24f8ac69313 0x2cca565c31d164d 0x1d3c00248d191a2) (w 0x163a980048e9f 0x1e23a9c76700f1 0x1dac03c47638ec6 0x11963e0846480f3)) (q (w 0x13423b3c7c909a1 0x1f2c268476b8f9a 0x17563ef85d489a3 0x1d8a3e0c7ef0fa5) (w 0x1fc43b847638fde 0x1d263f887488ee3 0x1d9a3e4c7f113dd 0x1fb43da47678fe2)))) (q (q (q (w 0x1dce3f687728f6b 0x1e323bdc7ed0ef5 0x1fb43ca478d8fda 0x13463f684d08f2b) (w 0x123a7c7e70e9d 0x1f6c03c40058fb6 0x11963ed846480f3 0x1dda3aec7ab0eb9)) (q (w 0x1eac3c147778f56 0x1e463d587908f07 0x1e723cbc7ab0f2d 0x1eac3d1479d8f56) (w 0xfa61f480188f47 0x621f1c3e30031 0xf9c00c446988d2 0xf961f2801887cf))) (q (q (w 0x62239c4730031 0x22b400c47ab9156 0x1f3645480188f97 0x623e9c8530031) (w 0x22d400c47db9172 0x1f9e41c80188fbf 0x623f6c8b70031 0x21ac00c47ef9162)) (q (w 0x20e644a80188fe3 0x6240ec81d0031 0x5423c40199166 0x360068478802b) (w 0x11e200bc01708f1 0x126c20c44798ffe 0x106e24d841a8833 0x1f2a20ec49b0839))))) (q (q (q (q (w 0x128c21147cb900a 0x108625184208847 0x250a212c4a30849 0x1041f247ff807e) (w 0x1eae40187aa87cb 0x282a23cc80508f1 0x20043e648058946 0x1f4e3fb87d28f9b)) (q (w 0x1f7a3edc8110fb5 0x1fd43f347df901a 0x1fb640787ec8fcf 0x22ba3f7c8090fdd) (w 0x1fe43f847f5900e 0x201e3fe88388fe3 0x6240ec7f31039 0x1cf446840199016))) (q (q (w 0x1ef433582449073 0x214e55b89250f12 0x13f2435c03100d5 0x1b8c1a0889587c6) (w 0x22ae00a87f49153 0x18a2456c17908e5 0xd92312c6250da6 0x1b8c27e46298656)) (q (w 0x22c61a0838c915f 0x157c2b686f30f79 0xe12459c7130e1a 0x22d64d6808d02d2) (w 0x135c095817301a1 0xd0c4c348b78686 0x24542e786ce9173 0x15e455187510ed6)))) (q (q (q (w 0x1b5c4db48d18aea 0xc2c18d88b49287 0x1c1c0bb89988617 0x13c05848b589aa) (w 0x26de38183869333 0x27be38388ad0711 0x13f2505c48f09f9 0xcc44924ad78922)) (q (w 0x3f45334b27865e 0xd0c1a0847294cf 0x2d2e2ec86e49667 0x146c28e86eb0845) (w 0x2d3e3838554969b 0x2d461a18b3f0029 0x5a4f5c31d13d5 0x16fa58cc29f1632))) (q (q (w 0x2c7a393c5c70e4e 0xcac314834d0236 0x2d4e3d58926963f 0x2d5634d85dd0cc5) (w 0x26c5abc76d0fb9 0x1c3c0d585410b06 0x1bc455d83cf079a 0x46c140815496b3)) (q (w 0x1b025adc26906ce 0x171a5aec4c10e76 0x249a5afc4c10e76 0x1b6c27c4b6191a6) (w 0x2d9603182cc96c7 0x4d60e180cb0269 0x2d9e373869b0c41 0x17fc2fe848f081d)))))) (q (q (q (q (q (w 0x126c4a6841c96d3 0x2dae3bf8160929b 0x160a5b6c5710e65 0x5c4554b6f8fb2) (w 0x5c00a87e69157 0x5c00a888096e3 0x5400b87d296e7 0x143cd829296eb)) (q (w 0x27e25bcc65716ef 0x43c0d04b7b8236 0x2d1e0ab8b4696fb 0x1e660b087990525) (w 0x201a5bfc0eb0699 0x2e0600b8015001a 0x5c00a800d0fe1 0x2e1626584ea9707))) (q (q (w 0x25ea5bac00d16e9 0x2dca5c3c5750afa 0x172c30b4b73801a 0x1d4c3da841a9713) (w 0x2e3637d89d69717 0x2e3e072856309d5 0x2e460f481dd1089 0x1f125c1c8711705)) (q (w 0x2dc25c9c4b10e8e 0x226c5c04b71801a 0x22ae00688aa9703 0x2e561ff86390bf5) (w 0x1c7a56ac3ff15a9 0x155c2754b978756 0x31408c45578992 0x2e6e34186229733)))) (q (q (q (w 0x2e5e37d857d172d 0x2e7624f849d0e35 0x1c7a0f8c78503e1 0x13aa5cfc1a90356) (w 0xf3a5d0c4c90a82 0x160a5d1c1d5072a 0x121c2774ba19742 0x126424e85b0974b)) (q (w 0xf9c1f486e4974f 0x11fc23e84ee9753 0x93c52280169757 0x2ebe1968378975b) (w 0x1ef25d8c1b30281 0xeb43b24bb3964e 0x7a41e94bb5875e 0x2ee625d85c2976f))) (q (q (w 0x22aa5ddc4b50b85 0x15c438f48ab919a 0x2efe3418662977b 0x12525e0c3a506c9) (w 0x7541e74bc380d2 0x2f1e0338038978b 0x18025e4c643081d 0x7943a94bcb8bb6)) (q (w 0x2f3e1998364979b 0x1f0e1f087c3061d 0x1b925e8c049028d 0x235c4bd4bd389b2) (w 0x2f5e42b897a97ab 0x2f662eb86390bf9 0x2f6e24c849d0b55 0x211407f810f0031))))) (q (q (q (q (w 0x2f7e0d6837897bb 0x23f23dfc7bf0add 0xf4a5f0c8f50e76 0x1a1c38e4be383ca) (w 0x2f9626484e88d0f 0x1c721bec3a706f9 0xccc1be4be7874e 0x2fae18e814e97d3)) (q (w 0x2fb63de85cf1249 0x2fbe34886ff0e5d 0x2f025f8c6c90c2d 0x17c25e0c3330242) (w 0xb7c5634bf38b9a 0x6960d2837897eb 0x1b3a5fbc6f712b9 0x1fd219cc3390996))) (q (q (w 0x2aea5fcc10f01fe 0xd5c16a4bfb8a82 0xe540d283ce86af 0xe5619b86ce834b) (w 0x24b25fec4cb09d9 0x175c49b431b8636 0x3006469897a97ff 0x1cd2601c5610e1d)) (q (w 0x10f435b4c058722 0x301e2b58ad2887b 0xe961d283a30ea5 0x1b3a5c6c3a71719) (w 0x3fc1ac4c098ca6 0x303613387d29817 0x2a8a607c55b0e1d 0xde432881610f06)))) (q (q (q (w 0xde405e8c1186ee 0x304e2ed8936817b 0x30562f886c909d1 0x1c6a60bc5110e69) (w 0x1a5460b4c198af2 0xe7438f4c1795a2 0x1cc260ec6f11837 0x1b7c27d469d8d3a)) (q (w 0x30862c78962983f 0x308e2018c1f0bfd 0x2c32612c10d153d 0x1d22586c31f0972) (w 0x1aea613c335066e 0x133c48d4c298952 0x1b1c38e4c2b899a 0x13e401a8410985b))) (q (q (w 0x30c608484f8985f 0x4c2619c5310dc6 0xe741b24c35837a 0xc945104c378656) (w 0x30e611582ae9443 0x30ee1a1816d0711 0xd3a588c3411621 0xbc461c434f8482)) (q (w 0x30f60ec83ce9873 0x14cc27d4c3f8736 0x310e37184f89883 0x311608d85711699) (w 0x502623c5d70c4d 0x105c3094c4983be 0x31361958b7e9897 0x1a82627c4150a1d))))))) (q (q (q (q (q (q (w 0xbbe36086b705de 0x48c53d86cd0a15 0x314e2028a1c98a3 0x1b9262ac6f90e35) (w 0x1b243094c578bba 0x316e26984f698b3 0x142262ec3f1164d 0x30c0984c5f898e)) (q (w 0x318628f85190392 0x1a5439d8a1b0c55 0xfac2f84a1b8dce 0x319632a86ce98c7) (w 0x13e2633c6c30e15 0x77c4a44c6981a6 0xb3432e82b498d7 0x95c03382b585aa))) (q (q (w 0x31be2638a8898db 0x13f2638c4030c05 0xe844bd4c7387d6 0x199c3de4c75873e) (w 0x319e63385f098ef 0xd323f0c7e10695 0x1d4c3a48b2701ae 0x39c5934c798eca)) (q (w 0x31f61a9834b18f7 0x25ea63fc6c30be1 0xf4a640c57b0ae6 0x7ac4bd4c8383d6) (w 0xf341e98c3f0732 0x321e2ac87bc990b 0x3226387870d0912 0x1564645c6f50e1d)))) (q (q (q (w 0x323e36a84fa991b 0x32462eb85db04ed 0x25ea649cc8b1909 0x48c0a24c9588fa) (w 0x326608984f8992f 0x1432574c12315d1 0x15842d64c9b8d9a 0xcf419f8880993b)) (q (w 0x14343668366993f 0xd32650c123082e 0x1f542c24ca398d2 0x329e20b850e994b) (w 0x25ea654c2390695 0x2ae40a24cab8aca 0x25ec33783069573 0x1c3c38986f30dea))) (q (q (w 0x1c32656c7630f3e 0xc1c657c6f30cd2 0x32b42ac85651546 0xe6c3b687630f3e) (w 0x2be4274479f8732 0x32b632486be95f3 0x32c604c80950b61 0x105c492821d0c2d)) (q (w 0x72c3984cb3824a 0x72e34a86e70e5e 0x32d62ac85651909 0x1c4c379866f1925) (w 0x324e6578cb50e1e 0x32d62c7873b0e5d 0x2b4265bcc7f0e19 0xdac4334ad18c6e))))) (q (q (q (q (w 0x2c140e58a169973 0x19ec12c85fc942f 0x1bc44e14cbb8bae 0x32f60fa808c9387) (w 0x188a522c3191489 0x2d1265fc68f0bba 0x32f2660c68f0bba 0x18dc5ff4cbd8406)) (q (w 0x330e11e830697ff 0x17d2662c2391249 0x33261a58cc78d96 0x32da665c0db0699) (w 0x17a4365834b0bd6 0x179e361870d0bce 0x280a666c63f155d 0x322c4294ccf87de))) (q (q (w 0xf4c45981850cce 0x8e444280db124a 0x3346490823d0482 0x25c21d85ef1165) (w 0x22141cd8753013e 0x334e16e88830c6a 0x7843b282db135d 0x1d2466983cf03a6)) (q (w 0x334449080db124a 0x33461208239110a 0x334e16f82db0c29 0x1d4c4928b271995) (w 0x74c0f08cd319ab 0x151c0b24cd7879e 0x7840498187031a 0x1e543a9407180e2)))) (q (q (q (w 0x61e29884fe8127 0x38c1f588891032 0xd4c2fa80d301e2 0x18d42f38a63111a) (w 0x1d4a0c6ccd11106 0x16cc2d6809f036e 0xf3c2b38cd985ba 0x22140c3888d03c6)) (q (w 0xfac49288891032 0x34c07880e301da 0xd4c2fa832f0662 0x220c31a85e70696) (w 0x16ca0c3c18d19a2 0x78c04f818d8ace 0x221461f8cd499a3 0xf4c1e782dd19a2))) (q (q (w 0x2a14120823903c6 0x27f44ad8b5a99a3 0x12ec324873b0516 0x1d4c0f083d305fe) (w 0x224c06980db124a 0xe6c1ce8399069a 0x221c3fd88850656 0xf3266ac52f00b2)) (q (w 0x6cc09f4cd799ae 0x1d6c038804d18f2 0x2c9c66987490efe 0x7741a683d30662) (w 0x335c66a881901c6 0x22143178cd1111a 0x8cc0c384270bce 0x1c654282410472)))))) (q (q (q (q (q (w 0x2c7a09fc0e31241 0x1642998cd5144a 0x8cc0c3813f1032 0x179e54282390482) (w 0x70434a8b630e71 0x23c13a8b5b159e 0x224c3a9828b0dce 0xe441ce839905fe)) (q (w 0x221461f83cf07a6 0x24942f3888d03c6 0xcac1a680d301b6 0x4fc40c853300b2) (w 0x90403888910c82 0x61c54282330472 0x61e2b18aaa80e3 0x1c60388aff1111))) (q (q (w 0x179e34f83b90e61 0x2aae55b87ad07e9 0xd2c58fc6c70e19 0x31da668c23d0cda) (w 0x2494386855f0ada 0x3b4363832f13ea 0x31de1a9834b01b6 0x179a645c55f1915)) (q (w 0x38c56645e78dce 0x36c4294cd58ace 0x335e56682390482 0xcac54b83711031) (w 0x2fb2038c07110fe 0x1b242f84bed8b9a 0x8f43f04cdb89da 0x199c3864cdd8cda)))) (q (q (q (w 0x2a1c3854cdf8de6 0x338e33a8b3699c3 0x3423c83451751 0x3142aa4ce5802a) (w 0x5c6724ce789ba 0x1464296813099cb 0x1fbc2c786e90a46 0x5400b83e707ca)) (q (w 0x1ba45e9413188f2 0xbdc1184bd38e02 0x2ef42aa4ce985e6 0x2dc25dec4c50d8a) (w 0xcec1c4483f907e 0x33ae3788aa496e3 0x2092176c2ed0789 0x104a1e2c0f101c6))) (q (q (w 0x1c043994ced8056 0x149427c4cef8b16 0x39c023814699e3 0x42429984fe99e7) (w 0x188c221862a99eb 0x86416c89268887 0x33de0f583cb06ee 0x12842518ced0899)) (q (w 0xcfc4034ced88ce 0xee434c873099f3 0x33f617982ae99f7 0x13e427b810307c5) (w 0x340620f845299ff 0x1ce2209c48f0825 0x96c3ed4d038cbe 0x1a2438e4d058496))))) (q (q (q (q (w 0x8d44924d07873e 0x14c20384509a13 0x343636f84fc9a17 0x632687ca2b0222) (w 0x10346874d1183be 0x344e0b688b89a1f 0x3456125825b07cd 0x246a68bc6f10e35)) (q (w 0x10ea68cc3ed07e2 0x337c6444d1b895e 0x18c42e58a789a3b 0x347e0b6819e94f3) (w 0x348625781eb0b65 0x188a5c4c6311711 0x20ca691c5df04e6 0xfa2692c4fd0202))) (q (q (w 0x13dc27c80350186 0x108602084209a4f 0x1fc2623c63b188d 0x318a694c1110202) (w 0x1b4c2fe4c638cca 0x316662c850c9a57 0x11dc4f78cfd0719 0x5e41a180130012)) (q (w 0xe3411382ae93df 0x158458b4cfd8766 0x30c636a8c309a5b 0x238400b80150fb5) (w 0x1db43ee85849a5f 0xfc412085f48fbb 0x34ce362870c9a63 0x312269ac3190d75)))) (q (q (q (w 0xa8c1c64c498246 0x18c41f785f49a6f 0x346974d398b96 0x5b43ed4d2f91c2) (w 0x34ee0d0819b00ce 0x108a59bc251166d 0x10421244238082 0x20160208804884b)) (q (w 0x327a435c49110d5 0x3f445b4c9f8676 0x2dce4438b72916f 0x2d9a5bac85916e9) (w 0x1bfc5aa4b678bba 0x2fe60898bf896ab 0x30c2660c63d1981 0x136c5334c318a62))) (q (q (w 0x34f633c8ad494cf 0x302a5cac5d71729 0x175c5274c0b867e 0x32d63748cb4949f) (w 0x342a67dc73d19f5 0x33b44d44d0b8c8e 0x2a063188a809353 0x2cda4f7c70713dd)) (q (w 0xd0c4544b378cee 0x2a5e1968a969153 0x2c4a607c6f5181d 0x19f45224b138dce) (w 0x2c661a08b18948b 0x25ea676c83d12f5 0x18dc60b4d3f91be 0x31b60058c6c982f))))))))) (q (q (q (q (q (q (q (q (w 0x349a65dc6371975 0x12745c34d278dbe 0x2ca624e8b28970f 0x1f0a640c49d1901) (w 0x2e9c66c47c38e82 0x234624e88d099b3 0x18926a0c56115a5 0x18926a1c4a3094e)) (q (w 0x2dca6a2c03f0082 0x351e38186ff0e02 0x27ba678c4d319e1 0x3944ab49ef801e) (w 0x352660f85fa92af 0x2d3a6a5c6df0bf5 0x1a3c3314d4d82e2 0x67a6a7c2a30cea))) (q (q (w 0x9a45cd4d5182e2 0x354e34c86b89737 0x35562698c6109f1 0xd042ef82491585) (w 0x7be3c281ee9aaf 0xd4c1a58c7b1a39 0x19ac2ac897a8f0b 0x1bc466f8a0f0e1e)) (q (w 0x35662b2871298f7 0x136c57a4d5b8cd6 0x35760b8838895eb 0xa6c1664d5f8e0e) (w 0x22c638288b09ac3 0xe1a59ec6ff1679 0xaa638283b30552 0x1c6a03cc0790fd1)))) (q (q (q (w 0xb526b1c71f05d6 0xc8c1f04d6580ce 0x18d41f78cda9acf 0x35ae322828a9ad3) (w 0x1c326b6c3911575 0xcb41bd834b0576 0x64e0c983569adf 0x13f455486431a95)) (q (w 0x35c6211852286af 0x35ce35f848d0d71 0x22ba6bac70319f5 0x19944894d77881a) (w 0x35ee26284ea9af3 0x26da1d9c3b30709 0x3645c249b7876e 0x35fe07584ea9afb))) (q (q (w 0x5c43838b3313b9 0x36060768b2693bb 0x1b26c1c3a706c5 0x36160cd819f014a) (w 0x2326c3c67f002d 0x17844588ce9038a 0x2b145b28069002e 0x2c4ee83410492)) (q (w 0x198a5b2c29f0022 0xf1c67482fb0596 0x17844588705038a 0x18c00b89ad13d2) (w 0x2c4ee834100d2 0x29ea165c29f0022 0x19dc6c348b18656 0x361e37889d699d3))))) (q (q (q (q (w 0x2926128867f1491 0x2d9600880ab16c9 0x6740e282ed1589 0xb2e165801116ca) (w 0xb3433282330be5 0x196456242ed85a6 0xe1403481690022 0x2c4ee82cb1632)) (q (w 0x355a165c29f0022 0x2adc3ac49dd84e6 0x2d962c784209633 0x272a6abc6c706c5) (w 0x3ac41549cb8cb2 0x283c4704d8991ce 0x36366bc88869b17 0x350a6c1c3331b05))) (q (q (w 0x355c3864d8f8c7e 0x1c0c37387390722 0x350c13484a5094e 0x5b408787ca9a87) (w 0x362a6abc19d0342 0x3634332863f1a86 0x4741b34d4391ba 0x129c5964d91866e)) (q (w 0x19943568d8b094a 0xb6c04d8306965b 0xe441b183cf079a 0x238455187350f46) (w 0x283c66f86c70dea 0x22f42f883ed0e1a 0x125c25284a70c92 0x364e31685cb056e)))) (q (q (q (w 0xd6408181150f95 0x2cb46c9889a9b2b 0x36346a186650d5a 0x20fa596c67b11b2) (w 0x2bdc6ab86c5171e 0x11c423388d50426 0x199423780890102 0x20fa5c7c823119a)) (q (w 0x23846ab87bb0ad6 0x119c5c7873b0b76 0x2334332846f08e2 0x21c458f8b7e971f) (w 0x114402c8823171e 0x17c445e83eb1352 0x128c250862f1502 0x233446c85cb0cca))) (q (q (w 0x54c41149a98cf6 0x34c06b828b09fe 0x1bd41a68d190ffe 0x337c11c83eb0d8e) (w 0x125c51d85f10e1a 0x2c7e19d8d949047 0x1ef43d7882307e9 0x337c12084850dea)) (q (w 0x28ec2f887130e1a 0x13843178b1f10e2 0x181433284971352 0xb241638d8d053e) (w 0x2b7c33d88d90b96 0x1cf46c542c7858a 0x2cb456f82c71047 0xb166a18665058a)))))) (q (q (q (q (q (w 0x2b7a163c6651045 0xb1e16386450646 0x1cd439d8c9311a9 0x208e24b84a5094e) (w 0x208c4d4c3910799 0x32aa411c97711c2 0x1bd439d88d5187e 0x1c4c3868caf11c2)) (q (w 0xc0418186bf141e 0x1284253882305fe 0x226c411c645092e 0xb1442c8681058e) (w 0xb16332847108ce 0x1d9258fc36b10e1 0x2cb63e483010606 0xb1c44d86651045))) (q (q (w 0x216423884670d02 0xcac1ce8362858f 0x2e3e1c983cc9047 0x2b7e141827d15bd) (w 0x25ea655c665141d 0x2d41b34d438606 0x8e412089151aaf 0x15941a5834d1546)) (q (w 0x1c4c66f86c70dea 0x125c39d88d50e1a 0x19ec46c86651b16 0xf1a6c5c269058e) (w 0x2241c683850e06 0x22f2045c33b0116 0xa0446e84511502 0x22c0b687cb04e6)))) (q (q (q (w 0x19c466841306d6 0x199425184a112a2 0xa0619d825511b2 0x240be836b0115) (w 0x20416682810926 0x20612a846f0112 0x19940408913110d 0x21c4356867b0632)) (q (w 0x2b7c16382c51b16 0x22626284fc8103 0x233431488af15f5 0x249406984e7016a) (w 0x9c1f582391242 0x9ac55a83868117 0x22c43882430676 0x12143a387bd0f12))) (q (q (w 0x2dcc2f88713004e 0x1bbc37b86f50de6 0x119c508870d0d8e 0x199424b846f08e2) (w 0x237431785cb056e 0x20433d88d91b1e 0x17da040c2c7058a 0x141c30b408b87de)) (q (w 0x8e405d88528503 0x1c34593834b0d9e 0x33746988d1d19be 0x2c7c2ac85cb092e) (w 0xb16378889b15a6 0xb612b802d05a9 0x125c68e8b270699 0xf1e12b8d64858f))))) (q (q (q (q (w 0xdac4388d31058d 0x1bc42e5889b058a 0x1cf43a088e111aa 0x236446e88bd0d7a) (w 0x191431f86490646 0x20425084a71136 0xc6442c42c58c5a 0x1d0c35e8b2b1376)) (q (w 0x20425084a70e2a 0xb1e2d182c50792 0x3212209c3ef15b9 0x19ac37a897b19a6) (w 0x125c389870f1a42 0x119e61f8cdf0b96 0x184c2d884170b0d 0x1db434681eb013e))) (q (q (w 0x1f2466987d50fc6 0x15642b28c851546 0x125c66f8c3f08ce 0x236446e88bd0b96) (w 0x18b4322863f0c92 0x11be0f5876c88cf 0xb1e16282c708cd 0x1af439a82ff1351)) (q (w 0x128425284a70e76 0x26c4bd44678102 0xb7c2448541173e 0x283c56983cf0c9a) (w 0xe744bb871f0e3a 0x125c23388e10de2 0x11c61318a9e88cf 0xb14163846711a9)))) (q (q (q (w 0xb1e1c88930858b 0x119e5938ca91249 0x124e07389c1028d 0x33da251c3031905) (w 0x8c1e683cf016e 0x24d41cb86fb06f2 0x12961968b971246 0x25da283c255153d)) (q (w 0x34d2356c6bb05fe 0xb1404084a1094e 0xbfc24b8c928f97 0x226a24bc85911aa) (w 0x1aec3e584970646 0x129c2508081058a 0x128404086ac892f 0x1cec44d88e1094e))) (q (q (w 0xb1435b84970e82 0x20625384a10102 0xf9a162c5410e1d 0x125e129826709ae) (w 0xe22250cd8106a5 0x15b438944a799fa 0x43c033819e8d5b 0x216610b83668f97)) (q (w 0x1422438c217124d 0x25421d4887882e 0x143c782429137 0x35c07389148f1f) (w 0x23361cb83ce917b 0x23562d6847f0b61 0x353246cc40309fd 0x149c48048dd89b2))))))) (q (q (q (q (q (q (w 0x249e06b891491c3 0x26a62ee87051a9d 0x13e24e0c5510dc9 0x13fa540c4f7006a) (w 0x102c27f4ab587d6 0xb3401981a095bf 0xd045564afb80d2 0x10046804b1f8e06)) (q (w 0x204485440180a6 0x236040808c9217 0x27224d6c0811359 0x20449e49c98102) (w 0x256e040895a927b 0x1962187c081061d 0x20458546598102 0x20e604088389617))) (q (q (w 0x273a565c0811595 0x2044f449cf8102 0x2ae04080aa93d3 0xc2a00bc081002d) (w 0x20453b430b8102 0x2cae0408b5094ef 0x3200ac0810029 0x2043e1400d8102)) (q (w 0x2d460408bac8f87 0x32f2510c0811441 0x20450b4b978102 0x2eb60408ce4942f) (w 0xb2a098c0810261 0x20467442cb8102 0x20604089ca9907 0x161a470c4d311c1)))) (q (q (q (w 0x624e5c5b30a82 0x10343f34c938686 0x32f634a86229953 0x17fa672c2dd18f1) (w 0x512674c5d704b2 0x108c28c4cf78366 0x340634c808c99fb 0x34d601e80410a3d)) (q (w 0x1f326a7c94d086d 0x101427f4d65802e 0x362e31e8aae9b03 0x363634a863d0d6d) (w 0x50a6c7c6951969 0x19fc3014d9381a6 0x176c3724d958812 0x16a62d489b89b2f))) (q (q (w 0x1fb26ccc0e31061 0x366e00a8017001a 0x367600a801707c5 0x10342048d9f88f2) (w 0x368e25885aa9b43 0x5400680170031 0x5400b87ee9b4b 0x14ac2e24da7801a)) (q (w 0x36ae26c85549b53 0x67c0de80a50425 0x36842ff4dad8336 0x28ba6d8c7011b5f) (w 0x12142194a2f87d6 0x36d60b88da49b67 0x36de27c843f09f9 0x18aa6dcc6ff1695))))) (q (q (q (q (w 0x32d26ddc69b0bba 0x1a5431249d193a2 0x18ac40286229b7b 0x1a5431f89d0900b) (w 0x36fe2ca873293a3 0x1cd25fac64d17e9 0x37061c886830ae2 0x36826e1cb4b1b41)) (q (w 0x2bc35c4dc58e02 0xffc00b40af8d6e 0x1600287e89b8f 0x2d52098c00d0261) (w 0x5c3ef4b558546 0x1dba6e4c00d002a 0x7f40464dcb816e 0x373e00a881c9b9b))) (q (q (w 0xf3a6e8c105178d 0x9d40464dd38722 0x1c042ca872e9bab 0x244631f89109baf) (w 0x376620682650c01 0x1ce26edc7031875 0x377e3808ddd8b2a 0x14826f0c59b0119)) (q (w 0x1c046df45218dfe 0x378e25f8b049b7f 0x180250ec40d1439 0x12a42194de58cee) (w 0x37a61f586bb1bcf 0x37ae37f8701002d 0x373e00680171b9d 0x1cca6f6c0350bfd)))) (q (q (q (w 0x281c0254de19bc2 0x28a40464def886e 0x245c39a86db05ee 0x18fc39d8d8f13a2) (w 0xbde296858f0d2a 0x28a608181151751 0x353205ecbdf0179 0x4143fa4bdf89aa)) (q (w 0x2b1c38d4df181f6 0x4246f84df39ac6 0x37d603387f49be3 0x2e2a250c4a10695) (w 0x15e462f4b8b8936 0xe861d08c3c9bef 0x1d4a61ec3311995 0x302665c1d303c2))) (q (q (w 0x1c444740c182c6 0x5b4587808c80e3 0xc0c1e94163801e 0x37ee20b883a9bf3) (w 0x65a6fec09503dd 0x1834367419783e6 0x2740f64dff9832 0x358c2d685ab173e)) (q (w 0x19ec32c82d49c03 0x38162d383ce9c07 0x22526e6c1f31b99 0x105c21b489587ce) (w 0x92c12d87ee9c0f 0x92c12d88069c13 0x383610b8b609c17 0xf3404d830103dd)))))) (q (q (q (q (q (w 0x96c00c4e0f879e 0x95c5e34e118496 0x384e10b8616978f 0x385626780b50a19) (w 0xe270bc7e30d19 0x27c2d84e19880a 0x38762438aaa9c37 0x387e20186430899)) (q (w 0x295a0cbc169032d 0x37ca591c4c71646 0x38863788851195e 0x1152711c28d0461) (w 0x13142844e25897e 0x38a6006840e9c4f 0x22fa712c6491c49 0x103c2fd4e2b882e))) (q (q (w 0x191c2294ac99592 0x38b602c84538806 0x3742402c6831009 0x1c5c30a4dd184ca) (w 0xfbc42a4e2f8d9e 0x19c0d04e3190c2 0x1a0c13486249c67 0x386e04d8e1a9c6b)) (q (w 0x66a71bc09d03dd 0x1bbc38e4e3982e2 0x1d3c3ba80f49c77 0x38fe01884109c7b) (w 0x11ba720cda109f9 0xba41b1446f83b2 0x391613083589c87 0x524e6c24f1399)))) (q (q (q (w 0x391e1a1816d1a6e 0x5f2495c3431255 0x37c5c24e49838a 0x392e2038602970b) (w 0xe745698e051835 0x17d2726c6f11c0b 0x311455d4e4f8d86 0x12b43b64e5186ca)) (q (w 0x12b63458ac70fd6 0x39261c38e490719 0x1c7a729c4d31945 0x34c4904c45988a) (w 0x395e3bd81289cab 0x396659382350695 0x128e3a484a30ec9 0x34aa184c3091ac1))) (q (q (w 0x95c1454e5b84b2 0x127c24e87209cbb 0x2ff606f8bfc8e43 0x16ca72fc36f10e5) (w 0x37c1a64e61813e 0x399610b826e9cc7 0xf3a537c62f14dd 0x393444e4e67873a)) (q (w 0xaf402e4e699a82 0x6240c580ed0906 0x1d8c3c0875f02ca 0x336404f84a10ed2) (w 0x30bc62d405d8b66 0x6261b7883282cb 0x276a0c5c94510a1 0xd845f842bd8a52))))) (q (q (q (q (w 0x18cc20b850f0a12 0x128631a8a0c8907 0x2f1a3afc4c509f1 0x135c27883e700a2) (w 0x18843688c3a89e3 0x103431d85d7100e 0x25ec44d85b0978f 0x228c31a84a1095a)) (q (w 0x1a0c44c83eb178e 0x13c427e889b914a 0x120c43f8e210596 0x15641c883a7075e) (w 0x361c68b8d630aca 0x108441b85791c02 0x14cc675889f112e 0x1ff444c81370a52))) (q (q (w 0x227a278ce550de2 0x2f1e278832b1ca6 0x229471089dd1135 0x140444b84210906) (w 0x358c60c8ceb106e 0xebc1c886f10af2 0x120e6c383a710fe 0x62c1658c3b07c5)) (q (w 0x120c20184051146 0x156443f8b6309fe 0x38041c883a70aca 0x15e467588371b0e) (w 0x4dc72a84f1178e 0x1bc419587fd1132 0xdbc7268e6910d2 0x69c07881ee8317)))) (q (q (q (w 0xf3c1a682db0136 0x4dc3148823079a 0x2394450839d11a6 0x21da241c18b0656) (w 0x62c24184f186de 0xb6c04d8e0c8907 0xf341e78a850046 0x208c0928127069a)) (q (w 0xe7429488ed0c52 0x8cc54241278656 0x924139828a9137 0x208c307871c978f) (w 0x183e195839d0d9e 0x208c38e82691009 0x14145ac4805873a 0x183c3148abb1a0e))) (q (q (w 0x183e46986f1073a 0x208e26989bd1ca1 0x172440286d51945 0x208c47685050d9e) (w 0x202c3148abb0236 0x23dc19586f1073a 0x62c45081270c1e 0x49e0c584f10906)) (q (w 0x26bc04d82db10e1 0x128a0c5c3cd079e 0xcac6514483846a 0x141608589888947) (w 0x100c548849709f5 0x183e1b7887c892f 0xe641e58e610ec9 0x62c402c7c9190a)))))))) (q (q (q (q (q (q (q (w 0x3cc37986f5090e 0x300c56e8c3f0e26 0xcac7318a7d150a 0x183c453856111be) (w 0x208e09388f911d6 0xafe15f866f1909 0x8c31480b50315 0x1442068dd08317)) (q (w 0x21c61658c3b0fb6 0x78c61e805d07a5 0xe441cc88711096 0x1bd415f88650316) (w 0x1c4c44986ef0de6 0x30fc54289b90e1e 0x321215fc8df159a 0x29f661f8caf1a86))) (q (q (w 0x1b6c38387051c81 0x29f443288711523 0xe441cc83931126 0x212c61f8a850316) (w 0x34c2b385650ab2 0x23e446f834d057e 0x19ac40242bf8656 0x1c4c66f818b0dea)) (q (w 0xd3461f8a850e1e 0x2cc3ed48058656 0x23e446f880490e3 0x2322402c2bf11fa) (w 0x14420b828b0c92 0x9a413787db0a1a 0x386c1b382cb0b0e 0x2cc05d80b51126)))) (q (q (q (w 0xbfc3cf87930faa 0x1f243b783990726 0x8e40c58865190a 0x251466f82330482) (w 0x4dc1a68c3f150a 0x1564425832b11be 0x23f440285670aca 0x229c27088f9057e)) (q (w 0x49c3078823024e 0x30fc5968c84824f 0x1be42ba871e857f 0x1d243ad804c8c1f) (w 0x1e2465782448df3 0x17bc5938ab70f7a 0xd4c5268a0f004e 0xcbc198855b0ad2))) (q (q (w 0x3ac1a68b170d9a 0x49c6a0882911a6 0x201472688e4900b 0x13242658160900b) (w 0xd342ad8bb29047 0x12e435d4b17959a 0x2d666038844965b 0x1b3a58bccaf162d)) (q (w 0x5125d9cb2709a2 0x32bc6a14bf19962 0x1343ae87c6985f 0x2645d584310962) (w 0x1d7627785b3028e 0x49c44e8c4d1035 0x1a0c35d4805900a 0x32c617386149757))))) (q (q (q (q (w 0x1db45c387c71b45 0x17bc24386708f8f 0x5c459983889a87 0xbd43504da38e0e) (w 0x380600f875c9ba3 0x10d421d86330839 0x51c70084ee9c1b 0x38860ee8e669c03)) (q (w 0x1c2a499c2f51265 0x19ec3604e418cce 0x297437089369c9b 0x398e018840e9ca3) (w 0xa2a733c653158d 0x13747234e6b8c92 0x347c06880690db6 0x27c2068c16d1b5a))) (q (q (w 0x2e6c38e44dd84a6 0x7943b249f19b06 0x30465e08c109737 0x9541658bdd153d) (w 0x21dc42f8c0716b2 0x1c541e484e1100a 0xb7c48748059a82 0x2e8c1e683cf0136)) (q (w 0x1bc438e8805111a 0x49c414839d11a6 0x20166a087150792 0xf3c18081d5185d) (w 0x2b4c2b4855b079a 0xf24093882911a6 0xe744028d410e2a 0x2d665c883ce900b)))) (q (q (q (w 0x954125825b0fa5 0x36b626388869747 0x62a736c6651421 0x1c1400a4e6f834e) (w 0x87c1374e479c8e 0x2f32739c3771ce3 0x6ac0f74bcd83aa 0x347c0348e4683df)) (q (w 0x39de1308a9e9ceb 0x359600a800d1ac9 0x2a125cdc1d51735 0x30dc1e789211cde) (w 0x39e661383649cdf 0x37c73dc3310699 0x38fe2488e3e9cfb 0x14826ddc6e71b75))) (q (q (w 0x1ba46eb45218dce 0x377e3748dde9baf 0x2922693c03d1a4d 0x18ec6744a498bb6) (w 0x33a602b8e248c77 0x1002629c53318a5 0x1ba44e844018c82 0x34ee1658d3a93a3)) (q (w 0x38da17bc6e905ed 0x127c2564e258932 0x1f1e5ed87c6895b 0x35ba02ec2dd00b9) (w 0x18d40454d6f8dee 0x30be1808c2e8117 0x7ba241c23b0905 0x7be1e783cd0136)))))) (q (q (q (q (q (w 0xd925a3cb4706f1 0x6b60d881ad13fe 0xccc37d8e731b05 0xd646f68b6893ff) (w 0x3400b8ba89bdb 0x30b66168a7a9753 0x17c271bc16d0fd9 0x1e5c3f54e738cd6)) (q (w 0xba432b89ff0d16 0xccc6c18a010e3a 0x18cc31788c493ff 0x454081881c9cff) (w 0x404088881c9d03 0x13fc26a8da09d07 0xfac6634e8589f2 0xdc1f14cc78696))) (q (q (w 0x103408584fe9d0f 0x36060858d809d13 0x14164da85051845 0xb42745c4030c8e) (w 0x3a3671f8411091e 0xda2747c2cb17f1 0x38d60918c2d1c6a 0x2f0e25a867d1785)) (q (w 0x3a462a084cd0a11 0xf8a749c4cd0a15 0x3a5627b8a810202 0x33fa74bc1150fcd) (w 0x326c53d4e999502 0x1bec62289f89937 0x4040888018988b 0x322c19888529d37)))) (q (q (q (w 0x3a761a68a0f19be 0x316a74fc67d0d81 0x8f474e4ea187d6 0x68274ec2390482) (w 0x3a5427c4ea38222 0xb2c5fc84709d2b 0x326e0918c9a88e3 0x1d9e2c187670fa9)) (q (w 0x3a9632685d10c25 0x62753c7071b41 0x17ea754c1150206 0x9a41b44eab8cf2) (w 0x2d2e3828b4a9d5b 0x3abe33786691545 0x2b4c65784890f7d 0x15647574eb1941e))) (q (q (w 0x3ad619d89509d67 0x2fd275bc53f1b41 0x283c56984890a82 0x3ae633c860297eb) (w 0x3aee29182e10aa9 0x29ea75ec34307c9 0x19741c64ebf8666 0x3b0e02484389d83)) (q (w 0x3b1636f85df1d31 0x218c1658e470fd9 0x13dc1fe8d9e9d8f 0x176c5144d9f9502) (w 0x17fc61186d30db2 0x3b26201864704ba 0xd94136826b1505 0x20144124ecb86c6))))) (q (q (q (q (w 0x201638a83c9024e 0x3b3600780071039 0x2f92767c2df03dd 0x3b3c1e64be58ab6) (w 0x1bc43908abb0e3a 0xe744028c070b46 0x201637d89fe8e43 0x24924ffc3ff1d71)) (q (w 0x8ec1a94e599cb2 0x1fb2767ce5901e6 0x12447314ed18596 0x3b4e04b890e9cc7) (w 0x3b0269bc7051a6d 0xba438e4ec18e0a 0x3b5e12583589dab 0xd6276cc2710461))) (q (q (w 0x2fb42fa4edb84aa 0x3b7e3788b9c9dbb 0x15a416f864d12f5 0x2b4c507871d0ab6) (w 0xf3404d8edf0de2 0xb7e1ce83cf03aa 0x19c43848bed0d9d 0x217432f8cb49dc3)) (q (w 0x210a771c86510be 0x212c42288491b1e 0xec01f828a9dcb 0xa6c7728169011a) (w 0x91c2f8862d1dc6 0xe1c111861b0466 0x1c3437786c30712 0x138c70684191dc2)))) (q (q (q (w 0x1f243d9808f09ce 0x2a8c48a82150f22 0x19c42f78222848f 0x2b7438787130d86) (w 0xcd42c38c9d048e 0x1a3414a83610246 0x1f543f1879d122a 0xdd41c887c91546)) (q (w 0x1b3a111c0e901b2 0x1c3c32784e306ba 0x88a123c6f30e1a 0x91c19d83470ad2) (w 0x1c4c2438222852b 0xcec1a3829515ba 0x27c0a28c0f048e 0xb7c1e982ff012e))) (q (q (w 0x88c48783d28447 0x91e39d89e68447 0x217c42e82958e06 0xfcc56e44e790ca) (w 0x1c0c4f343f38ad2 0x23bc47e8be111ea 0x17be19d84e714ba 0x1d42111c39b0445)) (q (w 0x1c4c56e86f3090e 0x51a3cecc0f0e1e 0x88c1e98c9d9da6 0x2d0a111c2231762) (w 0x19ac3894e0d8ae2 0x337c1f9897a9da7 0xb741e94ee1981e 0x1b144ab42238446))))))) (q (q (q (q (q (q (w 0x88e111895792ba 0x30ba771c569185d 0x3b8c56e8713090e 0x88c1cd8ee3981e) (w 0x8841b3422387a6 0x3b9633787128443 0x137c32f822f0dc9 0x357c61d8731070e)) (q (w 0x1a45be44df8e06 0x357c61d8d2f0fb6 0x21944258b110546 0x31408787da96fb) (w 0xb2c0348d3b033a 0x1c1c432884b1a5e 0x3b92773c7030e0a 0x32bc4bd8ee98ad2))) (q (q (w 0x7940ea8399181e 0x91c4214eeb8446 0xb7c2734eed9722 0x43c12387ee9ddf) (w 0x3bc609880690342 0x3bc45ee8ee10bdd 0x357c1c382a31622 0x3b9c1c481691876)) (q (w 0x7547778eed0676 0x7740f48ee703ca 0x2d0a2f7c2df039e 0xe6460785ef0fba) (w 0x7940ea839105be 0x2df4775822303d2 0x7747758ee7070e 0xe4416f8223039e)))) (q (q (q (w 0x1bd436742238676 0x249461385850442 0x1da43a987650fb2 0x44152808c8443) (w 0x1f760878e448bdf 0x1f743ed82551815 0x154c4bf4b7d8596 0x317c14a88ce92ff)) (q (w 0xb7c46f849b093a 0x302e0f48ba6852b 0xe4414a8e4591a6 0x288458042238446) (w 0x3b9e1c882469603 0x2ee40fb8205159d 0x1a644488ae91106 0x1cec39987350dce))) (q (q (w 0x255c41a8b430ae2 0x3b9c11183911116 0x30bc5f1897a9dcf 0xe4c7734be3995e) (w 0x27c3798c949dcf 0x2edc607870f15ba 0x32560f485610b66 0x221444683990736)) (q (w 0x3b9e1c98ee70446 0x1ccc39885931a01 0x317c4674eeb8e76 0x25c5494eed8936) (w 0x3bbe1c988929527 0x3b9e11182df1dce 0x1b4436d89e31ae1 0x1a6448549e38b1e))))) (q (q (q (q (w 0x35c625a87350b86 0x35c434a803d13c5 0x278e39d858f0e6a 0x2d0c2b887fb1ae1) (w 0x257441a89e31116 0xe4c39d86ef1a8e 0x1fee77382230722 0xe4c3778c031119)) (q (w 0x3bbc3fd8ee70446 0x25ea111c2df0446 0x35345c147fb919e 0x1cd46b886d50d22) (w 0x255c2b888330e66 0x279c43a81231412 0x1fe443387030e76 0x88c1c88393189a))) (q (q (w 0x21bc64a887692bb 0x25741cc839b189a 0x303c48d495d8446 0x2ec60d48bb093c7) (w 0x1ce264ac49d1dd9 0xc7c74f4d718d2a 0x154c2ce431f8972 0x357c69744b9838e)) (q (w 0x246c432864b1786 0x280c01383eb162e 0xcbc198884b146e 0x156c2b4856b0652) (w 0x3ac46f8acd16fe 0x21f416f8d2d11f2 0x257444983910446 0x257443e87b905be)))) (q (q (q (w 0x2ea2111c2df0446 0x132427547b9802a 0x1ee623c87b892bb 0x223251bc09712a5) (w 0x313443e4b178726 0x300414a8be29d3f 0xc047748c0f195e 0x7540f281e909ce)) (q (w 0x88c16f83cf079a 0x7a41238018852b 0x2c443ee87ef079e 0xcec61d8223052a) (w 0xf3c1238b90852b 0x91e14a82231086 0x24ba14ac6910261 0x2eec3dc44e79216))) (q (q (w 0x163c46e872f0d22 0xf3c0e7833b0dd2 0x24340ce4be38446 0x27a4771885d00c6) (w 0x73c5f188cf1012 0xf3417f83cf03aa 0x24340cd4be38446 0x217c165806317ba)) (q (w 0x202c77189e9121b 0x7540e78be31c8a 0xf3417f83cf03d2 0x28c1454bdd8446) (w 0xb54322802d00d6 0x2f4c2f18a5d04c6 0x1a4413b8bbb0262 0x163c397833b1b1e)))))) (q (q (q (q (q (w 0x3b8c41889cd0dd2 0x2f74421883d1722 0xf340e781d505fe 0xef41df8223079e) (w 0x4c61118930805b 0x75417f8ee31219 0x27a41e783cd039e 0x88c72281311016)) (q (w 0xb4111873b16b2 0x36ac5b9402d848e 0x163c39786911776 0x2474567490d8dd2) (w 0x24344f382fb038a 0xf3c0e7873b196a 0xf244458131111a 0x12dc3dc490d8446))) (q (q (w 0x170c46e89e90cb6 0x1ba42c788030e5e 0xb6c67687fb12f6 0x15a436386f306c6) (w 0x1c340e781d503ca 0xf3c1e68c0f0e26 0x196e332833b0446 0x1b1c3798ab312f5)) (q (w 0x1c3404781d50ad2 0xf3c1e68c0f0e26 0x3914098880b13d2 0x199432d8223123b) (w 0x88c39d891c8cb7 0x91c01686650cb6 0x1cec5dd402d921a 0x22342c783cf039e)))) (q (q (q (w 0x1c0c6a389311116 0x1e62016c223005a 0xb6c10f86510572 0xf34607870d023a) (w 0xd941b1837906ee 0xccc37b82231782 0x2d5a016c02d048f 0xda424d858505b6)) (q (w 0x196e0918c9b1686 0x1e665dc85390b81 0x7540f281e90cb5 0xb7c1e783cd181e) (w 0x2432016c02d0446 0x28945dd490d848e 0x243411182471a8e 0x1ada486c73b0b1e))) (q (q (w 0x3b2a48ec6790c86 0xf3a512c049008e 0xefc14a4a5d8446 0x1c0c46e89e7196a) (w 0x24342c785010e76 0x163c52e81cf1776 0x21d214ac73b0a02 0x22c443d48dd989a)) (q (w 0xa546268832921b 0x2ace0758cce852b 0x303c0ea81e50cb5 0xa5446e83cf079a) (w 0xa562d1822305be 0xa540988c4d10ed 0xa563ec85848263 0x36a2016c02d0261))))) (q (q (q (q (w 0x4c639d84bb0b1e 0x279232dc4490d81 0x166439948dd8e76 0xf060df83c093cb) (w 0x1a64351890b0b85 0x13642ca8eba9217 0x2896512814696af 0xb45dcc1dd14b9)) (q (w 0x2f7625f8a18805b 0x33f24acc0e512b1 0x153c2d04be38a7a 0x32d62a885a09803) (w 0xf347718b7d10c9 0x297444981d50676 0x212c46f8223048e 0x3a7c01682df1772))) (q (q (w 0xe2016c02d05be 0x1e3a111c04f04ae 0x2940cd4247866e 0x158470042df833e) (w 0x2df62c58d4c94bb 0x2325dccc830c01 0xa2426e4b2d965a 0x33f600e804c999f)) (q (w 0x31e2662c2411989 0x30826c7ca850476 0x8d46c74c218a4a 0xabc1c64d8f950a) (w 0x97475a4da9877a 0x380611a8a849b57 0x246a722c2170e89 0x396275dc6f50aca)))) (q (q (q (w 0x1ef4771c34d01ae 0x1c3438986c70aca 0x2c9c7714ee7995e 0x1ef437a8c889dc7) (w 0x3bbe33688e69ddb 0x13f26d8c6d91b61 0x36847554ef18daa 0x3bce6d086009d57)) (q (w 0x192412c84031669 0x38660298e189deb 0x31b23aac5250ea9 0xc5e109807f062e) (w 0x19dc5704c6d8376 0x95c0338e1895c3 0x3bde2b88e1a9c33 0x2b0a068c34301a1))) (q (q (w 0x2102561c6e30dbe 0x262c03d84e714b2 0x279c1c883bd077e 0x139e381802d0b1e) (w 0xf4c181879f1261 0x18cc62c49e783d2 0x9a450d88e9082e 0x109c1b3868d0842)) (q (w 0x1db451b8c270fd6 0xe441cd801b0eca 0x5040a283030602 0x232c38a83d3079e) (w 0x286e01688e30246 0x240c4c58571125d 0x137c1c883bd077e 0x371c5fc44df91c6)))))))))) (q (q (q (q (q (w 0xd642ff8ae31bda 0x1efa497c25d0c8a 0x1c342f886f5090a 0x3bbc31785cb0e26) (w 0x2df4474892f11ce 0x137c36986d50dce 0x32bc19d88e51196 0x73c0ee884110b6)) (q (w 0x238c0918caf1436 0xb4472885b09ce 0x108c3808b5689bf 0x73c5dd81311156) (w 0x163c4e88bef079e 0xd8c47182690dd2 0x2224199839314f6 0xb4472813709be))) (q (q (w 0xb442d88cb13ce 0xf3c09c834c89bf 0x139c444839306ca 0x286a273c02d0656) (w 0x22c46578399179a 0x238c1a680e71dc6 0x21cc472832b09ce 0x216c46584df13ce)) (q (w 0x19e436044df805a 0x279c39d88e489cf 0x137c016885b1196 0x13046ea89d089bf) (w 0x23742de81bd0846 0x1ba469a8c210eaa 0x14942c784d31342 0x19b4508880e8eab)))) (q (q (q (w 0xf943ef88950c4a 0x376c143827b0cbe 0x974125825b070e 0x1c0c0898eb50466) (w 0xa54285427b8676 0x210c41e81230ed2 0x6c06a8220852b 0x5040a2850b0936)) (q (w 0x15b43fd81230a1a 0x1c4c36286f5052a 0xb1428542218e1a 0x33b409186f5099a) (w 0x33bc6d042c59086 0x19145718d2b0c06 0xb146458bd504ba 0x884332866d0cde))) (q (q (w 0xe6c65785a30e2a 0x37e41e782218732 0x2b9c137427b84f6 0xd9c07c8003099e) (w 0x254c61387730f2a 0x6c3a987650302 0x5040a2839b0442 0xf4c1818301079e)) (q (w 0x9ec44588850246 0x8866e98347005a 0x116c3378d330529 0xf3213dccaf058a) (w 0x9ec14ac3990602 0x1bd42c2850a84f7 0x150428542c58d8a 0x1c3c3868eaf099a))))) (q (q (q (q (w 0x1da43b687d9058a 0x382422dc123058b 0x96c0cd816d0f56 0x168c38a8eb50496) (w 0x221422d492f8226 0x9ec14a892f1116 0x7540f285a30e2a 0x75611081cf03ba)) (q (w 0x1bdc19983931275 0x243a0eac1d50443 0xf3c04b83990736 0x2e8a13dc14507a6) (w 0x116e0898eb5157e 0x24be199839314f5 0x774418845b109e 0x2174091827b039e))) (q (q (w 0x137c3aa81d510ae 0xf3c1cd8d8e83ab 0x24ee1e983030602 0xb1424d849d0a1d) (w 0x3b8c11d8c7c858b 0x286e09b837293a3 0x7560ea8a378792 0x2d22573c2df1391)) (q (w 0x134c6d584f9182e 0x22144f34b498226 0x8a475a4bbb911a 0x134c19d86e51692) (w 0x1c0c39886910d2a 0x370c75c42298dd2 0x8bc4bf838e9693 0x9745a44bd58026)))) (q (q (w 0x18b41148bd50bc6 0x1ee434a84d30dca 0x1cc434887330b2a 0x8a6381833b0dd2) (w 0x178e47b88db13cd 0x1054114852712e9 0x46c1b0861b0c2a 0x17241c887310d06)) (q (w 0x1c0c269833b0dca 0x29941144b498dd2 0x1ccc2ca87b90c5a 0xcec37487310d22) (w 0x2298e06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,201762665545732),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(22,5704785945),(45,900803498022609028),(46,1081711380995159264246401588457770286972117010),(56,1026922973514604573),(60,1652863947285708816),(64,7563944286425543966854),(68,117111142907987),(69,486444290798067748),(70,95668115996806),(73,1328604774115033104),(84,8560230599291517042833),(85,105015240040582),(87,1153052362330144913),(94,20272937941219549022894557490112069655),(96,46857112471322310882193662088403124243),(104,554655172939053357979965489299),(147,139653010686105),(152,1148541614467653792),(153,117658348617879),(154,14362566807),(159,3557007385),(167,53199119357142800555049013),(168,27202085455049552476389380),(177,463042169349179571497212215443),(178,68916741679864737452097736),(195,53332018634781),(196,85772175048732),(197,23576451838467167586861077),(198,53331682918429),(201,71333301871346456875720853),(203,6899798442230055862412),(210,549474892626935839),(214,69823149367323),(229,1153061709118496927),(234,9445881507350871285785),(246,193137990638882247014594314256),(247,237713202408993703785947955224),(248,237708063957665923211175624720),(272,4362559533),(273,7231902881003271716997),(276,348491517656587675840941839929596126765114),(291,1918691091438528380932),(315,126455515504802),(317,2877984833665872633878),(320,31435871780660140518457367),(330,4362461229),(340,1058452027854962863),(346,56221544649715656311455884),(350,118211795427476),(351,32040113293504825300361261),(354,311989907329527239524118347792),(355,105009870544921),(357,102815948365981),(367,86321998758033),(368,10403119255),(374,53199119402182096639008866),(375,77380624464303882124443856),(379,9408879932815281692806),(382,8781690615065086386346),(388,842269349196890252),(389,58337570675921678262050950),(391,106114751643782),(395,4543735176414493671685917643047045),(397,8707732492637753811089),(399,1153049061714403473),(412,549493036313698323),(423,454892702778163205),(427,71335072974972307956236436),(446,4686022466315714117658),(450,104466155389082),(453,855786745283059866),(458,67076786634771),(464,69825498456095),(466,1783468337620541456),(473,869297544165146778),(480,864796144299262113),(481,139650863194298),(482,954846687443263509),(483,1062946280693801093),(497,887298196832829572),(498,109412279795844),(499,950348591616016516),(500,1022406185653944452),(505,6778691661),(512,8523368657784583823493),(519,954875284611965060),(520,1026932878649892996),(521,55531511914569),(524,179226167279687),(525,179227241021511),(526,179227241136199),(528,14362935495),(529,15436677319),(530,15436792007),(542,77380034168492421826535621),(545,74357719596934553291792550),(546,74357129229057803381031049),(553,8449581680389965529224),(557,7859155248047128289324),(562,1824016129241759820),(563,1787984580960206852),(564,923326993851793540),(567,15089873544343584096289),(568,8449451058406706356308),(569,986377388634980484),(570,1058434982672908420),(572,128657491853447),(577,1967586869847340681245629293510674),(585,29139205824517),(587,69218973125754596474650758),(592,499958389288804420),(593,118761551708213),(594,4685909886771397091381),(595,619040748924423076706566578330),(598,274854729019146898384798203934),(600,1513254010118275088),(604,123160269340827),(609,1008921229187940496),(616,14647120165776485146642),(622,1062977070777671843),(623,1148534464755277849),(626,3837377677628765667349),(627,9445777926760882086064),(632,123155570753588),(642,4706086069875033720018330048471174),(643,102816485318804),(653,999917878962077846),(656,1153061708111863998),(683,53332421550100),(705,12913153249393756520478),(706,12913288357932669026334),(707,12913288357382577635358),(718,1008928926708973726),(719,1144037465621479582),(720,1144036915530088606),(724,53331750248481),(746,14905446649199623692322),(753,8486511136302380195865),(755,9445881521098727104687),(759,842267149502496912),(775,69825498669118),(786,1071984270166769830),(788,4161183766),(797,127008962543789),(812,97318390186118),(813,77379960295934539928740016),(815,131403183644834),(824,32947139744651717431099436),(835,572024230066503727),(837,1648378493627318318),(838,1648386740300103726),(846,77380661420849021597499567),(848,1144045712696983726),(854,7248388125),(892,2656484278898184495108),(912,954832945695694872),(915,9408852906269245694112),(922,1153061708313116862),(923,7674638256168789745804),(930,3689546993468761587716),(931,1751958535203831884),(932,216056316706820),(933,7119440241202727064957092360413218),(934,6510256187),(935,220454363217924),(936,1806001730732277836),(937,1783468336479453200),(938,1153061707440644309),(939,139653010940059),(942,29319845709387882234544132),(943,118761551200339),(945,1751943139087859728),(946,1765453937969971216),(947,237713202851810149244262924306),(948,1805986334616305680),(949,14757800630218742456338),(950,1842015131635269648),(951,25388696716618210033680388),(952,3219733),(953,3252501),(955,3350805),(957,3252503),(958,3219739),(961,3350811),(962,36875964177441127523450905),(965,3219749),(966,3252517),(967,1918659562392644632580),(968,3350821),(970,3252519),(971,3350823),(972,77379554490086215728234648),(974,220458256080974),(975,3579019666808944074768),(977,3350833),(981,89070240825423),(983,3252549),(986,3252551),(988,9224480051020600803506),(989,8523710556),(990,1783483732595425356),(991,262472305979671137239970709532),(992,3187039),(993,9408852893623653761158),(995,2576128492271936313337056757792784),(996,1769972933713313868),(997,815246650847215749),(998,900808995714924616),(1001,774708206148550700),(1005,1144003375592931454),(1006,815249400700051589),(1007,1026909785281298532),(1008,486445941139087396),(1011,729668911339962396),(1014,1035916984536039526),(1015,963859390498111574),(1016,810737003167514676),(1018,954852191243370580),(1021,529870376669163829950157144080),(1023,15436439719),(1026,69825833975867),(1027,864780198695960640),(1038,729666712316706840),(1041,10404346509172259651611),(1052,9408708775135029731462),(1055,1053962173263609884),(1065,2211045117290069408411910976716804),(1068,27490274009110),(1077,108312365498509),(1080,1144003374653358099),(1088,837758600931737658),(1091,463922444504809545),(1098,7859042639913562456196),(1101,1351733),(1108,7859155246946811166852),(1109,1053962173800874068),(1110,8080516166485946712196),(1111,117111143162004),(1112,47832916992025),(1113,217710550695965),(1114,1013430326977323167),(1115,959369535638675603),(1116,7859155233203050152083),(1118,1842001386934575125),(1126,69823350923296),(1128,172883715272957970601425180759861584084996),(1130,53332622811168),(1132,1031443076219478164),(1134,140202833797321),(1136,125908511531209),(1152,1031443076219551945),(1153,51682885484566),(1154,53332152950815),(1155,47834259308569),(1156,52594619603403980974112900),(1157,633902377953726277413049180294),(1158,8486312977920252428313),(1159,2877912777172151681040),(1160,1153052362330136749),(1161,884795),(1162,224852409729028),(1163,1153052362061652113),(1164,1941626),(1165,32039854985043495507607556),(1166,9445804948358646309065),(1167,3557064724),(1168,434196),(1169,3959857188),(1170,218255339962372),(1171,15089675361768039424004),(1172,53330676531229),(1173,9224480046622621261971),(1174,8707655931444088512657),(1175,47833118367769),(1176,53330676531225),(1177,591806674035683027318484590732),(1178,3959857172),(1179,1044961022799421613),(1180,108307600261140),(1181,2877984838614547431449),(1182,1013416030708703366),(1183,1153027620231028896),(1184,1044931881580167207),(1185,135802438246554),(1186,55528894382125),(1187,11073396786),(1188,53332622442525),(1189,128106527227976),(1190,3763523139640452431888),(1191,495453140527923222),(1192,959366238378950813),(1193,23576710020813959689478148),(1194,75318694191126),(1195,5704491033),(1196,47834460299289),(1197,1013405584475758726),(1198,50583642480660),(1199,118761551200403),(1200,118761551241363),(1201,9076798002144061595846),(1202,9445777926758532939921),(1203,9076798002144061595798),(1204,122604070322286),(1205,572010485164728352),(1206,1144045712361414830),(1207,1108016365720871078),(1208,129757741858980),(1209,698125016612954162),(1210,9076770979996407218326),(1211,8523358256),(1212,8560320693827207323812),(1213,32039854985043496313012240),(1214,69827176415291),(1215,122606016749714),(1216,1153052362061512897),(1217,1049449226176331828),(1218,1153052362330144961),(1219,7859114700806403817619),(1220,567045152502920110435027959940),(1221,954858789118541908),(1222,124809067012292),(1223,8707908163813036957897),(1224,56631627382820),(1225,98966314680372),(1226,10268180532),(1227,1026920231916568620),(1228,7674638256168252833925),(1229,436895897662758932),(1230,8449514106052710547592),(1231,11878793260),(1232,9408839395470833500310),(1233,47834460618772),(1234,68010047216041584393093256),(1235,120411020501140),(1236,129208119943341),(1237,436895896656183316),(1238,869299743993495686),(1239,4161183782),(1240,574469467638996418572978274436),(1241,8560081979953923776648),(1242,8560320698775009566884),(1243,1148524020402372778),(1244,753723),(1245,8523653165),(1246,8523368657784919367830),(1247,128105184821300),(1248,9076816020391130185906),(1249,8523726913),(1250,99517413482644),(1251,1062977070912282820),(1252,75564763609927145485369478),(1253,866596112242180292797012377630),(1254,8707705475438841536675),(1255,1148524020670529670),(1256,218256615251993),(1257,124809067012244),(1258,59380138156052),(1259,572024229395619902),(1260,68010047053911997807755400),(1261,118761685950612),(1262,127006143783075),(1263,35736275525641),(1264,53332018757652),(1265,32039670517602758412091396),(1266,77380661420849020523757727),(1267,436892049170866201),(1268,1148522920890466438),(1269,1013416031782543520),(1270,67074571853850),(1271,120409074008211),(1272,609136625549358389139276808251),(1273,8707908163813708046537),(1274,753715),(1275,8301940138067320078360),(1276,8523309078),(1277,8449410519962276364451),(1278,1153061707910348975),(1279,1044961021390299300),(1280,571991241496346666),(1281,46733808017428),(1282,46733808017433),(1283,468414498119122961),(1284,51682885672982),(1285,1067470223769706644),(1286,499958389490360388),(1287,1040492),(1288,59380540940324),(1289,1148545463832297647),(1290,9445746397715736297617),(1291,633902378359527612239668691078),(1292,1153051260939215024),(1293,12886376473),(1294,8449581680390569140357),(1295,129208187396292),(1296,11879563398),(1297,129757876101283),(1298,255039224839774707326556250132),(1299,1108014716520554694),(1300,619044376439724661944037318790),(1301,1044961022799683717),(1302,1040457422299799716),(1303,120410818641989),(1304,1031443076219551949),(1305,1157531217576067100),(1306,311984466314865314643757482000),(1307,12080128025),(1308,884835),(1309,59380608049188),(1310,1040457422434017446),(1311,486445941139406884),(1312,8560320698774203957381),(1313,1130521718265848009),(1314,112711553024157),(1315,752158319288533062),(1316,1031441426414936227),(1317,1153051262549885121),(1318,382851052867067929),(1319,129757876101284),(1320,65893320078455522309865618),(1321,3579096243393221804052),(1322,486445941273698372),(1323,50583374045252),(1324,35738288889881),(1325,53330676506649),(1326,436895895246807060),(1327,50583374045204),(1328,4362559520),(1329,53330676416541),(1331,7933059316282608001171),(1332,1004422576154566802),(1333,9999654962),(1334,959382182504603698),(1335,60480052568134),(1336,9999704117),(1337,47830903496724),(1338,436899746758762521),(1339,869292046472691846),(1340,463926292795432998),(1341,47832916967449),(1342,29319771890910581945122861),(1343,3837377677628564643910),(1344,118761551708293),(1345,23575750736076182955098116),(1346,434212),(1347,67626139820052),(1348,53332018872340),(1349,31133492715770148257153028),(1350,6174711828),(1351,382835107532316680),(1352,1130529414847094932),(1353,671063284660772881),(1354,3837359656632313847816),(1355,32439150026777),(1356,135804183290052),(1357,3557081110),(1358,1941596),(1359,102816485245076),(1360,9445800448059164459184),(1361,1837526928123871308),(1362,8188076061),(1363,6510043165),(1364,8265100721706826399892),(1365,25390246441303525124358148),(1366,9408965504506401276067),(1367,1148545463832297670),(1368,713079154663467799570886598672),(1369,454910296507981849),(1370,118761551200325),(1371,213857293451268),(1372,7896044164966363897864),(1373,8523595838),(1374,53332421566534),(1375,842261101785809043),(1376,130300315967573),(1377,7785368267354646282403),(1378,842269898952695948),(1379,4095654622005155168302),(1380,71335183677961896250147016),(1381,9408708775136170582150),(1382,6174449684),(1383,837765198806908986),(1384,140203236565190),(1385,1040476),(1386,1062975421309100233),(1387,959382183109361805),(1388,47834460635158),(1389,67626139820100),(1390,6174711876),(1391,972894631258914949),(1392,1058473471150235812),(1393,129208187396260),(1394,15772459172),(1395,619026543492523177466085408902),(1396,463918596079820825),(1397,131406605836410),(1398,131404458352762),(1399,129757741613220),(1400,129757741613093),(1401,12819161138),(1402,9076798002144061104275),(1403,67077457846357),(1404,59379802611780),(1405,61963942288379895728021637),(1406,9408965512754617630815),(1407,5704687645),(1408,62871558931741159854276742),(1409,1153027620231053345),(1410,9445881510651823202480),(1411,9445881489759692783776),(1412,1153027619291398207),(1413,9371815289185559625786),(1414,1153052360249286801),(1415,6383294111765882896529),(1416,1126004372998037667),(1417,9445881511203122495678),(1418,391858252256108583),(1419,1008908577555357759),(1420,145687572529156),(1421,127558718357677),(1422,1071983720276877478),(1423,1148544912666878115),(1424,7969885235041178214486),(1425,3579091739247999885385),(1426,9408902454662783312048),(1427,218256615301124),(1428,38387305910397901178519568),(1429,8043699254927503499411),(1430,589330793883410858866835177606),(1431,1153051262348558512),(1432,9224480046622017118371),(1433,986391134744920196),(1434,1044961020786090148),(1435,1058471818326024355),(1436,414377898519330841),(1437,51682885648409),(1438,1153061708850094270),(1439,1058450378587521197),(1440,1071986469458567338),(1441,51682885672985),(1442,8781695141208057897161),(1443,48362825611697555146948629),(1444,42540468411944838201385421417229008919),(1445,9076856556085707235506),(1446,67103352950441143751065734),(1447,999919527893885082),(1448,584378428746742609997659922589),(1449,3286111874179291240596150509764612),(1450,9408902456312050704557),(1451,77078245480475383949738136),(1452,1008892082800541721),(1453,7969745628951496261682),(1454,9408902454662380519569),(1455,1148541614534426769),(1456,554626153516774707917492453380),(1457,138003206545556),(1458,1148541615004516551),(1459,1148547113166889158),(1460,70126147164364328548991108),(1461,14610226646838981910546),(1462,9445881521099733712991),(1463,14757827656764711682078),(1464,1126004372998103194),(1465,1053962173263855674),(1466,1053962173263740972),(1467,32038231518424479794610180),(1468,33549388792942766262992900),(1469,10134478907),(1470,9408852907918647320733),(1471,46732801359897),(1472,1053962173263904832),(1473,1053962173263806516),(1474,50583239565331),(1475,38387305919409498479771664),(1476,463926291855884326),(1477,3763460089245669244944),(1478,69825498636347),(1479,4362559536),(1480,1008892082800304153),(1481,32039854998555396720361488),(1482,1062976521022054601),(1483,869290396399935622),(1484,7822230220408129495172),(1485,14462598670296438546457),(1486,8523825231),(1487,69827175915551),(1488,105784551419031454325391380),(1489,99516876472364),(1490,490942942623146004),(1491,6510207008),(1492,619044377214654560520776073350),(1493,1062977069368344687),(1494,75566940577960761782386868),(1495,549473243359518746),(1496,34636696854548),(1497,8052418699641302172941567645597700),(1498,1765480878152605712),(1499,53330676416537),(1500,69219342083151319486726307),(1501,8264979050290590621721),(1502,9224358409844088791102),(1503,9224435015574619504751),(1504,3959676953),(1505,1013422629254963357),(1506,35738288906265),(1507,8560329678483788947592),(1508,8597214179225243263108),(1509,1062975419295498403),(1510,14610172622886114959385),(1511,4161232918),(1512,328780366661976081),(1513,1148542164492017842),(1515,425883413369146834369548369936),(1516,1062976521022021796),(1517,6510313551),(1518,1153051260469248145),(1519,999919528095211677),(1520,1157550457016320096),(1521,4990042282624419420395920449667224),(1522,6107603012),(1523,69827176546363),(1524,572024226845114394),(1525,58337054090504974547550261),(1526,30529029805962833669799940),(1527,1153061708850094302),(1528,3579091706258489786385),(1529,486447590608248900),(1530,572018182417276977),(1531,5704736797),(1532,815240603533221972),(1533,69825230233662),(1534,46733808017427),(1535,127008962420909),(1536,1144036915261628574),(1537,8188076117),(1538,1153061708313116735),(1539,8523522077),(1540,549500184615862322),(1541,53331616079897),(1542,69217681669002059599462444),(1543,745557),(1544,166075907614470545595552214958998074630162),(1545,1044961019779457187),(1546,3984965149814021595204),(1548,572024230268117079),(1549,69827176415297),(1550,8523595841),(1551,1022435876964696212),(1552,9408947486809692741830),(1553,70126147119328882098208916),(1554,959369537115160729),(1555,26374201348),(1556,1071986469256953937),(1557,32039744327098153717481476),(1558,572017631654559769),(1559,27203708975713964217704478),(1560,1112512817314111641),(1561,1013427026160492697),(1562,88520887820434),(1563,69823350874134),(1564,128654404575399),(1565,1126004372997906579),(1566,3557007379),(1567,6510092319),(1568,7859258841836089974932),(1569,118761551454356),(1570,534855084482621869633850294331),(1571,1108012517295702182),(1572,436896994557108244),(1573,4058752127208774099017),(1574,5704687641),(1575,109407715909654),(1576,51682885484569),(1577,959382182840967301),(1578,69826371108955),(1579,9224480051571229081778),(1580,4058752127208035762198),(1581,118761685950660),(1582,14647169698224553762867),(1583,51682885673030),(1584,74356907868128918665101461),(1585,1067461420562292834),(1586,499958389087551538),(1587,486445941139406916),(1588,118761551708181),(1589,53332622417945),(1590,4543735176414493671685367753015429),(1591,53332153114644),(1592,8707908163812835532964),(1593,117112082432069),(1594,314468809833471633321965903888),(1595,454906446874968093),(1596,193134666092882810383789850628),(1597,38387121451959413522022416),(1598,218256615178265),(1599,554002134774620228),(1600,32040113316027771239383056),(1601,1067479020399337635),(1602,32040113293504825300361264),(1603,14610298741271021862988),(1604,1783492529762345038),(1605,745501),(1606,794715),(1607,1112507869512106132),(1608,125909316518055),(1609,8264983616569360810080),(1610,14361993295),(1611,47830903496712),(1612,972894631594729629),(1613,47833453936665),(1614,193133457167108232850736095252),(1615,99517815881786),(1616,463918595274227737),(1617,972894631593680946),(1618,14462814860124271362078),(1619,463922444504735766),(1620,69218862373211118024933404),(1621,1941631),(1622,1153052360450842800),(1623,876589),(1624,4058752127208773902383),(1625,8052374135310934434733430491242500),(1626,1144052309028421790),(1627,59380608049220),(1628,106115354804276),(1629,15504023725),(1630,9408947490659057287334),(1631,1108014716520554662),(1632,129208120172745),(1633,91882088771732427979923472),(1634,1787984580960362514),(1635,887266307975061540),(1636,468429891147571236),(1637,14610172622886114959389),(1638,140203236540614),(1639,1062975418288971939),(1640,6778429485),(1641,468430992672432175),(1642,53329870954521),(1643,18112881628079162395642504784262766621),(1644,14610258206123582955552),(1645,3984965149813551693844),(1646,57181383073837),(1647,876645),(1648,59379802611732),(1649,1058442681066487971),(1650,1582183945549855294934464673742852),(1651,1126021967331369107),(1652,118760746303633),(1653,8523620381),(1655,9445881518899301408958),(1656,123709488275604),(1657,328791912003870725),(1658,959377234703130777),(1659,283744370790965256),(1660,7084364974254185283648),(1661,1148555360443310255),(1662,1188989886527569929),(1663,65289853518020814125973636),(1664,1148549307223376006),(1665,631424986976067842369496899746),(1666,1144013822228578430),(1667,572024229798092847),(1668,14646953510047129419780),(1669,1031438677367636101),(1670,124808865546388),(1671,1044961021926809733),(1672,53331682893849),(1673,7859155234852317593747),(1674,950359038251647110),(1675,8523726942),(1676,262473817026211141840735059986),(1677,3837359656632179630088),(1678,1783492529426800718),(1679,842259451914379404),(1680,436899746289295377),(1681,1108016365787996323),(1682,64383048409794454441328668),(1683,1022435876964417687),(1684,7859123712404174839860),(1685,1112518865903722660),(1686,53332018634777),(1687,1144042962843959422),(1688,3837377684774920298501),(1690,1108004270019068039),(1691,1058448728716058778),(1692,463926292661215268),(1693,76773689407023226968768638),(1694,125909249663177),(1695,628911625031406149845175746576),(1696,8523620437),(1697,32947139699609123483385893),(1698,130857454854279),(1699,140204578537530),(1700,71335183677956398759051412),(1701,1062977070777917636),(1702,999919527893885085),(1703,2109623164542386594285947847835656),(1704,986391133268639884),(1705,9445881513402212679855),(1706,9076770979996407218328),(1707,27490341003283),(1708,7248552013),(1709,6778789965),(1710,9224358429639325401245),(1711,986392784549593245),(1712,6899875013320668119180),(1713,69827176415279),(1714,1053962173263970376),(1715,140750441922720),(1716,486444290798067732),(1717,1031421082832502920),(1718,12818833502),(1719,32439150157850),(1720,9408965512754148131006),(1721,1153052362061488304),(1722,1148553157863235759),(1723,1031441424669900933),(1724,1941563),(1725,116004651442196),(1726,50583239335955),(1727,414377900465627161),(1728,972894630990520453),(1729,8523309094),(1730,7527046287531403542660),(1731,69825498636350),(1732,8412670144302153113621),(1733,1148544913740734662),(1734,9445881513402145833161),(1735,23576009044547406003380240),(1736,2550341651),(1737,81915294171144),(1738,8560320691627646886052),(1739,9224480048271284650147),(1740,6346382552037966684181),(1741,1053968771273293926),(1742,8634058123378244501636),(1743,8634058129976388632777),(1744,1053968221517553861),(1745,8080529691028858388612),(1746,1053965472738410592),(1747,1053962173935091798),(1748,5172633489680026594206960806281370),(1750,463922444504834121),(1751,70730720768154582065520804),(1752,77078282319927483605622948),(1753,3837341646082565283910),(1754,70730425507637967457575008),(1755,959382182841344148),(1756,9408947492308190380210),(1757,1148547113099509926),(1758,1148545463832068262),(1759,9445881518898898723006),(1760,1153061699789250623),(1761,619044377030187124733630783666),(1762,9408970009756571443397),(1764,1053967671761666148),(1765,25388696716619859502473220),(1766,783714856385847430),(1767,1053962173263577112),(1768,1144045712696983723),(1769,12818325536),(1771,1153061708313092311),(1772,8707894651364685750405),(1773,1148522371134759059),(1774,77078245480485829578776766),(1775,1148548761561784510),(1776,5192928283521803664847668568522886),(1777,9445881510651353235601),(1778,8671001163216125796516),(1779,941309501624598596),(1780,589330793883374830065117896774),(1781,140204578537635),(1782,574473397570472579474476384420),(1783,79792941346134117385961476),(1784,729669461565677652),(1785,38387896255756103330775116),(1786,64079451742694310860136532),(1787,572010484829167686),(1788,35737148063761),(1789,7379400247656378327068),(1790,237708063293524588113074257929),(1791,314473646016451012196487979058),(1792,3557138467),(1793,8449387998665067561094),(1794,69827176439873),(1795,3837386685926861209608),(1797,864790645331607616),(1798,122601385664537),(1799,237708063994631475549702422552),(1800,1008905833407463520),(1801,3837386691973973581859),(1802,47833453600787),(1803,1765480330611736622),(1804,7859218294043663564933),(1805,53332622581777),(1806,32946327961800136819097604),(1807,8449581680390435315910),(1808,69823350677529),(1809,8338730053320861573163),(1810,29017208250474767954706456),(1811,116004785676358),(1812,8634058127776761315525),(1813,7822320263809011974215),(1814,8449581680389965529241),(1815,314468205850267247214774861862),(1816,8412616112100734443564),(1817,779210707002622085),(1818,70126220825193096992505881),(1819,69520134439794206617665638),(1820,986391133470040212),(1821,137997233012798),(1822,15717290159701176636030980),(1823,125357748953229),(1824,67077390770268),(1825,61027056500783),(1826,3689546994568474542084),(1827,8043699253277296402579),(1828,75565907348601459046580370),(1829,8707908163812029923461),(1830,9445777926760881848493),(1831,553999935549767716),(1832,1044961019779457172),(1833,972895731306635314),(1834,1220661),(1835,14647102120587623063570),(1836,1787958192144269316),(1837,1112518865903722669),(1838,8560081978854546145413),(1839,116558500888628),(1840,436899744678412305),(1841,116561655931021),(1842,1324114368627269669),(1843,4095636605957378244654),(1844,116561118486625),(1845,905320293266129032),(1846,130299040931876),(1847,572000037992120373),(1848,1324114368627302439),(1849,468429893161033796),(1850,8043622684385975894163),(1851,842272647731642501),(1852,216058195787780),(1853,3556933651),(1854,5704687635),(1855,125357748199527),(1856,7859128216003466666008),(1857,7859042644861767557144),(1858,1053968221383336084),(1859,887299847174111366),(1860,1031443076219084933),(1861,69218973125754595333841030),(1862,564561111473924030507882152068),(1863,6899897530218219479124),(1864,51133398310982),(1865,51683154124822),(1866,7969952822022750052486),(1867,64381978345502597952192540),(1868,7969952822024025161862),(1869,8265100700813488201824),(1870,38387121366377276102647828),(1871,1144013269855019033),(1872,118761685950533),(1873,959354692097376389),(1874,490951190235635782),(1875,9261319493223376789691),(1876,8265100711259184210016),(1877,70730720768154582065520845),(1878,11207688214),(1879,1837528577391312941),(1880,38386936952996779717402652),(1881,15053034109838933213229),(1882,959369537115160733),(1883,1053968221181878363),(1885,304565289777510563246548074500),(1886,896319142197739652),(1887,47832917041177),(1888,1067482316853887130),(1889,3837283095438648614929),(1890,8523418197930777419910),(1891,569518312055557765267955957804),(1892,69218973125754596474896518),(1893,31132717826402866304253956),(1894,89070643503128),(1895,1787975784867405842),(1896,69520134489333801914761318),(1897,6778749005),(1898,572024227046481959),(1899,99517749026964),(1900,8338730058269066559651),(1901,99517749108884),(1902,2109620689871418346621656369348612),(1903,1040463),(1904,3726625151741696655376),(1905,1787958192144326660),(1906,6174646317),(1907,267424368257533037314429886468),(1908,5704884269),(1909,77078245480478680806457478),(1910,1783483733065187404),(1912,135803981824148),(1913,71335257464938191491080356),(1914,125908377215149),(1915,122602056458257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd4532c0bb0d9d 0x126c3b28c2f0e92 0x253c309835b04d6 0x34c00d8a0b0452) (w 0x178c5a481450282 0x16542e487b908f6 0x1b9434186950d22 0x1c0c19d87310e66)) (q (w 0xe441c9839b1776 0xf4c1e782ff0606 0x8a614a84d30dd2 0x2d2675a8abf1c21) (w 0x2e44110888d0226 0x8a611481cf03d2 0x213c70d870316d9 0x2edc1c883930f3e))) (q (q (w 0x2db642f88571262 0x8a626f86e90452 0x23d43178ec511ed 0x1c0c19d86e51d92) (w 0x2f5626986e91a6a 0x3842114c1d50451 0x24ea60bceb51bb6 0x1e7a49dc87711a6)) (q (w 0xf4c181893b174e 0x21dc4698d8e9277 0xe6c49d81e503d2 0x27445e6493b852a) (w 0x24c41e7887711a6 0x2db449dc93b052a 0x8a60ea82290dd2 0xb125b6c1e51bf1)))) (q (q (q (w 0x279a676c8ed0246 0x363e0f48d33974e 0x33b25e2c39b1789 0x2f1414a8b6d1b1e) (w 0x48c0f4827a99db 0x33b442b885d10be 0x75438a822919db 0xcec76286e483ab)) (q (w 0x1ba42698d350e06 0x2f566998bd48453 0x1e624f80790d19 0x178c2118bd50c25) (w 0x17244ba8229082a 0x1c0c269833b0dca 0x2f1465780790dd2 0x8a638a8b6d052a))) (q (q (w 0x8a408d8c690281 0x235c4f3422989a6 0x18d42f185d711ea 0x22ec4f34bd58c66) (w 0x38441ac49e79186 0x6c0698b610166 0xd8413581450282 0x2cb25b0c33b0c2a)) (q (w 0x28a43dc82751416 0x18fc58f8b670c4a 0x17244058b610bc6 0x1c0c269833b0dca) (w 0x34cc37483931776 0x148c39285950b36 0x178e14a84d30dd2 0x1ba42888d710845))))) (q (q (q (q (w 0x198434c82ae8e4b 0x14541c78739045e 0x2f5439285e305c2 0x1e4114852713ce) (w 0x2eec381833b0dca 0x1c5409b83d305fe 0x2db439d84d30dd2 0xe446578bc5052a)) (q (w 0x305c58b42298726 0xe4411481e91722 0x2d2444642298e76 0xf3c08981cf0442) (w 0x1cec114893116b2 0x137c0ea873b1276 0x178e24285f08453 0x268429185270e49))) (q (q (w 0x213c70d87030ae2 0xe441c9879f0236 0x7a41e9893104f6 0x8a442b873b10be) (w 0x137c26986e903aa 0x1c5439d8cec8453 0x3262114c1d50452 0x33da13dc4d30a4a)) (q (w 0x18cc30b480b8352 0xae4487493b882e 0xddc0d283cd05b2 0x5fa15cc6f70e1a) (w 0x15520bfc4d709aa 0x1bfc62b49a18e02 0x282e336871293cf 0x2cb63f6862f0fbd)))) (q (q (q (w 0x2d2666f8caf10c1 0x1b925b0c25307cd 0x2db627e8db91b8a 0x218a5b0c26716c1) (w 0x36a25ddc8611322 0x2f563818c3b02da 0x1bcc0db809f12f5 0x31ac2d98ba70902)) (q (w 0xb7464587130e1e 0x305e0f48567176e 0x1c3c24086f312f5 0x6dc5d385b30e26) (w 0x1b3a62bc1e90b5a 0x6c07c80bb0172 0x393205cc141028a 0x40c54f4c698c8a))) (q (q (w 0x34608080d09933 0xe22676ccaf1911 0x176415982af05e6 0x19dc00a42b38db2) (w 0x1b9c65e42f38cfe 0x1c7267bc63f197b 0xb961d4837705ca 0x6821d4c2ab070d)) (q (w 0x19c3e5833b18da 0x343430047cb8fba 0x2e5c14d83b298db 0x1c4c2b287bc9a1b) (w 0x204a6d4ccaf1a67 0x6c438f4dab9d6a 0x388a0d8c3ab06f2 0xccc1b1837704d2)))))) (q (q (q (q (q (w 0x122475286708757 0x37f26dcc70d0e1e 0x18d43f04dc58352 0x37562bc850e9b8f) (w 0x134c372833d1d31 0x2fd41e64df98dd6 0x2fd63788abb0e3a 0x1b926fec2cb1029)) (q (w 0x12fc35f4e098e0a 0x388e3798e409c23 0x2d0a720c7051d4d 0x3141c44e4d8af2) (w 0x3a9e1c889ae9d4b 0x326c62c8dc10a1d 0x190c6384dc18246 0x1446288842098e3))) (q (q (w 0x51275cc0e31891 0x329a764c04903ce 0x1bdc3674eef8ae2 0x2f9e37d8be69df3) (w 0x31e2622c3a71889 0x9341f24efb8046 0x3a2c3238e2d1456 0x3bfe4bf83849dfb)) (q (w 0x367234ec6ff0d39 0x30d26cec40507fa 0x2de261ac1490186 0x280438e80b5042e) (w 0xe9c500c9f91b06 0x28025bcc2e50046 0x4a2500c2e50046 0x4a61b383630366)))) (q (q (q (w 0x8601080b51249 0x13346158d191ce5 0x39ce3678d31099e 0x4b626d812d0a3d) (w 0x392a534c55314d1 0x303c3de4e4b8c8e 0x335a780ccaf1dd2 0x19b438786f31916)) (q (w 0x150c3674cd78e26 0x12243df85eb1e07 0xcb44dc8cdf0e1a 0xcb45bf8f058dee) (w 0x278e73e89e29e0f 0x1b3a73dc0d71cf5 0x5b45734f098c9e 0x1b9c4f34ae78686))) (q (q (w 0x13f4223865a9e17 0x105c6e0444789f2 0x91c765465b8c66 0x172c50885f1004e) (w 0xe7473742478c5e 0x347466287849b83 0x39be46d8dc08f0b 0x216263eccc518f9)) (q (w 0xcac4908efb0272 0x1c3c759870c90b3 0x135c5dc83e69d67 0x320c5e54bb98dbe) (w 0x19cc33c800c9df7 0x1c1c3828d9a9e1b 0x3c4601687209e1f 0x1bbc48c4f1389c2))))) (q (q (q (q (w 0x3c544a385fc9e2b 0x3c5619686450db2 0x3c3c32286d91d55 0x3c5444887070e0a) (w 0x23dc5e188489e2b 0x249448d8c890abe 0xd4c19783310482 0x236c27e80d3069a)) (q (w 0x218c333847b0db6 0x3c5447d870d0cda 0xb5223dc6ef0e1e 0xfac2488cc90466) (w 0x19b4431831908f6 0x1bbc316870d0cca 0x374223dcf1511f6 0x1b0435d8e8d0e46))) (q (q (w 0x218c66483190466 0x231c31a870d0cda 0x123c2458d9d0816 0x23ec377880f07d6) (w 0x102e236846b1e2a 0x1b6c1a980d309f9 0x11ac4078d9d1787 0x331c5e14e8d88da)) (q (w 0x23ec74688c70c6a 0x34340ce4bc39e2a 0x3c4c5e188e8998f 0x34c74e4bc3914a) (w 0x23ec5e1840b09fa 0x3c4c474847b1e2a 0x1c0c47f86db11b6 0xe745fa440b914a)))) (q (q (q (w 0x2f0e0338ea288f7 0x20b2746c36f1059 0x44c08388e9005a 0x3a8e0c5834c9d3b) (w 0x3c5e19981a5150a 0xb6c04d80931ce1 0xf3c1b18377034a 0x1bdc1c98333171e)) (q (w 0x62a0d2c8db0127 0x3c661c98e71987e 0x2ee260bcc171251 0x23a2279c4d509e6) (w 0x19b465b47218e42 0x3c6e08a87ec9773 0x1cc253ac56314e9 0xeb43434f1d8dd2))) (q (q (w 0x1f043b187470b0e 0x7c23e83f70f5a 0x29d421880990242 0x266c2ab8a870b5a) (w 0x158c07281470282 0x22441db88fe87ef 0x502218c6f70de2 0x240a2abc12103a2)) (q (w 0x4840a08bb10356 0x12ec2978e1e8ac7 0x1ad458185b08d0f 0x1af439a85710952) (w 0xf845cb86990d72 0x16cc0f3876c8d6b 0x15f42568ac70aca 0x1a2e34587eb0aea))))))) (q (q (q (q (q (q (w 0x1c2a3e0c6fb12f9 0x3a323f5c6f50ab2 0x694448497d805a 0x29d61b588a51337) (w 0x1c4a4f9c64313e5 0x2c4478d4a878ac2 0x8a412a8edb1932 0xe441ce88ff0e06)) (q (w 0xdbc41681dd079e 0xdac4528a750676 0x2c0c4be88e89607 0x23fa4bec36b114a) (w 0x3b6c1148b0388f6 0x229474e833b105a 0x29d44be884906d6 0xbc6c2497d86de))) (q (q (w 0xbe2358d5102e2 0x1c4a53ac26913f5 0x303c3798add1a86 0xe642418c030ac2) (w 0xd3406f8a850316 0x21ec61f832b11b6 0x19d46cd4d4392fa 0x1964746c2d50cfa)) (q (w 0x4244078d51032e 0x3b1c4f48da29d3b 0x203c033806300d2 0x251c74e4da390c6) (w 0x25f443d88631b46 0x25f444d887a9d3b 0x25f4542887a9d8f 0x199429f8da89e37)))) (q (q (q (w 0x17fc2fe87951b42 0x1fb41b385db04de 0xd3424180b3016a 0x8d43228ae31a1e) (w 0x21ec19588db1e36 0x334447d4f1b92fa 0xa547638f1b1e3f 0x21ec61f832b1d3a)) (q (w 0x22446a188e912fa 0x35447464d43834a 0x35c24188631b46 0xe6417f823301a6) (w 0x24c45db834b069a 0xcac46d8d43105a 0x22444be887b187e 0x322c02e4483834a))) (q (q (w 0x78c4948567187a 0x694241884914c6 0x25f443d8c3f11b6 0x39bc43d405d91fe) (w 0x339202ec05d12fa 0xf4c0d98097003a 0x7a40a08147079e 0x6961a6832f06a6)) (q (w 0x21ec66a83711059 0x120e02e88a512fa 0x1412672c13f1059 0x1ad2282c4030a66) (w 0x2244332873d1596 0x26e438988ff0862 0x22944078ad30e1e 0xc8c35a4acb80ba))))) (q (q (q (q (w 0x1ad602e88a5101e 0xcac4488c110e19 0x1ad41c883b70862 0x212402e88a511b6) (w 0x10c64be887b1cf6 0x1ef44638cf31dc5 0x169c32688e10ce2 0x361c55d871d11e2)) (q (w 0x23ec4be887b11b6 0x1ad637885590aca 0x282608c9d119d9 0x1d4c02f8049060a) (w 0x33cc5d987610f42 0x169447888e1118e 0x345c60c82d70afa 0x193432781cf172e))) (q (q (w 0x30444318671127e 0x1bc450786b50722 0x236c407843111fe 0x25f443d8e7b09c2) (w 0x20b456585590aca 0x229447d84831092 0xcb41bd405f80ba 0x368408883568863)) (q (w 0xb2c61d8d4d0fda 0x1dfc0b084311122 0x134c4638cf31766 0x15f42d388f111c2) (w 0x194468b8c190ae2 0xe44325864d0c9e 0x304435a88630ce2 0x1cf447f86f1141e)))) (q (q (q (w 0x13842d188db00be 0x15642b28f151cf6 0x20b44be887b1596 0x2294241884911f6) (w 0x27446d4405f80ba 0x17c332867b10c6 0x21ec46d8acb0ab2 0x23ec241884912fa)) (q (w 0xdc4452405f905a 0x17c3b0c05d0d6b 0x20e43a6889080bf 0x203c0ff8d4111fe) (w 0x20b202ec05d114a 0x17c474805d1a5a 0x25f443d84831092 0xa6c0c882d280bb))) (q (q (w 0x1e1202fcb971a1a 0x3aec565477f9cf6 0x35c4928d1d19be 0xd2c1a682410472) (w 0x120c4248761105a 0x21ec195805d11b6 0x273c6f0405d92fa 0x2f0c71b44838dd2)) (q (w 0x3a2a3b0c2cb0336 0x41476847858a66 0x63c68648a581f6 0x2b2e66287bc918f) (w 0xd4a5d9ce591e01 0x280e0798a03004e 0x38b2676c1711b09 0x9c1a84d438a66)))))) (q (q (q (q (q (w 0x10e21a8c3fb004a 0x1bec50043fb812a 0x2de637d8b789403 0x90448d855f1599) (w 0x39ec1a68353065e 0x378607186670cd6 0x20b44be8c4d10f5 0x23dc40787c29c5b)) (q (w 0x29cc47847c380ba 0x212439a80e30b1e 0x73c49e82070d32 0x21ec416880f0f86) (w 0x17447b874112fa 0x1d5453d88f08f87 0x20b43e183910656 0x38b4474897d10f6))) (q (q (w 0x1f0e02e88f70e82 0xe44416897d1219 0x2014448482d91e2 0x14942e384c1135a) (w 0x23fc4078391105a 0x38b447487410f86 0x1d046b3805d11ee 0x21ea3e1c05d11ee)) (q (w 0x81c424897d19ca 0xdcc02e88f70f86 0xc346a947c392fa 0x21ec57f88e8900b) (w 0x82450a482d92fa 0x23a65fa88fe9123 0x203c486c39113d2 0x1f0c2988891127b)))) (q (q (q (w 0x1fb2448c05d11ee 0xe1437180cf1502 0x203c4ad829b070e 0x1f0c02e88f70a62) (w 0x14c444885c11622 0x20b43e1805d11ee 0x3bfa448c8491e1e 0x28566cd8b2b0546)) (q (w 0x22d42a9838b0119 0x17447b880f142a 0x203c260890d0717 0x2124416805d11ee) (w 0x8242e348b59122 0x23dc298893d121b 0xe2a49ec7c300ba 0x224445a893d121a))) (q (q (w 0x17447b882d0a62 0x23da1c5c8490f86 0xe2c581805d0e76 0x3a244b087ec8717) (w 0x1f0c02e88f70a62 0x22d60858ade9123 0x256c046805502a9 0xe1c1c4829b0196)) (q (w 0x1fb407e88b70686 0x14c42058b11116a 0x23dc4be887b101e 0x20b41e487c300ba) (w 0x82425b87268197 0x20b429888e913d2 0x203c1c580cb0722 0x21243e1805d11ee))))) (q (q (q (q (w 0x8242988b5e8197 0x27a402e88f70f86 0x203c1c88bf511fe 0x1acc35885fc8717) (w 0x25fc4ad85c10b7e 0xe1c1c48227054a 0x22444b083410bb6 0x23dc298880f1e2a)) (q (w 0x21ec1c587c300ba 0x25f443d8f1f12fa 0xe22065c0cb10c6 0xe2e009834112fe) (w 0xe1c1c2834312fd 0x1cc4399838b0cbe 0x32c416438b8e06 0x15b448d40cb9092))) (q (q (w 0x3b406d8cd70472 0x337c6458921150a 0x368c45281a08817 0x32c1008cd110c6) (w 0x17447b897d10f6 0x65c70144b78f86 0x218c6d188a504b2 0x1ae2358c7c3101e)) (q (w 0x1cec5108b5d1a02 0x1b54485872e8d67 0x19e46cd8b7d0b16 0x1cec381880f0ce6) (w 0x2422393c05d11ee 0x34ac095838f04be 0x5a477581cd0dae 0x21c03e83bf0b26)))) (q (q (q (w 0x1ac415b87270d66 0x1c0c25b88fb0c8a 0x1f0c0658201101e 0x3ac2095c05d11ee) (w 0x2d04341871b0afe 0x13545d486730556 0x33c427c896111e2 0x236c40788910812)) (q (w 0x30c427086f10302 0x14c45b184ff1866 0x1c84084876110c6 0x80409b812b11fe) (w 0x32c02e88f70f86 0xaac4dd88fa8557 0x1c84084876110c6 0x32c100812b11fe))) (q (q (w 0x1f0c09b805d11ee 0x3cc06f8bb280bb 0x1744cd40cb869a 0x4ae73e8bb280bb) (w 0x1763e1805d0d69 0x3972155c0c514d1 0x474060404f809e 0x1e94492877d01ae)) (q (w 0x1fd2060c3b10f4e 0x44003800f1e22 0x12de26a8478871f 0x2032358ccc51019) (w 0x24843fc46b39376 0xaf4069810d0d6b 0x1c9e05a850a8e43 0x20c2ce84d51945)))))))) (q (q (q (q (q (q (q (w 0x1c863fc832b0e42 0x1b5439986a50e71 0xe4414584f90e06 0x3c641e782ff159e) (w 0x200c0ff880707a6 0x214041807b007e 0x44003800f0032 0x34c0aa81cf0e42)) (q (w 0xd2c119803b007a 0x842352c7f90656 0x20c03d86a506e2 0xec01e80d302aa) (w 0x8463fc832b069a 0x1f9c08481ff02a9 0x844408812719d6 0x3c00c803b007a))) (q (q (w 0x8461b78011000e 0xf452f8b210b59 0xdbc35a46a58082 0x1d862b080188e43) (w 0x3c00382110fea 0x319415f47a58022 0x1743fb8a8b0c26 0x20343228ad11636)) (q (w 0x20041f7842f0852 0x15cc1f5847d089e 0x201c09384c714ae 0x1f9c28d81ff1012) (w 0x3cc07885710952 0x2e1435285ad0b66 0x200c01e81cf0f4a 0xcac00c80410076)))) (q (q (q (w 0x8443fa836f0ff2 0x846008800f000e 0x8440aa80d30e41 0x502108c03b007a) (w 0x294a217c12103ae 0x2d4a227cb430246 0x1fe448f801d042e 0xd9c17384f917f2)) (q (w 0x240c26286cd099e 0x262c04a85a70a16 0x113c0a181410fce 0x3c0918c490ac6) (w 0x20c03d8011000e 0xe444a146a5810a 0x2b3c3688bbd0e43 0x20c03d80850f82))) (q (q (w 0x2b3c3908aba8f4b 0x1ba440887570f82 0x214041807b12ea 0x10401e851b0ae2) (w 0x1f0e2b087f48e43 0x1c00780190e42 0x1cf439947218022 0x142c2bc87db0fdb)) (q (w 0x15844c584f9098a 0x1ec0088007001e 0x64416c0850106 0x20240088007001e) (w 0x84c041859d0722 0x1a94069812300f6 0x1c00780191012 0x84476687210106))))) (q (q (q (q (w 0x124423c48498022 0x1f6c39c86910342 0x262c40384ff073a 0x159c2b0882d0fce) (w 0x21241c8808500f6 0x1a9406980830b3a 0x3b3439088090246 0x1c00780190422)) (q (w 0x269c3e1482d8022 0x202435280d3105a 0x641088ecd0e42 0x20b60088007001e) (w 0x1c0078b630f85 0x3c3b048498022 0x3e23b0c011000e 0x1d3c3ba87610ace))) (q (q (w 0xcdc2d381450036 0x29ec62888b1066a 0x3c00c88090246 0x1f0a3b0c011000e) (w 0x1d8441686d509f2 0x202435280d31092 0x1c00780190e42 0x1a9600882111d9a)) (q (w 0xb4390c36b0ff9 0x297c07587f90ec3 0x441088ecd0d4a 0x20b64d3817c8f87) (w 0x2032424c41700b9 0x351421484a10c6e 0x184440784ad1716 0x1b142668c190d06)))) (q (q (q (w 0x25ac2d5850b03ce 0xb9c2bc8dd5075e 0x22c4091832b06ce 0xfc4e9862a8943) (w 0x262c34a86e70082 0x1ec04280830f86 0xdac3fc84a10fb6 0x84476686a50ffa)) (q (w 0x44003800f0032 0xd3e073834e899b 0x20040608453101a 0x142c20b857b0ae6) (w 0xb9c020803b120e 0xcac1b3826b1162 0x6c49240c18246 0x79c3d38141028a))) (q (q (w 0x114e4018a350762 0x114c0db81d70b59 0x3ae44dc80c1099e 0x1284266805d04d6) (w 0xcac458836705ce 0x643fe836b0ff2 0x48c3528007001e 0x262c00882111d9a)) (q (w 0x1ec04280830f86 0x12861cc8c568183 0x39e41e882db0ec9 0x15cc04c84a106d2) (w 0x5142d685b30036 0x3040f489050282 0x3c00c88030246 0x441088ecd000e)))))) (q (q (q (q (q (w 0x1d5c0cd40c18d4a 0x12860f4872087a3 0xf428d85710b5a 0x84476686a50082) (w 0x1c00780110032 0x1fd42628d7e899b 0xf400789750a3e 0x15ce0208011000e)) (q (w 0x1fe42b986e907a1 0x73c0ef87e7099a 0x202428d85710b5a 0x64020803d0182) (w 0x8447668007001e 0x1ad2060c6a50022 0x2fe43f344cd81a6 0x1c0078c4914be))) (q (q (w 0x1fd22b9c0d30022 0x3c4ba8c611af6 0x1040088007007a 0x1e9427547c381a6) (w 0x2fe440887570b3e 0x77c3e187e70dd2 0x202428d85710b5a 0xf406984cd0ae6)) (q (w 0x3c00c80830082 0x441088ecd000e 0x2e3444042118d4a 0x3c37f87051022) (w 0x302266c011000e 0xff427e40c18422 0x84636d870108f2 0x1742b9c61106cd)))) (q (q (q (w 0x1a0c28584430d9a 0x204460c85791baa 0x1b4437784cd0422 0x846091803f0db2) (w 0x1a0c40786411a89 0x1b141b38c190c22 0x15e46ea850b0d9a 0x112427e44438246)) (q (w 0x203c224c6951a8a 0x9c2f844cd8182 0x79c5f846a59422 0x202c00d86f88eaf) (w 0x1c843fc46f99762 0x50448f87a583d2 0x1e923e1c01b003a 0x1f0c0a1814501ce))) (q (q (w 0x9ac3ab86f916a6 0x110c3ed8427099a 0x44003800f0032 0xd9c17384cf098a) (w 0x13363668a7b0246 0x7a42d389b90761 0x200c17387690f52 0x51400d804c8df3)) (q (w 0x1d8c3ac86f90282 0x302026c2e71006 0x122461544498892 0x100c4068a0d0be2) (w 0x200c62c84fd07d6 0x13f23d2c6c9098a 0x1e9459687a98806 0x16cc224805d04d6))))) (q (q (q (q (w 0x5040a2801b0132 0x15ec281804d03ce 0x1b3453d8367099a 0x1f6c2138123098a) (w 0x1c00780190886 0x8a4403404d8022 0x2c6c19587f906d6 0x2cb4305840306ce)) (q (w 0x44003800f0c5a 0x12cc25b44498c0a 0x11441ab84fd0ce6 0x10401d84030c8e) (w 0x304280853b0a6e 0x1ccc3548738896f 0x10401d84511de2 0xfac38485f0899b))) (q (q (w 0x2642d98649099a 0xd6c4a986cf03ce 0xe44213880305ce 0x2e6c4ef435b8b96) (w 0x309c1758b5308a6 0x253c19a83370666 0x20343e1835b06ce 0x1f6c4018449096e)) (q (w 0x15c448382110886 0x14dc026850b0af6 0x48c06085010a76 0x1c00780191d9a) (w 0x1b9c6b8435b8022 0x1f6c1c8835b101e 0x142c2b882110886 0x140429d8537009a)))) (q (q (q (w 0x6476681230182 0x8460088007001e 0x9b440786411b79 0x2e21adc041007e) (w 0x2643ba85b30ace 0x1f0c5a9874f03ce 0x1b2c19a833706b6 0x29ec45883690d8e)) (q (w 0x110c3ed84e10422 0x14dc026850b0af6 0x48c06085010a76 0x1c00780191d9a) (w 0xdac3fc40998022 0x8421adc8b10423 0x1be41b344498656 0x15ec091835b0892))) (q (q (w 0x5140f487fd03ce 0x48c026850b0132 0x140429d84430a6e 0x3c00c8ecd0182) (w 0x1ad2026c011000e 0x34c62487e717f2 0x140429b84e1009a 0x304003800f0032)) (q (w 0x247a026c0111d9a 0x1e1c558814319fa 0x200c3b187590ed2 0x109c29387f50422) (w 0x1ff402688090182 0x79c0eb82e703d2 0x1c00780191d9a 0x128400c40998022))))))) (q (q (q (q (q (q (w 0x1c00780110423 0x10e42d48a3486b7 0x20341e886350e2a 0x25343758c470a46) (w 0x35c5a9826b101e 0xf40a180d301ce 0x73c020803f1006 0x1f9c0f481d703ce)) (q (w 0x1fe440484d303be 0xb9c060853d06b6 0xd9c04c8801009a 0x3c00c8ecd06ca) (w 0x248204cc011000e 0xd6c3fc8099027a 0x248204cc0111d9a 0x3b3404c835b8272))) (q (q (w 0xc8c14540998022 0xf4601f803b0c92 0x3b34003800f0421 0x26604c87f90022) (w 0x84613185d91bc9 0x1f6c6a386e916ad 0x1c007839d0726 0x110e23580410022)) (q (w 0x18d4224c25d1019 0x201c22183ce88a7 0x44003800f06d6 0x110e02688090132) (w 0x203425bc66d1421 0x1bac02e825d1746 0x1122266c233001e 0x1f9a224c2331322)))) (q (q (q (w 0x18ac63586e112a2 0x148c2b8859f0d2a 0x10401f803d0dd6 0x1c00780190106) (w 0x289229bc4d30022 0xd6440880d3073a 0x15ee40186d70dd2 0x1f9c0898eb514a1)) (q (w 0x15ec291857118d6 0x10401e853700ba 0x1c00780190106 0x26476684d30022) (w 0x202406085271002 0x1c4038443009a 0xdac1098011001e 0x1b2221c08300f6))) (q (q (w 0x2aa42488e3f04c6 0x31ac3f381130342 0xf426685230ae2 0x1c00780190082) (w 0x149c26980111d9a 0x84c02688090182 0x110c109c08300f6 0x251c3fc444386d6)) (q (w 0x19ec35844cd8886 0x1bcc2b287d30f7a 0x1fac38687131dce 0x44003800f0cca) (w 0x35aa29bce7b1006 0x1ef4662880d0632 0x3b9c37985650fa6 0x3c3f5870d0e26))))) (q (q (q (q (w 0xec4018011000e 0x1d3a2bdce7b007e 0x18cc3b5861504d6 0x193c326805d0d9e) (w 0x1dfc4068671149e 0x200c2b285590e12 0x148a2d4ce7b09c2 0x2b4c2b887db0dd2)) (q (w 0x1c01e800f0b5a 0x16a2305c0410022 0x15ec30587091822 0x64401834b0a6e) (w 0x33cc2698007001e 0x149c40084430ff2 0x3b3402688090182 0x26626680990022))) (q (q (w 0x3b3404c87610fe9 0x110e0088007001e 0xb43fe823307a1 0x110c3fc80eb123e) (w 0x3c04c87f50a7a 0x4476680c1000e 0x1fe43b08ecc8133 0xf4600880990656)) (q (w 0x943f384491d69 0x44003800f01c2 0xfac22483588887 0x1fe419480d31552) (w 0x1bac02e80990656 0x15c401e84d30a46 0xf444c585270082 0x30403d80850106)))) (q (q (q (w 0x2d4a266c04d1012 0x11c024871d0d12 0x3c0a0814706ba 0xcd43638011000e) (w 0x17426684a1066e 0x149c29188010dd6 0x15f41e8898b09a6 0x64020803d0ae2)) (q (w 0x3b340608007001e 0x1fe402688090022 0x1ec04280990656 0x149c4c543d18106) (w 0x11c00f880109da 0x214041807b0286 0x114c2248d4e8943 0x1f9c2938eb51002))) (q (q (w 0x6c07080251316 0x1d5c5a984a101d2 0x358c38f83af06ba 0x1c007801907a2) (w 0x20240088ecd0182 0xcd436686c7009a 0x2b3c19587f9066e 0x1ec04280990666)) (q (w 0x17d4406401b8106 0x203c75a85d708a6 0x8c01284430fce 0x44003800f01c2) (w 0x1dd463580f881c3 0x1b942b880e10e9e 0x14f427084d30a46 0x64020803d1002)))))) (q (q (q (q (q (w 0x1b2c1948ecd0182 0xcac3fc8337066a 0x1c0c02688090dd2 0x1c007801b0fb6) (w 0x2641998acf0022 0x386041807b010a 0x3842938c030fe9 0x202436380c10032)) (q (w 0x44003800f009a 0x84c75a40e18132 0x148c2b88c6b0fce 0x1f6c374803d09a6) (w 0x262c020804d1012 0x1b3400d80e11512 0x1c00780191d9a 0x2b3c19587f90022))) (q (q (w 0x1ec04280990666 0xcac3fc836b0106 0x1361b7801b8132 0x18b421c863f1091) (w 0x1e7c14584af012e 0xfc01d880305fe 0xd9c20b826e8133 0x3dc00180b51c2a)) (q (w 0x1d943a987710f2a 0x2641e98a6303d6 0x62c11980230732 0x4dc401834d0696) (w 0xcac299880109c2 0x14a44048807120a 0x1343fc80c10036 0x44003800f0032)))) (q (q (q (w 0x1a40b88478809b 0x6a04cc1a10336 0x1fe2026c04d06e2 0x39c41a540c186da) (w 0x201c401832b069a 0x386008800f000e 0x13ac27480251c79 0x3e63668335066e)) (q (w 0x2d407a879d0ee9 0x158454681371006 0x1fd42b08adc81eb 0x1c0078019009a) (w 0x9454642138022 0x3e41b2821301ea 0x158400d813701c2 0x3c00c804d0fea))) (q (q (w 0x3982070c011000e 0x121c642897b0796 0x300c60787130de6 0x3841cc839b0426) (w 0x1fd42b08803100e 0x1c0078019009a 0x38600d83710022 0x6c0c3836f0ff1)) (q (w 0x1343fa801901c2 0x6e008800f000e 0x1364ac836d0fe5 0x140427087990035) (w 0x447668b430ae2 0xd1c06082070e82 0x3c008804d0fce 0x1fca026c01b000e))))) (q (q (q (q (w 0x201c01680c186de 0x440078007009a 0x163c1c78810809b 0xb43f9852d0a36) (w 0x138402688090e42 0x13600d8041007a 0x146c070c5711839 0x1ba44088041007a)) (q (w 0x262c29284d31a6a 0x1ec0428083009a 0x2c2c4a140f58036 0x3d43fe87c1159e) (w 0x1ba42b8897f1022 0x134c2928d350a36 0x10401e800f04f6 0x20c026898b0036))) (q (q (w 0x204207ac07b010a 0x1fdc114825d0d66 0x445fc89511db6 0x1ec04280831316) (w 0x3b6c16287f681f3 0xb740698097073a 0x5040a283cf178a 0x3e43f381dd07a6)) (q (w 0x327c2d18011001e 0x2024091892f000e 0x6c026872101ea 0x20c007882c809b) (w 0x13602680c081eb 0x73c1058a61100d 0xd3429880d302aa 0xf40078a970fe6)))) (q (q (q (w 0x6c01d8011000e 0x30602687f90656 0x3e601d803d13b1 0x1cfc2e08a690335) (w 0x27e43fe87db040e 0x3e47668123125e 0x3043f389db1012 0x1c00780111102)) (q (w 0x175c77942138036 0x1b9c332880d19de 0x1c341198f051b76 0x196c37b8923101e) (w 0x1ff41c887db0e7e 0x48c49788b113f2 0x149476688011012 0xfc40185310a5e))) (q (q (w 0x1fe400d85a30082 0x4406084e1009a 0x84a060c007001e 0x1343fc80c11caa) (w 0x44003800f1102 0x31341b887f28183 0x1fd402687f90427 0x4400780070182)) (q (w 0x9ee0d383ce8183 0x248c49a818b0c52 0x1343fc88030726 0x44003800f1102) (w 0xb1406087fc858b 0x1fcc29889a48183 0xf407880e31316 0x214041807b0076))))))))) (q (q (q (q (q (q (q (q (w 0x14c407c42c581a6 0xe446218386871f 0x11e403688b10546 0x2d8c4ed84911012) (w 0x5c40d0807b09fe 0xe3c76682070336 0x1c00782c50fce 0x27aa1e8c01101a6)) (q (w 0x20244588391040e 0x3b3406083d10a4a 0x1ff416287e7071e 0xd340698007001e) (w 0x1fe4008801b0656 0x2a441c34443809a 0x124440682af115e 0x1fdc036894508da))) (q (q (w 0x202445883910886 0xe3c76683d10a4a 0x34c042807b0342 0xd3416287e7040e) (w 0x6c02687f90656 0x1ff4003800f0022 0x84c3fa42c58182 0x44003800f058a)) (q (w 0x84e3fe804d0ff2 0x3e2162c55b12b9 0xe2207cc5310212 0xe4407a87031886) (w 0x14c40aa81cf079e 0x38c3ed898b0fe6 0xd346e08aff01a6 0x1c01e800f0fce)))) (q (q (q (w 0x1ec01d88030022 0xcac00d80850106 0x84c060804d0ff2 0x3d607c83728077) (w 0x32cc30c87e50d19 0x105c3198ad906c2 0x1fd462689f71002 0x3c1e7839901ea)) (q (w 0xf2400d8011000e 0x34c01d81810426 0xcac1a6834b0046 0x10e207ac04d0ff2) (w 0x62c1cc8dc51c4a 0x36b420b86330356 0x200c62689f71002 0x604109801b0b46))) (q (q (w 0xd34069834b0076 0xf4602687f90656 0x2f140f2839910b1 0x262c07c8ecd1162) (w 0x441a580f507a2 0x214041807b1006 0x1343fc832b0036 0x202407ac03b0426)) (q (w 0x3d207cc7150dd2 0x36ec02e87150c96 0x1fca07ac041007e 0x1fd428d8c4d0a5a) (w 0x3d44048c210b1e 0x3c6dd805d01f2 0xfc0088007007a 0x1343fc801b0082))))) (q (q (q (q (w 0x3704408403d8c96 0x1343fc8803007a 0x8041b9403d8426 0x84c00d803b0792) (w 0xe3c4c5403f809a 0x200c114812b0fe6 0x1fdc042808300f6 0x8c3ed803f0132)) (q (w 0xd341a58dc101a6 0x304109803b007a 0x6c02687f90656 0x200c0088007001e) (w 0x3e1918b2e800f 0x3c72008c6730d6d 0x1bb200dc3b70e06 0x18dc02e403b8c0a))) (q (q (w 0xfe3028422807b 0x1092020c6050d41 0x175c02e404d8c0a 0x20e2ee805c80f7) (w 0x172042c61f00b9 0x188402e40998d2a 0x3d6313805c8183 0x17207cc62300b9)) (q (w 0x181413b42138c4a 0xe3e30287fe84ef 0x1721e8c63d00b9 0x18fc02e44238c72) (w 0x110e375805c884b 0x172224c6e700b9 0x187402e44538bbe 0x1286347805c88f3)))) (q (q (q (w 0x172266c69b00b9 0x1a5c02e45378d3e 0x107e20f805c8a7b 0x172139c27300b9) (w 0x26f402e427584ea 0x16a651e805c8af7 0x1722ebca2d00b9 0x2abc02e45dd9446)) (q (w 0x182e556805c8bbf 0x17230ccb0500b9 0xbf402e461d9426 0x187e5b3805c85fb) (w 0x172310cb2500b9 0x2e5402e462397b2 0x189e568805c8c4b 0x1720e5c1cb00b9))) (q (q (w 0x32fc02e462b949e 0x18e6660805c8c6f 0x17231ec9c700b9 0x2d1402e463f9626) (w 0x1a3e50b805c8c83 0xbba34accbb00b9 0x2ffc02e42ef8c0a 0x179e2f3805c8d2f)) (q (w 0x17234dcc4700b9 0x26a402e469f93ba 0x1aa658f805c8d43 0x172200c40100b9) (w 0xbdc02e463b8c76 0x1ac66c5805c85ef 0x172359cd8d00b9 0x244402e45218a42)))))) (q (q (q (q (q (w 0x1b9e6f1805c8d6b 0x172375cb5500b9 0x2f1c02e46ed92de 0x1c86691805c8df3) (w 0x1723a7ce3500b9 0x3b1402e4759944e 0x1da64f8805c8ec3 0x2f8a3bacb1d00b9)) (q (w 0x32f402e477f8c0a 0x1e663028bba8f0f 0x1723cec9e700b9 0x3c2c02e47a599ee) (w 0x1fce6fc805c8f87 0x374202ecccd00b9 0xee439a46058c0a 0x1bc460847f78d32))) (q (q (w 0x1c06988948ff3 0x1ff601687f51242 0x4623ffc7f1100e 0xd343f8411986aa) (w 0x200619480d30226 0x4644008355022d 0x44c72a87f08233 0x200640e802d0fea)) (q (w 0x28a43748a730fdd 0x20043f3811703ba 0x34c3ed84691a8e 0x207401687f50232) (w 0x38843f34119800e 0x1fd43ff889517f2 0x1ffe00383c9005a 0x1c01688950fe9)))) (q (q (q (w 0xf3c1c981189003 0x20045fc87e703ba 0x1ff43f8802d026e 0x149c28c41198ffe) (w 0x35bc2a38eae8ffb 0x151e37b870d1372 0x1c4a3ffc2730425 0x15ac38948018ace)) (q (w 0xc3e003830e9007 0x232404c5671539 0x1c4c4408d800e 0x203e00389ac901b) (w 0x256a408c0071391 0x1c32c482d800e 0x20e600388388cb3 0x27a2424c007139d))) (q (q (w 0x1c0554859800e 0x53e003814e8157 0x11a2431c0071699 0x1c1854469800e) (w 0xf9e00383e68617 0x26c223ac00708e9 0x1c239487b800e 0xfa600383e888e7)) (q (w 0x22a21f1c00707c5 0x1c53b4891800e 0x22a60038b32914b 0x2882456c0071159) (w 0x1c5cb48b5800e 0x1a3e003868e91b7 0x3452474c00719fd 0x1c04048f1800e))))) (q (q (q (q (w 0x23de0038a288103 0x225217bc00705ed 0x1c24b4895800e 0x23ee0038e98892f) (w 0x1d8247fc0071d15 0x1c5804761800e 0x241e0038e94920b 0x3bf2484c00717d5)) (q (w 0x1c743490b800e 0x24460038c44921b 0x367249ec0071b99 0x1c3f9494d800e) (w 0x253e0038d0c8fe7 0x2b9a4acc00716c1 0x1c663495b800e 0x13ce00384f292bb))) (q (q (w 0x17a282c0070a09 0x1c241405f800e 0x1e1600387848907 0x1b92003c007118d) (w 0x142a463c4d30886 0x247c09180d30112 0xa7c1658e488113 0xa9476c496b8026)) (q (w 0x12454a496f8682 0x2ff40798bec92fb 0x262613a808c92ff 0x62a4c5c12313f1) (w 0xd04649418b84f6 0x18b4317862084f7 0x269640783889337 0x242a4d4c3711141)))) (q (q (q (w 0x1a4c046490b8a66 0x21244f2808c8d27 0x26c61b58876935b 0x26f647c839d16b1) (w 0x84a4e3c5270af5 0x273e30889c9884a 0xda420a868304d2 0x27661ce8c9b185a)) (q (w 0x26439749db8246 0x279636f860093bb 0x279e19e833f0031 0x2294161816912b9) (w 0x26439842c38616 0x25e427e49e98892 0xd5a4bcc4031846 0x27ae6d28da10cf2))) (q (q (w 0x343c4f5846b19d9 0x23924f8c64515c6 0x38c42289f101d6 0x2b1a4f8c0d31052) (w 0x2b4c50785410912 0x1bc455d871d195e 0xf403d878693ef 0x284e4a288f4941b)) (q (w 0x27da50ac32b141a 0x285447c86f11daa 0x8cc3c249f784d2 0x1a646b98da4942b) (w 0x1a7634c8dd70d3a 0x36c42cd84450efd 0x120c04686db0dfe 0x1ba4424869d0dd2))))))) (q (q (q (q (q (q (w 0x2b8c6d244458e7a 0x14fc015805b07fe 0x283c3328eaf0c06 0x2454047844511f2) (w 0x22c408e8ecb11da 0x191414583711052 0x9a408d88d30646 0x27dc66888f504d6)) (q (w 0x11161958365135e 0x3a8a34ec6331185 0x111445083cf034e 0xd9454282330476) (w 0x1116195885f11a6 0x284a3bfc5db07d1 0x36824fbc85f0656 0x9ec2108a1397a6))) (q (q (w 0x175c4468ae30bfe 0x245447285471456 0x8cc11d82350256 0xd341b38a85016a) (w 0x234c3138a0d04d2 0x4ae03d86450656 0x9ee11986650c55 0x23e43788a850e1a)) (q (w 0x4ae4fb885f0256 0x21ec26980fd09f5 0x350c126825f009a 0x21ee201805911fe) (w 0x32a47fca6b0579 0x23fa50bc32b11a6 0xbac34648ff8656 0x172456986131443)))) (q (q (q (w 0xd442ff845d0ada 0x1d6c3d68def07d6 0x1d243b78ab70fca 0x8d41a68e151cb2) (w 0x105c54282330476 0x1346a188c30c66 0xcac09b88ff11da 0x285c47286450bca)) (q (w 0x8cc069897886a3 0x196c4618a85069a 0x228439e88290656 0x239432288f90452) (w 0x4ac1a88829142e 0x117642f844513ee 0x22341a6889b13e1 0x4ac1a8832b074e))) (q (q (w 0x1eb642f844513ee 0x36c43f6859513d5 0xd3411980d315c6 0x2284374832b150a) (w 0x23e422e822911da 0x23941a888290f5a 0x27dc322812b142e 0x4ae42f84450722)) (q (w 0x17ec26b824d1219 0x19cc2ec8b4b15c6 0x236c41c43518c8a 0x19b411e8a10888b) (w 0x303c77480bc88bb 0xe9c60389f9141e 0x217a3d6c6f10666 0x15b477248ff9376))))) (q (q (q (q (w 0x1a3e187868e93d7 0x13c24f8cdd70841 0xccc77c49f78256 0x288e3238a40942f) (w 0x1e924bcc64312f1 0x26d2512c45304e6 0x11141c54a278c86 0x3382222c73d1aea)) (q (w 0x28b63328a298ad6 0x228251ec12b1361 0x27dc4148a3d0452 0x1fc02080ae9483) (w 0xbbc20184090986 0x1d0c50786650c06 0x19145718a4111f2 0x228401688e504ba))) (q (q (w 0x21dc4fb8829147a 0x8a447c4a418256 0x290447a89bb11f3 0x22844fb882910be) (w 0x32ac315485f947a 0x23fc47a8a4184ba 0x23e442f812b10ee 0x27dc4148a3d1142)) (q (w 0x211458b8a588257 0x3aa46e98b1090bf 0x9545c88a9f0e06 0x217c01688e50256) (w 0x6cc64e485f937a 0xadc1e983cf05ba 0x38c46981410256 0x2e44422885f10ee)))) (q (q (q (w 0x261c28a855490bf 0x241c74d816f0a76 0x1b7c37085db07c6 0x17f46878da10db2) (w 0x2b8c77a867b166a 0x145609582590c8a 0x217c01688e5026e 0x25443e589e691f3)) (q (w 0xc5a3e5c12b0226 0x2f0c0cf8d5102d6 0xf1c166865d1b4a 0xc5e09580670222) (w 0x4ac16580d10031 0x1976783892281a3 0xc5c068c0d1111a 0x23d40c088d3148a))) (q (q (w 0xc643e5887711f2 0xb4472885f0256 0x21da18bc3c9026e 0xc5c12a825701a2) (w 0x217c0c088f911ea 0x234c09b802d11ca 0x3c5a068c3c90256 0x234c1b78877162e)) (q (w 0x223437b80d11052 0x2d4002868c862f 0xd9c30a8cdf0732 0xd340118239135e) (w 0xcac31785cb150a 0x376c7198018800b 0x34c2058845127a 0x49c09588d3069a)))))) (q (q (q (q (q (w 0x1f2e19583c91052 0x1dbc389856913c5 0x8e40118cdf0816 0x9d43e5485f950a) (w 0x1c541348005144a 0x23d418b83c9024e 0x2662002c0d11052 0xc24357808d127a)) (q (w 0x19c1e3828b032e 0xb2c6ed801900a2 0xd34069840b108a 0xc6418b88d3000a) (w 0xcac1e481270256 0x16068882911ea 0x2a141a6818b06c9 0x141c8818b8656))) (q (q (w 0x23b2002c89b11a6 0x65e46186331c0e 0x147c0968ac307cd 0x54c0a5803f032e) (w 0xa2c021805100b2 0x49c18c8317141a 0xfac1e480d11052 0x191433d8d2b166a)) (q (w 0x52e095800504b2 0x379a0cbc2cf0255 0x26431386bb082a 0x49c18c8197071e) (w 0x19ec1e480d11052 0x52c3228b3507d6 0x230c095800504b2 0xb2c6ed80188297)))) (q (q (q (w 0x62c57f8391108a 0x52c77a840711ca 0x20a4093831711a6 0x191459a83c901a2) (w 0x52e095800504b2 0x65e49688591bb5 0x1e14205c69d0d29 0x4aa34ec12b04b2)) (q (w 0x65c00c440b8816 0x101c57f88450596 0x52c34e88e50816 0x9643228b350cf6) (w 0x20a41e48127000a 0x4ac18c831701a2 0x16068882909e2 0x34616f88110335))) (q (q (w 0x1972093c0051351 0x49c414818111a6 0x52c28a88f48297 0x20a449a80eb11ca) (w 0x1445089b1024e 0xb3c17a86b8824f 0x52e12c867b0c8a 0x253c33e86751b69)) (q (w 0x369202fc12b00be 0x3a6c33e86751c72 0x6216fc12b0596 0x3a6c16f83c7157e) (w 0xc5402f814f11ca 0x21dc09582cb1142 0x2284093888d06d6 0x4fc4144019800a))))) (q (q (q (q (w 0x211400288a106e2 0x1445089b10032 0x6638089ac800b 0x1b9a02fccfb0905) (w 0x3582093cbdd1cda 0x4ae0fa88db114a 0x39da16fc30b0599 0x14cc406430b822a)) (q (w 0x2b2c33843178806 0x15941d08c2e880f 0x201a1d0cad30ab2 0xe9c3b4440b8682) (w 0xf1c33a8d2e89e3 0x16ca28ac319148a 0x34ca34ec4ab0aca 0x27c64046af99be))) (q (q (w 0x244a373c5b30b5a 0x321a3b4c923080e 0x1e165d38cd90aca 0x1f2e24d849f0c25) (w 0x1a1e34388e10099 0x20b409848119196 0x4c625d873b13fa 0x2262414cf111195)) (q (w 0x4c446f882906e2 0x16425d8455009a 0x4c6322853510f6 0x20a602c889b0515) (w 0x5a42cd812f0399 0x2e3c4658885192a 0xe4417f82850a0a 0x298c41e893d079a)))) (q (q (q (w 0x20a417f8311116a 0x4be32283711132 0x100c069866506ad 0x221446589351226) (w 0x77c41e88390ac2 0x12645ed85b1039e 0x237c4108005093a 0x4bc4108c0b1132)) (q (w 0x3252097c8df000a 0x4bc34388cb11ba 0x9a445d8edf11be 0x126c3e5861b0c66) (w 0x18bc3e5412f893e 0x2e72097c12f11ae 0x912142c12f0d86 0xd5e490834b0046))) (q (q (w 0x8c3a4875b0095 0xd345bf8e7d0872 0x1ba461088cb0696 0x22ec3198887119e) (w 0x127424d8499007e 0x174c36486cb00e6 0x12e097828511be 0x2082142c02d1195)) (q (w 0x12c3658b7f0262 0x4c609785cb11ae 0x204230dc53310f5 0x172c46b804b0262) (w 0x251c513404b825e 0x172c46b86cb0b92 0x15842d54131825e 0x127424c81311196)))))))) (q (q (q (q (q (q (w 0x29b2098c04b000a 0x16ac2b088cb09a6 0x10cc1f5849d0932 0x22ec3198887119e) (w 0x1b2402580050262 0x126c24c812f0d96 0x6141a6404b893a 0x4c636487ca825f)) (q (w 0x20f20c2c52918b5 0x2e9c09784fd0212 0x1a1e24e84990b56 0x29fa408c56117b5) (w 0x35e444248298c6a 0x109419188390c42 0x1314343482d8096 0x20840c288cf0a12))) (q (q (w 0x20f441688991816 0x2044465849b025e 0x127424c85ab11be 0x4be1958ba7039e) (w 0x232c6d08ea71bbd 0x19cc21082691022 0x4bc2138627141a 0x61646f804b0132)) (q (w 0xfac24d84990865 0x251c315412f825e 0x18d446b81850656 0x4be76f804b025e) (w 0x26431f8b650e69 0xa1441041858e76 0xa1639d82f70eaa 0x1b6413a81cb0119)))) (q (q (q (w 0xa1421085df0426 0x245c0c288491132 0x3b7c46f80990e76 0x14213804b084a) (w 0x964315412f825e 0x110c20f80f4830b 0xa1662f88ca81eb 0x5c00a800d0f55)) (q (w 0x1a6400d84b885ef 0x33ec36b8203134a 0x1cf446d87f70e06 0x1200dc839040e) (w 0x81c00244b98a5e 0x14be39f8004840f 0x12298c5310009 0x81400246878e82))) (q (q (w 0x8061008004840b 0x1239dc73b0009 0x163c00244b5896a 0x162e2c580048b1f) (w 0x122c6c58d0009 0x16dc00245938b26 0x16462c880048b6f 0x1225dc4bb0009)) (q (w 0x16e400244bd897a 0x130626080048b73 0x1229ac5350009 0x14b4002452b8a56) (w 0x16ee2dd80048a5b 0x12292c5250009 0x82c00245b58b6a 0x16262c480048417))))) (q (q (q (q (w 0x120fdc1fb0009 0x7dc00241f983f2 0x836106800483ef 0x12104c2090009) (w 0x16f400245c78b8e 0x17062e080048b7b 0x122e1c5c30009 0x171400245bf8b7e)) (q (w 0x16762d1859c800b 0x130a2cfc5a30b3d 0x168c29d44c38b46 0x168e2d187428a77) (w 0x2c6a2e2c5331b01 0x1cf43fb473f8c8a 0x1d0e259891c8e83 0x367a3aac07d1209))) (q (q (w 0xedc22247f78972 0x20b62358eaa888b 0x6c241cc3c91211 0x1bec17241b18df6) (w 0xfde0ef83f685cb 0x234187853d0d7d 0x171c0e0820d108b 0x302c41048778b7a)) (q (w 0x142243dc5330972 0x221624e849b0ebe 0x20a2446c36f1041 0x221a450c49b0932) (w 0x18cc467849d0262 0x230e25d86c08263 0x2b62e080ad0b79 0x175a469c41f0ff9)))) (q (q (q (w 0xfac27b48db84ba 0x239676f88de91bb 0x2084476c1230a1d 0x149429888cf11eb) (w 0x237247cc49d0936 0x12642848433098a 0x16f246ec49d0936 0x134c0b248ff896a)) (q (w 0x241625d85bc82cb 0x18bc3e5c5cb0f95 0x245e47c89049213 0x83c04682a5136d) (w 0x43408981bb02f6 0x2b42aa8013067a 0x13542e088fb09f2 0x1ba409841bb8e02))) (q (q (w 0x6ec17b8bef0892 0x23e447f8edf11be 0x2b8a098c9171176 0x4c443741bb84ba) (w 0x4c648b88bb025e 0x162c0ea8da10e7d 0x22644108edf11be 0x2b8c098836b06de)) (q (w 0x1914097886f04ba 0x23e62a784f683ab 0x23e417b898d1a79 0x12e42018643143e) (w 0x23e40ea88ba91f3 0x126c47641d58262 0x22d430c48f9893a 0x3b7c46f85930f96)))))) (q (q (q (q (w 0x4c40ea88d70976 0x1f2c46e88ba8f97 0x14c447a47cb919e 0x127424d88cf0f96) (w 0x1f2c2c788e48f97 0x253422647cb8262 0x12e42c4841f0c72 0x9fc10946398976)) (q (w 0x163417b427f8d7e 0x9fc29e84a1011a 0x33a4226845507fa 0x9fe25d84b90262) (w 0x15c04681c10b8d 0x1b92226c4b90262 0x15442a789a706aa 0x11e42268457129a))) (q (q (w 0x12e409880850a7a 0x115a042c27f0976 0xc442c6844d129a 0x4c404286bf116a) (w 0x2392042c4bb0972 0x128435f88b50b26 0x18bc45d84bb010a 0x235c3e5862d0c6a)) (q (w 0x237a042c13103aa 0x215c45a85931376 0x1864472427f8632 0x12c45d84bb04fe) (w 0x4c4042886f025e 0x284a042c1d511ae 0x4c626987c300f6 0x75676f873b11bd)))) (q (q (q (w 0xcf43d54085810a 0x1084313427f867e 0x22ec319813106ab 0x237c13f84330806) (w 0x100c20688bb1dbe 0x9fe24d849907d6 0x13142698509119d 0x159c41e811309fa)) (q (w 0x127424d84990b56 0x9fe13f844d810a 0x208223ccbdb0109 0x20f44678cf50112) (w 0x127423c856711c2 0x175c1198403010a 0x21bc09788bb0096 0x33d441e408984fe))) (w 0x233a13fc0850ace 0xf4404c864111da 0x3b7c46f849d0936 0xaa3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9445732883617782431840),(3,7121285480700766822549),(6,128657491853445),(7,1153051262348558529),(8,9445804951658792001744),(10,128657491853459),(11,128657491853475),(12,77380661402819776862339216),(13,140200686084253),(16,1787947745307435021),(22,5704785945),(23,8080516171984176128148),(29,139654554370151),(30,15638241382),(31,13423403111),(32,1144045712696524903),(37,6912860213),(38,14362927207),(39,8560081978854546219141),(45,900803498022609028),(46,140202900766822),(47,77380661420849020255346832),(56,1026922973514604573),(60,4649079464410648657936),(61,15369789542),(64,923333042776555660),(65,15772442726),(66,14294974543),(68,15369674831),(69,486444290798067748),(70,11678236816),(73,56080328040507),(76,17114718310),(84,8560230599291517042833),(85,12819243169),(86,1153043564894232672),(87,1153052362330144913),(92,5598247137599228537564089414787094),(94,20272937941219549022894557490112069655),(96,9076870068534930620518),(101,382848852837154861),(104,9224214307852166316180),(112,14966317121),(122,8560307181928007909478),(124,9076870068534930358374),(140,729663412841750553),(147,77380661200134150908846116),(148,10256777042040805589010),(149,58337570657902331346264204),(150,9076770979995400216723),(151,5302198325),(152,77077470577609399957078118),(153,117658348617879),(154,14362566807),(159,3557007385),(165,1153047410500821165),(167,6494033124647932264501),(168,27202085455049552476389380),(177,463042169349179571497212215443),(178,8412688193342863409352),(191,959382731590189211),(194,129757741424742),(195,53332018634781),(196,85772175048732),(197,42885316067381),(198,53331682918429),(201,71333301871346456875720853),(203,631420753558776215540413472915),(210,3579019666808272789524),(214,69823149367323),(216,69822948196383),(221,129208187396277),(229,1153061709117907046),(234,17247764559),(246,193137990638882247014594314256),(247,237713202408993703785947955224),(248,237708063957665923211175624720),(251,88521357631584),(252,88521357598816),(253,106113677910112),(256,88521223381088),(258,88521223315552),(259,106113677893728),(260,88520954880096),(261,106113677860960),(262,106113677795424),(264,1058471819668267181),(265,1071984267951915110),(272,4362559533),(273,7231902881003271716997),(276,140199275798553),(291,17946667281373004683014839191342358544),(313,11208515686),(314,11745419366),(315,95668720124007),(317,125901397082149),(319,7859218306687778398287),(320,31435871780660140518457367),(322,954814803888169030),(330,4362461229),(340,1058452027854962863),(341,122608030015637),(345,69219378796482287537242266),(346,56221544649715656311455884),(348,2877984843563289427984),(350,118211795427476),(351,32040113293504825300361261),(353,869297544299389085),(354,6107602964),(355,105009870544921),(357,102815948365981),(367,58337570657905630082474124),(368,10403119255),(370,69822948196399),(374,53199119402182096639008866),(375,77380624464303882124263527),(377,1067479020399337619),(379,128657491853391),(382,8781505959783715651686),(388,842269349196890252),(389,959369537115234437),(391,12953460894),(395,8449631219985866236036),(397,8707732492637753811089),(399,1153049061714403473),(412,549493036313698323),(423,454892702778204165),(424,9076856556085908562098),(426,1148543813423792230),(427,10773348928149529133090),(429,29139272933399),(446,4686022466315714117658),(450,104466155389082),(453,77380661402803833541066908),(455,11476983911),(458,67076786634771),(464,4685909886771397009453),(466,1783468337620541456),(468,9224430487233363329187),(469,68310876587796746245488699),(473,869297544165146778),(480,864796144299262113),(481,139650863194298),(482,954846687443263509),(483,1062946280693801093),(488,15638012006),(497,108312768168068),(498,109412279795844),(499,116009349562500),(500,124805442584708),(505,6778691661),(507,30226724546072331453440025),(509,3837283095438648680465),(512,7969961826475842773094),(515,2211045117290069552535895816839186),(517,7084391995850875764800),(519,954875284611965060),(520,1026932878649892996),(521,55531511914569),(524,179226167279687),(525,179227241021511),(526,179227241136199),(527,118210990497894),(528,14362935495),(529,128108474212454),(530,1908838),(535,53328394526740),(536,549471593689333786),(542,77380034168492421826535621),(545,16577650790),(546,1148553157863235756),(547,77379960277921240930713748),(548,17114783846),(550,117111143178319),(551,3579087232899458736148),(553,15235047526),(557,7859155248047128289324),(558,56631627259949),(562,1824016129241759820),(563,1787984580960206852),(564,112710814679172),(567,15089873544343584096289),(568,8449451058406706356308),(569,120407396073604),(570,129203489095812),(572,14294941775),(573,8523661377),(577,77380661420831976348565648),(585,29139205824517),(587,8449581680389965389972),(592,16040943718),(593,118761551708213),(594,4685909886771397091381),(595,619040748924423076706566578330),(598,274854729019146898384798203934),(600,1513254010118275088),(602,14027432032),(603,56631627194404),(604,119311307448416),(605,14027399264),(606,114912455172192),(608,14026940512),(609,941364485729419361),(614,140203773485158),(616,14647120165776485146642),(622,1062977070777671843),(623,1148534464755277849),(626,3837377677628765667349),(627,9445777926760882086064),(632,74357498213433238438592571),(633,69218862436267560658968708),(642,8560320691627378376857),(643,102816485318804),(648,122610110759111),(650,76774833105157995984101502),(653,999917878962077846),(656,1153061708111528038),(658,119311441764448),(661,119311441666144),(662,119311441272928),(663,141304358510688),(664,119311307055200),(666,119310501748832),(667,140203772993638),(669,977398780306587745),(670,16040452198),(675,1837511532880502829),(680,1017924023550074905),(683,17044376592404),(689,47830836387860),(697,499956188252094486),(701,7969961829224621981798),(705,12913153249393756520478),(706,12913288357932669026334),(707,12913288357382577635358),(708,122610245099616),(709,140202699612256),(711,140202699579488),(712,122609976205408),(713,140202699120736),(718,1004422578033639521),(719,1144036915529629793),(720,1144036915530088606),(721,141304291393633),(724,1031442525658071142),(730,122610110439520),(731,141302211158112),(732,122609573568608),(733,141301808111712),(734,1153043564894748768),(735,999917878492004448),(736,1153043564894355552),(737,1153043564357484640),(738,117111478493317),(739,1153040265822601312),(746,14905446649199623692322),(747,1031441426146426982),(750,129757741342822),(751,1148545463496523878),(753,3984965149814424313933),(755,9445881521096176820326),(759,842267149502496912),(770,1144045712696500327),(773,9408965492959381577830),(775,69825498669118),(780,9445881498006969516134),(781,8560320691627378286695),(782,1148545463496335462),(783,1148547113166618726),(784,9408902454660233035878),(785,1062975419631042662),(786,1062975419899781222),(787,140203102093414),(788,4161183766),(789,129757741351014),(795,1108014716520022118),(796,70125925753896397955711072),(797,125907236135014),(798,1062977070777794662),(799,9445881511200907837542),(800,8781695138458540515430),(812,11879686302),(813,9445881440274957803545),(814,30528919071444748980158489),(815,131403183644834),(824,32947139744651717431099436),(835,17248559200),(837,2576140874392781290742434289270809),(838,1648386740300103726),(839,633902378359392499852666716262),(841,131407411396752),(842,15369347174),(843,125906229502054),(845,1108011415703437414),(846,53331481927712),(847,102815948365926),(848,129205167038566),(850,3984965150914137309189),(852,1148533366251085926),(854,7248388125),(855,14610307750669568393294),(856,1148542163283918950),(857,9445881513400602271846),(858,1153052362329661542),(883,262472608174219037550970257440),(885,9408902456309097799782),(886,1108016365586137190),(892,8560081978854344818790),(912,1108016365787439206),(914,77078245349868794726113470),(915,423386199231733779),(922,1153061708313116862),(923,7674638256168789745804),(925,17249067104),(927,15369535661),(928,140202632290479),(929,1153052361860161737),(930,3689546993468761587716),(931,1751958535203831884),(932,216056316706820),(933,7119440241202727064957092360413218),(934,6510256187),(935,70125003020314914723446809),(936,1806001730732277836),(937,1783468336479453200),(938,936859234150260876),(939,436900842579345425),(940,1108014716520284262),(942,29319845709387882234544132),(943,118761551200339),(944,1022435876964573286),(945,1751943139087859728),(946,1765453937969971216),(947,237713202851810149244262924306),(948,262470492037476328944565583890),(949,14757800630218742456338),(950,1842015131635269648),(951,25388696716618210033680388),(952,3219733),(953,3252501),(954,1071982619825324134),(955,3350805),(957,3252503),(958,3219739),(959,125909316288644),(961,3350811),(962,14610298741269008359456),(963,1148545463496261734),(965,3219749),(966,3252517),(967,1918659562392644632580),(968,3350821),(970,3252519),(971,3350823),(972,8412489973376875855908),(974,9408947492306915049574),(975,3579019666808944074768),(977,3350833),(978,140202900504678),(980,1031441426750709908),(981,89070240825423),(982,572003887155208237),(983,3252549),(986,3252551),(988,9224480051020600803506),(989,8523710556),(990,1783483732595425356),(991,262472305979671137239970709532),(992,8523595835),(995,2576128492271936313337056757792784),(996,1769972933713313868),(998,900808995714924616),(1001,774708206148550700),(1005,1144003375592931454),(1006,815249400700051589),(1007,1026909785281298532),(1008,486445941139087396),(1011,729668911339962396),(1013,7248552027),(1014,9408965512753543913662),(1015,963859390498111574),(1016,810737003167514676),(1017,75566202627131371444150374),(1018,954852191243370580),(1019,8634058128326919790688),(1020,4685909886770591670297),(1021,529870376669163829950157144080),(1022,74357129229059453252870342),(1023,1071984267951890534),(1024,7248551965),(1025,7248453661),(1026,9445881513402212671661),(1027,864780198695960640),(1028,15905595421),(1029,34636696854536),(1030,69219378967641615043338372),(1031,106115691405456),(1032,6510256207),(1038,729666712316706840),(1041,10404346509172259651611),(1044,454910296977907782),(1046,8634121187518869840077),(1052,869289846576422965),(1055,1053962173263609884),(1058,77379812681441304382668902),(1060,140200686117008),(1065,2211045117290069408411910976716804),(1068,140200551866512),(1071,32644723723207786650312722),(1073,8191327264458147430550),(1077,108312365498509),(1080,1144003374653358099),(1083,77379812717478350087307360),(1085,977398230617284673),(1088,837758600931737658),(1090,972894627433209935),(1091,463922444504809545),(1094,12147351576),(1096,959369536980811908),(1098,959355791005073540),(1101,1351733),(1104,55531042103369),(1106,106114751766686),(1108,120409074065540),(1109,1053962173800874068),(1110,986391133604241540),(1111,117111143162004),(1112,47832916992025),(1113,217710550695965),(1114,1450142),(1115,959369535638675603),(1116,7859155233203050152083),(1118,1842001386934575125),(1121,9445795942808189010016),(1123,9224389968582357172326),(1126,69823350923296),(1128,172883715272957970601425180759861584084996),(1129,74357129229059453252870246),(1130,53332622811168),(1132,1031443076219478164),(1133,1031441426146566246),(1136,125908511531209),(1138,2080847),(1140,7969952822024025161860),(1142,51682885550105),(1144,116010624786578),(1147,75566940483364826897465493),(1148,5839118361),(1149,972894631594729634),(1151,1153043564894724192),(1152,1031443076219551945),(1153,51682885484566),(1154,1153043564894691424),(1155,972894631594573981),(1156,6913040463),(1157,8449626716386238865554),(1158,108312969625746),(1159,2877912777172151681040),(1160,7969961829224554684475),(1161,884795),(1162,224852409729028),(1164,1941626),(1165,32039854985043495507607556),(1167,3557064724),(1168,434196),(1169,3959857188),(1170,218255339962372),(1171,15089675361768039424004),(1172,53330676531229),(1173,9224480046622621261971),(1175,47833118367769),(1176,53330676531225),(1177,591806674035683027318484590732),(1178,3959857172),(1179,1044961022799421613),(1180,108307600261140),(1181,463924643527991334),(1183,1153027620231028896),(1184,1044931881580167207),(1185,135802438246554),(1186,55528894382125),(1187,11073396786),(1188,53332622442525),(1189,128106527227976),(1190,1053962173867958469),(1191,7121285480700766822554),(1193,23576710020813959689478148),(1194,75318694191126),(1195,5704491033),(1196,1031440325292630162),(1197,9224214298506317430931),(1198,7121285480700498362508),(1199,118761551200403),(1200,118761551241363),(1201,9076798002144061595846),(1202,9445777926758532939921),(1203,9076798002144061595798),(1204,122604070322286),(1205,9224353924389826568355),(1206,1144045712361414830),(1207,1017916331868324003),(1208,129757741858980),(1209,698125016612954162),(1210,9076770979996407218326),(1211,8523358256),(1212,1031441426146427028),(1213,32039854985043496313012240),(1214,3837359656632313913361),(1215,2048768509300564457257346401738773),(1216,1153052362061512897),(1217,1049449226176331828),(1218,1153052362330144961),(1219,7859114700806403817619),(1220,91819825299558),(1221,69824827318297),(1223,8707908163813036957897),(1224,56631627382820),(1225,98966314680372),(1226,10268180532),(1227,1026920231916568620),(1229,9408902433218614861925),(1230,8449514106052710547592),(1231,11878793260),(1232,1148539965468721306),(1233,47834460618772),(1234,9224241334399142150288),(1235,120411020501140),(1237,436895896656183316),(1239,4161183782),(1241,8560081979953923776648),(1242,8560320698775009566884),(1244,753723),(1245,8523653165),(1247,128105184821300),(1248,9076816020391130185906),(1249,8523726913),(1250,99517413482644),(1251,7933059333877948137574),(1252,130855172620390),(1253,866596112242180292797012377630),(1254,8707705475438841536675),(1255,8781541983078880698407),(1256,218256615251993),(1257,124809067012244),(1258,59380138156052),(1259,572024229395619902),(1260,572004985794142230),(1261,69824827367449),(1262,9445881521099733975142),(1263,35736275525641),(1264,53332018757652),(1266,1062975420302393508),(1268,1153061709118160998),(1269,5167751197),(1270,67074571853850),(1271,120409074008211),(1272,9445881514500852089031),(1273,1062975421309165769),(1274,753715),(1276,8523309078),(1277,8449410519962276364451),(1278,1153061707910348975),(1279,1044961021390299300),(1280,38385682434769485039968277),(1281,5704687621),(1282,46733808017433),(1283,468414498119122961),(1284,51682885672982),(1285,6778748973),(1286,140203101831270),(1287,1040492),(1288,59380540940324),(1290,1031441426146336805),(1291,6577340475),(1292,1153051260939215024),(1293,12886376473),(1294,8449581680390569140357),(1295,129208187396292),(1296,1648386740300103743),(1297,1031448572972007557),(1298,17114095718),(1299,1031448573777617060),(1300,59379332390932),(1301,1044961022799683717),(1302,130297832382484),(1303,120410818641989),(1304,1031443076219551949),(1305,1157531217576067100),(1306,311984466314865314643757482000),(1307,12080128025),(1308,884835),(1309,59380608049188),(1311,486445941139406884),(1312,125906229125222),(1313,1130521718265848009),(1314,112711553024157),(1315,752158319288533062),(1316,1031441426414936227),(1317,1153051262549885121),(1318,382851052867067929),(1322,486445941273698372),(1323,50583374045252),(1324,35738288889881),(1325,53330676506649),(1326,436895895246807060),(1327,50583374045204),(1329,53330676416541),(1330,549493033964576787),(1331,7933059316282608001171),(1334,959382182504603698),(1335,60480052568134),(1336,9999704117),(1337,47830903496724),(1338,8449410519962142138407),(1340,463926292795432998),(1341,47832916967449),(1342,29319771890910581945122861),(1344,118761551708293),(1345,23575750736076182955098116),(1346,434212),(1347,7248552021),(1349,31133492715770148257153028),(1350,6174711828),(1351,382835107532316680),(1352,1130529414847094932),(1353,671063284660772881),(1355,32439150026777),(1356,135804183290052),(1357,3557081110),(1358,1941596),(1359,102816485245076),(1360,9445800448059164459184),(1361,1837526928123871308),(1362,8188076061),(1363,6510043165),(1365,25390246441303525124358148),(1369,454910296507981849),(1370,118761551200325),(1372,7896044164966363897864),(1373,8523595838),(1374,53332421566534),(1375,842261101785809043),(1376,130300315967573),(1378,842269898952695948),(1379,4095654622005155168302),(1380,71335183677961896250147016),(1382,6174449684),(1385,1040476),(1386,1062975421309100233),(1387,959382183109361805),(1388,47834460635158),(1389,67626139820100),(1390,6174711876),(1392,1058473471150235812),(1393,129208187396260),(1394,15772459172),(1396,463918596079820825),(1397,131406605836410),(1398,131404458352762),(1399,129757741613220),(1400,129757741613093),(1401,12819161138),(1402,9076798002144061104275),(1403,67077457846357),(1404,59379802611780),(1405,61963942288379895728021637),(1406,9408965512754617630815),(1407,5704687645),(1411,9445881489759692783776),(1412,1153027619291398207),(1414,1153052360249286801),(1415,6383294111765882896529),(1416,1126004372998037667),(1418,391858252256108583),(1420,145687572529156),(1425,3579091739247999885385),(1427,218256615301124),(1428,38387305910397901178519568),(1429,8043699254927503499411),(1432,9224480046622017118371),(1434,1044961020786090148),(1435,1058471818326024355),(1436,414377898519330841),(1437,51682885648409),(1438,1153061708850094270),(1439,1058450378587521197),(1443,48362825611697555146948629),(1444,15302230123),(1445,9076856556085707235506),(1447,999919527893885082),(1448,584378428746742609997659922589),(1451,77078245480475383949738136),(1453,7969745628951496261682),(1457,138003206545556),(1460,70126147164364328548991108),(1461,14610226646838981910546),(1462,631423777423076956279640834196),(1463,14757827656764711682078),(1464,1126004372998103194),(1465,1053962173263855674),(1466,1053962173263740972),(1467,32038231518424479794610180),(1468,4685738734590984757269),(1469,10134478907),(1471,46732801359897),(1472,1053962173263904832),(1473,1053962173263806516),(1475,38387305919409498479771664),(1476,463926291855884326),(1477,3763460089245669244944),(1479,4362559536),(1481,32039854998555396720361488),(1484,7822230220408129495172),(1485,14462598670296438546457),(1487,69827175915551),(1488,105784551419031454325391380),(1489,99516876472364),(1490,490942942623146004),(1491,6510207008),(1493,1062977069368344687),(1494,75566940577960761782386868),(1495,549473243359518746),(1496,34636696854548),(1498,1765480878152605712),(1499,53330676416537),(1500,57181383196717),(1502,9224358409844088791102),(1503,9224435015574619504751),(1504,3959676953),(1505,959361839124422789),(1506,4362330137),(1508,8597214179225243263108),(1509,1062975419295498403),(1510,14610172622886114959385),(1511,4161232918),(1512,328780366661976081),(1513,1148542164492017842),(1514,631420149095875414875190829203),(1515,425883413369146834369548369936),(1517,6510313551),(1518,1153051260469248145),(1519,999919528095211677),(1520,1157550457016320096),(1522,6107603012),(1523,8523726907),(1524,572024226845114394),(1526,30529029805962833669799940),(1527,1153061708850094302),(1529,486447590608248900),(1530,69825834000446),(1531,5704736797),(1532,815240603533221972),(1533,69825230233662),(1534,46733808017427),(1536,1144036915261628574),(1537,8188076117),(1538,1153061708313116735),(1539,8523522077),(1540,549500184615862322),(1542,69217681669002059599462444),(1543,745557),(1545,1044961019779457187),(1546,3984965149814021595204),(1547,53330676260889),(1548,572024230268117079),(1549,69827176415297),(1550,8523595841),(1551,1022435876964696212),(1553,70126147119328882098208916),(1554,959369537115160729),(1555,26374201348),(1556,1071986469256953937),(1557,32039744327098153717481476),(1559,27203708975713964217704478),(1562,10805764245),(1563,69823350874134),(1564,128654404575399),(1565,1126004372997906579),(1566,3557007379),(1567,6510092319),(1568,7859258841836089974932),(1569,118761551454356),(1573,4058752127208774099017),(1574,5704687641),(1575,109407715909654),(1577,959382182840967301),(1578,69826371108955),(1580,4058752127208035762198),(1581,118761685950660),(1582,14647169698224553762867),(1583,51682885673030),(1584,74356907868128918665101461),(1585,1067461420562292834),(1587,486445941139406916),(1588,1153047412648313005),(1589,53332622417945),(1590,8707894644216719245460),(1591,53332153114644),(1592,1062975420436652196),(1593,117112082432069),(1594,314468809833471633321965903888),(1595,454906446874968093),(1596,193134666092882810383789850628),(1597,38387121451959413522022416),(1598,1787984580960264210),(1599,554002134774620228),(1601,1067479020399337635),(1602,32040113293504825300361264),(1604,1783492529762345038),(1605,745501),(1606,794715),(1607,1112507869512106132),(1608,125909316518055),(1611,47830903496712),(1612,959369537115160723),(1613,47833453936665),(1616,463918595274227737),(1617,972894631593680946),(1618,14462814860124271362078),(1619,463922444504735766),(1620,69218862373211118024933404),(1621,1941631),(1622,1153052360450842800),(1623,876589),(1624,4058752127208773902383),(1626,1144052309028421790),(1627,59380608049220),(1628,106115354804276),(1633,91882088771732427979923472),(1634,1787984580960362514),(1636,468429891147571236),(1637,14610172622886114959389),(1639,1062975418288971939),(1640,6778429485),(1641,468430992672432175),(1642,53329870954521),(1645,3984965149813551693844),(1646,57181383073837),(1647,876645),(1648,59379802611732),(1649,1058442681066487971),(1651,1126021967331369107),(1653,8523620381),(1657,328791912003870725),(1658,959377234703130777),(1660,7084364974254185283648),(1665,631424986976067842369496899746),(1666,1144013822228578430),(1667,572024229798092847),(1668,14646953510047129419780),(1669,1031438677367636101),(1671,1044961021926809733),(1672,53331682893849),(1673,7859155234852317593747),(1675,8523726942),(1676,262473817026211141840735059986),(1677,3837359656632179630088),(1678,1783492529426800718),(1679,842259451914379404),(1680,436899746289295377),(1682,64383048409794454441328668),(1683,1022435876964417687),(1684,7859123712404174839860),(1685,1112518865903722660),(1686,53332018634777),(1687,1144042962843959422),(1688,3837377684774920298501),(1691,1058448728716058778),(1692,463926292661215268),(1693,76773689407023226968768638),(1694,125909249663177),(1695,628911625031406149845175746576),(1696,8523620437),(1697,1031441426146705561),(1699,140204578537530),(1700,71335183677956398759051412),(1701,1062977070777917636),(1702,999919527893885085),(1704,986391133268639884),(1706,9076770979996407218328),(1707,27490341003283),(1708,7248552013),(1709,6778789965),(1710,9224358429639325401245),(1711,986392784549593245),(1713,69827176415279),(1714,1053962173263970376),(1715,140750441922720),(1716,486444290798067732),(1718,12818833502),(1719,32439150157850),(1721,1153052362061488304),(1723,1031441424669900933),(1724,1941563),(1726,50583239335955),(1729,8523309094),(1730,7527046287531403542660),(1731,69825498636350),(1732,8412670144302153113621),(1735,53330676391961),(1736,2550341651),(1737,81915294171144),(1738,8560320691627646886052),(1739,9224480048271284650147),(1740,6346382552037966684181),(1744,1053968221517553861),(1747,1053962173935091798),(1748,14610307748470075277357),(1749,64382199792004273633722392),(1750,463922444504834121),(1751,70730720768154582065520804),(1752,77078282319927483605622948),(1753,3837341646082565283910),(1755,959382182841344148),(1756,302088805457422456064091668524),(1759,9445881518898898723006),(1761,619044377030187124733630783666),(1763,486444289992597540),(1764,1053967671761666148),(1765,25388696716619859502473220),(1767,1053962173263577112),(1769,12818325536),(1770,572010484829044758),(1771,1153061708313092311),(1772,8707894651364685750405),(1773,1148522371134759059),(1774,77078245480485829578776766),(1776,4021845114515557163033),(1779,941309501624598596),(1780,589330793883374830065117896774),(1781,140204578537635),(1782,574473397570472579474476384420),(1783,79792941346134117385961476),(1784,729669461565677652),(1785,38387896255756103330775116),(1786,64079451742694310860136532),(1787,572010484829167686),(1789,7379400247656378327068),(1790,6899816456628497383448),(1791,314473646016451012196487979058),(1792,3557138467),(1794,69827176439873),(1796,9076856554436439793842),(1797,864790645331607616),(1798,122601385664537),(1799,237708063994631475549702422552),(1800,9445804950007443751057),(1801,3837386691973973581859),(1802,47833453600787),(1803,1765480330611736622),(1804,7859218294043663564933),(1805,53332622581777),(1806,32946327961800136819097604),(1807,8449581680390435315910),(1808,69823350677529),(1809,7181475932),(1811,116004785676358),(1812,8634058127776761315525),(1813,7822320263809011974215),(1815,314468205850267247214774861862),(1816,8412616112100734443564),(1821,137997233012798),(1823,125357748953229),(1824,1130529414847176891),(1825,61027056500783),(1826,3689546994568474542084),(1827,8043699253277296402579),(1829,1062975419631042693),(1830,572010484829167641),(1831,553999935549767716),(1832,1044961019779457172),(1833,972895731306635314),(1834,1220661),(1835,14647102120587623063570),(1836,1787958192144269316),(1837,1112518865903722669),(1839,116558500888628),(1840,436899744678412305),(1841,116561655931021),(1842,1324114368627269669),(1843,4095636605957378244654),(1844,116561118486625),(1845,905320293266129032),(1849,166075409437982812595044820124442267369506),(1850,8043622684385975894163),(1853,3556974611),(1854,5704687635),(1855,125357748199527),(1856,7859128216003466666008),(1857,7859042644861767557144),(1858,1053968221383336084),(1860,1031443076219084933),(1863,6899897530218219479124),(1864,51133398310982),(1865,51683154124822),(1867,64381978345502597952192540),(1871,1144013269855019033),(1872,118761685950533),(1874,9224227823600259997843),(1878,11207688214),(1879,1837528577391312941),(1880,38386936952996779717402652),(1881,1837535724686655533),(1882,959369537115160733),(1883,1053968221181878363),(1886,896319142197739652),(1887,47832917041177),(1888,1067482316853887130),(1889,3837283095438648614929),(1892,436889297707253777),(1893,31132717826402866304253956),(1895,1787975784867405842),(1897,6778749005),(1899,99517749026964),(1901,99517749108884),(1902,2109620689871418346621656369348612),(1903,1040463),(1904,3726625151741696655376),(1906,6174646317),(1908,5704884269),(1910,1783483733065187404),(1911,1004359347591520278),(1914,125908377215149),(1915,122602056458257),(1916,53881573171250),(1917,8449590678241492107427),(1920,217709007192109),(1921,549493036850831410),(1924,549499085104234546),(1926,130307497607301),(1928,116556756066369),(1929,8523522113),(1934,9445881521099197046974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c2c6c44d10dd 0x9fc23c45518aa2 0x163213fc5511042 0x9fe13f88bb025e) (w 0x10fc0898885119d 0xf44358883d0c82 0x237c45d85670132 0x242468b84330b56)) (q (w 0x127424f849b0932 0xfac04488d7010a 0x1284390447984fe 0x135c26a83e7129a) (w 0x22622a8c4050daa 0x44c1b584f910f6 0x2f6c0428567107a 0x18d431788bb0aa2))) (q (q (w 0x235c04284790c5a 0x208223cc27f0112 0x233c080812316b6 0x10fc13487ab06ce) (w 0x2894195883d0c82 0x159c04c85df0f0e 0x2e9c2d588df039e 0x127424f84991a2e)) (q (w 0x22ec1e88405010a 0x11e4437804b025e 0x149c3b0408584fe 0x21404488d71212) (w 0x114c693857a84ff 0x1b7c13f886f0096 0x1eaa13fc527010a 0x14cc62984fb01fa)))) (q (q (q (w 0x12c22988f91042 0x21436f844d10de 0x258221fc27f119e 0x23e441044798a66) (w 0x242422987ab08f2 0x9fc467843f080a 0x216042808911ae 0x21bc22683eb0865)) (q (w 0x21445d812f0c6a 0x126c24c808911ae 0x21440888ca810b 0xa120eac1d50113) (w 0x9fe24d849d010a 0x136c1f3840105ed 0x187c2c7851909b2 0x2242958edf11be))) (q (q (w 0x110c20f85a904e6 0x1d4039827f0ff6 0x118422f845900ee 0x27c478640738846) (w 0x3b7c46f80990c4e 0xf412e8b690bfa 0x21bc042807b03aa 0x1ce03988bb025e)) (q (w 0x232a03ac52b0a31 0x1cc46b80851142 0x72c377870c80ef 0x186435988b50cca) (w 0x1dc45d88e503aa 0x1dc04484ba80ef 0x1dc41488ba80ef 0x214465849b0932))))) (q (q (q (q (w 0x12039c07311ae 0x83400240778976 0xdac4374089897a 0x2232097c0730096) (w 0x21bc04288cb005a 0x4bc44c80730096 0x1ce0fd808c8097 0x2142042c25d132d)) (q (w 0xeaa097c815005a 0x1bdc19e824f0726 0x206412782cf045e 0x43c07f881d0596) (w 0x75618c8107005a 0x207416589131031 0x41c016810f01fe 0x41c09781d50cca))) (q (q (w 0xba43a58ba083ab 0x360c53d8be70f82 0xe9c3dd85691782 0x228a13fc04b0666) (w 0xa16316862f1826 0x1e3a17bc6451825 0x284466d8339004e 0xd1c51282850b96)) (q (w 0xb2c43f86f7042a 0x9fa142c2f71146 0x14fc14288a715ee 0x267c6718a451702) (w 0x21fc37b824f042a 0x333c5a8427f8596 0xa2459b42859906 0xa16641828509ba)))) (q (q (q (w 0x43c40380d304fd 0x75440d812f01fe 0x11ac5e4427f820e 0x93c14284dd1796) (w 0x13b42f48ef8850b 0xa144518333098e 0xb2c43f80d309c2 0x4bc07f810f100e)) (q (w 0x9fc332810703aa 0x732142c1d5113e 0x165c45383c316f6 0xa64117808d17a6) (w 0xb54167819500c6 0x267c6718b510326 0xb2c43f833d049e 0xa1407f810f100e))) (q (q (w 0x41c097827f0cca 0x196416a419383aa 0x7362a789c0832b 0x756365835f0c2d) (w 0x11a2127c181022d 0x204a13fc2530206 0xa161e2884116fe 0x254a144c4b50b8d)) (q (w 0x12c54142f78096 0xeae0258a8a8673 0x214a1e1c04b1165 0x12c3a944018096) (w 0x113602587bc887f 0x1d9222cc04b0ec5 0x12c3b6445f8096 0x11a60258aa288c3)))))) (q (q (q (q (q (w 0x1d4223cc04b0f91 0x12c3a344998096 0x119602584648937 0x19c224ec04b0f7d) (w 0x12c4bd449f8096 0x15ee0258bb48a9f 0xe920f8c04b03e1 0x12c51a43a58096)) (q (w 0x165e0258c2a8b1b 0x1e7a05ec04b0179 0x12c64245a98096 0x17a60258c788bbf) (w 0x31da30cc04b1911 0x12c68c461f8096 0x1ac60258d1c8ce3 0x332a359c04b18f5))) (q (q (w 0x12c25247478096 0x7b602581ec894b 0x2fb2237c04b08dd 0x12c707474b8096) (w 0x1d4e0258a7c8ea3 0x243a15fc04b057d 0x12c61747638096 0x7be02581ee8ecb)) (q (w 0x2e6a3b6c04b1799 0x12c63a478f8096 0x1eae0258eca8f3f 0x3ac23dec04b1db9) (w 0x12c77047bf8096 0x1f26025891a8f87 0xae23e5c04b1d5d 0x12c5c942b98096)))) (q (q (q (w 0x20460258db88ff7 0x3c02410c04b1ce5 0x12c6d448298096 0x69602581a4907b) (w 0x151a3fcc04b0ff1 0x12c04945478096 0xfde02583f68127 0x3782123c04b048d)) (q (w 0x12c34548538096 0x215e0258eb28d17 0x32a437c04b12fd 0x12c3d640cb8096) (w 0x1976025865c8f5b 0x62a42fc04b10bd 0x12c203418b8096 0xe8602583a0880f))) (q (q (w 0x1aba43dc04b1dd9 0x12c3b446af8096 0x97478888728097 0x7c604a81f08ed3) (w 0x1122442c925087d 0x1d843f9488d9322 0xf342c98c048ec3 0x1fce39d82ff0cb2)) (q (w 0xfd444cc7af0899 0x110c26988d29143 0x361456b819e9167 0x232e22489dc9177) (w 0x233e106832707c1 0x18e2008c4a10021 0x110c20f87fd07a2 0x1354480463989a6))))) (q (q (q (q (w 0x234e5718dae8ffb 0x1a1c10681fb1089 0x235e113890c908b 0x237638287071155) (w 0x346383817101a1 0x66c0d0816d1be9 0x1f743fa48df8596 0xcec5fc80d11cea)) (q (w 0x175453248e58596 0x237a2eac4650f92 0x2ec1a648df9be2 0x33142f583310d9e) (w 0x19cc33c88aa91eb 0x242602b828a91f3 0x243e374858f0e65 0xae2461c6491185))) (q (q (w 0xe4c5c783cf0136 0x19d445549178666 0x81c2e1491b8cfa 0x10403f84c2923b) (w 0x24f625d8454925b 0x1f763ee8ddb0fe9 0x6524a8c3990a9d 0xa6c04680651236)) (q (w 0x71c1c382a31156 0x1c0c19d83890aa6 0x5f20cac72d04aa 0x71c28380c511ca) (w 0x83404640c58aa6 0x307444e417d83f6 0x2c3a0fdc57111d6 0x196435e491b97f2)))) (q (q (q (w 0x246c494884092a7 0x2dc414f839110b2 0xcec0fd8703071a 0x246e062836b113a) (w 0x1c0c0e78dd316e1 0x227406281fb1236 0x2aec47541fb86d6 0x1c0c1ce88ea9237)) (q (w 0x227419d83910712 0x15c4062836b1236 0x22ac58688589237 0x1c0c0ca858b16e2) (w 0x31469b81fb1236 0xdbc41240c58676 0x21041e781dd032b 0xedc44e88e503f7))) (q (q (w 0x774539491b8722 0xdbc54f882501a6 0x1f74420497b84aa 0x238c1b5889d12f6) (w 0x246c3998b110dd2 0x316062833b0e06 0x2a7c747839d03f5 0x31606288eb04aa)) (q (w 0x3140fdc36b1139 0x1f7629585bc818b 0x1ad248dc93305a5 0x163c28c49338132) (w 0xdac48b889c92f7 0x2862062c0c51112 0x3c742ce497f8632 0x265e1b8889c931b))))))) (q (q (q (q (q (q (w 0x216c4dd822911d5 0x239c062836f104a 0x26a604787aa9333 0x27f20fdc99903f5) (w 0x1cc00249998c92 0x12ec2c780890e82 0x1304424852080e7 0x2646b986bf0d02)) (q (w 0xed41f046818c42 0x72c2ce49ad83ea 0x10f431e49b19196 0x10f604c8627007a) (w 0x1c040e585e70d1d 0x34f421e86731156 0x7ea0e5c1fb00f6 0x72c210468f9482))) (q (q (w 0x26426f8dd7113a 0x31434788eb0c4e 0x7ec12e862b11f2 0x1a3e2c588ca8397) (w 0xd620e5c1cb0329 0x1b84245840f006a 0x180c57185fd05de 0x32ac38a825d0c8a)) (q (w 0x22aa01ac1cb03f6 0x1fd4177848b13de 0x9747258ae30c06 0x137438a81cb018a) (w 0x32ac0fd80350c86 0x12ec498819491f3 0xd1c3b48ae305de 0xd432181cb0e2a)))) (q (q (q (w 0x22241cb8cab03f6 0x25b201ac89d11f2 0x72e2fe86b905f2 0xe1a0fdc36b0069) (w 0x14ac03942ef901e 0x23ac062822880e7 0x6541b5889d03f6 0x6563e58d58818b)) (q (w 0x7ee2b285590ea5 0x1da62fd848b0d6d 0x21ca47cc2050119 0x22241c980c50316) (w 0x26f61c9818a936f 0x24924e0c6331895 0xb6410c876d0046 0xf3c49189351cf6))) (q (q (w 0xb661968377079a 0x121c1a580cb080d 0x2b7438989f50de6 0x277673e8c0f0e1e) (w 0x34ec08280fb0fb5 0x224c41488650596 0x20bc1a68935164e 0x12a4f1ca03005a)) (q (w 0xcb437b89131e12 0x12e4328d3b1126 0x138c0258e591051 0x212c10089e301a6) (w 0x280c4ee856b0ad2 0xb44178c0f1cfa 0x20a473e8ece8097 0x27742b0804a93c7))))) (q (q (q (q (w 0x9c012835293cf 0x27de23c8e1693e3 0x115a509c56b09dd 0x229a50cc6490976) (w 0xdac4534a3587a6 0xdbc417802d147b 0x1f2c3568d3e949f 0xc0c2308caf1916)) (q (w 0x7741e98bc5052a 0xae2528c36f105e 0xccc1c983cf03ca 0x2a4c76d41e5905e) (w 0x2f141cc88650ec6 0x77452c8a5107a6 0xae61b7882f114e 0x294626b816d1175))) (q (q (w 0x3ad4283825b1a0a 0x23ac15c884b0226 0x794449833b149e 0x79651e83c906de) (w 0x23ec27e84b90821 0x4e00480130206 0xae620b8e150edd 0x1b9e38786f30dcd)) (q (w 0x1c34327864d1381 0x14f417e4a3d8de6 0x337c200885e949f 0x36c77a88fd0472) (w 0x248454288eb01da 0x4dc645886515fe 0x23f4429870c90bf 0x23ac1a68ef50d8e)))) (q (q (q (w 0x217c417802d01c6 0x19c242fc2b710ca 0x1bd41a685f101b6 0x1c3436386c30de6) (w 0x217c4644a538c6a 0x217e542823914a6 0x199c6458c3d080d 0x217c30f8a538cd6)) (q (w 0x2aaa42fccd110ca 0x200c06d84850ce2 0x1bd41a685f10e26 0x1c3436386c30de6) (w 0xdc409f882e9007 0x298442f88a694c3 0x80429a85c690bf 0x79443e4a618976))) (q (q (w 0x29a603d80f894cb 0x5b409582570fb5 0xb2c69d894f0322 0x1234058808c8257) (w 0x2bec01482d50536 0x5b40b487db0066 0x12361658069033a 0x18c03388a91349)) (q (w 0x34bc383817112ba 0xb0c0958007091a 0x19c12b82de800f 0x11dc1518e470fb6) (w 0x1e165800708da 0x103a095c67b0d69 0x1a1c4c242c3896a 0x8f43368dc685bf)))))) (q (q (q (q (q (w 0x332462e887a891b 0x253e51d86670696 0x50a4aec49916dd 0x62a0f8c14103e2) (w 0x2742d54985873a 0x21b46a1887894d7 0x206a53bc873102e 0x205a53ec36b06de)) (q (w 0x23c41ac4a7f9326 0x1b0c3068c189507 0xa061408e2e8c1b 0x15e4364860d0a11) (w 0xa0614083668a13 0xd76366835d0a15 0x84a306c07b0bf9 0x2a261348361189e))) (q (q (w 0x288a535ca6b0b59 0x31c7524a2384be 0x135c6758d249517 0x100c515824d0fe2) (w 0x2a4e2eb842300f6 0xd7428785731831 0x14040268a770246 0x2a4c3788d870af2)) (q (w 0x15ce2f2842709c2 0x37fc62f8a6b1715 0x131c2b0835d1bee 0x361c1d683af0af2) (w 0x19ac3e34a778de2 0x1f1e71187bb14d6 0x16c46ea812303d9 0x1edc34284b10836)))) (q (q (q (w 0x1164230854f0f8a 0x224406844598af2 0x171467a8109129a 0x2a241b38123102e) (w 0xd74325868507a2 0x3461d388670d06 0xa041b086110a1d 0x361c1ae85090c5e)) (q (w 0x34456344b18af2 0x159441984b1075a 0x30643e385670ab2 0x361c1d683af0af2) (w 0x21cc2b988790de2 0x153a068c42714ee 0x7b425581231d26 0x16b453585ab0c9a))) (q (q (w 0xebc1ce85790f76 0x2a222b9cd87075a 0x48c3428367084a 0xebc1ce81ed0a9e) (w 0x1ede341835d075a 0xe743db81e714fd 0x15cc2b285590af2 0x1bc460c8d8719d6)) (q (w 0x2e23dbc0d110da 0x194c4ca88170246 0x12bc2bd854f0ee2 0xe742bc87b70b62) (w 0x15cc2b085650ab2 0x361c1d783ad19d6 0x34443686f11832 0x142c089875e81a3))))) (q (q (q (q (w 0x14ec0918e4d006a 0x168c41b836f1036 0xe742bc85010e2a 0x1b3a01acd87084e) (w 0x13e426288871cce 0xeb42b985590aca 0x15e46c3835d0e2e 0x33ac1b580348ca7)) (q (w 0x181c3088280806b 0xeb41d78b8b0a12 0x143c140c57906ba 0xd762bc81230eae) (w 0x2092303c64d0e19 0xd7453e46119b56 0xe7406880351a2e 0x3a0a01ac5791b0e))) (q (q (w 0x34640c88131bfa 0x13e238bce550069 0x142c21384c50a76 0x361c280812306ba) (w 0xd7638b85791a2e 0x7b455e88d508b1 0xebc1ce85790502 0x181c2564281875a)) (q (w 0x66c0b4898888b3 0x84c22c85b1039e 0x389c6db44598d06 0xf4422c44ad882a) (w 0x156437883ad075e 0x2064409808f095a 0x33ac1408a6b074e 0xd7440f8d871a2e)))) (q (q (q (w 0x1ea2140c5790e2e 0x12c4367882b098a 0xcac40f82810a12 0x1c5c2bc8d170de2) (w 0x194a140c03506ba 0x1c5c14084270a76 0x33ac2bc8d170a02 0x15845918a768503)) (q (w 0x10544e7435d8af2 0x48c54d850f04d2 0x1a0c140835d104a 0xa0601a85791a2e) (w 0x221a1aec2cb11bd 0xd3465785d50b2e 0x3344542823b046a 0x22240ff835d10b6))) (q (q (w 0x15642b0889d1082 0xe9c1ce85730aca 0x1bc4140832b1b0e 0xd467585791a2e) (w 0xd7453b899686bb 0xd761408d87073a 0x7b653581ed0b59 0x1ddc07b80bb0e4d)) (q (w 0x283c011864d08d2 0x142a22cc34b069a 0x1162092c4cf024a 0xeb40f685650ab2) (w 0x33ac6c3839d075e 0x4dc1ae84e11a2e 0x15e401a832b0502 0x116625d86b683db)))))))) (q (q (q (q (q (q (q (w 0x20da256c1770709 0x12c60c48371130a 0x48c4ec836b106d 0xbda284c4b11026) (w 0x504013842b012a 0x3ac56c891f0286 0x9e09184c7149a 0x21046fd84b909fd)) (q (w 0x18bc1fc409587d6 0x1c643648c591382 0x25604a850f0a1a 0x18b43178c23108d) (w 0x1c6441d8c590972 0x308a17bc50f086a 0x28cc49f43f98c8e 0xfe442389451062))) (q (q (w 0x27417b8dfb0972 0x20dc19581cf027a 0x17a411988410722 0x1d243c9826f012a) (w 0x85c45e87b101ae 0x30dc0f880d301ce 0x2a6c1d783ad004e 0x48c28488330c52)) (q (w 0x2560f684b11026 0x251441883151cd5 0x20ec25c83f9108e 0x2540a280430092) (w 0x210413488370656 0x17a411980d3004e 0x7b461b81f101ce 0x85c31483af075a)))) (q (q (q (w 0x48c28488331536 0x359a013c4b11026 0x9c1a540958d0e 0x9e28488330656) (w 0x734145803b0849 0x129c1c6822f0456 0x18c05184731152 0x66c0ce81010222)) (q (w 0x168465a847702e2 0x26b440784c10b86 0x1a1c1038323012a 0x8ae25d85c6839b) (w 0x130440742f78972 0x170425d8538862b 0x24943a343f98b86 0x12c604d8762886b))) (q (q (w 0x2a6a284c1a70ec5 0x110c53445738236 0x9a431686830c12 0x165e1348a9a8af3) (w 0xf9a2eac2db0ec5 0x58a303c4d7080a 0x21641de83bf03fa 0x3ee38180fb1876)) (q (w 0xf9a0b1ca531005 0x85427c89611d12 0xf0c2b389250a62 0xc0421f43c38e26) (w 0xbec1e046098606 0x12f404642fb90b2 0x2b417d85c08783 0x1ba4296890f0e5e))))) (q (q (q (q (w 0x194e2b089dc85f7 0x58a38bc4d707cd 0x58e30f82410472 0x82610481f90119) (w 0x187e24384810865 0x149426986e912f5 0x1d1e0db89488e4f 0x199c4a788f50c31)) (q (w 0x1c3c31a85650e1a 0x1bec1cb82d88ebf 0x1dde10381a085b3 0x24d23c9c64510f1) (w 0x2eba3d4c9231402 0x1d123d8c6fb072e 0x1ede49d8a790ba6 0x23343d881831269))) (q (q (w 0x1c7c17281ee8307 0xcb41cb86fb094a 0x2c626080b0872f 0x12964398f1110f9) (w 0x1ec602c85351279 0x379a3e2c4791949 0x19243d847c787d6 0x1d8629287608f63)) (q (w 0x101a0e1c1c30aa9 0x25d2466c6670cd6 0x12fc3aa48d58a4a 0x115c293804c8eab) (w 0x24f6293803e91bf 0x2fe05f812309a1 0x134610085310b81 0xdbc0998d131745)))) (q (q (q (w 0x340a4a2c113077e 0xe1c0b482270b3a 0x89e4a287030712 0xdbc4a2c2291029) (w 0xe1a4a7c3b710a2 0x2d8c27f84d711ae 0x393c4eb48d789f2 0x265e26b8ba292f7)) (q (w 0x12e24d6c11309f2 0x23c24d6c9ad03da 0x44c27c89cf89ae 0xcec113886493b3) (w 0x149c25c8113005e 0x14cc293885d0502 0x2172017c9d90972 0x26b62938227935a))) (q (q (w 0x21944a78ddb1745 0x89c432494f935a 0xfac3cc888d0886 0x253c24b8c8f10c2) (w 0xbe0898233005e 0x14c43658a7b1029 0x13f41f5897b0bea 0x218431a885d0466)) (q (w 0x243427e422790aa 0x11243ce860b17aa 0xdbc40a44978e06 0x125c20b8c9b0c17) (w 0x21744e7822710ca 0x21544ec833b0226 0x31cc4c8402f805e 0x20e0418e08844f)))))) (q (q (q (q (q (w 0xdc45d816d1745 0x44c01784d309fa 0x99c52887d2805f 0xbe089802f04a6) (w 0x27a224bccc50899 0x13470f47998e76 0x1e7625d84b911b6 0x289a446c73b121d)) (q (w 0x94c60648bb8bb6 0x181e30384fe84a7 0x20c44a7c02f1d69 0x30ec129497b94b2) (w 0x26b642688311d6a 0xcbc19889f11c39 0x273e1a58cc90fc2 0x13546a583511b41))) (q (q (w 0x1e621a8c6450daa 0x149462d49d98e06 0x13544168b7493e3 0x24042e28a1f101a) (w 0x171632184030a66 0x24d411980d318d9 0x5f42e14a019246 0x2052513c73d0e82)) (q (w 0x3b407180db0786 0x1c34363834d01a6 0x28ce33c86008787 0x81c17b4a4d96ea) (w 0x1a1c4614a518d0e 0x1ea619687a894a7 0x2e92534c4250d7d 0x2bc448f4a778ad2)))) (q (q (q (w 0x29f633388610cca 0x130425a801916e9 0x1ba42c78a270e82 0x21340428aee8033) (w 0x199c430866514fa 0x12ec2278a5e944f 0x90a227c8550832 0x2acc69c843b003a)) (q (w 0x184c135844f07de 0x1b0434184a90c2a 0xc8c3c687b50d72 0x113e2e58137025e) (w 0x2acc53ec36b1099 0x113c3248a7f90aa 0x4bc191899b0e7a 0x1094310444f826e))) (q (q (w 0x1994191849f089e 0x29dc2268137025e 0x216042862a889f 0x21924cdc9211099) (w 0x29fa227cd41089e 0x127c4cf844f14a6 0x4dc097802d0cca 0x12d45ba444f94ee)) (q (w 0x20c41038d4d0b86 0x15c4262856b0d0e 0x13b427789e1109e 0x4dc0978be70e36) (w 0x268c00c885c94ef 0x278409b812f0e7a 0x289c1f58a7710ca 0x6632586f30c9a))))) (q (q (q (q (w 0x6600c82c5089d 0xdb648b836d10a1 0x2484227c36f1099 0x205200cc019102a) (w 0x94c1ac464b86e2 0x2134418833b157e 0x289c1b6884e944f 0xdb6418884d020e)) (q (w 0x29f2513c30f1611 0x8044184a779242 0x14b4670856b0b82 0x642c78a77025e) (w 0x24841b6452d8e76 0x20c41008a611c62 0x4bc670856b1346 0x14b442e873b0032))) (q (q (w 0xfe24d1c37106db 0x13844d188151c1a 0x268e296885d0e76 0x1d0440a85711675) (w 0xdb44d1817d0416 0xdb6296885d098e 0xdb44328019141d 0x4ba00cc01913aa)) (q (w 0x213a1b6c36b06de 0xcdc6ab44c78dee 0x1bcc37a844c8a5b 0x215429a81549347) (w 0x2a6c49d80510236 0x85410b81290fa6 0x1f241a5877b02da 0x1bdc37989a3109e)))) (q (q (q (w 0x8041d5819b0d9e 0x138c2b485610ab6 0x37c079832b01a6 0x3c441880eb102a) (w 0x1134327870c81e3 0x193e271855b0d9e 0x27561b689dd1099 0x249419589a30c9e)) (q (w 0xdb442680df01e6 0x15a44ee40df8032 0x37e1b6884d01be 0xcac327cb791245) (w 0x138c3674a7d909a 0xd2c569821d14ff 0x213400c832b0de2 0x27a2544c0df06da))) (q (q (w 0x1b3c07883910dde 0xd2c10b821d135e 0x275427185610e76 0xcac06f8a8910ca) (w 0x6600c836d109a 0x1dbc2b8812510b9 0x60409b84d1057a 0x235206fc85b01a6)) (q (w 0x24ec42e40f18dd2 0x1094340837286db 0x1dbc09b8229133e 0x9a410b80b5141a) (w 0x8c1a389af0c52 0x12e428844d18e76 0x1cd436c8b6300ba 0x264268839113d2))))))) (q (q (q (q (q (q (w 0x134639d80d310b6 0x14c442e865b1029 0x196c15c44e38a4a 0x138c5b1890f10ba) (w 0x214215cc0d310b6 0x1cec5288a61128a 0x874487836c8d03 0x138c15c8b63042e)) (q (w 0xae601180d310b6 0x1dbc1b6c65b10b9 0x85c08d80b501e2 0xae41c889af0c52) (w 0x13443408855007e 0x60400c885b0e76 0x85c3db42b98046 0x105c70a84d18ede))) (q (q (w 0x1cc246ac0230cb6 0xe443418ae31b62 0x21844d786150c8a 0x8cc11c8217043a) (w 0x17443268614843b 0x1a744d1887b0e1a 0x2a6c3b789250272 0xcac1a580230a5a)) (q (w 0x6c26345d18c66 0x8a43a288510ebe 0x16b24eac02301ae 0x19ac384846908de) (w 0x16b636786f50be2 0x8744ea82bd1029 0x18cc46a885d0dd2 0x34c0c0801910b6)))) (q (q (q (w 0x2154195834b0572 0x274c28888ca843b 0x10943d286ef0426 0x215450688610ebe) (w 0x1d7c43048d58132 0x1b7436d86ef16da 0x26bc1c889e90db2 0x87422488d504d2)) (q (w 0xae4069801910b6 0x87642a832b0696 0x36c44698ddd0841 0xf403d862715c6) (w 0x1dba46ac0990892 0x8c00c818113aa 0x1aba544c32b069a 0x1d7c66286f50802))) (q (q (w 0x23544308b490472 0x8c29689af0722 0xcac00c834d10b6 0x1082357c233084e) (w 0x109439a863f0b1e 0x217231fc73b0132 0x18fc01f8a7901e2 0x26bc54d83910236)) (q (w 0x30f420040f1884e 0x174437986f51006 0x3c4357834d0ebe 0x8e4195885b0c6a) (w 0x8741a640f18482 0x16b22e8c4270656 0x14a44b18571156a 0x275405d86f3102a))))) (q (q (q (q (w 0x1d7c4288a8901a6 0x174439e873b1242 0x8e431a832b0dd2 0x16b62e58427007e) (w 0x133c4908a890571 0x16b442e84170a1a 0x1c9427c42b98472 0x1b6436f842101a6)) (q (w 0x10943d282131242 0x84e21382b90132 0x26447f8dd716e9 0x1ba42c7873b17de) (w 0x34c086899a8573 0x26439c45ad857a 0x20c410e88648ba3 0x21440b1834d130a))) (q (q (w 0x187c24f46af8656 0x105c1e18c8b147a 0x17942d6885d0c66 0x10243ac8b748787) (w 0x13e427f89a70daa 0x189c4328ceb0a62 0x108472a83c3007a 0x37a1e1c5ad084e)) (q (w 0x1a1c3e98023042a 0x214474489610696 0x7b41a689850a62 0x134206fc32b09c2) (w 0x2a144908e150046 0x37c4328627082e 0x4dc27083c31062 0x109c2d6842110ba)))) (q (q (q (w 0x17ac41040df889e 0x18d43788a0f19be 0x2c646f743c38472 0x174418841701b6) (w 0x13fc1f5873b043a 0x108409b853113a6 0x248401180d3084e 0xd2c1e188650472)) (q (w 0x2184227832b0c6a 0x1762d6885d01be 0x8c40080db0801 0xe441cc821289a3) (w 0x6c05a88510c52 0x213c26888310ede 0x1d7c66f86f70dea 0x2194078826900ba))) (q (q (w 0xd2c01182390786 0x2184227832b1242 0x217409b84e101be 0x25641ac405d8b5a) (w 0x1f4c1168a0c81bf 0x2d5c01f8131019e 0x14ec2ca86e90aaa 0x1354206805d084e)) (q (w 0x14bc39940f18e02 0x29ec497839110a2 0xca4448884f0263 0x17440a85db16da) (w 0x213c19981308427 0x162c2aa8213115a 0x149442e870109aa 0x4c602e8815134e)))))) (q (q (q (q (q (w 0x84e297822910a1 0x3c4098844909c6 0x103402e8815134e 0x133c023888481e3) (w 0x158c2868143140e 0x105c650826b04da 0x1ba4319885d0246 0x48c65341318892)) (q (w 0x3184673885d0ae2 0x1ec2ed803f0fa6 0x135402e8815084e 0xcf41a6884c845b) (w 0x1b9419480c70fa6 0x34c27a8131045a 0x17440a870101e2 0x3c626a840d07d6))) (q (q (w 0x10dc10f80470671 0x55c20a837d140e 0xba42b885550a46 0x1c7438f811b0af2) (w 0x217437d83651b06 0x22a442783a714f6 0x13c2098c3290dba 0x148c01f807b007a)) (q (w 0x29ec08d857110ba 0xccc1d389f90f82 0x17440a86f1084e 0x176c4f787d2843f) (w 0x87c4278e410dca 0x135407888650262 0x17440a83eb081a 0x87e1b588508263)))) (q (q (q (w 0x162443182e1169d 0x2192116c4d50a4a 0x12bc5eb43c399d6 0x1c6c2d883af0d0a) (w 0x2f7c2b88abb1ac6 0x14fc34e83c31062 0x357a1e1c8650de2 0x20c45ef85711ada)) (q (w 0x109c11683c303be 0x8b602e881510ca 0x245c1e1c21f1099 0x213a227c3a70f52) (w 0x1b5c01d844f045a 0x5dc2f7403b90ca 0xe241c388cf0fa6 0x213c428868713de))) (q (q (w 0xa041c883a7073a 0xf442e84210e9e 0x1b5c368803b0886 0x368407888650262) (w 0x17440a8427081a 0x94c48f884c8077 0xf42ff40f18466 0x135c06f413180f6)) (q (w 0x38c45784fd109a 0x17440a8a7701a6 0x8b47108850845b 0x1b92116c05d102a) (w 0x134c3838bdf0a26 0x113c33c8b74889f 0x3c42ed83411796 0x34c08881010fa6))))) (q (q (q (q (w 0x21742698c5b09fa 0xec116883103da 0x34c089899a81e3 0x2142268c831089f) (w 0x37c4268c37039a 0x135c42e81230e2a 0x27c426888af09fa 0x2054116883101e2)) (q (w 0x37a078c03b00ba 0x135c371884d0226 0x9a420b869a81bf 0x109c2108a9b0a1a) (w 0x1b5406f885d0246 0xcac53640df898a 0x13f4089822d909a 0xec02e881501be))) (q (q (w 0x176c1a086e481bf 0x44408087d309a3 0x37c26986e909fa 0x3c443287030076) (w 0x20c466a884c81bf 0x138c19d88f689c7 0x1c0c37489f109a2 0x84c32d44e389fa)) (q (w 0x40c08a87d30d52 0x14ec116805d102a 0x13dc27e84e310ba 0x84e02e8815084e) (w 0x8b6418813f1099 0x2dd411689591465 0x84c36f84d709aa 0x2054078886501be)))) (q (q (q (w 0x196a06fc03b00ba 0x24bc04288510a5e 0x2162f28679154e 0xcf465082b114e9) (w 0x5ec3e98131010e 0x339c4d0811504a6 0x1354380858b09fa 0x2a944f8885d16ea)) (q (w 0x37c42786f71062 0x21401d805d102a 0x20c455289f110ba 0x1bdc01d805d102a) (w 0x2932042c0df109e 0x1b7c26b84d512b2 0xec042811309fa 0x1bdc48c8a00810b))) (q (q (w 0xec042884d01e3 0x20c2042c0df109e 0x1ea44268aa70226 0x134c4f884fd074e) (w 0x21941d38a7b10ba 0x37c4278333010a 0xee02e88150076 0x1272042c39d12f5)) (q (w 0x1c34389813f0dea 0x13fa06fc4e11692 0x121463f41319caa 0x205406f870d0e26) (w 0x150c38740df90c2 0x17ac20389a30d9e 0xd3c73d834b08ce 0x18d406f866b0cce))))))))) (q (q (q (q (q (q (q (q (w 0x17440a803b10c2 0x161206fc84d0656 0x48c53d850b036e 0x27c423c885d0faa) (w 0x1bd42f883eb07da 0x1c3436386c30d8a 0x218431a8b49141e 0x5ee02e88150076)) (q (w 0x84e7328795087d 0xb5c02380490671 0x73c0be8141028e 0x153a116c6870b8e) (w 0xe640ee8c8b17a2 0x155c116885114b2 0x85406981131062 0x23ec27c81650916))) (q (q (w 0x109c269852513e2 0x199c06f805d102a 0xec430817b0cd6 0x8b6114886482f7) (w 0x17440a821f13b6 0x37e0bd885d01be 0x388c385866b08d1 0x19c4023843682f7)) (q (w 0xd8c20e8335124a 0xba434487b51b22 0xeb42ba871d089a 0x94e31a81ed170e) (w 0x216a16bc6f70ebd 0xe4446b43398032 0x44c19d8eb5005e 0xf4431b402f909a)))) (q (q (q (w 0x253436a890d044a 0x257c27c84ff09aa 0x13fc1f582331322 0x2152112c8d910c2) (w 0x34843b144378fee 0x9400f814688cf 0x15f40dc401f87ea 0x3022012c121035a)) (q (w 0x12e43fe41218caa 0x21942e28944835b 0x216c470885d03da 0xe444a741b98032) (w 0xe7411643f5935a 0x215402e88151262 0x6e600c885b0372 0x24044b086df1215))) (q (q (w 0x2152116c1b90a62 0xce411684e380ba 0x21740698a72845b 0x20540ee88e109fe) (w 0x216c20181b90972 0x144e1e4822d025e 0x144c4188131005d 0x245c42784b90806)) (q (w 0x8b4097885b0372 0x113c42d41318792 0x113e1e4822d025e 0x248454d80231c89) (w 0x48c2f28e7b150a 0x144e116881510ba 0xfd60c083f51099 0x155e269852509f1))))) (q (q (q (q (w 0x1c1422783f50a26 0x6e448b884f0076 0xf24116812f10b6 0x27a201dc13110aa) (w 0x1c0c39d890f06da 0x29641c8839d10ca 0x4c442a803b1062 0x213c0dc822d102a)) (q (w 0x196c305403b922e 0x2052097c73b13d2 0x245c427808500ba 0xe444bd860a810b) (w 0x219448b884f025e 0x18d40b1884d010a 0x1b9a042c03b10c2 0x24a434e812f8732))) (q (q (w 0x2142b381e314c6 0xf4c335812e810b 0x4be0f188011252 0x8a402687b11029) (w 0xe74432873b13d2 0x26bc42641318722 0x20543b182db06de 0xf3c52c809b03a6)) (q (w 0x21840978131079a 0x217404288550076 0x15c455d8864825f 0x73c17b85bf0e76) (w 0x159c25d84b9079e 0x23c1b7820e8263 0x2d240b1854f109a 0xbdc2de862f0382)))) (q (q (q (w 0xe64432873b13d2 0x4c41c8839d0736 0x15b42af84b90976 0x21841e4812f0ace) (w 0x217404288550076 0x1e6443240859062 0xbda097c391073a 0x12ec39d89fd0412)) (q (w 0x7b406f84368263 0x1c14381870710ca 0x245c42780850db6 0x16f2042c33910ba) (w 0x12ec06fc73b0b1e 0x1fea116c5270373 0x1c4c1e98481013e 0x8b42b381e30b66))) (q (q (w 0x322c19c8085084e 0x8b6418803b1692 0x22342b3846714c5 0xdb61c8839b0732) (w 0xae42c7803f12c5 0x21541b689290a4a 0x213c38186e9045a 0xce40428831122e)) (q (w 0x26c0e9854e810b 0x2fd41e78d070ada 0xe74378897715a6 0x322c5a4808510ca) (w 0x1422042c03b1062 0xf341e782db0136 0x253c42689af0c52 0x216c0428917109e)))))) (q (q (q (q (q (w 0x2504296422d8032 0x24845428cc5044a 0x14cc02c8785005e 0x17442a86490262) (w 0x2d244308917109e 0x4241e582ff0076 0xe744328229102a 0x6442d8085045a)) (q (w 0x205453084e2805f 0x11e42ef878f0e76 0x1c3c38986f50cd6 0x6442d808510c2) (w 0x8b41ce88650732 0xbc1e9803b1692 0x1abc22d884c8263 0x1cec09782f70c5e))) (q (q (w 0x21401d88610792 0x2194381801910b6 0x245c427822d073a 0x6601783d3039e) (w 0x642b285590bbd 0xec5a4802f0262 0xbe39d8a608033 0x23d42f58f030899)) (q (w 0x199c335834b15a6 0xcac01dc6f1141e 0x4be4f28a6c810b 0x5b43e982150e89) (w 0x38c06b88311b0a 0x100c42a805d102a 0x213c0978409081a 0xd2c53e82330046)))) (q (q (q (w 0x283c490866501a6 0xcac1a3808510c2 0x8746cc8814825f 0x64428873d00ba) (w 0x2154490812f10ca 0x1a04263861880bb 0x35c4188cc50036 0x2d241b8881501c6)) (q (w 0x219400c885110c2 0xd2c1a6805d025e 0x34c02e89790656 0xcac1a58233069a) (w 0x171c2c983c08037 0xf0a02ec17d0b82 0x71c2ce412f8032 0x45427d41318aa6))) (q (q (w 0x6c09741c7880a 0x4be00c821e8037 0x9205ec0bd13f1 0x192a012c1d7075e) (w 0x213400d885b189a 0x6600c8851025e 0x6e38283410751 0x13c2097c4d30a75)) (q (w 0x4bc27f41d78df6 0x6bc0a8412f89fa 0xa4437e843106ee 0x21d20a8c32d08c6) (w 0xdac4394035806a 0x8761ae88e2835f 0x22ea10fc281104d 0xcfc23a4225849a))))) (q (q (q (q (w 0x2d5c6e18da1067a 0x8b627e86e9057a 0xb0a140c7790251 0x7dc47c42918976) (w 0xb0e11d834a8573 0x20f43868e590d8e 0x13242ae84e88673 0xdb6292891086bb)) (q (w 0x11e21d4c98d0e69 0x1a3403c87e30aee 0x2e2430982e9170e 0xbac65840798b96) (w 0x17c21e0c3cd05d7 0xf0e2e586350cda 0x26ec3f58b4913ed 0xfd615b85e50cda))) (q (q (w 0x7660ec81eb08bd 0xfd61e183ed07e9 0x16aa21bc57518a9 0x16aa227c54b0a8a) (w 0x11e222dc5490a86 0x11e2227c44f0de6 0x309c367845b195e 0x184c214844f07e2)) (q (w 0x172c1e183ed07ea 0xc0c22f43c38c6a 0xf0c0ec83d3187e 0xc042e583c08787) (w 0x209a1e0c6350786 0x258a1e1c8250a4a 0x2740a243f58a4a 0x1f6a214c0490872)))) (q (q (q (w 0x2a5c038444f8202 0xdb6269836c80e3 0x197c15682f101f1 0xbc618f8018855b) (w 0x6218fcd291065 0xb440b431d863a 0xedc398445b90e6 0x15a43a544638e06)) (q (w 0xd0c3f8446781b2 0x134c38186a9118e 0x131e59a80188903 0x13264e086c9110d) (w 0x138e3a985651dc9 0x142664684f1852a 0x19bc3348c8d057d 0x8240024513950e))) (q (q (w 0xcdc72b86088a93 0x9a41b48363034e 0xf341e787930f0e 0x12022a5c07b0bca) (w 0x145c2898873143a 0x189c2e8863f0e4a 0x1ec381844310d2 0x21f443a854b0722)) (q (w 0x21a4049886708f6 0x27c44394481826e 0xfac1f683ef057e 0x1c3436186f50be2) (w 0x32bc43a866d0c6a 0x8a440b43ed90d2 0xadc23d887d0902 0x21b41f6887910d2))))))) (q (q (q (q (q (q (w 0x19bc2a0876487db 0x25dc56983cf173e 0xe743788a0f1576 0x205c39d82fa8903) (w 0x163c3938873005a 0x21f43818875007e 0xfb448b88670902 0x323427142fb90d2)) (q (w 0xbee434829505f6 0x1ccc00280ab0d81 0x1cec25d852b0b1e 0x1bd437489830ea6) (w 0x1994336866f0dde 0x2b4c389870f10fa 0x37c25240ab852a 0x19b443c88e10976))) (q (q (w 0x6e443e40df8a56 0x7ec29580df141e 0x21d414a82fb0156 0x12e422d40ab90d2) (w 0xe6c3b240df8a6a 0x15ba0dcc3cf07a6 0x6ac0d381d31412 0x20cc017887c83f7)) (q (w 0x153c3b281e112ee 0x6e43c7881703f6 0x142423c84990fa2 0x21a414a8caf0156) (w 0x21e44c1898e805f 0x21cc38686650cda 0xae20fdcc0f0a8a 0x12ec39d85c71332)))) (q (q (q (w 0x21f4434850901be 0x15a42b688330f7e 0x142406f81fb005e 0x1343d8402f90d2) (w 0x1cec3c7843d102e 0x1bd443c84790372 0x21f4332866d0cde 0xbc56987130e1e)) (q (w 0x2ac2848501052a 0x24ea017c869195e 0x105c36186c5162a 0x27604e83fa81bf) (w 0x3a44337854f0372 0x105c06f870f0e1a 0x1c0c39d89e90c66 0xe741cd886710fa))) (q (q (w 0x32bc14a83910726 0x2ac284802f10da 0x1ab4234402f90d2 0x1d442308c8b0f96) (w 0x7ee1e68303195e 0x6ae0d581a71205 0x7ec11489db10f9 0xa5401783cf0356)) (q (w 0xadc43480ab0a12 0x2ae20b889e805f 0x6217dc2330c21 0xb4471425984b2) (w 0x6542ef43ed904e 0x65665788570dea 0x20aa1fdc9370031 0x541f2443d805a))))) (q (q (q (q (w 0x6222dc017001a 0xc9c35d425184a2 0x244c64680bc894b 0x2f61d383330dee) (w 0x2f605e856515a5 0x2702256c3b50959 0x396a271c26d13ee 0x5242df45178c8a)) (q (w 0x5260b28557096a 0x27ea2a4c4bb0a91 0x62141c29f0506 0x22a4372454b92ca) (w 0x158e33d80188abb 0xe5a108c2110031 0x12e448041838306 0x2b8c75b87c8872f))) (q (q (w 0xcbc1a982330476 0x13e465180d30662 0x74c0f7432f89ee 0x306c14a83cf03f6) (w 0x12c2198c6f1073a 0x25dc1e78d0703a6 0xcc4378839d08f6 0x341c1cf8bf48663)) (q (w 0x7bc38f439f8de2 0x1bc41cf8331073a 0x215c23783d28663 0xe7e1cf86f10742) (w 0xcc63788e050661 0x232a131c2630031 0x621d0c73b0b1e 0x19e43b44575961a)))) (q (q (q (w 0x15e620b8a6e8aef 0x15f625d83d11089 0x192409382331211 0x1676198881a824f) (w 0x2dca2d5cdfb1085 0x272c2d845ad9226 0x171677d80188b7f 0xa22062c0c510e5)) (q (w 0x298444b45d18412 0x314c18b45ef906e 0x48c42143178dbe 0x163c28e460b9026) (w 0x192e26985250dd2 0x15c42c88a270e3d 0xb3400c45918d0e 0x186e323861a859b))) (q (q (w 0x316c4b08a8107c5 0xa6c00c467189a6 0x19c629486708537 0x178413882a70461) (w 0x9c641c80188463 0x6dc3e242a78196 0x8ec49341ef83de 0xd2c49a8547046a)) (q (w 0x22f43e583388cf7 0x32341a6823501ae 0x1d72340c32b0696 0x26ac2b08a8f003a) (w 0xcb433d40eb81d6 0x20e44f180188cf7 0x1aa64e680188d1b 0x283c3328d4b072d)))))) (q (q (q (q (q (w 0x39451443978806 0x19bc72c89a28d5b 0x326c20a874e8d5f 0xaec48982968dcf) (w 0x95612a8018852f 0x6215dc3190031 0x98400c426584ca 0x926124801884c3)) (q (w 0x6212bc2570031 0x19d400c43198cfa 0xb5616a80188ceb 0x62167c2cf0031) (w 0x19400c467d8cfe 0x1a6034801880cb 0x62169c2d30031 0xadc15842d185a2))) (q (q (w 0xabe15b82ae8563 0x62036c2b700d9 0x19c00c429f853e 0x19de33b801880cf) (w 0x62150c2a10031 0xadc03742a38546 0xc36186801880df 0x6214cc2990031)) (q (w 0xa7400c42c98592 0x1860308018853b 0x62031c0630031 0x271400c467f933a) (w 0x196632c80188df7 0x6232fc2b70cbd 0x53c00c46fd958a 0x1c964528018829f)))) (q (q (q (w 0x623a5cb2b0031 0x24fc00c431b8636 0x1d4e15b8c388ea3 0x6215ac2b50031) (w 0xadc4f7475d948a 0x1de652480188ed3 0x62253c2b7094d 0x34ec00c47879622)) (q (w 0xbb617680188f1f 0x623d4cb370031 0x20400c42cb8596 0x1a5634a80188103) (w 0x623e8cd950031 0xf1c00c47d39ca2 0x1fde77a8018878f 0x6239fc73f0031))) (q (q (w 0xc2400c47fb95c2 0x88e11180188613 0x8a23fecedb0031 0x31a400c4229856e) (w 0xbce17980189007 0xe2a159c2b70565 0x2f0c00c438b856e 0x1ad635a8018902b)) (q (w 0x6234bc6970031 0x1bac00c46a18d42 0x201640280188dd7 0x6234fc69f0031) (w 0x13cc00c46f98df2 0x20c659f801889e7 0x62027c04f0031 0x61400c463b8c76))))) (q (q (q (q (w 0x52e0a58018830b 0x620cbc1970031 0xc2c00c483992d6 0x145628a80188617) (w 0x137a222c2b70889 0x24cc00c44df856e 0x1fce3f98018907b 0x62422ce190031)) (q (w 0x246c00c484d9bb2 0x21464bf8018909f 0x6207dc0fb0031 0x4ac00c485592a6) (w 0x215e47280188257 0x62003c0070031 0x11c400c45078a0e 0xab615b82ac88e3))) (q (q (w 0x6215bc5170031 0x123c27b40198506 0x2fdc0c988368507 0x10f621e88a28327) (w 0x2a7a247c2610e2d 0x181c27c451791ee 0x216e49788c08c0f 0x3442ec1191039)) (q (w 0x123c1ac4861802a 0x20e438b448f8df6 0x13f237dc6db0616 0x239a432c8af091e) (w 0x374275443d887a 0xa8433140dd8996 0xe440c542a18bc2 0x132e34886ff0e62)))) (q (q (q (w 0xf341e78cd30961 0x68c2c987350722 0x1b4c331829d011a 0x1fcc35e84c10996) (w 0x12c637f86910cea 0x26c3b181a70c51 0x69e1e683cf19a6 0x132e2e5862f0722)) (q (w 0x117431785cb034d 0xcac06f8820834f 0x210c2f0c5cb0c5e 0x1ec41b947f39076) (w 0xae42e14821868e 0x1cac34c81630fe6 0x1ba439d8cdf0c5e 0x218600b8860910b))) (q (q (w 0x1cd435e858b0632 0x1f32442c73b110a 0x546d3800d0bc2 0x162c18c800d802e) (w 0x5639d87350d7a 0x1cac34c82090b85 0x1cec66f8885002a 0x54c2e040158dd2)) (q (w 0x1fcc14582b906e6 0x1a9c30a816304d2 0xd1c341872b0d32 0x1341198821002a) (w 0xaec11c83c90dd2 0x12c466f84cb034e 0x18bc22e85cb0e76 0x1cd42c5800c82a7)))))))) (q (q (q (q (q (q (w 0x208400a84b502a6 0x1ba402683c90472 0x337c26582bb034e 0x18bc2e5873b0962) (w 0x330a006ca8508ba 0xf341e78cd30136 0x1daa00ac62f0b96 0x194421840bb8176)) (q (w 0x69e0918a9a82a7 0x22fa1d2c9250749 0x232218c81f005a 0x1ccc43086990b32) (w 0x65222ecb3d0e62 0xcc406419588de 0x158c26385fb1a92 0x22e40bc8dc28067))) (q (q (w 0x3572258ce410686 0x25b435d44cb8722 0x17860b781988b33 0x1ac63588d5b1345) (w 0x1ac2395c4610f95 0x18923b5ce7b18fa 0x287c697804d0cf2 0x100c70f81ad11c2)) (q (w 0x1f2e25c84bb0c86 0x45c1a9823d00d1 0x125426b80d30052 0x4dc69784f709fe) (w 0xbfc51a4029868e 0x128435b86bb0d0e 0x115c3e588fd0052 0x13fa014c4b90976)))) (q (q (q (w 0x19d4697411781a6 0x45c1a9823d0632 0x1f2c47e84b90052 0x34c2a884f88053) (w 0xa625c80291242 0x13422a8043192d 0xa447984b90976 0xf3c26588928053)) (q (w 0x212c52888a70cba 0x34c0718b631886 0x1f2c47e84b91242 0x1a1c1b940298052) (w 0x106430986830d7e 0x8f43a482bb0f66 0x39ec4e782390482 0x140431c862f0b96))) (q (q (w 0x1f2c47e86490052 0xd1c09b84270976 0xfac08b402989c2 0x25c21d81470997) (w 0xf3c16e8307013e 0x1e8411e863507a6 0x592183ce7b198a 0x132c1a944f78a4a)) (q (w 0x38fc3bb44cb9992 0x34c07181171096 0x132c18388a71242 0xa446486350bca) (w 0x354428a83e2822f 0x197444982cb1a3e 0x214c2f843079096 0xc1c071834d0d96))))) (q (q (q (q (w 0x13d46648233047a 0x18d42f283eb1c7e 0x1243b143079192 0x132e16e81471762) (w 0x218414d80690101 0x20c46af81f70572 0x22bc32e88930f1e 0x132c06980e31096)) (q (w 0xf3c66e8391026e 0xc1c464863507a6 0x24d2040c029022e 0xe4419686f7168e) (w 0x81c00387511126 0x1a1c246813f1096 0xa44648081114e 0x7140a5808c8103))) (q (q (w 0x1d443bb819b00c6 0x29c4103831d0d0e 0x212a08bc0071126 0x20447e8117027e) (w 0x217403382d2838b 0x2a4415c895b0536 0x24bc44982cb0f1e 0x38c425855711e6)) (q (w 0xbfc1e784cb01a6 0x158c0e288a707a6 0x23f401488c9026e 0x38042f441c58102) (w 0xc0c1808cf3178a 0x71401488c907a6 0x212c2ab81cc860f 0x229c49080d301c6)))) (q (q (q (w 0x1a4c16f448d860e 0x36842e186730982 0x132e32286870b42 0x934046805b1365) (w 0x5bc48e87db0982 0x5fc27e84cb0aa6 0x343c10383230d0e 0x234a0bfc5570c8a)) (q (w 0x59c3ed85db049a 0x1914687817f02d6 0x139e25a84e682ff 0x17e41458269034d) (w 0x170c3608c0109fa 0x1b403e84c10146 0x155c479817f0332 0x38c42582071a1e))) (q (q (w 0x1914273813701a6 0xcb41a686870646 0xc1c453848d1126 0xa404088fd038a) (w 0xa462688ea8053 0x396435786188053 0x1e12040c339195e 0x130a051ccaf1cb2)) (q (w 0x158c20481cb0152 0x1fdc39f82591006 0x23f407386450146 0x1dac0d285a305fe) (w 0x23ac1e483d31262 0x28e0148e7b01d6 0xb3c26186050d75 0x1a542048ae50636)))))) (q (q (q (q (q (w 0xc8c39f82590ac6 0x396443d417f8c8a 0x232434e817f195e 0x101c33388fd0fee) (w 0x244c4dc89230aca 0x323404080071126 0x39ec05188a70926 0x3354075884b11d6)) (q (w 0x502014ca650052 0x14e2051c11f01aa 0x3562e385c30b12 0x21f208fc1e51d3d) (w 0x17820d2c1e5027e 0x9cc14541a78202 0x59c26541c5849a 0x69c29284fd0332))) (q (q (w 0x1f6c38b89070202 0x1f2c02d806d038a 0x343c343832309ce 0x165c34d41678c8a) (w 0x69e08089870dae 0x9cc4fd86d70d35 0xac40d387db049a 0x73409985530246)) (q (w 0x149428885a111e6 0x13042e385c30022 0x4dc0b3807f00fa 0x343c3438029039e) (w 0x69442581170c8a 0x21f408f88eb0f96 0x1614287416783ca 0x14fc479880b082e)))) (q (q (q (w 0x34bc3eb85570c52 0x3964069813d0272 0x8ec4908e7b15ca 0x45c0b38a850466) (w 0x21f427381a51096 0xa40f283230c8a 0x47c47587cb1192 0x7941b941178d0e)) (q (w 0x171208bc137022e 0xd6c1b2411f84a2 0x21f419580290722 0xa40e7809503ca) (w 0xb2c40a844e827b 0x19744498cd10f1e 0x774425802d11d6 0x79443e813d114e))) (q (q (w 0x45c47e8029039e 0x33144918892822f 0x39ec66886b1000e 0x7a445381e510fa) (w 0xa408b81df1096 0x1a043fb817e800f 0x79443e8d2d11d6 0x77c42581e9114e)) (q (w 0x1c47e8029022e 0xa601e8620800f 0x204a08bc36b1065 0x4f608b8371189a) (w 0x39f449083ab14fd 0x204c0c48a030656 0x15a409e8837005a 0x1f120b3c7090ab6))))) (q (q (q (q (w 0xdbc409417f836a 0x4f441b802d0313 0x6944ee8832834b 0x694419416782ce) (w 0x15a437987c4834f 0x1c4c3868c0f036a 0x20ec6fd8dad15b2 0x20dc2708f1102ce)) (q (w 0x140402687b1027a 0x2a1c01688130252 0x3cc12282170ef6 0x268c662878d069a) (w 0x278c73e87130ad2 0x59c38686c70696 0x3ce0d3813d106e 0x232094c2bb1185))) (q (q (w 0x5dc4568659009e 0x59e0138842809f 0x5de22484431096 0x164c18c84b510a9) (w 0x148439a8701107e 0x69e39d809913d2 0x6d629e829b05f9 0x3ae07581cf029d)) (q (w 0x20d20e2c3711025 0x1994260891310b2 0x69c41e80990d7e 0x278c425873b0576) (w 0x6944198f110ca6 0x1384212813d106e 0x164c39240f381e6 0xedc297838a827b)))) (q (q (w 0x1ccc09e8b06834b 0xedc381852f02fa 0x72e48b8834827b 0x3a020e6c4d3138d) (w 0x43408181150232 0x9ce283869f0233 0x211c11489bb1095 0x210408c835904ba)) (q (w 0x8a61b7881301e6 0x24bc42189310aad 0x8a419d88350726 0x204c07988410232) (w 0x72a114c83706de 0x20dc079884104e6 0x2298452 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,9445732883617782431840),(3,17046683673),(6,77078134155931315805364277),(7,1153051262348558529),(8,9445791439210440949862),(9,68916630976877347308986464),(10,91882162774890302098808869),(11,128657491853475),(12,70428378443608906261618732),(13,129205368479907),(15,97926090784102505085403161),(16,1787947745307435021),(18,69825498177561),(19,85770430504988),(20,9408902453010965594214),(22,5704785945),(23,105565196288045),(25,70126147119328881762574380),(26,963869284827406388),(29,69825766793266),(30,15638241382),(31,13423403111),(32,1144045712696524903),(37,9371513495779763822645),(38,14362927207),(39,574470373816906349673381584940),(45,900803498022609028),(46,77380661267701892436574304),(47,77380661420849020255346832),(48,79724056453164),(49,86321394720812),(50,112709673787436),(51,86321126219820),(52,112710479093804),(54,918813498284212269),(55,918820095353978925),(56,1026922973178863641),(57,9445881501855260352608),(58,74357129229057803381424224),(59,9445732883617312669792),(60,17614380569795092138529374129323819024),(61,15369789542),(64,3579073703406194540548),(65,9076856545638803193958),(66,8523653173),(68,77379443782593027605930080),(69,486444290798067748),(70,11678236816),(73,6845636667),(74,106115624075360),(76,17114718310),(78,468414498118836241),(81,391830761713639443),(84,8560230599291517042833),(85,7896071211305891586112),(86,1153043564894232672),(87,1153052362330144913),(88,6493974569610130817120),(92,5598247137599228537564089414787094),(93,14757800630218742456341),(94,69825498406940),(95,14647120164676905934871),(96,9076870068534930620518),(98,140751716122676),(101,46732801359917),(104,64380908375745644525223960),(106,633891496625094947632911155296),(110,50583239368723),(111,553999384854470719),(112,14966317121),(117,53196315114235139595796505),(120,1031441425810022453),(121,10469679132),(122,8560307181928007909478),(124,9076870068534930358374),(125,9408681737044121247788),(139,106113341489180),(140,959366237305086017),(143,1031444174589943852),(144,61030076661810),(146,6308945939),(147,77380661200134152318492773),(148,1153051260468592684),(149,1153052361859317804),(150,9076770979995400216723),(151,7859213803088084369505),(152,122609909063777),(153,117658348617879),(154,14362566807),(158,77078097667814419084345388),(159,3557007385),(164,4624939100299950884020381107282016),(165,1153047410500821036),(167,6493974536619681030188),(168,264937002018468247098760511492),(169,4501496505172345921562),(177,468429890140864541),(178,8412688193342863409352),(179,117658214195228),(187,135800155848732),(189,1837535724955205722),(190,106114550341728),(191,38085074460002242498494487),(193,571992890763812888),(194,129757740843052),(195,53332018634781),(196,99516271525912),(197,4362584117),(198,53331682918429),(201,58035117733939961261416492),(202,3578961110666798538785),(203,631420753558776210592141303852),(210,77078097667814417876385837),(211,77076031465798242922758172),(213,47832916828191),(214,1031444725486919776),(215,116561185243188),(216,69822948196383),(218,7010605017908716027948),(220,405365752267644960),(221,129208187396277),(225,9224371956382669463703),(226,106113341292568),(227,7969952822025367494789),(229,102265050898460),(230,968391031363125350),(234,468430990793400343),(235,9076843043631986950203),(236,1765464384605634593),(242,17047134334),(246,8523620439),(247,20937491106743614927065002408197455896),(248,237703832053142425012367704084),(251,88521357631584),(252,88521357598816),(253,29016618026729151119212568),(256,88521223381088),(258,88521223315552),(259,106113677893728),(260,95668317397088),(261,106113677860960),(262,106113677795424),(264,1058471819668267052),(265,3763342978062567587856),(270,963886877013450836),(271,963853891664617496),(272,4362559533),(273,7231790289362984411180),(274,125908377215139),(275,7859258812692790288420),(276,7084364964907933548572),(277,1153040265352839264),(278,42374213535086631981182129267012698244),(280,1058443780712333475),(291,2190755283370137769868831165194256),(292,11074297900),(295,6641512495602214141981),(296,125905155678252),(297,21103969149531002270681780362477248528),(298,12148056108),(299,11074052140),(300,15369281580),(304,99516876365868),(305,125906229436460),(306,125905155432492),(312,869282694717415468),(313,7859155248043235221548),(314,11745419366),(315,95668720124007),(317,125901397082149),(319,69218862409250361008365700),(320,14462634690846583357458),(321,1067471873238515917),(322,7822122132361160572949),(324,1153040265621274720),(328,954878033189175392),(330,4362461229),(331,90068884478223824697204770),(332,96218744381484),(333,102816082649132),(334,129204361715756),(335,102815814148140),(336,9224444023324233981996),(337,129205167022124),(339,869282694717415474),(340,1058452027854962863),(341,122608030015637),(342,609136625364710828609026965549),(343,1053937981793255469),(345,69219378796481737177382957),(346,56221544649710708374732844),(347,135805525598252),(348,95668317429856),(349,1450028),(350,118211795427476),(351,3911146642273403936813),(353,29140413947909),(354,6107602964),(355,105009870544921),(356,130303604662316),(357,102815277228076),(358,792727003912568876),(359,1062946280492531756),(360,8707655929794820931628),(361,1062946280492335148),(362,1062946280089681964),(363,454916893577797685),(364,571992890763812889),(367,1071986469257093216),(368,10403119255),(370,69822948196399),(373,468430992672546863),(374,53199008586589874149933100),(375,9224241334399142281360),(376,1153049061714173996),(377,1067479020399124524),(379,1153038616085397600),(381,56523960472931922107138072),(388,842269348592713772),(389,959369537114906668),(390,11879702572),(391,12953460894),(394,941358437811839072),(395,1031449123533430937),(396,15906480172),(398,12953460780),(399,7859123712403637174300),(407,4706086069875033760501242765156397),(408,8523358232),(423,454892702778204165),(424,8707894644217726066866),(426,1148543813423792230),(427,10773348928149529133090),(430,50033483874333),(438,7933059328375423500347),(446,4686022466315714117658),(450,104466155389082),(455,11476983911),(458,67076786634771),(459,8560320691627378073696),(463,69825498456109),(464,1148555358362189920),(466,2324555484358324125700),(468,633902378359559146783848513633),(469,3800475185030400983044),(473,869297544165146778),(480,3800484196077745479725),(481,8006571527915635900440),(482,954846687443263509),(483,1062946279619862572),(488,15638012006),(497,108312768168068),(498,109412279795844),(499,116009349562500),(500,124805442584708),(502,963886878691082305),(505,6778691661),(506,9076798001594171441248),(507,3689785711190469746713),(508,77379443773591873450606688),(509,1044961022799421484),(512,269902968419044799595709349892),(515,269902968419188923580549472274),(517,7084391995850875764800),(519,954875284611965060),(520,1026932878649892996),(521,55531511914569),(524,179226167279687),(525,179227241021511),(526,179227241136199),(527,118210990497894),(528,14362935495),(529,128108474212454),(530,1908838),(532,3837251568588969656337),(535,53328394526740),(536,954873082366459969),(538,19646741822333036586483716),(539,69826371133531),(542,1026937276159164516),(543,217706389553168),(545,16577650790),(546,1148553157863235629),(547,77379960277921240930713748),(548,17114783846),(550,217710416576588),(553,15235047526),(556,9445804952208547586144),(557,128657491853511),(558,5192928283521803615308071191052353),(559,215507366297616),(560,224853215133712),(561,9445881518900173611195),(562,222658218901580),(563,250093812281182046009059090436),(564,224307486343244),(567,1842025578270933025),(568,8449451058405632016428),(569,120407396073604),(570,129203489095812),(572,216061149134924),(573,8523661377),(576,8523358253),(577,77380661420831976348565648),(583,7859263334439393067052),(587,32040260867456313921413138),(588,220459195646028),(589,213862125879372),(590,32040076413534074370097180),(591,4021867644610805334060),(592,16040943718),(593,118761551708213),(594,8781713156155115053201),(595,619040748924423076706096726061),(598,986394433816969375),(600,4990039803419352042758830176764051),(602,14027432032),(603,56631627194404),(604,119311307448416),(605,14027399264),(606,114912455172192),(608,14026940512),(609,941364485729419361),(611,1044961020786016300),(612,495452590168531017),(614,140203773485158),(616,9224480048271284723875),(622,1062977070777671843),(623,1148534457574465561),(625,2555846084481894796322580917198887),(626,3837377677628765667349),(627,9445777926760680521824),(632,53332354277421),(633,69218862436262611849871404),(635,8412683688643120398432),(642,8560320691627378376857),(643,102816485113900),(644,6510092333),(648,122610110759111),(649,53332018733101),(650,76774833064621749436399660),(651,619044376439751685192142848162),(653,999917878962077846),(658,119311441764448),(661,119311441666144),(662,2550308883),(663,141304358510688),(664,119311307055200),(666,119310501748832),(667,140203772993638),(669,977398780306587745),(670,16040452198),(675,224304331923501),(676,77379443782593026330927200),(677,9445777926757928804396),(679,3911115109377417396240),(683,118211795386464),(686,75566940541932514921898116),(689,15906676780),(697,10133872678),(698,1153052360249057324),(699,9445804950009323208909),(700,495452590638293065),(701,215512802385936),(702,905329638778912864),(705,12913153249393756520478),(707,12913288357382577635358),(708,122610245099616),(709,140202699612256),(710,38083524784860919274651664),(711,140202699579488),(712,67405547412749969133617248),(713,140202699120736),(715,11207614486),(716,628944875140651142094492401838),(718,105563317854232),(719,1144036915529629793),(721,141304291393633),(724,436884902211100688),(725,7896107269241981952028),(726,1053962173263855724),(730,122610110439520),(731,141302211158112),(732,122609573568608),(733,141301808111712),(734,1153043564894748768),(735,105785658232683075817701406),(736,1153043564894355552),(737,1153043564357484640),(739,1153040265822601312),(744,9445705855970422497376),(746,220700573614456848),(747,1031441426146426982),(750,129757741342822),(751,3911146642273403936816),(753,3984965149814424313933),(755,9445881521096176820326),(756,16019964363487499526471684),(759,77378336694164096027197468),(771,972894630990594196),(772,1783461189855322142),(773,963856092365029399),(774,1062977070777532518),(775,69825498669118),(776,56523960527012504185045016),(780,217711490449505),(781,1031441426146336871),(782,1148545463496335462),(783,490949539156009030),(785,1062975419631042662),(786,1062975419899781222),(787,140203102093414),(788,4161183766),(789,129757741351014),(795,1108014716520022118),(796,968391031362732128),(797,125907235553324),(798,1062977070777794662),(799,1148527868893773920),(800,8781695138458540515430),(805,1148536116774879328),(807,4685738736240654909461),(809,6510256181),(812,11879563308),(813,9445881440274957803545),(814,3726674680892707012633),(815,131403116462125),(824,118211795501209),(826,15906725932),(827,130307900350508),(829,32439150157849),(830,130307497500716),(831,8449514106052240539692),(832,53329871085593),(835,17248559200),(837,314470321581150059905082048537),(838,106113610194997),(839,9445881521097921052768),(842,15368765484),(843,125906228920364),(846,53331481927712),(847,102815276777516),(848,129205166456876),(850,3984965150914137309189),(852,8707705475438841454636),(854,59379332390937),(855,4538389963632011264004),(856,26575937633),(857,4685927911613991731216),(858,1153052362329079852),(883,8559861263434839998489),(885,9408902456309097218092),(886,1108016365586137190),(892,8560081973354974461996),(893,65894316432335028151009324),(894,842269898281418796),(907,117112149655684),(912,1108016365787439206),(914,106114751643692),(915,1148536116775272544),(917,4021795557326933180432),(922,1153061708313116862),(923,7674638256168789745804),(925,17249067104),(927,15369535532),(928,140202632290479),(929,1153052361860161737),(930,3689546993468761587716),(931,436883800618950685),(932,216056316706820),(933,8043699254927503286316),(934,6510256187),(935,70125003020314914723446809),(936,1153027620230922284),(937,128654337433645),(938,110511657197708),(939,436900842579345425),(940,1108014716520284262),(942,112710948986924),(943,549494686386561077),(944,9224340427884796362848),(945,220701673461628944),(946,3320756242576816054302),(947,237713202851810149244262924306),(948,120409073803309),(949,55531847196697),(950,1783461189653897241),(951,25388696716618210033680388),(952,3219733),(953,3252501),(954,1071982619825324134),(956,1031441426414854188),(958,3219739),(959,125909316288644),(961,3350811),(963,1126004372997955628),(965,3219749),(966,3252517),(967,76773689348474781941350444),(968,3350821),(969,128105185050676),(970,3252519),(971,3350823),(972,1148555356684468320),(974,8449572673190710648928),(975,38387305887873854989656080),(977,3350833),(978,140202900504678),(980,1058471818325942316),(981,3800308529850533150724),(982,69824693100589),(983,3252549),(984,110514207400032),(986,3252551),(987,255041944922787768852172390404),(988,9224480051020600803506),(989,8523710556),(990,257522056869060610790890029060),(991,4685905389770114441244),(992,8523595835),(993,454910294695854096),(995,941360630995689542),(996,3911115109376611991556),(1000,8560320691627646812204),(1001,1044961019779252268),(1005,1144003375592931454),(1006,9445732883068026953824),(1007,1026909785281298532),(1008,486445941139087396),(1011,729668911339962396),(1013,7248552027),(1014,9408965512753543913662),(1015,963859390498111574),(1016,810737003167514676),(1017,35560905755436562526004239139118268444),(1018,954852191243370580),(1019,125908377215020),(1020,572010482547138585),(1021,1058473471150161964),(1022,99517748903980),(1023,1071984267951890534),(1024,7248551965),(1025,1153047412648312876),(1026,9445881513402212671532),(1027,864780198695960640),(1028,15905595421),(1031,106115691405456),(1032,36876074884939264656195628),(1038,729666712316706840),(1041,10404346509172259651611),(1044,26575806509),(1046,8634121187518869840077),(1052,9224353924389826486316),(1055,1053962173263609884),(1058,7859218285246966439980),(1060,140200686117008),(1062,8707894651364685422636),(1063,72242025639121463295442988),(1064,1153051260939214892),(1066,9445804952206936621100),(1067,7822261759899507261484),(1068,140200551866512),(1069,7896107223059943350297),(1070,729666712316706881),(1071,1143983581363085341),(1072,1053962173263577153),(1073,8191327264458147430550),(1074,959374484917354540),(1077,108312365498509),(1079,250093812170479058623748546581),(1080,1144003374653358099),(1083,77379812717478350087307360),(1085,217710416633932),(1088,837758600931737658),(1091,463922444504809545),(1096,959369536980811908),(1098,959355791005073540),(1100,178677753790540),(1101,1351733),(1104,32039855012065095822385156),(1109,1053962173800874068),(1110,986391133604241540),(1111,117111143162004),(1112,47832916992025),(1113,999917329072070758),(1114,1450142),(1115,959369535638675603),(1121,1153051260469248096),(1123,9224389968582357172326),(1125,1153061709118423142),(1126,32946955232154640814743570),(1128,172883715272957970601425180759861584084996),(1129,8560320698775345209508),(1133,1031441426146566246),(1134,1130520068394278996),(1135,574468561203061794159583101031),(1136,125908511531209),(1140,7969952822024025161860),(1142,51682885550105),(1144,116010624786578),(1146,14647264293610085326885),(1149,972894631594729634),(1151,1153043564894724192),(1154,1153043564894691424),(1155,972894631594573981),(1156,8560194570494498078865),(1157,8449626716386238865554),(1158,108312969625746),(1159,9445881521097653338208),(1160,7969961829224554684475),(1161,884795),(1162,224852409729028),(1163,532539),(1164,1941626),(1167,3557064724),(1168,434196),(1169,3959857188),(1170,218255339962372),(1172,53330676531229),(1173,9224480046622621261971),(1174,628945781908712744723743039585),(1176,53330676531225),(1178,3959857172),(1180,108307600261140),(1181,463924643527991334),(1182,977399330935201895),(1185,135802438246554),(1187,11073396786),(1188,53332622442525),(1189,128106527227976),(1190,1053962173867958469),(1192,32039854976030250885169168),(1194,75318694191126),(1195,5704491033),(1198,32040076422541273759055902),(1200,118761551241363),(1203,9076798002144061595798),(1204,122604070322286),(1207,1017916331868324003),(1208,129757741858980),(1209,698125016612954162),(1210,9076770979996407218326),(1212,1031441426146427028),(1214,3837359656632313913361),(1216,1153052362061512897),(1218,8523358261),(1219,7859114700806403817619),(1220,91819825299558),(1221,69824827318297),(1224,56631627382820),(1225,98966314680372),(1226,10268180532),(1227,959382731254702124),(1228,1153061706299678895),(1231,11878793260),(1233,26576117836),(1234,9224241334399142150288),(1235,120411020501140),(1236,5350019686225605238788),(1239,4161183782),(1240,77380661420833627024703585),(1241,8560081979953923776648),(1242,8560320698775009566884),(1243,1153038065322328129),(1244,753723),(1246,4362559541),(1247,128105184821300),(1248,495452590436966473),(1249,8523726913),(1252,130855172620390),(1255,3837377677078271795236),(1256,218256615251993),(1257,124809067012244),(1259,572024229395619902),(1260,1148522371134308448),(1263,35736275525641),(1264,53332018757652),(1265,5704687661),(1267,1143983580289441845),(1269,5167751197),(1270,67074571853850),(1272,118211795779680),(1273,1062975421309165769),(1274,753715),(1276,8523309078),(1278,1153061707910348975),(1279,1044961021390299300),(1282,46733808017433),(1284,51682885672982),(1285,6778748973),(1286,140203101831270),(1287,1040492),(1288,59380540940324),(1289,46733807820820),(1290,1031441426146336805),(1291,6577340475),(1292,972888033585070176),(1293,12886376473),(1294,8449581680390569140357),(1295,129208187396292),(1296,1648386740300103743),(1297,125909249630341),(1298,17114095718),(1300,59379332390932),(1301,1044961022799683717),(1302,130297832382484),(1303,120410818641989),(1304,1031443076219551949),(1307,12080128025),(1308,884835),(1309,59380608049188),(1311,486445941139406884),(1312,125906229125222),(1313,1130521718265848009),(1315,752158319288533062),(1317,1153051262549885121),(1319,855780697969082470),(1321,1062960025931481184),(1322,486445941273698372),(1323,50583374045252),(1324,35738288889881),(1325,53330676506649),(1326,436895895246807060),(1327,50583374045204),(1329,53330676416541),(1331,7933059316282608001171),(1332,1153052360450637926),(1333,53332622934033),(1335,60480052568134),(1341,47832916967449),(1344,118761551708293),(1345,950359039124078738),(1346,434212),(1347,7248552021),(1349,1126004372997841043),(1350,6174711828),(1352,1130529414847094932),(1356,135804183290052),(1357,3557081110),(1358,1941596),(1359,102816485245076),(1360,9445800448059164459184),(1362,8188076061),(1363,6510043165),(1365,25390246441303525124358148),(1369,454910296507981849),(1372,7896044164966363897864),(1373,8523595838),(1376,130300315967573),(1380,71335183677961896250147016),(1382,6174449684),(1385,1040476),(1386,1062975421309100233),(1389,67626139820100),(1390,6174711876),(1394,15772459172),(1396,463918596079820825),(1397,131406605836410),(1398,131404458352762),(1401,12819161138),(1402,9076798002144061104275),(1403,67077457846357),(1404,59379802611780),(1406,9408965512754617630815),(1407,5704687645),(1428,38387305910397901178519568),(1432,9224480046622017118371),(1436,414377898519330841),(1438,1153061708850094270),(1445,9076856556085707235506),(1447,999919527893885082),(1457,138003206545556),(1461,14610226646838981910546),(1465,1053962173263855674),(1467,32038231518424479794610180),(1471,46732801359897),(1472,1053962173263904832),(1473,1053962173263806516),(1484,7822230220408129495172),(1493,1062977069368344687),(1494,75566940577960761782386868),(1499,53330676416537),(1500,57181383196717),(1502,9224358409844088791102),(1503,9224435015574619504751),(1504,3959676953),(1506,4362330137),(1511,4161232918),(1512,328780366661976081),(1518,1153051260469248145),(1520,1157550457016320096),(1522,6107603012),(1523,8523726907),(1524,572024226845114394),(1529,486447590608248900),(1533,69825230233662),(1534,46733808017427),(1537,8188076117),(1539,8523522077),(1543,745557),(1546,3984965149814021595204),(1547,53330676260889),(1548,572024230268117079),(1549,69827176415297),(1550,8523595841),(1551,1022435876964696212),(1554,959369537115160729),(1556,1071986469256953937),(1562,10805764245),(1565,1126004372997906579),(1566,3557007379),(1567,6510092319),(1568,7859258841836089974932),(1569,118761551454356),(1574,5704687641),(1580,4058752127208035762198),(1583,51682885673030),(1585,1067461420562292834),(1587,486445941139406916),(1589,53332622417945),(1591,53332153114644),(1592,1062975420436652196),(1598,1787984580960264210),(1605,745501),(1606,794715),(1608,125909316518055),(1611,47830903496712),(1612,959369537115160723),(1613,47833453936665),(1616,463918595274227737),(1620,69218862373211118024933404),(1621,1941631),(1622,1153052360450842800),(1623,876589),(1627,59380608049220),(1628,106115354804276),(1634,1787984580960362514),(1636,468429891147571236),(1639,1062975418288971939),(1640,6778429485),(1642,53329870954521),(1647,876645),(1648,59379802611732),(1653,8523620381),(1660,7084364974254185283648),(1667,572024229798092847),(1668,14646953510047129419780),(1669,1031438677367636101),(1672,53331682893849),(1675,8523726942),(1677,3837359656632179630088),(1680,436899746289295377),(1683,1022435876964417687),(1685,1112518865903722660),(1687,1144042962843959422),(1688,3837377684774920298501),(1694,125909249663177),(1696,8523620437),(1699,140204578537530),(1704,986391133268639884),(1706,9076770979996407218328),(1709,6778789965),(1714,1053962173263970376),(1716,486444290798067732),(1719,32439150157850),(1721,1153052362061488304),(1723,1031441424669900933),(1724,1941563),(1726,50583239335955),(1729,8523309094),(1731,69825498636350),(1732,8412670144302153113621),(1735,53330676391961),(1736,2550341651),(1737,81915294171144),(1739,9224480048271284650147),(1744,1053968221517553861),(1747,1053962173935091798),(1750,463922444504834121),(1753,3837341646082565283910),(1759,9445881518898898723006),(1764,1053967671761666148),(1765,25388696716619859502473220),(1767,1053962173263577112),(1780,589330793883374830065117896774),(1781,140204578537635),(1782,574473397570472579474476384420),(1783,79792941346134117385961476),(1784,729669461565677652),(1785,38387896255756103330775116),(1789,7379400247656378327068),(1797,864790645331607616),(1798,122601385664537),(1800,9445804950007443751057),(1801,3837386691973973581859),(1802,47833453600787),(1805,53332622581777),(1807,8449581680390435315910),(1808,69823350677529),(1809,7181475932),(1812,8634058127776761315525),(1813,7822320263809011974215),(1821,137997233012798),(1823,125357748953229),(1825,61027056500783),(1833,972895731306635314),(1834,1220661),(1836,1787958192144269316),(1839,116558500888628),(1840,436899744678412305),(1841,116561655931021),(1844,116561118486625),(1853,3556974611),(1854,5704687635),(1855,125357748199527),(1858,1053968221383336084),(1860,1031443076219084933),(1864,51133398310982),(1867,64381978345502597952192540),(1872,118761685950533),(1878,11207688214),(1886,896319142197739652),(1887,47832917041177),(1888,1067482316853887130),(1889,3837283095438648614929),(1892,436889297707253777),(1897,6778749005),(1899,99517749026964),(1908,5704884269),(1911,1004359347591520278),(1915,122602056458257),(1921,549493036850831410),(1928,116556756066369),(1929,8523522113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c3418e3b118d 0x5dc1ce80270e42 0xcf42128a251096 0x3cc420822908a6) (w 0x26144254229906e 0x20dc1148833144a 0x60e16c81828563 0x157216cc5630c55)) (q (w 0x212c37788350892 0x1c5c507870d1226 0x28ac3e88665107e 0x1ec01e81850ff6) (w 0xbf615880f31082 0x1e54662826f0a59 0xe6411c81a70d62 0x62c42588470722))) (q (q (w 0x2484119847b05fa 0x2a141148833106e 0x20ca0d3c2291066 0x1da441a42fd950a) (w 0x245411988d30a8e 0xf451587e70166 0x211c03d80f31082 0xbf411a823b047a)) (q (w 0x8a441981a70562 0x8a672a89a6834f 0x176c00d882d002e 0x14c474489610fce) (w 0x27442a38813106a 0xc0c322860908c2 0xf4c1c8839b0602 0x3cc41b8841079e)))) (q (q (q (w 0x93411488d28563 0x3a244b087e70bb6 0x14c432280f31082 0x8a607988411026) (w 0x8a44e882950ed9 0x20da114c8370562 0x20ea114c2290a12 0x210c3ce82b1910e)) (q (w 0x9fa17ec0f31082 0x199430084fd04ce 0x1bfc3868da1107e 0x1b6436d86ef0e02) (w 0x36ca133c0f31082 0x9fe748849d08fe 0x19bc17e817f0a19 0x1c3c38986c50dea))) (q (q (w 0x20ec6fd863304fe 0x3cc42088430f3a 0x238401f417f995e 0x2104425817f0e4e) (w 0x150460e417f81e6 0x3cc0bf8ad30f7e 0x20dc1148833034e 0x20cc0c488371b1e)) (q (w 0x19143e9417f8452 0x19416a418982fe 0x5cc046874b0cb2 0xe1c1c4829b02f2) (w 0xc07b41738686 0x12c4135857282f3 0x26f405988350e8a 0x8c36f85db07d2))))) (q (q (q (q (w 0x2a1449085fd081a 0x158c322873f056e 0x3cc42085e5034e 0x20cc0bf8259106e) (w 0x37ec28641898312 0x25d42d588108453 0xfc693853f0c66 0x1fdc27a8da11076)) (q (w 0x17642ed86f10e7e 0x21042f281a70da6 0x212c0c4817f01e6 0xd4c119897085fb) (w 0xc1e17e818901a6 0x20d200cc2630031 0x6420184f51222 0x134c30085fd067a))) (q (q (w 0x20cc42182630232 0x212c17e8307004e 0x6240bf80f31082 0x1ba43724019906e) (w 0xcf42ed87791bd6 0x45408c860b09e6 0x98e0798841021a 0x96413189351065)) (q (w 0x5fc199839306ca 0x6441b818901a6 0x98e72a81888033 0x20cc08c8ccf0d51) (w 0x210400c883504c6 0x6240bf883701e6 0x210a00cc17f0ac6 0xfac44384ff0a4a)))) (q (q (q (w 0x1b3c1a48991139e 0x1bd438785410a86 0x172c31780f31082 0x248400c8847034e) (w 0x243c09487f282ff 0x5439d82390722 0x1e8c4258a850dde 0x12742348ad30e1e)) (q (w 0x69c07986650cd6 0x64423883719be 0x6264198e5502fe 0x1c4c131c4850939) (w 0x3cc0bf81890be2 0x39540d385cb0c5e 0x64423883319be 0x14a4114884282ff))) (q (q (w 0x1b1405a84ff084e 0x1c3466283eb1142 0x21042f986a50be2 0x69c2e5862f01e6) (w 0x644238cdf1242 0x8a647a89ce8313 0x3cc0c487090ebe 0x323435881a70c5e)) (q (w 0x211c3b588131ab6 0x27c2d441898032 0xbac23785df0b66 0x6244fa834b002a) (w 0x32346ad84690f46 0x20cc72a8cdf02fe 0x69c2e5862f106e 0x20d200ac019108e)))))) (q (q (q (q (q (w 0x5438786f70a0e 0xbfc354883482ff 0x7a438783d30dee 0x5fc08681191026) (w 0x5407988410cca 0x204a0bfc713106e 0x309408c8787058e 0x1bbc37b8835153e)) (q (w 0x211c508870d0466 0x3cc42081a70032 0x20d20c4c837002a 0x2d454f816113da) (w 0x25c12a814701a6 0x2e417581b30ec6 0x18bc0f48931176e 0x3cc1a381a70b96))) (q (q (w 0x62438486b10ee6 0x5466f84690f06 0x159400c8847106e 0x30940e540b982fe) (w 0x540798841106e 0x8cc4cb822682ff 0x2e4409810d02fe 0x210400c8847034e)) (q (w 0x2e6646801501e6 0x59a086c665059d 0x17c41f580b913e2 0x211c0d385cb0c5e) (w 0x2e607988410032 0xe4442c808f048d 0x2e442587030f0e 0x2a7c4098119042a)))) (q (q (q (w 0x244c119883502fe 0x6442381a71422 0x3cc4208837068e 0x1aa408c40b9802a) (w 0x20d412a82bb153e 0x3cc4208837122e 0x5605c8665002a 0x2aaa05cc4d50df5)) (q (w 0x17cc2f8823f046e 0x64336884682ff 0x15143868189802a 0x121465788a08367) (w 0x17cc2f8823f0397 0x18bc41b80f30782 0x6442381a70b96 0x133c1ca41e9802a))) (q (q (w 0x1f3c4e089250caa 0x27c424e856f1086 0x8dc1f584850396 0x21042f985f10d4a) (w 0x69c2e5862f01e6 0x7a400a8019108e 0x211a0c4c1b30312 0x62400a80191416)) (q (w 0x21040818e96802b 0x2854409401981e6 0x3cc4208681150a 0x69e00a81170313) (w 0x1cf4313865b0389 0x20ec00a80271096 0x69e28081a70842 0x20d442586e90889))))) (q (q (q (q (w 0x210c00a8913141e 0x1a0440941b3834e 0x210426984d10ce2 0x372a0e5c6e901e6) (w 0x24d433d823b046a 0x72c41a89231ade 0xcf46cb41cb81e6 0x13f4206822c83d3)) (q (w 0x72c41981e90032 0x17c1938029007e 0x1ba4079884109a6 0x20ca014c0150e7a) (w 0x99c41a8da101e2 0xa438187010dfe 0x69c42180f31082 0xcba014c1b30cca))) (q (q (w 0x1fe440985290c8a 0x3cc42084d3195e 0x7a61b580148397 0x212c0e582159066) (w 0x19bc0d388430052 0x6441940298366 0x27cc27d85db0312 0x199401484030a4e)) (q (w 0x69c42184d30366 0x20fa014c0f31082 0x1ec01e8083105a 0x626079884102ee) (w 0x213433e8677107d 0x135426b811f0fce 0x69e07988410dbe 0x2104014856318e1)))) (q (q (q (w 0x6ce014825901e6 0x18620e5c02904b1 0x2dc12281530f1a 0x8c48986f70006) (w 0x2ec326849882a7 0x1b3c10b87b70c2a 0x12240a983ab0e8a 0x26e41968c8d0046)) (q (w 0x3cc49a89231226 0x45c31988350dee 0xa42f28015030a 0xa42b181b31076) (w 0x29c39e859882a7 0x1914435854b0bfa 0x6ce18e82d50e7e 0xc740e582cf0536))) (q (q (w 0x158c014801502a6 0x9ec48940298052 0x179c09e41539246 0x4f629781a50e06) (w 0xd520d2c1531069 0x20cc46d82670ec2 0x540bb813d034a 0x4f601480f31082)) (q (w 0x20cc0d287070311 0x62636e86db03d2 0x9c20689f11085 0x134437283430fce) (w 0x5dc01480f31082 0x5de09e884b00f6 0x135c0d388391951 0x21040bb86e309aa))))))) (q (q (q (q (q (q (w 0xb7a0bbc18901e6 0x150438d803d0d06 0x2b4c50787bf0cca 0x5441981a502ee) (w 0x212c378802901e6 0x35dc3f34177827a 0x210419e833f0032 0x231c0b3401981e6)) (q (w 0x21040c481770032 0x4f4425807b01e6 0x4f632183968033 0x8d424e815f1229) (w 0x26e42a38d6f0476 0x39ec0e2415f9246 0x2aec4254167802a 0x5de00a8391076e))) (q (q (w 0x1b4c42189f30561 0x21042228703121e 0x62600a868701e6 0x134c0d2c5250945) (w 0x4f441d88871086 0x150c0bb81891096 0x64420849d0a82 0x20cc0af88350cca)) (q (w 0xa4337866903d2 0xb0c357413d81e6 0x59c09e870f13ea 0x20ea09ec1e91066) (w 0x210c4bc876f0cb6 0x34c119823b046a 0xd341a583b7121e 0x1b1c377884b02ce)))) (q (q (q (w 0x7a43868a0f1066 0x5407988410d0e 0x244c41a80190052 0x52c0d94019827a) (w 0x1a1c18e856304b2 0x6600a80290032 0xa63938073007d 0x210c6fd84b900ed)) (q (w 0x1a0c04c8a6f0052 0x21043a0873502fa 0x1cf400c884701e6 0x266402e4029802a) (w 0x17639e84b90976 0x143c02e8dfb0c7d 0x15c42c788430c16 0x3cc42083710052))) (q (q (w 0x192c3054029802a 0xccc1b2811b06e2 0xa41c883b7106a 0xa600a80f31082) (w 0xfc3d286d91195 0x134c28e85230a4e 0x34c408b405d8dd2 0x18d44e485cb0f56)) (q (w 0x210429385111076 0x64423801501e6 0x3842039c36304d2 0x18dc41f40778c92) (w 0x5419184251ae6 0x14a40398812827b 0x1dc09e803f12ea 0x9a402e85950e5a))))) (q (q (q (q (w 0x20d4047833306c6 0x21041c883b71092 0xc8c374873d01e6 0xb5c08b405d802a) (w 0x54231883500e7 0x1de3748019108e 0x5400c8073108d 0xd3c08b40738052)) (q (w 0x23c1af83610f56 0x1a0c34c8615011a 0x25d4294881300ee 0x3cc420883b007e) (w 0x1ba408d859b0052 0x172c31780150e7a 0x23208bc019108e 0x12cc4fe845700ae))) (q (q (w 0x4f63248527129a 0x45c04c84251ae5 0x16542cd883f027a 0x2cf419180f31082) (w 0x1cf4374811b00ba 0x24f404c4117802a 0x45c39a851d0a46 0x5439e811b00ba)) (q (w 0x1ba4079884109a6 0x1c0c039883480bb 0x20d208bc0150fda 0x541c883b7179e) (w 0x59e22280148297 0xbc4032828705a9 0x1cc41a81670632 0x1ca42ca805f107e)))) (q (q (q (w 0x52c59e8077022e 0xc8c37480290e7a 0x36fa02fc05d002a 0x290c24140658dd2) (w 0x20fc09e808700fa 0x52c41d8b3d00ca 0x3cc420805d00be 0x17637480150e7a)) (q (w 0x113410a88f51245 0x199c33586f70a7e 0x21ea02fc019108e 0x1b3c49184cf198a) (w 0x26c42e58333042a 0x199c02f883f0dfe 0x1cf400c88470cd6 0xa402e8843002a))) (q (q (w 0xe2202fc9130dee 0x118c39a86d70262 0x17c41a8d47076e 0xa402e80150e7a) (w 0x704668875080bf 0xedc38187350752 0x5439e8019108e 0x17e02f846b0052)) (q (w 0x1c34032c8f50d61 0x20d4039c9230dee 0x64423805f00ef 0x249202fc2150052) (w 0x79c3d3814101ae 0x2340d1858d0762 0x182c53d834f024e 0x9ac19183711026)))))) (q (q (q (q (q (w 0x1c541e4832b04da 0x1a6401480150e7a 0x18541348a6f1bf6 0x1a0c02e88430b96) (w 0x211c02f80990c5e 0xdd40f488330032 0xa40f4883300ee 0xea00ac019108e)) (q (w 0x6944194029865a 0x9c42184d303d2 0x3cc42080151096 0x9c72988428077) (w 0x20cc19580f31082 0x17600a884b03d2 0x174293875f1075 0x210401388430076))) (q (q (w 0x1bc400c884701e6 0x7a441980151096 0x660be8750802b 0x1c941f040278d0e) (w 0x17610380148077 0x17e0f289e710f9 0x20ba03bc0e30029 0x24b435c4007800e)) (q (w 0xaec2b187d11006 0x13c457286450d2a 0x14141b888a70b46 0x8cc329864511d6) (w 0xcac47e8c8d0696 0x145203ec1e510fa 0x30ec3ed80671aa2 0x1bbc16582330722)))) (q (q (q (w 0x1d7c4498a850316 0x21f442f801505ae 0xb2c43840f383ca 0x90411c88930ede) (w 0xcac542834d122e 0x79443e885f002a 0x42407988c9108a 0x217c00a813709c2)) (q (w 0x14240f2887d00fa 0x1f41b888a680fb 0x79443e865311d6 0x3ce4d38d2e80fb) (w 0x17c27388eb15ca 0x1e3c44941178c8a 0x217c66889bd002a 0x79443e892101a6))) (q (q (w 0x2b9414480f2824f 0x49c47e805f11d6 0xd2c490823301a6 0x1f41958371114e) (w 0x21f2079c1e510fa 0x229a09ec1e50096 0x14c4475813d054e 0x21f403e832b01e6)) (q (w 0x14d411540f383ca 0x52e17c828a827b 0x45a0b3c24d1365 0x17c4758531029a) (w 0x82c45381f9116a 0x5442f88fd1136 0x79443e80f30402 0x135c620405f80fa))))) (q (q (q (q (w 0x3ce201890b01fa 0x8043438127114d 0x21f403e885f002a 0x3a1208bc05f03ca) (w 0x23aa093c53115ca 0x45c47e81270096 0x1f402f8687114e 0x34c195834b0466)) (q (w 0x1c0f2887d1242 0x5438b8906800f 0x17e08480148097 0x5203ec05107c9) (w 0x19445bb41098402 0x49e3478006822f 0xf3c52c81d303f5 0x564395414d852a))) (q (q (w 0xde4388828f02ba 0x47a0acc6f706ee 0x1d9208fc403035a 0xe6c1e98c8b13d6) (w 0x22842f84177829a 0x28c2e5817e8313 0x15b417b81cf0afa 0xe12051c66d0e22)) (q (w 0x195c1be417f901e 0x1f543be847902c2 0x520d1c3330b06 0x95c18441138226) (w 0x69e21280f8834b 0x6ce36b86e104ea 0x6ca0e2c67d1155 0x334401741b38a7a)))) (q (q (q (w 0x196412b82cc8397 0x7a61f6889e83cb 0x225a0fcc9b71139 0x3c4447342018862) (w 0x110c21042079146 0x174210ac7210ffe 0x155c09942278a62 0x21ca0dec1bd186a)) (q (w 0x1f72115c0e501c6 0x14f435c422d8b12 0x91e2e98e12848b 0x1ad200cc29b0031) (w 0x193c49a42678942 0x1bc460c427b8656 0xa3e25f84a4850f 0x52153c8df08a1))) (q (q (w 0x1b741ac41a18342 0x4d609a81548563 0xb0e26a853109f1 0xb1e27c8c43091d) (w 0x21e2175c6e3091d 0x170a178c36b0d1a 0x1a1c260820d0b22 0x19bc38542fd8de2)) (q (w 0x163c00343078ad2 0x1db44ef81448613 0x35c0738c7d0bd2 0xd2c11c8bc5069a) (w 0xc6e31483990656 0x1e6439d800d08b9 0x10fc381808f0eba 0x31f416e83911116)))))))) (q (q (q (q (q (q (q (w 0x4e41e983cf0cba 0xd2c119831b0246 0x6041a680d7178a 0x1272006c32b026e) (w 0x1c3433585eb1e06 0x100209cccdf0e1e 0xe84006431b8472 0x127424285f10c5e)) (q (w 0x1bd4003831b0e26 0x4e437786c30de2 0x604016834b069e 0x1dc66f8cd11cf6) (w 0x363b5832b069a 0x116c41686df1461 0x12ec3218e1f143e 0x1de0d684b90806))) (q (q (w 0xf2418dc34706e5 0x1cec003432f826e 0x1cec71080068673 0x21cc42b8015018a) (w 0x31439d80070662 0x62c24080c50b46 0xf2448b839d1112 0x296c39d43318e2a)) (q (w 0x340628331000e 0x215c444434991ce 0x1cec60b80150692 0x3144398331000e) (w 0x2762006c8e7001a 0x22241c88cc50d62 0x1c48b818b150a 0x28943fa43498662)))) (q (q (q (w 0xa2c05a859686a7 0x1fd402882571242 0xaec2128a250692 0xdbc4398331000e) (w 0x2d6006882511ce 0x21cc05a80b30691 0x3441288e706de 0x58e0b18014816b)) (q (w 0x1c4de888901f6 0x3ee3178e5f0662 0x19c1e38c630071 0x1fd46f8805104ae) (w 0x26f444481630596 0x3ec15d836f10e6 0x209405a862f0b96 0x239a006c8e7001a))) (q (q (w 0x1cea01cc00d19a2 0xe406280b58a12 0x360068331000e 0x1aea01cc73b03f1) (w 0x183431e848b04f2 0x1c8c506803d0cf2 0x1c0c38081f91156 0xcc400383c90dfe)) (q (w 0x6541e940fb801a 0x26bc72f4163852a 0xc0c26f88250b52 0x283434a826902c6) (w 0x58e0068331000e 0x58c31383a10841 0x3ec1988007001a 0x334064815482c7))))) (q (q (q (q (w 0x222402c83430106 0x24c41282090a6a 0x1fd430e84df0a12 0x1c22484cd0e42) (w 0x1ec51184230662 0x712041c163001a 0x32621186230ff6 0xbcc31286eb1155)) (q (w 0x32413282510fea 0x1ec51183528193 0x112404188ab1256 0x58c03d8d3d01f6) (w 0x20e1988007001a 0x18f4128892b1219 0x20c2b182d90192 0x1ec19880070892))) (q (q (w 0x340b1842301f6 0x20c0a988888107 0x2d434b4083801a 0x21cc0068331000e) (w 0xe2041c083018a 0xe619880070792 0xcc4003873b0189 0x32606d8434816b)) (q (w 0x13470a87b11c55 0xe443b7890f11c6 0x2a140c58023046a 0x209401c87031242) (w 0x2d4041873b09be 0x32201cc331000e 0x32601182350732 0x2a140c5803902ee)))) (q (q (q (w 0xa2a01cc0b51242 0x103c005802b04ee 0x1cfc094880509ce 0x191439d85630576) (w 0xcc4003803904b2 0x21ca015c083001a 0x1a01cc82519aa 0x2bf205ac33109be)) (q (w 0x27c33285af056e 0x1c2b385a90e26 0xac0f1800d0662 0x9ac30a86830722) (w 0x342f287450ba6 0x20c19880070e06 0x3b406d892914c6 0x21cc00a8a851242))) (q (q (w 0x342430440cd8056 0x54e1c782d081f7 0x23c02c886b0cfe 0x1d8c45f85630e7e) (w 0x8cc07d80cd0c66 0xe6414280db01da 0x30fc4908a8505fe 0xcac0068a631252)) (q (w 0x20c0158873002a 0x3428482588107 0x142401540cd8056 0x65c1e387f482ab) (w 0x5542b182bb0596 0x341988007019a 0x11c400a40838106 0xdbc4128c17016a)))))) (q (q (q (q (q (w 0x36041802b001a 0x3600689171111 0xae1b182db03b1 0x121c1e783cd08f2) (w 0x2a1c56e86c70de6 0x20e2b0870f191a 0x177c2378e6108c1 0x11a40418c3f0732)) (q (w 0x32345438add090e 0x342b0870f0de6 0x2d6236882c8107 0x33607680db0f91) (w 0x55633e867710c1 0x1a0b1c27f0e1d 0x2bf400341958b16 0x71615c8014832f))) (q (q (w 0x2272079c31701e5 0x3c4400641f9801a 0x9462b182b68413 0x27fa05cc33b0171) (w 0x1c5c47442658c86 0x9fe1928bdc84f3 0x200a030c0610445 0x19140dd42238576)) (q (w 0x4601e80108377 0x20e2142c32314a5 0x1c1c49542b78682 0x8be11782b28573) (w 0x4a159c6f10e39 0x1b8c1a8401389ae 0xb6e29a85488597 0x1a920d4c1a90355)))) (q (q (q (w 0xa5c14941ab8b96 0xa5e19583568527 0x1e20a4c5310291 0x149c4b340798c62) (w 0xbfe381800685e7 0x1a18bc6e9000d 0x1c0400343258dfe 0xd2622480068663)) (q (w 0x1a1a8c723000d 0x1cb400343538e7a 0x26604c800686ab 0x1a1abc691000d) (w 0xedc003435b8d32 0xd8629b800686bf 0x1a1bac595000d 0xeec00343778772))) (q (q (w 0xe2e1df800686fb 0x1a1cac3bd000d 0x164c00343978a5e 0xea639a80068743) (w 0x1a1d8c731000d 0x1cbc00343b78e66 0x1e39c80068773 0x167a020c7150081)) (q (w 0x1c542d143bb8e2a 0x5b60b68014877b 0x520b7c16f0029 0x5a400a41918322) (w 0x5ae0b5801482d3 0x520b8c1710029 0x41c00a406980d2 0x3fe07f8014820f))))) (q (q (q (q (w 0x52080c1010029 0x7f400a41ff83fe 0x80e101801483fb 0x520c7c18f0029) (w 0x44400a410f821e 0x41608280148223 0x52033c0670029 0x7d400a406380c6)) (q (w 0x7ce0f9801483eb 0x52102c2050029 0x66c00a41f783ee 0x67e0cf80148337) (w 0x520ccc1990029 0x6040354015833a 0x1be0c0806e80d7 0x227a0c0c181041d))) (q (q (w 0x25320cec6831382 0x7040ca88b51542 0x12ec17b86490b7a 0xefe1ad808c841f) (w 0xf0634185790131 0x21521e3c35b0761 0x22d465643e58cea 0x14ac53d889e8847)) (q (w 0x6fc43f80050666 0x170a002c3910716 0x7dc04641bf840a 0x10fe1d0808c886b) (w 0x111608780ff100d 0xea2224c1710335 0x5b4403444f8d06 0xeee0e483ba88a3)))) (q (q (q (w 0xe3222bc1690709 0x117614f82b702e2 0x201a231c05f09fd 0xaf2237c1010222) (w 0xf4422c42bd80be 0x11c603181a088b3 0x31e44880c70815 0x22b2205c0630029)) (q (w 0x170c05386fd03ca 0x218a23fc38d0aa6 0x149418b830905e6 0x2644e442f389a6) (w 0xda420b82690903 0x48c44b84211936 0x16dc5a74483913e 0x1a0c35d86b9077a))) (q (q (w 0x103426888ad1386 0x1cfc2b182510576 0x2e0c26a87070792 0x121e12c87d10ff6) (w 0x292a245c3d11c21 0xdc4415448d884a 0x7341dd88b2891f 0x114e2298b308777)) (q (w 0x11dc04382af0959 0x91618982448927 0x3020e1c1c90385 0xcc419281c988b6) (w 0xd62189c3490db2 0xc946e444a38226 0x21845c044a58662 0x49c1a481c8895b))))))) (q (q (q (q (q (q (w 0x26020e4c3390626 0x12c632484bb0d0e 0xdde1be83770119 0xfd2259c317076d) (w 0xee225fc309062e 0x3592265c309062e 0x2092266c331064a 0xb400644cf827e)) (q (w 0x134671f81a0801b 0xb1a26fc7870231 0xcf476b42c78226 0x137e26f850689e3) (w 0x13e471f85bb0341 0x135c54144f389fa 0x11f623e88a089eb 0xf9a282c4d108c5))) (q (q (w 0xe1a1f3c4db1446 0xd4c1d844db8536 0x132c210450d8132 0xcbc43a45118182) (w 0x2641d84515913e 0xd0c1a087f08a3b 0xb341c1819e8a43 0x19c08882570576)) (q (w 0x19b431a8cb68707 0x35dc1108883111e 0x464457840507d6 0xcfc42e802d03f2) (w 0xcec1e48137067a 0x246416a452f946e 0x35dc2028e3f0576 0x22bc486813710ba)))) (q (q (q (w 0xf2401681f90232 0x28dc297833f067a 0x29540d945358dee 0xcec16a82b50cca) (w 0xfac29bc2bb067a 0x220c31a8e3f121a 0x35dc44788af080a 0xcf419f885d0232)) (q (w 0xf2401681f9026e 0x14bc29a8a370676 0x14d618483b68a5f 0x150e1e98e1b0ec5) (w 0x143226fc2ff09bd 0xd2404c83770626 0x1344eb87b08a8b 0x178c0bd45478a02))) (q (q (w 0x15fc59484610cd6 0x158c6f4417b8b02 0x21a40fd873f0576 0x118609b864506e2) (w 0x5ec04e83cf1325 0x160423088790b96 0x1c7c34186850d12 0x18cc20b8d870566)) (q (w 0xfd204ec54710da 0x219a0bdc5251532 0x21d440b880f1316 0x170c29285310982) (w 0xe4455d85710b82 0x118402e809488c3 0x29ec40b446180ba 0xccc184853110ea))))) (q (q (q (q (w 0x130443385c30b8e 0x151e1c8837706be 0xdc42a4c8ed102d 0x15c41d88349082e) (w 0x152e1d4830910ea 0x14c421284170a91 0x2e0c25a86bd0506 0x15c42a586db064a)) (q (w 0xc3c1848875032a 0xa0e4df83a90742 0x2e0c43683250a95 0xa0c35f8d730976) (w 0xea40ca83a1061e 0xcc425988748507 0x2345c189c10742 0x15141ad83570b96))) (q (q (w 0x12ce341868706ee 0x12cc3788aed07c1 0x1a9c260868710f2 0x3162259c4bb10da) (w 0x21b431984170246 0x2d3c5f388668a97 0x18f42ee890d02ea 0x1a8c259808d0c56)) (q (w 0x135426086ab0d4e 0x12840be8b830b86 0x14c440b854b0a7a 0x21d434186870972) (w 0x14f40be85c082eb 0x1a1c2e044a18d0e 0x205c482854a8967 0x5d425084b30416)))) (q (q (q (w 0x25a443a86830d0e 0x21fa0bac6830de2 0x228c0148cd10d42 0x18c046420b930a) (w 0x26bc2ea83cc8943 0xa5c53181788967 0x2a14011832f0b52 0x117c3c587711242)) (q (w 0x1a0bccc3f0732 0xa5e04c83491dee 0x14cc73f8d1b1189 0x1b5427e84f907d6) (w 0x15460b483888a7b 0x15443c383830fbd 0xd6c04688b7031a 0xa5c77b853d000e))) (q (q (w 0x7ac1e9809f012e 0x20ac1c88179011e 0x34c3298083065e 0x245c44782ff1242) (w 0x26c2594007930a 0x30fc00383cd079e 0xa8c03382d2800f 0x5c40b68dc90fbe)) (q (w 0x41c089843c812f 0xbfc1ca84da8137 0xbfc1c58550820f 0xf241b7843c82f3) (w 0x199435488fa831b 0x137a05cc0b90e1a 0xf3c0f5c391073a 0x634612882b03ba)))))) (q (q (q (q (q (w 0x245c447418d84aa 0x20aa0c6c18d052f 0x26c1b783590a5e 0x6361e48255031a) (w 0xf36297836f1055 0x136e12d824b0fbd 0x4c0b68491033d 0x363c110888f09fa)) (q (w 0xf2421e809b031a 0x136c38b836f1056 0xdbc21e825b0496 0xf3404d83590792) (w 0xe441db40138792 0x63460b81768137 0x4c1b7882b03ba 0x74c774854e8027))) (q (q (w 0xa5437a86f303c2 0x144c2b5870f02ee 0x67e101808c831b 0x3164125c571089d) (w 0x151212dc3910a1e 0x26435f8d730982 0x10f60918366879b 0x149418488ff02c9)) (q (w 0x26940b4808c82cb 0x124634388a2889f 0x13ca26dc0670fbd 0x44c16382eb0972) (w 0x14f603481a089e7 0xea41d883170261 0x12e4268413185fe 0x134608982c710ca)))) (q (q (q (w 0x1af22a8c33b020d 0x228a2aec3e10b72 0x170a009c01306d6 0xd7c1db456f86aa) (w 0x15e61af83b08ae7 0xe122becb7f11cd 0x102c00a880f0592 0xd0422e42c982e2)) (q (w 0x24840648a848b03 0x3ea064c3d30316 0x2a141cd80db01da 0xea07dc18b1242) (w 0x1a400a838102d2 0x17438387051b92 0x1d441ea814e8077 0xf56451801310f2))) (q (q (w 0x5b408882b70fbd 0x18c20581a102e2 0x161640787508b07 0xec1ea88e70b06) (w 0x102a01dc8a300ba 0x1bdc196837712e6 0x162e1c8801310f2 0x228c009827110f1)) (q (w 0x14c402f85048b1f 0x22c41b688ee8a0b 0x21e417b85051056 0x239c2c583910026) (w 0x17401d888f0b1e 0x228c02e87511146 0x4c0c588788077 0x5b426d458b8722))))) (q (q (q (q (w 0x1f7a26dc19b0342 0x1e1c26d8a8b020a 0xa5c2c7c10905fe 0x20ac1e482070b16) (w 0x4c43c803b065e 0x164e22e84da8b23 0x14c46218b63052e 0x20ac084859100be)) (q (w 0x4c43c803b065e 0x160c1c0840a8077 0x124401d4297901e 0x2d8c62185928703) (w 0x1f7a248c53100be 0x136e26d81010222 0xf24103858b0b1d 0x21e41c0832f1056))) (q (q (w 0x20ac08484910026 0x4c43c8381065e 0x60c5f0803a840f 0x21e41c08207111e) (w 0x8cc086403b8026 0x23459c8ce10536 0x7d44158d890e4a 0x21e41ea81ff0406)) (q (w 0x228c47385610026 0x1d34447410d8076 0xd4c473803b021a 0xec4738d411146) (w 0xb320c1c4db021b 0x63c3ef88af006e 0x41c1c283430322 0x7d4392808d0536)))) (q (q (q (w 0xd7c3c381830406 0xde08688a305fe 0x45a103c3711145 0xdec17181178432) (w 0x66c0ab891306f2 0xd3401180d301ae 0xcb4103882b0696 0xdc171c88f0dee)) (q (w 0x261a1c0c01310f2 0xec41ba86d70266 0x12946e483a90fbe 0x19c14e82f50532) (w 0xb54167819100d2 0x8cc06989130cca 0xcb4086834b069a 0x4c43c8037111e))) (q (q (w 0x234392837703fe 0x228c1c0820303ea 0x22bc48682cc806f 0xe141a18191031e) (w 0xbfc3c3829b020e 0x228c1a980368267 0x1c9414f8456806f 0xa5c45183e10306)) (q (w 0xdea0c1c10d1146 0x283c0cd8157022e 0x34c06b80e705ca 0x81c415834b069a) (w 0x21e40c1888f065a 0x35e01b86f10026 0x6440d286fd0fbd 0x39e14d838502da))))))))) (q (q (q (q (q (q (q (q (w 0x7d40468725101e 0x35e45180d70406 0x21e406b827b111d 0x5fa01bc0370026) (w 0xadc169809700c6 0x372438282a30cea 0x14f42248097863a 0x1a416940d79146)) (q (w 0x117438380970632 0x4443ef8341053e 0x228c18e80d70202 0x39c0464069821a) (w 0xf6c1ef820303ea 0xb8c01b88a300d2 0xdc1ee801310f2 0x160426d40379146))) (q (q (w 0xdc01d808305fe 0xe54186813280d3 0x1a40fe81f3011a 0x20c43c832f1056) (w 0xee01b80130076 0xec4478917006d 0x4c43c8037130a 0x21e419580cb006f)) (q (w 0x4d201dc8e70026 0x1044184819900a2 0xbdc14485c11c7e 0x424298846317c2) (w 0x228c284803b00be 0xf3201dc03706e2 0xcac2be4069872e 0x25e00988791056)))) (q (q (q (w 0x35e02e835f0129 0x244c337866902bd 0x18b473f806881cf 0xc8c2128068821b) (w 0x105c5108c58822f 0x23ba099c12314f6 0x1f9401f8133097e 0x39ec72c8151022e)) (q (w 0x434542823b046a 0xbdc46280d7111e 0xe5c02e80970646 0xcbc451832b006e) (w 0x1a0400988791056 0x21e401b803b1056 0x2614451403b8026 0x25e1b8801310f2))) (q (q (w 0xbc4473410d8076 0x20ac19788a300ba 0x4d60098879021a 0x19a41c88bfb0939) (w 0x2b4c50780950912 0x228c02e813509c2 0xdc086882b065e 0xee01d801310f2)) (q (w 0x21e408686811055 0xde01d80370026 0xda01dc3a105b5 0x436009887915fe) (w 0x1a0c04c84c911dd 0xedc1d885710612 0x8c1238744826b 0x105c5428921187a))))) (q (q (q (q (w 0xc5c1a488ef1cfe 0xdc462858b026a 0x223c17f801310f2 0x83c50c4135922e) (w 0x57e094805902af 0x4344738531026a 0x4c43c832f1056 0x43407d80c8821b)) (q (w 0x2f840098879006e 0x21e4071848e8193 0x248445180370026 0x326064801310f2) (w 0x322071c3a10b85 0x4fc4154097812e 0xdc0098879012e 0x3266b98544812f))) (q (q (w 0x3ee1a983d10916 0x43617f8395078d 0x21e44518007012d 0xc0c2d440078026) (w 0xdc0038a631252 0x123a003c8a3012e 0x4c43c803719aa 0xbda003c007012e)) (q (w 0x12840d040138672 0x23201bc179020e 0x1fc204bc55102f2 0x4d617f858102da) (w 0x90a0bfc2ff0b01 0x173c437849b0f12 0x17dc2f88bf30046 0x60e1f786351ad2)))) (q (q (q (w 0x42419c82f70a09 0x215418c8b80831f 0x2340ca835b07ca 0x12e40fb82050b7a) (w 0x69619c82f70976 0x4d20f9c10f10b9 0x81420581a10222 0x41c0bc808d00c6)) (q (w 0x21c01d413590ce 0xf942ba84ac8077 0xc941ab84ca810f 0x1704056818083ff) (w 0x7fc25683310386 0xbcc269852511fe 0xc6424a40ad8612 0x21c1ab84ad129a))) (q (q (w 0x7040c08195014a 0x1162043c2f70976 0x2e0a052c099153a 0x49c350810d044e) (w 0x3b4a0e1c2ff0692 0x253427f42078ada 0x16f2113c4b9134e 0x21e25c84bb010e)) (q (w 0x91e198832510c1 0x33146458cdf0899 0x24841038a8501b6 0x160422285068513) (w 0x64c0bf887e852f 0x15a457c4193888a 0x60e1f78be50306 0x2ff45f28cc9119a)))))) (q (q (q (q (q (w 0xa662f7863507de 0x6540df84350b85 0x19d418c835b1702 0x192425d81290d7e) (w 0x206c559829d912e 0x267c0fc88690532 0x25e19d80968533 0x208c0b080d909d9)) (q (w 0x1bdc1998bc106f6 0xa34031809710fe 0x126416782d50f02 0x2f9433286670cd6) (w 0xdbc40d83ef0306 0xa6414e81f904aa 0x1ad206cc007133e 0xce406c41618132))) (q (q (w 0xa660fc8aff01b3 0x100423c82170501 0x19ac36680ef09ca 0x13bc1ae80dd0cce) (w 0x295c09b818309d2 0x37631a856b07de 0x37440d80e509dd 0x227a06ec56b07de)) (q (w 0x65452f85bd0a56 0xc6440d8b8101ca 0x12ec094836f0cea 0x15ac00380dd112e) (w 0xa6443481f901b2 0x3760c780d98672 0xcb437b81391245 0xce40b240ef90fe)))) (q (q (q (w 0xea477789c88273 0x48c0b2c39104d2 0x85e1958a7b087a 0x4e444f84210782) (w 0x206c19c81a5112e 0x364434800701ba 0x37600388690512 0x1b5c2da809b14f5)) (q (w 0xac440d889f0652 0x14941ac84d109e6 0x36416381130a62 0x120a04dc0dd04aa) (w 0x326440387870722 0x95443f82ff0616 0x59421e4139884e 0x48c09c833314f6))) (q (q (w 0x109c210889f0782 0x4e404388968273 0xdbc40d8339015a 0x26c06e80d9000e) (w 0x1d646b98b808137 0x3661a484250132 0x108a06ec1090a09 0xee25d80990076)) (q (w 0x26c0038cd11329 0x17c411f84668273 0x2f940458d69182a 0x22e1f786350cda) (w 0x596184852b1209 0x7dc10283bf0845 0x227c25d8e0d07f2 0x7e4045889702ca))))) (q (q (q (q (w 0x1c04d81391036 0x7e433686ad0672 0x1c04d81391036 0x22d420b80d88117) (w 0x15c41d081950a1e 0x105c13489c881b3 0xea41c88c9b06d2 0x225c21083c101b2)) (q (w 0x9e206cc89f0246 0x10144a6808d0462 0x7dc10284d711e2 0x269c27c84ff1886) (w 0x155c06c84b905ee 0x1c66888690226 0x22c09c881b0136 0x55c13f409b8672))) (q (q (w 0x16f41d0818100ae 0x36425c84bb05ee 0x4e440d8007015a 0x15e19c809b0116) (w 0x23403184bd0e6d 0x4240bc81070cb2 0x33142b489a28117 0x39f43f087130e1a)) (q (w 0x19ac2038a848137 0x39f466f8c0f0136 0x18c02a80b08137 0x23202ac2bb0212) (w 0x662058c179020e 0x414033808d02d2 0x2c436b8521021a 0x42404d891710ce)))) (q (q (q (w 0x359202ac36f00aa 0xc6409e84cd024e 0x18bc31a81610cea 0x230a02ac10900aa) (w 0x26c389886d0cca 0x21b204dc2bb0826 0x26c31780a515fe 0xdbc02a856b0826)) (q (w 0x303c24b405583f2 0x26e5428e7d19be 0xb5421886650305 0x25c10280630eaa) (w 0x95448b82bb1032 0xb41f9809b102e 0x10c43328128812f 0x25c2b584130e26))) (q (q (w 0x15c19c805503f2 0x2645344055800e 0x18d41f78bb8812f 0xee19c803a8137) (w 0x154003836f0395 0xb0411b8292814b 0x1f0c20d8091096e 0x6a43cd8c5f0eca)) (q (w 0x6e423287b503de 0xa544148cdf181e 0x26c336818d07e6 0x7e402a83ed005a) (w 0x24602b80a5000e 0xc2429583391209 0x29404d84310122 0x15c0fc800700aa))))))) (q (q (q (q (q (q (w 0x2c410281a080ab 0x34427f8c431c7e 0x26e08987fc8123 0x10943ac8d730f71) (w 0x29609383490132 0x57a06cc18f00a9 0xa2406c41058a62 0x322c2714107800e)) (q (w 0x12fc43a893b19be 0x70c10385cb007e 0x245c082886710da 0x3640038055020e) (w 0x1a06cc33900ae 0x72c06c410599a2 0x49206cc36f000e 0xe443b783a90ae2))) (q (q (w 0x62c1e082390482 0x2441e18a851242 0xce402a84e1103e 0x15c00389171032) (w 0x83c27f409181b2 0x34404884b90252 0x36419c891700aa 0x246003828900ae)) (q (w 0xada083c9171031 0x2340e7829f08fe 0x15441c583cf0232 0x7ac17f833b0a0e) (w 0xaec19c881909be 0x1540488817122e 0x2062048c05701b2 0x18d41108a3b05f6)))) (q (q (q (w 0x108a092c66d103e 0xbdc11381f706ae 0xce408981250976 0x74c4a8412589c2) (w 0x5342af86f303c2 0x1c4c103870d02ee 0x41401781250cda 0x1c02a80570122)) (q (w 0x44c27c409181b2 0x26c48b813481b3 0x21d2092c52f065e 0xce40568049192e) (w 0xcbc09b886d0ec6 0x2ae2093c12503ba 0x1d8c19c80ad0092 0xe4c09381eb1106))) (q (q (w 0x29645e283d30732 0x12609b812503ba 0x1240928339010d 0x98c5dc4049826e) (w 0x1c3437a8a0b195e 0x9f405240878cda 0xce4043862f0902 0x1384210870d0dde)) (q (w 0x44c2ab866d0a5e 0xcbc0038049005e 0x4a043c05500ae 0x101444a8231038a) (w 0x36427f84d711e2 0x44c04384b9044e 0xcbc024802f0a5e 0x5da009c05500ae))))) (q (q (q (q (w 0x124009808783ba 0x4e02b809100aa 0x1702024c2ff0ae5 0x149418482f3037a) (w 0x170c0ca8dce80ab 0xddc260857507ca 0xc741cb83e106fa 0x24602e83e080af)) (q (w 0x296316862f00d1 0x15a056c35b0961 0xddc106881719a2 0x15e1b8836b06aa) (w 0x68206cc8b10189 0x496031840b0556 0x33442e385470a71 0xe5c09284c10962))) (q (q (w 0xd541bb820d06be 0x4c1b8836b0612 0x4fc2a34125800e 0x130425885c70a72) (w 0xdac1b88057024a 0xddc1068007072e 0x15e009830906aa 0xe5c10684c10b85)) (q (w 0x15e02b801306ee 0x105c36280a310d9 0x28242a4850b018a 0x15c418488750246) (w 0x284411e8817072e 0x28e1ad83a90cda 0x1d42092c3c110e9 0x373a093c013072e)))) (q (q (q (w 0x19d418c8b83027e 0xd6c1d4855d032a 0xe5c048812702fa 0x4c1b8836b0646) (w 0x174051817c824f 0xdac1b88127012a 0x29408b8057072e 0x4e00380130646)) (q (w 0x14d202bc31d0121 0x2e640d040a3862e 0x7f405840a58816 0x4a60b88b82824f) (w 0xfac04788af0161 0x1b0c37985f10a9e 0xe641cd85650ab2 0x4d60c587130e1a))) (q (q (w 0x15942e68899003d 0x1fac51f85f70be6 0x388c23e8c668273 0xda09ec7eb0b66) (w 0x3fc0f94037824e 0x5361a4851c824f 0xdbc0abc65310d1 0x2c4202806082bf)) (q (w 0x14cc27c86e30e2e 0x31a030c17f00be 0x31e02f80370706 0x7e4063807310fd) (w 0xa24434881b02be 0x57e40d836f10d2 0x5962788cf906b1 0x19940bcc2d500ce)))))) (q (q (q (q (q (w 0x9542b087130326 0x7e44cf80eb10d2 0x16cc3328c288303 0x77c0728a5c8307) (w 0x60600981f90302 0x57a0c6c7090ebd 0xfac432418f9436 0x26c0b280670a6e)) (q (w 0x1e20c9c2550226 0x1e634e84af085a 0x1e409c801d0279 0x1a7c35481470cca) (w 0x326454f880701a6 0x3444711887f0616 0x159c0ef8aa718d6 0x9544cf84e10326))) (q (q (w 0x6cc03382b480f3 0x44c04d850702ca 0xcec28b413984aa 0x4e4553887f05fe) (w 0x18bc1a480990e42 0x63c12a80790c5a 0x1c0af8181133e 0x18443340798026)) (q (w 0x1861b7886d122e 0x4e62708611020d 0x7e2015c3cb0055 0x27042c3413d950e) (w 0xb74510854304de 0x3dc0c5802b0a5a 0x177c61f8a390482 0x28ec49082390656)))) (q (q (q (w 0x11343ca877308f2 0x11943f484990fb2 0xe0c29040f78fd6 0x57e02f8867006e) (w 0x57c66f856501ed 0xdbc48984e10e26 0x34409a40f79002 0x4d640089131032)) (q (w 0x4d440b82550c21 0x244c40080f71032 0x254425940f789c2 0x19ac3338c8d187e) (w 0x245c0af41359a42 0x4d60c6813482bf 0x1d8a0c0c0f702be 0x252469082dd036e))) (q (q (w 0x159c0f18a631252 0x63c1b78180831f 0x205c12a81388303 0x63c0c081350327) (w 0x1bcc0c440f781ee 0x9042b285590d86 0x4d651d87130e1a 0x138409a880100c1)) (q (w 0x954400813880c3 0x138409a8061102e 0x16a40158e6080c3 0x323423c818b0bbe) (w 0x19ac333802b93ea 0x4d6030836f02be 0x4d438480651509 0x196030836f02be))))) (q (q (q (q (w 0xb7461f8e610ec5 0x159c0f183d31252 0x19607b8065026b 0x1ac447a87090055) (w 0x64c3358667139e 0x184032813509c2 0xa2a015c08301ee 0x14b4134848100fa)) (q (w 0xd2404c87210166 0x90411c89210ede 0x138415d8a850466 0x1962f68a8480c3) (w 0x57c317862d00c1 0x60c400406186de 0x78c2b380990576 0x186317862d00c2))) (q (q (w 0x9cc083407d8636 0x3dc03e881681ef 0x20c015862f00c2 0xae03c8013000e) (w 0x14bc09b809b06e5 0x4c60b802d03f2 0xaba015c0790056 0xe241c683950cc2)) (q (w 0x18617f816d0dca 0x18203cc66d0279 0x382c50884d70692 0xcec27883590466) (w 0x44c336891310fe 0x1c668886900f2 0xafa030c02b0026 0x1846468d5b19be)))) (q (q (q (w 0x1860158013000e 0x1e645784f509f9 0xac03ec66d1001 0xae009800700c2) (w 0xaa030c33d07c5 0x4fc40f40f786e2 0xedc0e0819e827b 0xbfc1af810d07c2)) (q (w 0xa9432f410d86a6 0x80c1c38131089e 0x4341f086d71286 0xc8c1a9835f05fe) (w 0x57e1b5802a8263 0x60604c832301f5 0x7d4101830f0191 0x15e2064c09906a6))) (q (q (w 0x244c433418385fe 0x19b401581310313 0x4160098105000e 0x21d20c7c1f5033d) (w 0x64e08d8123039a 0x414009807d000d 0xc7407d407d82be 0x26a41bb40fb8132)) (q (w 0x34c0d041058722 0x107409d84388333 0x1d243eb87b30b7e 0x8e4091811d198a) (w 0x3b2417382128277 0x10bc09d8a9b0c52 0x4ee195834f123e 0x67e069893501a1)))))))) (q (q (q (q (q (q (w 0x1d4436b82030161 0x2c61af8353021a 0x205c18e80731032 0xac03e800701ee) (w 0xd6c35c40f78026 0xdc41448816821b 0x3de07b802b000e 0x4ea064c4250191)) (q (w 0x25c31a84a90332 0xd3c3aa87ab1106 0xddc195808f00c6 0xd4c1f0839106be) (w 0x85c445408f863a 0x108c1ba804d1106 0xea40588b730192 0x1af418c83e507ae))) (q (q (w 0x2341ad831d06a6 0x16c4254820303ea 0x2341ad83a90ae2 0x73c0fa820307ae) (w 0x1ce1a98073011e 0xaa047c1910709 0x3dc003807d00e6 0x335400940738026)) (q (w 0x1062039c07301ee 0x29bc3ab8ec90a06 0xd941368a2108be 0x172c36780bf06ce) (w 0x1ed423c81610fc6 0x1ac466f8d5b0cca 0x2f046018c8d0e1a 0x2c443386f70666)))) (q (q (q (w 0x1f4015831d06a6 0x4c03980f7000e 0x9dc0278942812f 0xd6c2b88b83076e) (w 0x1afc63583190cea 0xbfc1af878710a2 0x2a9c2d988670952 0x159c039864901f6)) (q (w 0x4c07b809703be 0xac1a9807d063a 0xea418b8124809f 0x15c417f835f076e) (w 0x21b44dc8c6b10ce 0x1cc07b8007009e 0xd4c00980970ace 0xeda009c15f0056))) (q (q (w 0xae18b833106ea 0xc3a027c5530335 0x1ce1f0838902d2 0x1f615e81ed113d) (w 0x25e1dd804f1165 0x19b4058ca0f0025 0x33ac00940c9800e 0x3ee2bd8aba81ef)) (q (w 0x4964c5836d113d 0xe1209dc2f50081 0x4a0afc08d0536 0x2b4c00941619a82) (w 0x6661b881f882d3 0x6620d2c6650d51 0x214003419982c2 0x12d443b41a98026))))) (q (q (q (q (w 0x109429284f70d0e 0x1304407888a8367 0x15c42e085c30a4a 0x9ec1c88abb1162) (w 0x32409f805700ba 0x203a0dcc0130d0e 0x17440c80d108e2 0x1c144802900ae)) (q (w 0x1a1c0dc80130192 0x9c00c8a4e80af 0x262c3a788670722 0x10940d988750842) (w 0x1a1c06482bb0026 0x1b5c3688386804f 0xbf440780191aaa 0x324292836d10ce))) (q (q (w 0x326a00cc0130d0e 0x152c0d9c50f0e32 0x6443a8123082e 0x4c4368027007e) (w 0x15c1b5881706d6 0x12c457589048033 0x4c37880190972 0x5743b340198d0e)) (q (w 0x6c41bc871f02b6 0x19d413340278d9e 0x661b8801880af 0x3ba08cc119100d) (w 0x1674003832f00e2 0x27c76140718026 0x81c64583d30f3e 0x4c003862f079e)))) (q (q (q (w 0x2704342816303ba 0x1bc4434886d082e 0x1c31780130b96 0x219c48b8868813f) (w 0x49443f407180e2 0x21a2092ce2101df 0x48c0d94085810a 0x225c44f84171382)) (q (w 0xc2c64c880682b7 0x4c077869f02bb 0x1a077c0c904aa 0x52042c013010a) (w 0x218c71f82e1037a 0xe742b88a5902f6 0x149437880851836 0x4c2ce803f09a6))) (q (q (w 0xb1c05c812482c7 0x167437880c902c6 0x3e205cc5250026 0x1a0c08d8d271d5a) (w 0xe742b882b310c6 0x1c434f80851836 0x149400986f109c2 0x2e4221842509a6)) (q (w 0x492038c0c90576 0x1c407782c704e6 0x32415d85250172 0x1452038c0130b3a) (w 0x69442e409f813e 0x4941858c99141e 0x14bc04f82550136 0x3242e5815b065e)))))) (q (q (q (w 0x4c2ce800709c2 0x14bc092809a813f 0x27c1b980ef04e6 0x167406482bb00e2) (w 0x1a038c0130032 0xccc013409b8512 0x17c2013c6f1074e 0x201c35486651d42)) (q (w 0xb1c013887f1932 0x6a44348255038e 0x12e406482bb09c2 0x18bc2e584d30a02) (w 0x9e00980070c72 0x6ac2a084851141 0x1aec332870b0be2 0xe7415986830d0a))) (q (q (w 0x18bc2e586f11836 0xb1a04fc013000e 0x27c01340b99c42 0x32415d84e10c72) (w 0x9e32484bb084e 0x21a40218d930a0d 0x32402681a908aa 0x262c43f81230972)) (w 0x77c89f0026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,348486034023162925492795563587565005570073),(3,1867876),(6,14227611673),(7,1153051262348558529),(8,1153050712592744550),(9,1867902),(10,87971266134044),(11,128657491853475),(12,125358621335648),(13,129205368479907),(15,97926090784102505085403161),(16,1787947745307435021),(18,69825498177561),(19,8412683688642919006304),(20,69825766842421),(21,1153041915560050814),(22,5704785945),(23,105565196288045),(25,70126147119328881762574380),(26,963869284827406388),(27,56523849797006269822107676),(28,7822230218755170533405),(29,905307646197547104),(30,15638241382),(31,13423403111),(32,1076488965479981159),(36,9445840973306367795326),(37,972894628373102620),(38,14362927207),(39,1004423124165492764),(42,9445701356767365021792),(43,140753259773996),(45,900803498022609028),(46,106113677393948),(47,117108257234972),(48,887308644407984260),(49,79724055724060),(50,59930430971957),(51,77524495597596),(52,8560158541694794252384),(53,918813498284212253),(54,918813498284212269),(55,918811848412078109),(56,1026937826451849312),(57,633900865099139614269141942300),(58,74357129229057803381424224),(59,125908377215072),(60,117111143178388),(61,15369789542),(62,64382384133323876507058204),(64,3579073703406194540548),(65,14227873857),(66,125357211942976),(67,432381301375606809),(68,77379443782593027605930080),(69,497708419642519864682628874268),(70,11678236816),(71,7010605014609241939996),(72,9445602264932789518364),(73,6845636667),(74,106115624075360),(75,4361245487996270773487039824011292),(76,16040050790),(77,15301255197),(78,445704660241359649037070352436),(79,574473094674772706244229136449),(81,9445858983856384753760),(82,4300316542750938114658276290691100),(84,8560230599291517042833),(85,7896071211305891586112),(86,905329639718633568),(87,1153052362330144913),(88,1867884),(90,1044961022799683789),(92,65289853387386731607982105),(93,14757800630218742456341),(94,69825498406940),(95,14647120164676905934871),(96,9076870068534930620518),(98,140751716122676),(99,527420492074684902891300683804),(100,1867821),(101,46732801359917),(102,32039854976023651869237269),(104,64380908375745644525223960),(106,633891496625094947632911155296),(107,869297540876206108),(108,9445687776694686433305),(110,8412674674293616672796),(111,553999384854470719),(112,14966317121),(113,9445669802433385054304),(115,3542153196960083189788),(117,53196315114235139595796505),(119,315819923841473844706141512745825763590169),(120,1031441425810022453),(121,125908377215129),(122,8560307181928007909478),(123,15301615645),(124,9076870068534930358374),(125,215512802639888),(127,99515802738716),(128,117107988783132),(130,58337718020152195981451268),(131,102264782463000),(132,88520954478620),(134,9445795942806511280254),(135,99515802624028),(136,117107988668444),(137,117110136283164),(139,106111328632928),(140,64382384259443911017250948),(143,8449568162991462678572),(144,61030076661810),(147,6678451021395375169564),(148,70729687561309976984453148),(149,1153052361859317804),(150,9076770979995400216723),(151,7859213803088084369505),(152,7121285454857947684892),(153,7423673907866782897467568540762137),(154,53330676383773),(156,64381978354507592545566744),(157,1076488965278654567),(158,900803493190082589),(159,3557007385),(164,564567761230181345650365620320),(165,8818588599115484266632),(166,1153058956312035430),(167,6493974536619681030188),(168,264937002018468247098760511492),(169,71333117363368374190268460),(170,8744788135109963817004),(171,864790091011891264),(172,27807581513141479828332560),(173,529898790189245227204130373657),(174,527420492074811024578164817964),(175,7010605008011702435884),(176,15301615701),(178,7084364966006908551232),(179,8560320671284668424328),(180,1867868),(181,120407194820636),(182,102814740275228),(183,120406926319644),(184,120409073868828),(185,75566571444903858872148012),(186,4848025797992390409435819585306676),(187,432381301375631389),(188,4787124090147267136224735529369628),(190,106114550341728),(191,842262748972023836),(192,110513871634534),(193,9445840982102460817534),(194,129757740843052),(195,53332018634781),(196,102266661863476),(197,4362584117),(198,4021845124963602341941),(199,106114550341660),(200,88521089064988),(201,64382716296300646302425111),(202,122610244370528),(203,9224480053217744371807),(204,125358553899105),(205,87971266199580),(206,72241213793185400758018112),(207,64380908375742895746154520),(208,87970863480860),(209,1416263396346737775531158002368487630624227346),(211,1108016365384810598),(212,1867829),(214,1031444725486919776),(215,116561185243188),(218,7010605017908716027948),(221,15772459189),(223,9445732879215507537948),(226,95668316930076),(228,589330189420595642534363709536),(234,468430990793400343),(235,9076843043631986950203),(236,1765464384605634593),(242,765698807467909164),(244,963886881375977558),(246,8523620439),(248,237703832053142425012367704084),(250,106113677910044),(252,14228652116),(253,29016618026729151119212568),(255,1153050711652548704),(256,954873085051469896),(257,106113677795356),(260,14228119617),(261,8670996640920169660469),(264,1058471819668267052),(266,1071984268086108262),(270,963886877013450836),(271,963853891664617496),(273,140752857989164),(274,125908377215139),(276,982961267451948822420636893237),(277,954862078995406869),(278,9445719372269144842336),(279,8449631200742399492141),(290,9445795942807652130918),(291,1130515666857607233),(292,11074297900),(293,1153025966668111967),(295,6641512495602214141981),(296,16577765420),(297,21103969149531002270681780362477248528),(298,12148056108),(299,11074052140),(300,15369281580),(301,633863385114819247494014689302),(304,99516876365868),(306,125907840344228),(312,869282694717415468),(314,11745419366),(315,95668720124007),(321,5192886182375948663015697455775796),(322,129755862540384),(323,69826371133527),(324,6778429469),(327,8781713156154645291153),(328,954878033189175392),(330,4362461229),(331,75564948117911268302880796),(333,102816082649132),(336,9224444023324233981996),(337,129205167022124),(339,70125556787483128968052839),(340,1058452027854962863),(342,609136625364710828609026965549),(345,8523726910),(347,1126019766160744492),(348,1108009767845453971),(349,1450028),(350,118211795427356),(353,986405426651365472),(354,6107602964),(356,71636935355368606542430236),(357,1062975420436734139),(359,1062946280492531756),(360,8707655929794820931628),(361,1062946280492335148),(362,1062946280089681964),(363,454916893577797685),(364,125905088069676),(367,1071986469257093216),(373,959382731254562860),(374,53199008586589874149933100),(375,9224241334399142281360),(382,968380032488562784),(383,16845856894),(387,67075914178605),(388,122609975935072),(391,12953460894),(393,9261337509270549151846),(394,941358437811839072),(395,16577650814),(396,15906480172),(398,12953460780),(399,7859123712403637174300),(402,16846250110),(408,16846119038),(412,17248010336),(420,16576921702),(424,141304090452094),(425,17248559230),(427,16040943742),(429,16040452222),(431,106115691405438),(432,131403384602726),(442,122610245099646),(443,106115691053182),(450,104466155389082),(455,11476983911),(459,141300197212256),(463,69825498456109),(464,122606217838688),(466,2324555484358324125700),(468,1153052361390276734),(469,3800475185030400983044),(473,869297544165146778),(475,9445859000900962992254),(476,9445859000902036996222),(478,141300130111585),(482,954846687443263509),(488,15638012006),(497,108312768168068),(499,8449626717486421975202),(500,124805442584708),(505,6778691661),(506,9076798001594171441248),(507,3689785711190469746713),(508,77379443773591873450606688),(509,1044961022799421484),(517,720660612505763868),(519,954875284611965060),(524,179226167279687),(526,179227241136199),(527,118210990497894),(528,14362935495),(530,1908838),(532,3837251568588969656337),(539,69826371133531),(543,1004398384079945824),(545,16577650790),(546,7084364964907463475228),(547,77379960277921240930713748),(550,217710416576588),(551,75564985011397773837336604),(552,58035339153454128402268188),(553,9224480037823038382182),(557,128657491853511),(559,215507366297616),(560,633889682535263109962149560348),(564,224307486343244),(567,7859177755599165718556),(569,120407396073604),(570,129203489095812),(572,216061149134924),(573,8523661377),(579,4706086068967380030001993300213804),(581,9445804932963335544934),(582,1153051260939149414),(585,8080543201828076249133),(588,220459195646028),(590,32040076413534074370097180),(591,4021867644610805334060),(593,959366238378950684),(595,619040748924423076706096726061),(598,1053962173263904920),(600,130855374168160),(604,119311307448416),(605,14027399264),(607,968391031161602144),(608,14026940512),(609,941364485729419361),(611,1044961020786016300),(613,9445858996502446194784),(614,1130515670078832712),(615,954846689523834909),(622,1062977070777671843),(623,64382310499499657759563820),(627,9445777926760680521824),(643,102816485113900),(644,6510092333),(646,9224480028478732746854),(648,42540367076656659825509152104693678176),(649,53332018733101),(650,963875885453852697),(653,999917878962077846),(656,842272098378350644),(658,119311441764448),(661,119311441666144),(663,12013019161),(664,119311307055200),(669,977398780306587745),(670,923325894473646108),(674,8560208090637752320102),(676,6641512465361684447284),(677,60452932304050583872372761),(679,3911115109377417396240),(683,118211795386464),(689,15906676780),(695,77380070935857236938834016),(699,9445804950009323208909),(706,9445602263282448728108),(708,122610245099616),(710,38083524784860919274651664),(718,105563317854232),(726,1053962173263855724),(735,105785658232683075817701406),(736,1153043564894355552),(737,1153043564357484640),(747,1031441426146426982),(750,129757741342822),(771,972894630990594196),(775,69825498669118),(781,1031441426146336871),(783,490949539156009030),(789,129757741351014),(797,125907235553324),(800,8781695138458540515430),(815,131403116462125),(826,15906725932),(831,8449514106052240539692),(832,53329871085593),(835,17248559200),(837,314470321581150059905082048537),(842,15368765484),(847,102815276777516),(848,129205166456876),(852,8707705475438841454636),(857,4685927911613991731216),(858,1153052362329079852),(883,8559861263434839998489),(886,1108016365586137190),(892,8560081973354974461996),(907,117112149655684),(912,1108016365787439206),(914,106114751643692),(927,15369535532),(929,1153052361860161737),(930,3689546993468761587716),(931,436883800618950685),(932,216056316706820),(934,6510256187),(937,128654337433645),(938,110511657197708),(940,1108014716520284262),(944,9224340427884796362848),(948,120409073803309),(951,25388696716618210033680388),(954,1071982619825324134),(959,125909316288644),(968,3350821),(969,128105185050676),(971,3350823),(977,3350833),(980,1058471818325942316),(982,69824693100589),(983,3252549),(984,110514207400032),(986,3252551),(988,9224480051020600803506),(989,8523710556),(990,257522056869060610790890029060),(992,8523595835),(995,941360630995689542),(1000,8560320691627646812204),(1015,963859390498111574),(1016,810737003167514676),(1019,125908377215020),(1021,1058473471150161964),(1022,99517748903980),(1027,864780198695960640),(1028,15905595421),(1031,106115691405456),(1032,36876074884939264656195628),(1038,729666712316706840),(1063,72242025639121463295442988),(1069,7896107223059943350297),(1073,8191327264458147430550),(1088,837758600931737658),(1096,959369536980811908),(1101,1351733),(1109,1053962173800874068),(1110,986391133604241540),(1112,47832916992025),(1113,999917329072070758),(1114,1450142),(1121,1153051260469248096),(1123,9224389968582357172326),(1128,172883715272957970601425180759861584084996),(1129,8560320698775345209508),(1133,1031441426146566246),(1134,1130520068394278996),(1136,125908511531209),(1156,8560194570494498078865),(1161,884795),(1163,532539),(1168,434196),(1170,218255339962372),(1172,53330676531229),(1178,3959857172),(1180,108307600261140),(1187,11073396786),(1189,128106527227976),(1194,75318694191126),(1195,5704491033),(1198,32040076422541273759055902),(1207,1017916331868324003),(1212,1031441426146427028),(1214,3837359656632313913361),(1218,8523358261),(1220,91819825299558),(1221,69824827318297),(1224,56631627382820),(1231,11878793260),(1234,9224241334399142150288),(1235,120411020501140),(1239,4161183782),(1242,8560320698775009566884),(1244,753723),(1246,4362559541),(1248,495452590436966473),(1249,8523726913),(1257,124809067012244),(1264,53332018757652),(1265,5704687661),(1276,8523309078),(1282,46733808017433),(1287,1040492),(1289,46733807820820),(1291,6577340475),(1292,972888033585070176),(1294,8449581680390569140357),(1297,125909249630341),(1300,59379332390932),(1301,1044961022799683717),(1302,130297832382484),(1303,120410818641989),(1312,125906229125222),(1315,752158319288533062),(1323,50583374045252),(1324,35738288889881),(1327,50583374045204),(1331,7933059316282608001171),(1333,53332622934033),(1341,47832916967449),(1344,118761551708293),(1346,434212),(1350,6174711828),(1352,1130529414847094932),(1357,3557081110),(1358,1941596),(1359,102816485245076),(1362,8188076061),(1363,6510043165),(1373,8523595838),(1376,130300315967573),(1380,71335183677961896250147016),(1382,6174449684),(1385,1040476),(1386,1062975421309100233),(1389,67626139820100),(1390,6174711876),(1394,15772459172),(1396,463918596079820825),(1397,131406605836410),(1401,12819161138),(1402,9076798002144061104275),(1403,67077457846357),(1407,5704687645),(1445,9076856556085707235506),(1447,999919527893885082),(1461,14610226646838981910546),(1471,46732801359897),(1472,1053962173263904832),(1473,1053962173263806516),(1493,1062977069368344687),(1494,75566940577960761782386868),(1502,9224358409844088791102),(1503,9224435015574619504751),(1504,3959676953),(1512,328780366661976081),(1522,6107603012),(1523,8523726907),(1524,572024226845114394),(1537,8188076117),(1539,8523522077),(1547,53330676260889),(1551,1022435876964696212),(1566,3557007379),(1574,5704687641),(1580,4058752127208035762198),(1583,51682885673030),(1589,53332622417945),(1591,53332153114644),(1605,745501),(1606,794715),(1608,125909316518055),(1612,959369537115160723),(1613,47833453936665),(1616,463918595274227737),(1621,1941631),(1623,876589),(1628,106115354804276),(1642,53329870954521),(1647,876645),(1653,8523620381),(1667,572024229798092847),(1669,1031438677367636101),(1672,53331682893849),(1675,8523726942),(1685,1112518865903722660),(1694,125909249663177),(1696,8523620437),(1714,1053962173263970376),(1719,32439150157850),(1721,1153052362061488304),(1724,1941563),(1726,50583239335955),(1729,8523309094),(1735,53330676391961),(1736,2550341651),(1744,1053968221517553861),(1747,1053962173935091798),(1750,463922444504834121),(1767,1053962173263577112),(1782,574473397570472579474476384420),(1783,79792941346134117385961476),(1785,38387896255756103330775116),(1802,47833453600787),(1812,8634058127776761315525),(1823,125357748953229),(1825,61027056500783),(1834,1220661),(1836,1787958192144269316),(1841,116561655931021),(1844,116561118486625),(1853,3556974611),(1886,896319142197739652),(1887,47832917041177),(1888,1067482316853887130),(1929,8523522113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479771 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xeb40f880d30c0d 0x12e4458809b075e 0x57204dc0130246 0x1a7c04d886904aa) (w 0x227c4c5887f01de 0x27a04dc0c90026 0xe74373409f89c2 0x27c05c859d0a2a)) (q (w 0x12e432480270136 0x167403884270976 0x4c00c80c90576 0x21a414480dc804f) (w 0x9c00c836f000e 0x14c40a4886280e3 0x26e00980e109a6 0x27204fc47b0025))) (q (q (w 0x1bc44c28875073a 0xdbc04d809f0026 0x212038c02700e2 0x291c145408586de) (w 0x172c31789910466 0x1a844d38b828137 0x3f41fe891710ce 0xdbc04d86f907c6)) (q (w 0x1ec420a83eb010a 0xaec32480070032 0x16450c84050192 0x21601380710a62) (w 0x21410589a708b5 0x26c37c83e301fa 0x10541f583fd080a 0x192402c87b11432)))) (q (q (q (w 0x64013853100e2 0x32400980070576 0x66c03384508033 0x1c1415b40278342) (w 0x6460381f880cf 0x301c00940718026 0x1c61b58070810b 0x1c038828910e5)) (q (w 0x68a038c0850032 0x27e43e08be7023a 0x9a042c98b1782 0xb3c222829b038a) (w 0x1c1c14b40278d52 0x9c18c8675095a 0x9542ad808510fe 0x1c1f986f1133e))) (q (q (w 0x4c104836f0b3a 0xdac00c80710192 0x2142a68be88137 0x9c43f409d8f82) (w 0x1994167828d013a 0x267c12a809b0e16 0x167400383f30de2 0x32400c820906de)) (q (w 0x9e009836b00e2 0x16145f2808510cd 0x170c43684c107de 0x2aec34185710962) (w 0xe4440b83f30566 0x1a1c13883e106e2 0x3240138007063a 0x4c378807100ba))))) (q (q (q (q (w 0x53c08483728137 0x21a403880c9133e 0x9c00c82090136 0x43c1ac40278026) (w 0xbf4407409b84c2 0x36444488e3013b 0x25406283910052 0x7e402e80070d0e)) (q (w 0x4c013801900e2 0xdc40138019104a 0x6600c802703f2 0x102c052837f03c9) (w 0x58400c402780c6 0x27e0b88dce80e3 0x3d2052c1990031 0x7d410189d31312))) (q (q (w 0x4c04b852707a2 0x27c0cd40978032 0x203c0da409f8a7a 0x27c0fa8203011a) (w 0x207c16b88190d42 0x1c44128007012e 0x7b441380c9063a 0x205c0cf80130032)) (q (w 0x1c41b58371104a 0x29441240978192 0xd0c17740a580e2 0xb4c12b8063103a) (w 0x1c141518067059e 0x19e18e84770cea 0xa6c1c2819105d9 0x7d4101808d101e)))) (q (q (q (w 0x20640688067013e 0xdac40b831d0052 0x32405283710c5e 0x4c04b80070b96) (w 0xa6c04782d28053 0x80c392880f011a 0xed4013406783ea 0x6a40d74027901e)) (q (w 0xba4345408f80e2 0x645f38d830f82 0x2fc5b540978026 0x48408e8be9013f) (w 0x2f9c4fc80970cae 0x9437880710666 0xd9204bc0130032 0x4746c8826f075a))) (q (q (w 0x17d43de86cb0b9e 0x2342052c013000e 0x29412180030436 0x1c37880710192) (w 0x51a001c0130032 0x1141b380a10042 0x324359826f060a 0x4c00c8007004a)) (q (w 0x390c15940018002 0x60098001075a 0x74010c023028d 0xc00086cb0bea) (w 0x4c37880071be6 0x1e8c3cb8791089a 0x25f4129400188d2 0x1074000801f0007)))))) (q (q (q (q (q (w 0x16942d387af0f6a 0x2c43338df3089a 0x1c0f686f100e2 0x5a42ac85650026) (w 0x169c07d40018032 0x9600c801303ce 0x11605f80bb0281 0x14f40cd836b0251)) (q (w 0x28665c86a100ce 0x44c0a0819310d9 0x37cc2d380a101a6 0x18d405886650cce) (w 0x15642b280970002 0x1c37880c902d2 0xa40d480130032 0x740a240018792))) (q (q (w 0x106400f81d51322 0x4c00c81ed00e2 0x264200ec0070c5e 0x741f880470042) (w 0x1b3c19a8337124a 0x1ebc3da8025008a 0x1c424c844d08f2 0x172c00981ed0de2)) (q (w 0x642b28559000e 0x7e66f8006803b 0x400f801d02d1 0x1132000c08f0052) (w 0x1c333818d0452 0x156400986f100e2 0x21b200ec0190aca 0xc7a00fc8751166)))) (q (q (q (w 0x38fc42740218226 0xbac03c84470a0e 0x345c2b8801f0226 0xaec35a8683050e) (w 0x7e400c80c900ae 0x199400980710002 0x1ed420e8002803f 0xa1c38d8437089a)) (q (w 0x6406486b50d06 0x1c31a80130de2 0x199c33581a9003e 0x21a2001c665000e) (w 0x1ad41b786831386 0x4c00c83bd0192 0x194003401f8002 0x7600e8ad2804b))) (q (q (w 0xc2ce801f004a 0x4c00c83bd0cca 0x5e2001c0b10002 0x21a44cf811304aa) (w 0x199403881f90192 0x7641e740018002 0xe743078d0708f2 0xc37880190002)) (q (w 0x4c003866b0cce 0xc3178013003a 0x62000c0b1000e 0x1794000c00101ee) (w 0x1e47080008007 0x2e0a009c6950001 0x14845a586e50e0e 0x660008a2b06d6))))) (q (q (q (q (w 0x21d443384d30886 0x2d40f680bd06d6 0x76000807b007a 0x741b5868708c1) (w 0x19cc1ba85ac803b 0x122c1dc84210cca 0xc4c0608327015e 0x2641a985450306)) (q (w 0xf405a801d0692 0xb7a00ec00100f6 0x1704292825d02ea 0x18ac122857102fa) (w 0x283c65786651be6 0x1a1c387856d0abe 0xf405a86f119d6 0x7e000801300f6))) (q (q (w 0x1a435f84a91a21 0x2641a98545064e 0xf405a801d003e 0x219a00ec00100f6) (w 0xae40aa401f81ae 0x61434f87f10692 0x1ec01e8a2b090e 0x245c01788670002)) (q (w 0xd62012c13710d2 0x28ac12e81650a5e 0xa6000807b007a 0x94022ca410001) (w 0x44c0144047803a 0x244c6c7887e80af 0xf404c80c080cb 0x1a6000834900f6)))) (q (q (q (w 0x2d404c87590391 0x41a4807b007a 0x97454e862a80e3 0x85203cc0010ace) (w 0xf8c3b0805506a2 0x17fc21080290206 0xf4515825d00d2 0x446d813700f6)) (q (w 0x94023805700f2 0x91c463401d803a 0x17fc2eb84210812 0x1ec01e825d00d2) (w 0xc945c140258002 0xbc00940298662 0x11e00e881706e2 0xcfc030405586d6))) (q (q (w 0x28ac12e80250bfe 0x206c000807b007a 0x11c02a836f0b3a 0x191c000401d803a) (w 0xf62018000804b 0x2023c3ff0001 0x1914000405584ba 0x1862b1800080af)) (q (w 0x2034c3fb0001 0x176c00040798bb2 0x25e3018000811f 0x2050c5fd0001) (w 0x103400040a58bf6 0x2c62fc8000815f 0x205cc4090001 0x97c00040bb8cf2))))))) (q (q (q (q (q (q (w 0x3161268000817f 0x2064c5ff0001 0xc4a540d18ce6 0x37633f800081b3) (w 0x2070ca2b0001 0x131c00040ef8c02 0x3de001849e81eb 0x207dcd3d0001)) (q (w 0x26d4000411d9a16 0x49669580008243 0x2094c7a90001 0x287400041379b42) (w 0x51e26e8000828b 0x20a4cded0001 0x1fdc00041559592 0x58639f800082bb))) (q (q (w 0x20b1c7fb0001 0x88c00041658e86 0x5d6001881082d3 0x20bcc22f0001) (w 0x18ac000417b9522 0x6362eb8000830b 0x20c8c00307ed 0x1ec00041938bba)) (q (w 0x666376800080f7 0x20cfc7750001 0x186c00041a195aa 0x69651180008347) (w 0x20d4c0030f25 0xc3a241ab92f2 0x6be0dd80008007 0x2008c0110001)))) (q (q (q (w 0x6b400041b191a6 0x4ae0958000835b 0x20d9c5770001 0xb2c00040f181e2) (w 0x6e61128000836b 0x20ddc63b0001 0x1f4400041bd8422 0x70e12880008383)) (q (w 0x20e3c2590001 0x47c000416782ce 0x72e2738000823f 0x2019c0330001) (w 0xb6400040f381e6 0x73e5728000839b 0x2007c00f0001 0x2d4000407780ee))) (q (q (w 0x7561328000816b 0x20ecc3e70001 0x324400041dd8efe 0x40e08181188003) (w 0x4dc256831901dd 0x40e08a810281df 0x45650786650309 0x45208cc1710029)) (q (w 0x79600e81159136 0x13540b8804f169d 0x7ae4a38184809f 0x2cc40e80990429) (w 0x3234040842501c2 0x73454286810476 0x740f2807b031a 0x5bc1ba8554831b))))) (q (q (q (q (w 0xcc44d384730a76 0x226c0c641cd8e2e 0x7fc210418d803a 0x26419c80710392) (w 0x109403b807b016a 0x1432038c1e5031a 0x444097418d86be 0x1540c241ed815e)) (q (w 0x231a0f8c66503df 0xbfc0c641f39d7a 0x1c840f98420831b 0x30403880f301c2) (w 0xd2404c842500f6 0x2c433140e185fe 0x13ec1ba81b1175a 0xab41a280fd15ea))) (q (q (w 0x14a426988c708a6 0x30407c83130842 0x1ec04c8425016a 0x384079834900e2) (w 0x794038801d068e 0x9d40cc401d8026 0x2c60e3818480e3 0x38607a8e6305a9)) (q (w 0x1a0c2aa85711a2d 0x2fc1f18641019e 0x6140c980a502aa 0x1b94235801d084a) (w 0x296221807b09b2 0x33e43987ad10cd 0x1c1c067832b03d5 0x296058801d014a)))) (q (q (q (w 0x3ce10f86810069 0x3d64f186811049 0x29605880a501e5 0x80c0fa880f02bd) (w 0x29207cc1710592 0x22aa052c3711956 0xc6433a87bb0ac2 0x29400e80b10cca)) (q (w 0x55607a8872814b 0xdc4052801d1a82 0x1b920afc1ef014b 0x222426c87070676) (w 0x2ec06889131156 0x7403d86f115ee 0x57c3328443014a 0x15840f887ba82bf))) (q (q (w 0x57c00e821d030b 0x199405840a5814a 0x21a437889e315ee 0x2c600e81f90106) (w 0x2c400e818503f1 0x5ac00a40a5814a 0x222200ac06d011a 0xc8c0c186b91af2)) (q (w 0xd2400e809906a6 0x9c2036c0a5084a 0x219a058caff031e 0x57e1a4874d031a) (w 0xc4c0cf8af30299 0x2641a983231ae6 0x5360af832b084a 0x158452b83eb0375)))))) (q (q (q (q (q (w 0xd84038416b90ea 0x2c40b540718692 0x278c0af407180e2 0x294036814d00e2) (w 0x1c6023809680db 0x2bda036c36b00d9 0xfac332856115b6 0x71c052c0c90142)) (q (w 0x7e403d80cb084a 0x7404188690656 0x1ec05240b180da 0x109402a801d03f2) (w 0x69a036c0b100da 0x2c61a4807b0132 0x26bc62f8391032d 0x2c40608269082a))) (q (q (w 0x2c61a4807b0132 0x1b4060ccab0509 0x7e47898868829b 0x4560a68115003a) (w 0x694290414d8302 0x205c04988670116 0x1ec434802f005a 0x1d2016c01d03f2)) (q (w 0x1ec184841f03b2 0x2dfc0fc40758692 0x2c4413408b8656 0xb417f84250116) (w 0x740fc817f00ea 0xb400e81f913c6 0x41c40d40758076 0xcac00e81f916fe)))) (q (q (q (w 0x53401680750076 0x1232016c06d022a 0x19943438095062a 0xee036805d141e) (w 0x1b9c0eb844310e9 0x1ec40b8867074e 0x32c073888880eb 0x1d4195801d0026)) (q (w 0xdc401d842500da 0x4c4f1802e8077 0x4e00e803b03f2 0xee04c83390255) (w 0x1ec04c83390a21 0x6cc18940758692 0x1d403d80990672 0x1094016801300eb))) (q (q (w 0x184360401380da 0xb634384bb063a 0x4c00e8c0710e5 0x24e03681168117) (w 0x1b4049802f0075 0xf14490403b8116 0x4c00e83710117 0x2bfc0fc40938076)) (q (w 0x7401d80130126 0x7603080e08027 0x12ec0b280110391 0x264212833900ea) (w 0x114009401180f6 0xcfc07f87fc8027 0x11609384448077 0x4603680130021))))) (q (q (q (q (w 0x2202009c1870071 0x444010810101e2 0x1b843dc81ab01f2 0x58c04b86d30db2) (w 0xf40e381210382 0x1c5a036c1b9004a 0x1d60d584fd017e 0x1d203dc00701e5)) (q (w 0x6e401081b9007a 0x1a04098881880eb 0xf403d807501e2 0x1e43dc406d80da) (w 0x1b203dc6d90dc2 0x3e4455406d86d6 0x58c06480a1008e 0x9a023c1c7004a))) (q (q (w 0x5c407c838900ce 0x9418c8070804f 0x9c03d4067838e 0x237402386d30dc2) (w 0xe3c484402780ce 0x9a023c38d134a 0x9e43988250d02 0x285c54d809f06f5)) (q (w 0xc1d5826b0432 0x323473d80230aca 0x1bdc49a89b91782 0xcac0138889150a) (w 0x4441288730d02 0x11a001c36b00da 0x1b64370807b02e2 0x4401280a50da6)))) (q (q (q (w 0xc18e81c700ce 0x24243a9838c8047 0x25bc1a0844f0642 0x1c1c23b8025011e) (w 0x1d4c1d9402782e2 0xc3c029828b04ee 0x94013849308e6 0x440b8876908ee)) (q (w 0x31405f8472804f 0x292013c769004e 0x7540128b8300f2 0x11e27080f5004e) (w 0x113c1c6865f051d 0x14e38282a91d82 0x1b643778ac10341 0x5b40298b83094e))) (q (q (w 0x138407a87f10a42 0x2fc0628027004a 0x8e0118003008e 0xe92023c6d901f5) (w 0xd9c1b28a6b04d6 0x147c28c811b0ae2 0x110443a80e9098a 0x295c4f084e90896)) (q (w 0x4941c783eb01ba 0x2bdc33282cf012e 0x219c1998d7d0dee 0x15840e38025102e) (w 0x3ac40c40538022 0xf242b080531372 0x14e0118003063a 0x1b1c37b80cb10cd)))))))) (q (q (q (q (q (q (q (w 0x8c00180531806 0x23c04d83e88007 0x772011c03b0dc2 0xd6405280ff021e) (w 0xc3c086808c8077 0xdc41b5800280a7 0xb6012802c8007 0x2e0c0ca8027019d)) (q (w 0x1a1c06880bb0b86 0x1d402e82850976 0x652013c003005a 0x2ec2e188ab141e) (w 0x12ec343866501a2 0x278c02e8077050a 0xdac0018027005a 0x205c0c888728007))) (q (q (w 0xc28080070026 0x2554153400786d6 0x344443a84a90246 0x4401e81df19aa) (w 0x9e33280968027 0xcac1a587130466 0xf42b38013102e 0x4e0128003000e)) (q (w 0x33541158a5f10e9 0xf14637406d8ace 0xe40368817104e 0xdac00180070026) (w 0x94019400786e2 0x302009c533007a 0x11c22d406d800e 0x28c36d83250a32)))) (q (q (q (w 0xc5c04483770056 0x1c1cb852b0612 0x170c3aa843e808f 0x4740be80bb00de) (w 0xe5c00180ad050a 0x13400384bb005a 0xe0368011008e 0x18c1c7805b0515)) (q (w 0x71c16a80af059e 0xc8c001806102c2 0x6c23a40078022 0x66c05c8b8302da) (w 0xc09781ed009e 0x2f443383d907ba 0x5c41ec83888037 0x2d400c81b10da2))) (q (q (w 0x8404780c50682 0x219c01a84d30036 0x2efa00cc1a9017a 0xdfc159807901a2) (w 0x13c0cd83911706 0x1afa00dc17b00e6 0x63c26182ef05ea 0x5ec05c801b0406)) (q (w 0xc09781ed1122 0x46405386be8037 0x6c40c78041002a 0x3144b780b5039e) (w 0x7b400d8021011e 0x1c05e88670032 0x4419181a90006 0x1a00ac37119d6))))) (q (q (q (q (w 0x77200cc0570d02 0x1dbc05080b303da 0x8ec11a834d0cca 0xc1a58a0f0466) (w 0x15c003832b0032 0x561b88ceb002a 0xc740e380570039 0xdc40aa40198006)) (q (w 0x28200ac0150032 0x5200dc08f0492 0x138400c40159a82 0x1e0038018803b) (w 0x4054401980ae 0x1ae405084c306b6 0x15c0e381690382 0xe41a9831d00c2))) (q (q (w 0x600180150032 0x31ac43385710091 0x8640b8353154e 0xd8a000c01d0001) (w 0x79c2a783a304da 0x1f8c25481330b7e 0x19bc23c800f0faa 0x2f046468caf0cca)) (q (w 0x4c443381890666 0xc4368633102e 0x400a801106a6 0x206405b8d6e801f) (w 0x4c464686810102 0xcac1a5834d0476 0x3e0078001002a 0x21d436380df14f5)))) (q (q (q (w 0x205c0108317154a 0x76008800310da 0x30f456680ed0101 0x3c00e8567191a) (w 0x61b88001002a 0x1e02b8371000d 0xfd4439822b1425 0x1bc440b871b0ae2)) (q (w 0xfac341800706e2 0x1840b081c305be 0x4402b8003007e 0x23c06281b0801f) (w 0x2a042e0804b0b12 0x24200ac52509a6 0x1a1c3d68867013a 0x17400a88730646))) (q (q (w 0x2bac28d40158d0e 0x93c33280c305be 0x134c2ab8a0f1502 0x1c3c2b588730a4a) (w 0x1bc4007801506e2 0x44001803f00ae 0x4f2007c00110ea 0x2c03540158006)) (q (w 0xe3c17c827705a2 0x130421d80430516 0x1ae40e583eb0952 0x15c0b08169038e) (w 0x4418e80610d0e 0x400a86330017 0xdc40078011000e 0x15040db895c801f)))))) (q (q (q (q (q (w 0x1ae4341871b0e3a 0x283c65784890cca 0x15c34386f10e1e 0x3e00780010646) (w 0x1a00ac1db17a1 0xc43686330016 0x52c020401d8022 0x4405781cf00b6)) (q (w 0x71c35c84c10116 0xc02b816102d2 0xc7403080010d0e 0x1e000801d000e) (w 0x326c2a487190a95 0xc4368817082e 0x33424e401d8022 0x2a1449080cb046a))) (q (q (w 0x19bc6578ad30656 0x1a0c38d857f141e 0x7450786650d72 0x15c19186870de2) (w 0xdc4003800f0002 0x40058018800f 0xddc26081be8017 0xa41cb83090146)) (q (w 0xe443418282801f 0x48c75f887318b2 0x3c43a8ae9082e 0x21b43198397003e) (w 0x562007c0110006 0x15ac00a88670666 0x21cc11580490722 0x12fc18483170146)))) (q (q (q (w 0xc4368397007e 0xe4412540198022 0x48c64d854918b2 0x3c00c8875082e) (w 0xc8c0e580290016 0x21b440b863300ae 0x400383970006 0x1b64050400b8022)) (q (w 0xddc02983a1076e 0x5a40e181c70982 0x1c030839700ae 0x1a8c092400f8002) (w 0x661d483b70b86 0x4140e78d65032a 0x133454282330476 0xcac19183970396))) (q (q (w 0x76008800300ba 0xddc260856f0d7d 0x207c09e801c803f 0x7600080070006) (w 0xac36c8e290191 0xfc25f80a303fe 0xcc400c40218022 0x840e78da7032a)) (q (w 0x206465781328033 0xfe2014c0110c66 0x1dbc2708dad0ae2 0x1f9401481510266) (w 0x6420b8e151cb2 0xd3406b805d0c66 0x8cc01082350476 0x15c19181cb0696))))) (q (q (q (q (w 0xcac0088003072e 0xc8c1cb801e8033 0x6602b805d0032 0x1d6c6e78a2f1bdd) (w 0x36c20b8749039e 0x8d4412882701a6 0x4fc49082330476 0x443198aff150a)) (q (w 0x7c25f84ce803f 0xfc00e801915fe 0x72c007800b0006 0x4003839700ae) (w 0xdac1b880110646 0x9b40db858c8003 0x328464d850f0852 0x48c12d40038246))) (q (q (w 0x4431984171d7e 0x2e0008372800f 0x1ae4261807f0081 0xaec0ae80b9039e) (w 0x1840b48161038e 0x21a2007c01100ae 0x21fa00cc0010d02 0x15408980bd153e)) (q (w 0x760058ceb0002 0x44c00fc05506b1 0x2c00e8c170a5e 0x56a00ec0010b3a) (w 0x28408185c90aae 0x1545078665028e 0x167402b80110002 0x400e80770016)))) (q (q (q (w 0xe7452c84a2803b 0x154000859d0a5e 0x39a400ec01d0016 0x8c03440218002) (w 0x3245de89388047 0xe2406981790722 0x1c1c0b88359071a 0x154042887f0676)) (q (w 0xd62014c0010a7e 0x51c19d802b808a 0x12b43d680bb10fe 0x7e42ce83070052) (w 0x7410480210de2 0x15c01181af00aa 0x7e460380010016 0x155200ec001003a))) (q (q (w 0x7740e6816f032a 0x4dc23786d90dbe 0x58c00d80a1015e 0x15c0e3816102ba) (w 0x860008061003a 0x8c1f58a0510d1 0x840fc805702c2 0x21a2010c0011036)) (q (w 0x2a9c66a887f1932 0x67435c40238002 0x17240118339097e 0x28401f8897100e) (w 0x740ae80af0036 0x15c01080611036 0x4415d8161038e 0x39450940238002))))))) (q (q (q (q (q (q (w 0x5841f5802303f2 0x8600080211036 0x25c05781cd026d 0x8e089801d028e) (w 0x1994032833b0945 0x6bc02a81ab0046 0x440d80190226 0x1552011c02100ae)) (q (w 0x6d40578137115a 0x19942b88147012e 0x21fc377871318d6 0x2a9c55281af00aa) (w 0x402b80190ace 0x4010881b0046 0x18cc00380028047 0x38a001c011082e))) (q (q (w 0x1e18888b5038a 0x225c25f8003113d 0x8c19c8077007e 0x44000881b003a) (w 0x294370803a8007 0x255c02b801900aa 0x206c010800303f2 0xce400340198002)) (q (w 0x8b40e283f8800f 0x344256835b032a 0x1c36081cb0d7e 0x400e83390976) (w 0x206c6268868800f 0xaa011c00103f2 0x15405081470dc2 0x71406a40298002)))) (q (q (q (w 0x7419c835b0d46 0x132c57481e88057 0x2ec25683310056 0x6bc00382010052) (w 0x7e440d80570046 0x7400c83390006 0x206a011c0010022 0xa60008869027e)) (q (w 0x49445a8005076d 0x12ec01283391186 0xcc40ca8a2d0002 0x6bc02a81d5095a) (w 0x7e4072801d0052 0x117a002c0011036 0x744309861705d2 0x46c0a181410856))) (q (q (w 0x131436484790a46 0xb14275866f0cd2 0xc5c184801509de 0x18cc52f81e91452) (w 0x15ac0028201007e 0x7e400c802301ca 0x206c00e80210006 0x3ba001c0010022)) (q (w 0x47c0de8103183e 0x95401e81ad0972 0x1f1c0b440058002 0x9404b401582c2) (w 0x7c0054019807a 0x2c08980030a5e 0xc02a8138803f 0x305c010c01f0016))))) (q (q (q (q (w 0xe4426f40238006 0x7455389291032 0x8c00580210006 0x15440480188053) (w 0x153a00cc00b0042 0xc0418184ab0e8e 0xf4c2d989290de6 0x6440f8aa5191a)) (q (w 0xa401181e30ace 0x220a00cc0030042 0x37c0ba402390b6 0x18cc645888b082e) (w 0x137c01189170022 0x29641c8803f097e 0x6400e800b000a 0x21c0088003003e))) (q (q (w 0x7e00c801f0006 0x209c20b83390029 0x207c00e803f097e 0x18cc008800b000a) (w 0x7c0058005103e 0x1c3a002c0110032 0x7ec2a780df0ada 0x5dc14a81d303c2)) (q (w 0x840088c8b195e 0xfc40f84bf104e 0x6400e800500ee 0x160088003003e) (w 0x2a3406985130a0d 0x2c3a685611032 0xc002800d03f2 0x9400340158002)))) (q (q (q (w 0x5240478126800f 0x245c40c833b06b2 0x140068057000e 0x2c02a80150006) (w 0x15c1f580268007 0xc2b58add0e26 0x140fc800b00aa 0x2a9403e40038002)) (q (w 0x1600080030de2 0xef4002839f001d 0x2ac0ba40058002 0x31c43f82bd0dee) (w 0x2e0429f81a3112e 0x71c02b81630382 0x1e00180010022 0x3dc53380ab0c3d))) (q (q (w 0x1c4c43f86f3115a 0x1c2b38aa7154a 0x2e0440386e10a7e 0x58c00d80af0142) (w 0x1840b081c70382 0x68c44b863300ae 0x1e00180010022 0x2a140ee82330361)) (q (w 0x14a40a2812d134e 0x68c01f831709a6 0x202005c0110006 0x2a14490823b1c2a) (w 0x225c005889f082e 0x4400080030346 0x21a402b8007191a 0xa82005c001000a)))))) (q (q (q (q (w 0xf8c09b8357064a 0x51409689a709f6 0x18418b84d30a52 0x440018013007e) (w 0x1fbc36c8172801b 0x2bc050888b0722 0x71c4de818b0036 0x18443a805702c2)) (q (w 0x1b8401b8882801f 0x3640e380a1122e 0x4e00180610026 0x17242548bab1381) (w 0x71c1f580a10866 0x18402b82bb02c2 0x4c00884170c66 0x2c002800d001e))) (q (q (w 0x2c284800b026a 0x36000802e8017 0x32003c135000d 0x34c00280071242) (w 0x16001800b00be 0x14003c36f0005 0x71c0e78136800b 0xc00285310066)) (q (w 0x6c409b8c1e8017 0x141618531039e 0x32007c0570006 0x3c0058233150a) (w 0xc00282c300ae 0x1fc4030801a800b 0x12005c00d0352 0x3f4085800b1caa)))) (q (q (q (w 0x160038003000a 0x2e002800103f1 0x4002808302ad 0x54c145400d8016) (w 0x440e380510062 0x1640b3400f8006 0x11ac23b840f0082 0x4e00280110006)) (q (w 0x103c168846d0275 0x4600280111cc6 0x440338129002d 0x5a435d83390026) (w 0x3400783e30522 0x15c0e382bb02c2 0x278c006c00500c2 0x4006802f0016))) (q (q (w 0x3e4f1800a801b 0x46005800102ad 0xaec0a78aff0211 0x21a44f1800b0006) (w 0xe00880010016 0x5a2005c0050411 0xce400281610522 0x20c00680090016)) (q (w 0xba001c0050006 0x1c0008003001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3916,(R u1 Z6 1),(R u1 Z6 1)⟩,Z797,Z1751,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z322 71),Z4052,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u84 Z1004 84) 92),(R u37 Z1908 37),(R Z2804 u126 126)⟩,⟨Z473,Z1184,Z2170,(R u121 Z3143 121)⟩,⟨Z652,Z1489,Z2401,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3949,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z827 1),Z1813,Z2641⟩,⟨⟨(R Z360 u136 136),Z4072,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1056,(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨(R u27 Z499 27),(R u84 Z1225 84),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z704 u94 94) u110 110),Z1563,Z2434,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z884,Z1848,(R u84 Z2683 84)⟩,⟨⟨(R Z410 u137 137),Z4106,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2057 120),(R u120 Z2911 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1279 121),(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨(R u71 Z740 71),(R Z1600 u91 91),(R Z2484 u110 110),Z3668⟩⟩,⟨⟨⟨Z285,Z4011,Z285,Z285⟩,Z907,(R u37 Z1880 37),(R u101 Z2745 101)⟩,⟨⟨Z451,Z4131,Z451,Z451⟩,(R u7 Z1141 7),Z2117,(R u121 Z2943 121)⟩,⟨(R Z621 u5 5),(R u27 Z1358 27),(R u62 Z2341 62),Z3375⟩,⟨Z772,(R Z1656 u94 94),(R u121 Z2532 121),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,Z1755,Z2601⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 (R u84 Z1014 84) 92),(R u37 Z1913 37),Z2824⟩,⟨Z479,(R u84 Z1209 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 Z3166 62)⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1496 u94 94),Z2409,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z847 65),Z1819,Z2645⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1064,Z2011,(R u120 Z2893 120)⟩,⟨(R Z515 u3 3),Z1235,Z2253,Z3251⟩,⟨(R u7 Z713 7),Z1568,Z2450,Z3610⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,(R u84 Z891 84),Z1858,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u65 Z422 65),Z4113,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1112,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨Z573,Z1296,(R u37 Z2287 37),Z3319⟩,⟨(R u71 Z749 71),Z1606,Z2488,Z3699⟩⟩,⟨⟨⟨Z293,Z4019,Z293,Z293⟩,Z917,(R u101 Z1890 101),(R u62 Z2762 62)⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R u7 Z1148 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z628,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u62 Z2346 62),Z3386⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),Z2547,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z808,Z1761,Z2613⟩,⟨⟨(R u7 Z336 7),Z4060,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1032,(R u101 Z1938 101),(R u120 Z2834 120)⟩,⟨Z484,(R u120 (R u84 Z1215 84) 120),Z2201,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z680,Z1553,Z2415,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3961,(R u65 Z68 65),(R u65 Z68 65)⟩,Z859,Z1831,Z2650⟩,⟨⟨Z386,Z4088,Z386,Z386⟩,(R Z1073 u69 69),(R Z2034 u56 56),(R u120 Z2899 120)⟩,⟨(R Z540 u91 91),(R u57 Z1245 57),Z2262,Z3259⟩,⟨(R u7 Z720 7),Z1577,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4002,(R u84 Z181 84),(R u84 Z181 84)⟩,Z897,Z1867,(R u37 Z2710 37)⟩,⟨⟨Z436,Z4117,Z436,Z436⟩,Z1125,(R Z2086 u33 33),(R u121 Z2935 121)⟩,⟨(R u92 Z588 92),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2316 101),Z3324⟩,⟨Z759,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3746⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4024,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z944 84),(R u101 Z1896 101),(R Z2776 u56 56)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u71 Z1167 71),Z2145,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z635,(R u92 (R u84 Z1437 84) 92),Z2382,Z3413⟩,⟨Z782,Z1728,(R (R Z2562 u58 58) u178 178),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z817 1),(R (R Z1787 u3 3) u33 33),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨Z490,(R u120 (R u84 Z1221 84) 120),Z2217,Z3231⟩,⟨(R Z700 u110 110),(R u27 Z1558 27),Z2424,Z3522⟩⟩,⟨⟨⟨Z87,Z3967,Z87,Z87⟩,Z873,(R (R Z1843 u44 44) u164 164),Z2676⟩,⟨⟨(R u1 Z395 1),Z4102,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1080,(R u120 Z2053 120),(R u120 Z2907 120)⟩,⟨Z547,(R u57 Z1254 57),(R Z2273 u124 124),Z3263⟩,⟨(R Z728 u143 143),Z1588,Z2470,Z3661⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4007,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z903 84),(R u37 Z1873 37),(R u37 Z2719 37)⟩,⟨⟨Z444,Z4121,Z444,Z444⟩,(R u7 Z1132 7),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨Z602,(R (R Z1339 u94 94) u122 122),(R u62 Z2332 62),Z3351⟩,⟨Z768,(R u92 Z1639 92),(R u121 Z2519 121),Z3754⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4028,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u84 Z997 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,(R u71 Z1174 71),(R (R Z2166 u110 110) u122 122),(R u57 Z3117 57)⟩,⟨Z644,(R (R Z1470 u30 30) u157 157),Z2388,Z3424⟩,⟨Z791,(R Z1736 u33 33),Z2586,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z798,Z1752,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z327 71),Z4053,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u84 Z1005 84) 92),(R u37 Z1909 37),Z2806⟩,⟨Z476,Z1196,Z2181,(R u121 Z3144 121)⟩,⟨Z653,Z1490,Z2404,Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3950,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z833 u145 145),Z1814,Z2642⟩,⟨⟨(R u71 Z361 71),Z4073,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u120 Z2888 120)⟩,⟨(R u27 Z503 27),(R u120 (R u84 Z1226 84) 120),Z2222,Z3239⟩,⟨Z705,(R u27 Z1564 27),Z2435,Z3551⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R Z885 u20 20),Z1852,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1105,Z2059,(R u57 Z2923 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 Z1280 121),(R u37 Z2281 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u71 Z742 71),(R Z1601 u91 91),(R Z2485 u110 110),Z3670⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,Z908,(R u37 Z1885 37),Z2748⟩,⟨⟨Z452,Z4132,Z452,Z452⟩,(R u7 Z1143 7),Z2124,(R u121 Z2944 121)⟩,⟨(R Z623 u5 5),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2342,Z3382⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),Z2537,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,Z1756,Z2604⟩,⟨⟨(R u71 Z332 71),Z4057,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1019 84),(R u101 Z1932 101),(R Z2829 u56 56)⟩,⟨Z481,Z1210,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1497 u94 94),Z2411,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),Z1822,Z2646⟩,⟨⟨(R u71 Z368 71),Z4083,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,Z2022,(R u120 Z2895 120)⟩,⟨Z520,(R u57 (R u27 Z1239 27) 57),Z2254,Z3254⟩,⟨(R u7 Z714 7),Z1569,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3979,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z892 84),Z1859,Z2700⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1121,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨(R u92 Z580 92),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3321⟩,⟨(R u71 Z751 71),Z1614,(R u57 Z2490 57),Z3701⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4021,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u27 Z932 27),(R u101 Z1891 101),(R u62 Z2770 62)⟩,⟨⟨Z456,Z4139,Z456,Z456⟩,(R u7 Z1149 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z629,(R u92 (R u84 Z1431 84) 92),(R u62 Z2348 62),Z3388⟩,⟨Z778,Z1712,Z2548,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3939,(R u65 Z31 65),(R u65 Z31 65)⟩,Z809,Z1763,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z337 7),Z4064,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u120 Z2836 120)⟩,⟨Z485,(R u120 Z1217 120),Z2202,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z683,(R u27 Z1554 27),Z2418,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3962,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,(R (R Z1839 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨Z387,Z4090,Z387,Z387⟩,(R Z1074 u69 69),(R u120 Z2049 120),(R u120 Z2902 120)⟩,⟨(R Z544 u91 91),(R u57 (R u27 Z1248 27) 57),Z2264,Z3260⟩,⟨(R u7 Z722 7),Z1581,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4004,(R u84 Z183 84),(R u84 Z183 84)⟩,Z899,Z1868,(R u37 Z2712 37)⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,(R Z1126 u94 94),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨(R u92 Z592 92),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3325⟩,⟨Z761,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3750⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4025,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z947 84),(R u101 Z1898 101),(R u120 Z2780 120)⟩,⟨⟨Z460,Z4146,Z460,Z460⟩,(R u71 Z1169 71),Z2152,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z637,(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2383,Z3415⟩,⟨Z785,Z1729,(R (R Z2563 u58 58) u178 178),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z819 1),(R (R Z1788 u3 3) u33 33),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨Z493,Z1222,Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z701 u94 94) u110 110),(R u27 Z1559 27),Z2427,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z881,(R (R Z1844 u44 44) u164 164),(R u84 Z2677 84)⟩,⟨⟨(R u1 Z396 1),Z4103,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1083,(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨Z551,(R u121 Z1268 121),(R Z2274 u124 124),(R u120 Z3298 120)⟩,⟨(R u71 Z733 71),Z1589,Z2480,Z3663⟩⟩,⟨⟨⟨Z189,Z4008,Z189,Z189⟩,(R u84 Z904 84),(R u37 Z1875 37),(R u101 Z2729 101)⟩,⟨⟨Z446,Z4122,Z446,Z446⟩,(R u7 Z1135 7),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨Z605,(R u27 Z1352 27),(R u62 Z2335 62),Z3352⟩,⟨Z769,Z1642,(R u121 Z2523 121),Z3756⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4029,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 (R u84 Z998 84) 92),Z1905,(R u120 Z2792 120)⟩,⟨⟨Z467,Z4153,Z467,Z467⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨(R Z646 u69 69),(R (R Z1472 u30 30) u157 157),Z2389,Z3425⟩,⟨Z794,(R Z1737 u33 33),(R Z2588 u122 122),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3920,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z799,Z1753,Z2594⟩,⟨⟨(R u71 Z328 71),Z4054,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 (R u84 Z1007 84) 92),(R u37 Z1910 37),Z2817⟩,⟨Z477,(R (R Z1204 u20 20) u56 56),Z2183,(R u121 Z3149 121)⟩,⟨Z665,(R Z1494 u94 94),Z2406,Z3469⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z840 65),Z1817,Z2643⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),(R u120 Z2890 120)⟩,⟨(R u27 Z509 27),(R u120 (R u84 Z1227 84) 120),Z2250,Z3245⟩,⟨(R u7 Z707 7),(R u27 Z1565 27),Z2437,Z3608⟩⟩,⟨⟨⟨Z152,Z3973,Z152,Z152⟩,(R Z887 u20 20),Z1853,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1106,Z2064,(R u57 Z2924 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1282 u91 91),(R u37 Z2284 37),Z3317⟩,⟨(R u71 Z745 71),(R Z1602 u91 91),Z2486,Z3689⟩⟩,⟨⟨⟨Z289,Z4016,Z289,Z289⟩,Z909,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2753⟩,⟨⟨Z453,Z4133,Z453,Z453⟩,(R u7 Z1145 7),Z2126,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z625 u5 5),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3384⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),Z2541,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,Z1758,Z2606⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4058,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1023,(R u101 Z1934 101),(R Z2830 u56 56)⟩,⟨Z482,(R u120 Z1212 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1498 u94 94),Z2412,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z851 65),Z1825,Z2647⟩,⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1070 u69 69),Z2026,(R u120 Z2896 120)⟩,⟨Z523,(R u57 Z1242 57),Z2256,Z3257⟩,⟨(R u7 Z716 7),(R u27 Z1571 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3999,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z894 84),Z1865,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z428 65),Z4115,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1123 u94 94),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨(R u92 Z584 92),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3322⟩,⟨Z754,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3703⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4022,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 Z935 27),(R u101 Z1892 101),(R u62 Z2771 62)⟩,⟨⟨Z457,Z4140,Z457,Z457⟩,(R u71 Z1163 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3050 u91 91) u124 124)⟩,⟨Z631,(R u92 Z1432 92),(R u62 Z2349 62),Z3390⟩,⟨Z779,Z1724,Z2554,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z811,Z1765,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1047 u5 5),(R Z1957 u110 110),(R u120 Z2837 120)⟩,⟨Z486,(R u84 Z1219 84),Z2203,Z3211⟩,⟨Z689,Z1556,Z2420,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,Z869,(R (R Z1840 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),(R u120 Z2051 120),(R u120 Z2904 120)⟩,⟨(R Z545 u91 91),(R u57 (R u27 Z1250 27) 57),Z2267,Z3261⟩,⟨(R u7 Z723 7),Z1582,Z2468,Z3645⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4005,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z901 84),Z1869,(R u37 Z2714 37)⟩,⟨⟨Z441,Z4119,Z441,Z441⟩,(R Z1128 u94 94),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨Z594,(R u92 Z1317 92),(R Z2325 u110 110),Z3327⟩,⟨Z764,(R u92 Z1637 92),(R Z2511 u33 33),Z3752⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z950 84),(R u101 Z1899 101),(R u120 Z2783 120)⟩,⟨⟨Z461,Z4147,Z461,Z461⟩,(R u71 Z1171 71),Z2158,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z638,Z1447,Z2385,Z3417⟩,⟨Z787,(R Z1734 u33 33),(R (R Z2565 u58 58) u178 178),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z821 1),(R (R Z1791 u3 3) u33 33),Z2632⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1053,(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨(R u27 Z496 27),(R u120 Z1223 120),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z702 u94 94) u110 110),(R u27 Z1560 27),Z2430,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z882,Z1845,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z398 1),Z4104,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1088,Z2055,(R u120 Z2909 120)⟩,⟨Z557,(R u121 Z1270 121),(R Z2275 u124 124),(R u120 Z3299 120)⟩,⟨(R u71 Z736 71),Z1594,(R Z2482 u110 110),Z3665⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4009,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z905 84),(R u37 Z1876 37),(R u101 Z2736 101)⟩,⟨⟨Z447,Z4123,Z447,Z447⟩,(R u7 Z1137 7),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨Z609,(R u27 Z1353 27),Z2336,Z3359⟩,⟨Z770,(R u92 Z1651 92),(R u121 Z2525 121),Z3757⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4033,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u84 Z1001 84) 92),(R u37 Z1906 37),(R u120 Z2795 120)⟩,⟨⟨Z470,Z4157,Z470,Z470⟩,Z1177,(R (R Z2168 u110 110) u122 122),(R u57 Z3123 57)⟩,⟨(R Z647 u69 69),(R Z1473 u157 157),Z2392,Z3443⟩,⟨Z795,Z1749,(R Z2589 u122 122),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z800,Z1754,Z2600⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u84 Z1011 84) 92),(R u37 Z1911 37),Z2821⟩,⟨Z478,(R (R Z1205 u20 20) u56 56),Z2185,(R u121 Z3150 121)⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1495 u94 94),Z2408,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),Z1818,Z2644⟩,⟨⟨(R u71 Z364 71),Z4078,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1062,(R u101 (R u71 Z2000 71) 101),(R u120 Z2891 120)⟩,⟨(R u27 Z512 27),(R u120 Z1228 120),Z2251,Z3247⟩,⟨(R u7 Z710 7),(R u27 Z1566 27),Z2439,Z3609⟩⟩,⟨⟨⟨Z156,Z3974,Z156,Z156⟩,(R Z890 u20 20),Z1855,(R u84 Z2689 84)⟩,⟨⟨(R u65 Z421 65),Z4109,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1288,(R u37 Z2285 37),Z3318⟩,⟨(R u71 Z746 71),(R Z1604 u91 91),(R Z2487 u110 110),Z3696⟩⟩,⟨⟨⟨Z290,Z4018,Z290,Z290⟩,Z910,(R u101 Z1889 101),(R u62 Z2758 62)⟩,⟨⟨Z454,Z4134,Z454,Z454⟩,(R u7 Z1146 7),Z2135,(R u121 Z3036 121)⟩,⟨Z626,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3385⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),Z2542,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,Z1760,Z2607⟩,⟨⟨Z334,Z4059,Z334,Z334⟩,Z1025,(R u101 Z1937 101),(R u120 Z2833 120)⟩,⟨Z483,(R u84 Z1213 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z679,Z1499,Z2414,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z856 65),Z1830,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z370 71),Z4086,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),Z2029,(R u120 Z2897 120)⟩,⟨Z526,(R u57 Z1244 57),Z2260,Z3258⟩,⟨(R u7 Z719 7),(R u27 Z1572 27),(R (R Z2459 u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4001,(R u84 Z179 84),(R u84 Z179 84)⟩,Z895,Z1866,(R u37 Z2706 37)⟩,⟨⟨(R u65 Z430 65),Z4116,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1124 u94 94),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u92 Z586 92),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3323⟩,⟨Z758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3745⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4023,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1895 101),(R u62 Z2773 62)⟩,⟨⟨Z458,Z4141,Z458,Z458⟩,(R u71 Z1165 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨Z632,(R u92 (R u84 Z1434 84) 92),Z2351,Z3412⟩,⟨Z780,Z1726,Z2560,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3942,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z814 1),Z1773,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),Z1958,(R u120 Z2839 120)⟩,⟨Z487,(R u84 Z1220 84),Z2207,Z3226⟩,⟨(R Z699 u94 94),Z1557,Z2421,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3965,(R u65 Z71 65),(R u65 Z71 65)⟩,Z871,(R (R Z1842 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z392 1),Z4094,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,Z2052,(R u120 Z2906 120)⟩,⟨Z546,(R u57 (R u27 Z1251 27) 57),(R Z2272 u124 124),Z3262⟩,⟨(R u7 Z725 7),Z1583,Z2469,Z3651⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4006,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z902 84),Z1870,(R u37 Z2716 37)⟩,⟨⟨Z443,Z4120,Z443,Z443⟩,Z1129,(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨Z599,(R u92 Z1328 92),Z2330,Z3328⟩,⟨Z765,(R u92 Z1638 92),(R u121 Z2516 121),Z3753⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z969 u91 91),(R u101 Z1901 101),Z2786⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,(R u71 Z1172 71),(R (R Z2164 u110 110) u122 122),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z641,(R (R Z1469 u30 30) u157 157),Z2386,Z3420⟩,⟨Z788,(R Z1735 u33 33),(R (R Z2567 u58 58) u178 178),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z823 1),Z1799,Z2637⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨Z497,(R u120 Z1224 120),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z703 u94 94) u110 110),Z1562,Z2432,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z883,Z1846,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u1 Z402 1),Z4105,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1089,(R u120 Z2056 120),(R u120 Z2910 120)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1271 121),Z2276,Z3300⟩,⟨(R u71 Z739 71),Z1595,(R Z2483 u110 110),Z3666⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4010,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z906 84),(R u37 Z1879 37),(R u101 Z2742 101)⟩,⟨⟨Z450,Z4130,Z450,Z450⟩,(R u7 Z1139 7),Z2112,(R u121 Z2942 121)⟩,⟨Z618,(R u27 Z1355 27),(R u62 Z2339 62),Z3372⟩,⟨Z771,Z1652,(R u121 Z2529 121),Z3773⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1002 84),(R u37 Z1907 37),Z2798⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,Z1182,(R (R Z2169 u110 110) u122 122),(R u121 Z3142 121)⟩,⟨(R Z651 u69 69),Z1487,Z2394,Z3445⟩,⟨Z796,Z1750,(R Z2591 u122 122),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
