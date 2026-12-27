import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3473729) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624741008) (lf 35738356211743) (lf 7181475939)) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (lf 127005875314855) (lf 1646665) (lf 7449976939)) (node (node (lf 117110136348821) (lf 102266124582956) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 51132995624981) (lf 16577798361)) (node (lf 121506572230797) (lf 103915996881045) (lf 51133398294557) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (lf 55528088969251) (lf 106115691372703) (lf 13134568226422340206628)) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 68726792478765)) (node (node (lf 100615985504407) (lf 126455917625396) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 990909030104334484) (lf 16980599003)) (node (lf 6375596055) (lf 135802505322647) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 84122371432581) (lf 3473751) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499043) (lf 106115624304816) (lf 61029942616103)) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (lf 58827831877675) (lf 5167947789) (lf 1067481769849749676)) (node (node (lf 119307280507017) (lf 125356808634426) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766697) (lf 5973286937) (lf 139104060407996)) (node (lf 35736342749209) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3408169))) (node (node (node (lf 42334217805837) (lf 3424613) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855876) (lf 125907840344261) (lf 57731273498697)) (node (node (lf 83418980732527781374738436) (lf 1277980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318390292621) (lf 1513254010118275088) (lf 679987)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 12282405043) (lf 6376104027) (lf 3326211)) (node (lf 106113677910173) (lf 139101174472885) (lf 12986944728738600517712) (lf 3506485)))) (node (node (node (node (lf 10872832132) (lf 3178821) (lf 10872832132) (lf 10872832132)) (lf 2886000675) (lf 34638576148527) (lf 15504023779)) (node (node (lf 5435957257) (lf 3539315) (lf 5435957257) (lf 5435957257)) (lf 819750800968704162) (lf 44535120453641) (lf 7449960491)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 12544200349672429731860) (lf 16510681304)) (node (lf 8117414157133615939732) (lf 846776247694688404) (lf 53332555767837) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 864796144030826654) (lf 130307766132963)) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (lf 128104447402149) (lf 876635) (lf 68726792233005)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (lf 26941189365801) (lf 6376022039) (lf 2072701)) (node (lf 12819112095) (lf 1107986125593821334) (lf 139103322218709) (lf 3391773))) (node (node (node (lf 110512261111941) (lf 3391835) (lf 110512261111941) (lf 110512261111941)) (lf 95119098552453) (lf 106115489988768) (lf 13208364209916567371814)) (node (node (lf 29139004465171) (lf 138548666662936) (lf 29139004465171) (lf 29139004465171)) (lf 129204227498147) (lf 15906513101) (lf 7449960551)) (node (node (lf 972865490711134356) (lf 109964048269376) (lf 972865490711134356) (lf 972865490711134356)) (lf 797232803100295312) (lf 53332287234073) (lf 210014909087806)) (node (lf 53328528777241) (lf 106115557187765) (lf 6510338139) (lf 3195179))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 117111747289221) (lf 15638257893)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 97318390243469) (lf 123159329734800) (lf 2023635)) (node (node (lf 981886983952621714) (lf 1736788) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550856883) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 123708011454623) (lf 103915996946589) (lf 12986944728738332016672) (lf 3424567)))) (node (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (lf 11208532131) (lf 4228341791) (lf 15504007331)) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1384489) (lf 99135164195684672269221896) (lf 16846266603)) (node (node (lf 30238650343447) (lf 138550008840236) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 119311307530437) (lf 8389615723)) (node (lf 2214846491) (lf 30239992635415) (lf 68725718556749) (lf 3227927))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969221) (lf 1441187619047604256) (lf 130307766132901)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 792726454291169416) (lf 1925339) (lf 130307900350637)) (node (node (lf 10330573011789929414664) (lf 125356540198966) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 26941055115281) (lf 1540279456575832086) (lf 1711436586065690716)) (node (lf 14966579355) (lf 11585104751532957909034) (lf 139103322218653) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 125905424130181) (lf 55531042054213) (lf 128108608643239)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (lf 1053937981860438178) (lf 15906611405) (lf 16040935654)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 3959857203) (lf 14564368585) (lf 3162371)) (node (lf 35736342700049) (lf 103916399665325) (lf 6510338079) (lf 3391789))) (node (node (node (lf 918828891648401540) (lf 3539303) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540203047) (lf 1026932878649892996) (lf 15638257833)) (node (node (lf 86321931657349) (lf 116559507521576) (lf 86321931657349) (lf 86321931657349)) (lf 6936768500368374268044) (lf 5704933395) (lf 2056371)) (node (node (lf 51129505521677) (lf 1835104) (lf 51129505521677) (lf 51129505521677)) (lf 12550824083) (lf 14832853147) (lf 3227913)) (node (lf 106113677893777) (lf 9298023808194401697964) (lf 123709890896033) (lf 3359035)))) (node (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (lf 8338730055520019054755) (lf 106115691405495) (lf 59930162520133)) (node (node (lf 10805715081) (lf 3441021) (lf 10805715081) (lf 10805715081)) (lf 57727649128487) (lf 128107132035271) (lf 9224444023324234498218)) (node (node (lf 3691241495) (lf 109963242962996) (lf 3691241495) (lf 3691241495)) (lf 11745452199) (lf 121510330671253) (lf 1007707)) (node (lf 2080595991) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3424537))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (lf 88255274378863047984037892) (lf 1441187619047604256) (lf 1044961022799544484)) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (lf 1044931881915941000) (lf 6241787981) (lf 130307497500845)) (node (node (lf 84122774184073) (lf 105565599039546) (lf 84122774184073) (lf 84122774184073)) (lf 11215908654132681342992) (lf 5973385289) (lf 139105000063196)) (node (lf 1318945) (lf 105015911211163) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 900812294652502148) (lf 3514795) (lf 900812294652502148) (lf 900812294652502148)) (lf 125906229436549) (lf 55531042021381) (lf 9076843046387410583718)) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (lf 11068532859376786292772) (lf 53331750395977) (lf 1007699)) (node (node (lf 10404368998033204142098) (lf 123158724870216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405347) (lf 15101272217) (lf 3252619)) (node (lf 87045020344130017658339344) (lf 139100906021037) (lf 14967062686) (lf 3375413))) (node (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 96218610196643) (lf 6912811079) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 1376296) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488437388) (lf 14295916691) (lf 1126035161941164210)) (node (node (lf 88521223397517) (lf 138553766936676) (lf 88521223397517) (lf 88521223397517)) (lf 169328347856916) (lf 53332555817045) (lf 3162383)) (node (lf 123705863905425) (lf 35738356244535) (lf 1013431976446263456) (lf 3350935))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 4362592311) (lf 6778806307)) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (lf 100617059360931) (lf 44535120453701) (lf 7315742763)) (node (node (lf 117110136283269) (lf 105564659515436) (lf 117110136283269) (lf 117110136283269)) (lf 7449485359) (lf 46734814781461) (lf 16510681304)) (node (lf 121506840682645) (lf 103366241173668) (lf 68725718605853) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (lf 29140078338083) (lf 105015911309487) (lf 13134550210374361710628)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10920940892388331929608) (lf 8560262138234951729288) (lf 68726792429645)) (node (node (lf 86871620378770) (lf 1474612) (lf 86871620378770) (lf 86871620378770)) (lf 16040583343) (lf 990910679573102740) (lf 16980598971)) (node (lf 86441664369572614550798358) (lf 855784546461073558) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565667) (lf 106115624304800) (lf 61029808365607)) (node (node (lf 15944596496403) (lf 125354526933016) (lf 15944596496403) (lf 15944596496403)) (lf 10994736874783114616866) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 97318390276241) (lf 53332287332425) (lf 8255299679)) (node (lf 53330676293663) (lf 9224227824150619963546) (lf 9298154428528259072156) (lf 3424553))) (node (node (node (lf 9887797121270329483268) (lf 3457381) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1368103) (lf 125908377215173) (lf 57731273498665)) (node (node (lf 83418980840616371454885892) (lf 138548935098396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 130304007577771) (lf 1513262256791060496) (lf 1666398938913718322)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 12550840499) (lf 6241869907) (lf 3350935)) (node (lf 123705863954589) (lf 106115557073053) (lf 106389051217826615441096736) (lf 3522869)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (lf 6644097059) (lf 34638576148511) (lf 15772459235)) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (lf 1035923583082487970) (lf 44535120437257) (lf 7181459499)) (node (node (lf 17044108140563) (lf 125355869110316) (lf 17044108140563) (lf 17044108140563)) (lf 4228243495) (lf 12544182333624451366932) (lf 1900760)) (node (lf 8117414157133615939724) (lf 103366241058964) (lf 68725987057741) (lf 3227925))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 860289795624386718) (lf 128108474425541)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 128104984289447) (lf 181426532859980) (lf 13429720636300764741676)) (node (node (lf 10330320810210796666888) (lf 109963377180726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416622125) (lf 6375923735) (lf 1711436586065690716)) (node (lf 14966595743) (lf 1107989974220062870) (lf 123709890928797) (lf 3440925))) (node (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (lf 125905692598437) (lf 1613893) (lf 13208337187768711561254)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (lf 129205167038635) (lf 14832738501) (lf 7449960495)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (lf 864788446912512144) (lf 123709622493385) (lf 210014908956734)) (node (lf 35736342732817) (lf 106115557187757) (lf 6510338139) (lf 3244331))) (node (node (node (lf 95118293049477) (lf 3424615) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 125908377182341) (lf 128108608659657)) (node (node (lf 99516339626131) (lf 102265856147496) (lf 99516339626131) (lf 99516339626131)) (lf 130304007577765) (lf 1728595) (lf 2023603)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 12282388643) (lf 14967087323) (lf 3547567)) (node (lf 88521223381137) (lf 139100905971885) (lf 12986944727638820388896) (lf 3473719)))) (node (node (node (node (lf 4630618117) (lf 3408201) (lf 4630618117) (lf 4630618117)) (lf 11476967587) (lf 4228309039) (lf 15772442787)) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (lf 26940786663461) (lf 99135754527523827993837576) (lf 15906726059)) (node (node (lf 2080579607) (lf 100067638165556) (lf 2080579607) (lf 2080579607)) (lf 11879702695) (lf 117112149942421) (lf 8389615707)) (node (lf 2214846487) (lf 34638307581975) (lf 68725718556701) (lf 3277079))) (node (node (node (lf 40134925950981) (lf 3424597) (lf 40134925950981) (lf 40134925950981)) (lf 29140078338053) (lf 175926223028272) (lf 128108474179749)) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (lf 1044931881915957412) (lf 15705260236) (lf 139104127639725)) (node (node (lf 10330573015638421454856) (lf 126456051843126) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35737416605713) (lf 1540282755513368598) (lf 208915598770268)) (node (lf 12819095703) (lf 11585104751532957909018) (lf 139103053717709) (lf 3359011))) (node (node (node (lf 756688309946753156) (lf 3440993) (lf 756688309946753156) (lf 756688309946753156)) (lf 99517413499013) (lf 46734143692805) (lf 9076870068535266394310)) (node (node (lf 29138736029701) (lf 102265050841116) (lf 29138736029701) (lf 29138736029701)) (lf 1053944579064430763) (lf 14832738445) (lf 16040935598)) (node (node (lf 32437673631771) (lf 1572928) (lf 32437673631771) (lf 32437673631771)) (lf 3557187619) (lf 119311307448473) (lf 3187075)) (node (lf 53328528744465) (lf 103916399665309) (lf 778331) (lf 3457325))) (node (node (node (lf 253969) (lf 3309933) (lf 253969) (lf 253969)) (lf 10846928735012546469922) (lf 1026937276696404100) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486564) (lf 745555) (lf 1859795)) (node (node (lf 10478164982626875818004) (lf 138553498501216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1482805) (lf 16846151899) (lf 3326217)) (node (lf 123705863938193) (lf 9298023808194401697948) (lf 8302034753247350751392) (lf 3391803)))) (node (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 106115691405487) (lf 59930162520101)) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (lf 10920688686960707141640) (lf 128106595131529) (lf 1941613)) (node (node (lf 10256632915856673923090) (lf 116560312827956) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 990910679573217476) (lf 1007675)) (node (lf 4228112411) (lf 1396149973036613654) (lf 123709890978005) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (lf 95119098552483) (lf 175926222913568) (lf 1062975421309026468)) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (lf 1400875) (lf 7315529805) (lf 139104127393965)) (node (node (lf 119307280507029) (lf 109963645616186) (lf 119307280507029) (lf 119307280507029)) (lf 97318524526761) (lf 5973385241) (lf 139105000063164)) (node (lf 18144022470681) (lf 138001528610971) (lf 9298167940976811344076) (lf 3260711))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (lf 6641602578041397330052) (lf 11953868503918762827780) (lf 9076870068535266164902)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (lf 11068532857727317475340) (lf 44535388905489) (lf 1007667)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 14564270233) (lf 3260675)) (node (lf 87046200935750735069642768) (lf 139100906021021) (lf 1843297) (lf 3391797))) (node (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (lf 100616656707747) (lf 179227241021511) (lf 15638012073)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 119860996235410) (lf 2023655)) (node (node (lf 121506840682651) (lf 1884262) (lf 121506840682651) (lf 121506840682651)) (lf 1387137825643986964) (lf 68725987057755) (lf 3211535)) (node (lf 123708011454617) (lf 35738356244527) (lf 1013430876934635680) (lf 3375425))))) (node (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 4362592303) (lf 7181492323)) (node (node (lf 2214731785) (lf 3473779) (lf 2214731785) (lf 2214731785)) (lf 127005875298467) (lf 40136939708425) (lf 7449960547)) (node (node (lf 7822122132367603810436) (lf 109962706092076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3154468903) (lf 51132995510293) (lf 2015464)) (node (lf 6936696433977169445004) (lf 103366241173652) (lf 53332555767885) (lf 3457297))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (lf 55528894275619) (lf 105015911309471) (lf 13134568224772871192612)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 10920940892388331913224) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 100066162565266) (lf 138550545711156) (lf 100066162565266) (lf 100066162565266)) (lf 8781505959783715651750) (lf 5973368855) (lf 16846250171)) (node (lf 10805829787) (lf 1107989974220161190) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 92919001325701) (lf 3539287) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436579) (lf 869299194305052832) (lf 61029808136231)) (node (node (lf 29138736029715) (lf 126454038577176) (lf 29138736029715) (lf 29138736029715)) (lf 102816082665643) (lf 14027432133) (lf 1135037413527748780)) (node (node (lf 720660063086346376) (lf 1523770) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751766673) (lf 53332287332377) (lf 7449862207)) (node (lf 18143888220177) (lf 9224218816401005428890) (lf 9298167940976408625308) (lf 3457321))) (node (node (node (lf 9887797121271134789636) (lf 3506533) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 30239321546787) (lf 117111478853765) (lf 57731273269289)) (node (node (lf 86321931657363) (lf 94569274638376) (lf 86321931657363) (lf 86321931657363)) (lf 130303739125925) (lf 123709085524113) (lf 2056439)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (lf 12148170915) (lf 6241869851) (lf 3449251)) (node (lf 106113677910169) (lf 139101174472877) (lf 12986944728738600517664) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (lf 6644129827) (lf 4228341815) (lf 15369789603)) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (lf 1035927981531660455) (lf 57729796874249) (lf 16040960235)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 12544200348022960848916) (lf 2056315)) (node (lf 8117414155484147122316) (lf 1499191) (lf 53332555702301) (lf 3277077))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 29139809902597) (lf 1581121) (lf 128108474425509)) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 128104447402121) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 84628054144109948558278664) (lf 116560447045686) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737416622121) (lf 1540282755513466950) (lf 208915598884972)) (node (lf 10671579287) (lf 9076653868811560468630) (lf 139103322218701) (lf 3522845))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (lf 99517145063557) (lf 46734412161093) (lf 13208364209916567142438)) (node (node (lf 15944596496389) (lf 94568469331996) (lf 15944596496389) (lf 15944596496389)) (lf 102816082649251) (lf 15906480325) (lf 7449927727)) (node (node (lf 972865490711134344) (lf 123158187999296) (lf 972865490711134344) (lf 972865490711134344)) (lf 1466419) (lf 15101272277) (lf 210014103650366)) (node (lf 53328528777233) (lf 106115557187741) (lf 794719) (lf 3309867))) (node (node (node (lf 112711552966797) (lf 3457383) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 1026937276964864197) (lf 128108608659625)) (node (node (lf 117108525670547) (lf 105564391079976) (lf 117108525670547) (lf 117108525670547)) (lf 130304812916909) (lf 696403) (lf 2056419)) (node (node (lf 51129505521691) (lf 125359358771296) (lf 51129505521691) (lf 51129505521691)) (lf 12282388627) (lf 14832853203) (lf 3383707)) (node (lf 106113677893785) (lf 139100905971869) (lf 123710025212065) (lf 3506487)))) (node (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (lf 15235063971) (lf 4228309023) (lf 1053968771944571042)) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (lf 22542605918217) (lf 99135754527527676485877768) (lf 16846282987)) (node (node (lf 3691192343) (lf 102266661453876) (lf 3691192343) (lf 3691192343)) (lf 12819243183) (lf 121510599237781) (lf 8389615675)) (node (lf 4228128799) (lf 1396149973036711974) (lf 68725718491165) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 22541666230281) (lf 22541666230281)) (lf 55528894341157) (lf 175926223028256) (lf 1062977070778040516)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 1044928033423917192) (lf 1679437) (lf 139104127590605)) (node (node (lf 10330573015638421438472) (lf 1490998) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 35737416572945) (lf 1777753) (lf 139105067180253)) (node (lf 14966579351) (lf 11585104749883086422042) (lf 121510330736797) (lf 3178789))) (node (node (node (lf 900803498022609028) (lf 3473761) (lf 900803498022609028) (lf 900803498022609028)) (lf 125906229502117) (lf 55530236715013) (lf 9076870068535266394278)) (node (node (lf 46730922074117) (lf 105563585773596) (lf 46730922074117) (lf 46730922074117)) (lf 1053944579064422562) (lf 15906480269) (lf 16040902830)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 3557187603) (lf 14564368537) (lf 3195139)) (node (lf 53330676293657) (lf 139100906021045) (lf 6376087583) (lf 3522861))) (node (node (node (lf 385041) (lf 3211631) (lf 385041) (lf 385041)) (lf 10847144907794660253730) (lf 1026937276964839556) (lf 15638241481)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488486540) (lf 679955) (lf 1859763)) (node (node (lf 10478164982626875768844) (lf 126459138850916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3195149)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 1013431976714764448) (lf 3522875)))) (node (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (lf 24741763391523) (lf 106115691405471) (lf 59930162274341)) (node (node (lf 14026940553) (lf 3506557) (lf 14026940553) (lf 14026940553)) (lf 10920940892388331929636) (lf 128107132035209) (lf 68726792478821)) (node (node (lf 87421443301523) (lf 123157382692916) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 990910679573217428) (lf 8255135803)) (node (lf 6375596059) (lf 105015642841255) (lf 139103322218715) (lf 3490073))) (node (node (node (lf 9740205143287027277828) (lf 3408215) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 99517145063587) (lf 106115691421873) (lf 1062977070777794724)) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (lf 32438747504683) (lf 6241755205) (lf 1135037413930598604)) (node (node (lf 88520954929289) (lf 116560715481146) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 6510288969) (lf 139104999932092)) (node (lf 35736342749213) (lf 7010609527555859234970) (lf 8265136760400524181660) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3375461) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113757855906) (lf 11953940565911115702276) (lf 9076870067985174806694)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786243596) (lf 53331750395921) (lf 811091)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 3959840803) (lf 1008925627771322520) (lf 3285391)) (node (lf 87046201075363972919820304) (lf 106115557138605) (lf 53332690051153) (lf 3424565))) (node (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (lf 127004935774371) (lf 1638599) (lf 1049465172316979368)) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (lf 3288719403) (lf 1744981) (lf 2023607)) (node (node (lf 86322065875085) (lf 138553901154406) (lf 86322065875085) (lf 86322065875085)) (lf 1387137825643986964) (lf 53332555816989) (lf 3244303)) (node (lf 123708011454609) (lf 35738356244511) (lf 1859683) (lf 3408193))))) (node (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 4362592287) (lf 6913024035)) (node (node (lf 3288473609) (lf 3506547) (lf 3288473609) (lf 3288473609)) (lf 127005875364007) (lf 57729796874311) (lf 8255299691)) (node (node (lf 7822230218758660702340) (lf 116559775957036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243499) (lf 12544200349672429731908) (lf 2015448)) (node (lf 8117288054694580748428) (lf 99517749035156) (lf 68725987057749) (lf 3490067))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 864796144299262110) (lf 13134568226422339960868)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 92919941079177) (lf 8560262142083443753096) (lf 59930162339885)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 6376071191) (lf 16846119099)) (node (lf 10805829783) (lf 1107989974220161174) (lf 123709890928845) (lf 3326235))) (node (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (lf 99517413531813) (lf 106115624206496) (lf 13208364209916567371846)) (node (node (lf 46730922074131) (lf 1245208) (lf 46730922074131) (lf 46730922074131)) (lf 102815948431523) (lf 14832771277) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 138550948364346) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751733905) (lf 48933972287513) (lf 210014909087838)) (node (lf 35736342732825) (lf 9224227823600260169882) (lf 1826911) (lf 3522857))) (node (node (node (lf 86321394720901) (lf 3539301) (lf 86321394720901) (lf 86321394720901)) (lf 56627600613411) (lf 125908377247941) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 130303739125901) (lf 114912656949392) (lf 2023651)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148170899) (lf 6376087579) (lf 3482023)) (node (lf 123705863954585) (lf 139101174472861) (lf 12986944728738600452128) (lf 3408183)))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (lf 87650737709102135901454371) (lf 4228341807) (lf 15772475619)) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (lf 1035927981531652258) (lf 99135754527527676485877828) (lf 15906726115)) (node (node (lf 1677910035) (lf 1409068) (lf 1677910035) (lf 1677910035)) (lf 7449600047) (lf 12544200349672429617172) (lf 1024123)) (node (lf 8117414157133615890572) (lf 34638307680279) (lf 68725987057693) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 3375445) (lf 22541666164741) (lf 22541666164741)) (lf 55528894308389) (lf 35738356162593) (lf 130307766132933)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 128104447385737) (lf 1925325) (lf 139104127639781)) (node (node (lf 10330573015638421454868) (lf 123157516910646) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 35737416605737) (lf 1540282755513466902) (lf 208915598884956)) (node (lf 12819095707) (lf 1531963) (lf 123709890863261) (lf 3440927))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (lf 125906229469349) (lf 55530505183301) (lf 13208364209366475784230)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 129205167022243) (lf 13758931085) (lf 1648378493627318318)) (node (node (lf 972865490711117960) (lf 125357211287616) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691421747) (lf 123709622493337) (lf 1720442135247568958)) (node (lf 53330676293661) (lf 139101174472891) (lf 6510338079) (lf 3326251))) (node (node (node (lf 918820095555379332) (lf 3506535) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540137507) (lf 954875284611965060) (lf 15638257865)) (node (node (lf 117110136283283) (lf 109962437656616) (lf 117110136283283) (lf 117110136283283)) (lf 130303739076749) (lf 6107603027) (lf 2056403)) (node (node (lf 51129505521685) (lf 126458870415456) (lf 51129505521685) (lf 51129505521685)) (lf 12550824099) (lf 16846135515) (lf 3178761)) (node (lf 123705863938201) (lf 139100905906333) (lf 123709890961569) (lf 3522871)))) (node (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (lf 11476983971) (lf 96111964126363120197550110) (lf 1876069)) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (lf 26940786663433) (lf 99135754527527676485861384) (lf 16040943787)) (node (node (lf 3691175955) (lf 105565196386356) (lf 3691175955) (lf 3691175955)) (lf 16040468655) (lf 119311307415701) (lf 1007723)) (node (lf 6375612447) (lf 1396149973036711958) (lf 105180088500219139439820828) (lf 3408153))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (lf 55528894275589) (lf 1441187619047604256) (lf 1062977070778040484)) (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (lf 1044931881915957384) (lf 5436448837) (lf 139104127590573)) (node (node (lf 88520954929301) (lf 138550679928886) (lf 88520954929301) (lf 88520954929301)) (lf 11215841098488869093392) (lf 6510288981) (lf 139105067180221)) (node (lf 14966841503) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 900812294115631236) (lf 3490145) (lf 900812294115631236) (lf 900812294115631236)) (lf 125905692565637) (lf 55531042086981) (lf 8781695141208057757862)) (node (node (lf 46732801155093) (lf 109961632350236) (lf 46732801155093) (lf 46732801155093)) (lf 1417261) (lf 1712209) (lf 1007715)) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 15101272265) (lf 3227907)) (node (lf 53330676293649) (lf 103916399599773) (lf 778271) (lf 3309873))) (node (node (node (lf 148437157003280) (lf 3285391) (lf 148437157003280) (lf 148437157003280)) (lf 10847144912193109418018) (lf 1630279) (lf 15638241449)) (node (node (lf 99516071190661) (lf 126455112319016) (lf 99516071190661) (lf 99516071190661)) (lf 8707709974640019669132) (lf 14698586323) (lf 1728691)) (node (node (lf 88521223397525) (lf 1867876) (lf 88521223397525) (lf 88521223397525)) (lf 169328347856932) (lf 1810525) (lf 3244301)) (node (lf 106113677861009) (lf 1564735) (lf 1013431976714698912) (lf 3277119)))) (node (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (lf 29139809902627) (lf 106115691372719) (lf 13134568226422340206660)) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (lf 89464347790445215167578120) (lf 8560262142083443769540) (lf 59930565189677)) (node (node (lf 100615582834835) (lf 125356405981236) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 972894631594852500) (lf 16980599019)) (node (lf 4228112407) (lf 105015642742935) (lf 123709890977949) (lf 3522841))) (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905424130211) (lf 869299194305052832) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32438613270563) (lf 7315497029) (lf 1135037413930598572)) (node (node (lf 119307817394327) (lf 123157785346106) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 6510288921) (lf 1139548160517701820)) (node (lf 53328528793629) (lf 9224227824150620029098) (lf 9298167940976811344028) (lf 3375401))) (node (node (node (lf 24740957888517) (lf 3391845) (lf 24740957888517) (lf 24740957888517)) (lf 8412490009117514285188) (lf 117111747322053) (lf 1908841)) (node (node (lf 83417800140907063963435012) (lf 126454307012636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318390292645) (lf 53331750363153) (lf 811059)) (node (node (lf 120409073885339) (lf 1638472) (lf 120409073885339) (lf 120409073885339)) (lf 3959840787) (lf 1794139) (lf 3293443)) (node (lf 88521357631641) (lf 106115557138589) (lf 53332690051105) (lf 3473717))) (node (node (node (lf 11678236816) (lf 3359091) (lf 11678236816) (lf 11678236816)) (lf 100617059377319) (lf 1884359) (lf 1925227)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (lf 3288719399) (lf 48933972369429) (lf 16577781943)) (node (node (lf 121506572230805) (lf 2064508) (lf 121506572230805) (lf 121506572230805)) (lf 169328347742228) (lf 68725718605909) (lf 3260687)) (node (lf 8265006124671624773776) (lf 4362592315) (lf 6913040483) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b94382487f914621fa5aac55b0e112d4e2ef812e96a3098c14e4b4f8a8a07540974b31816a2cc25a6c0db169716245a24b498c461b742854b458a862d125a3c45114992d16228850e967f072459f4b438aae19d43814b418a8e2cfe01d8134967b15643834b3b87ca1d0259cc0d70a1504f609e82b0966f09ec1d24b3588ce18ea411c84b0ebb12ac3ae8822966701b417c4b31835a05a2597c8590f392cb60978b2b88622ca64d087988ecb1f743ef87650ece226443187310dae1882593c3d905960bda592c351138d273e57f8251139d2c8e1b083a8939f0ad431b8639099a007423741e783ce273a590c26d07292c7e32f861f0c4e17fc11a822f121a19c44724b1d80f60d14215844696371c541fc872d136610ca58cc6210dae1cb258bc66304da0a72516c6db14592c5637c83c709ee06b40b34b1384da19941504a0b83aa282c3964b1181ae0dfa41dc8a3107509861b484190781097612e800504c12c3e2688b0d8d2612ca585c0b1161315c40b34b0783ee0d1c2234b05879228fa3fbc77f10ee1fda581c25105691e2604f807e81c300040708751111e1e22580c3e10e7919ae30484630cd618e257fc25108d618e257ec12100fd2bee0dc843495f3086c1bb4af7880610ca57ac83715d1228645088a30fb12bce4d388928d2b1a5437c481d81f2147a3a9c753103a12aa578c35106ed2bbe2ff862095db0e5c1ca811704e209bc4ce4aeb91221d52339c47f0ce611f2574c70f0e592b9e4468898863b1a343698323063a0efa572c4ed0a5d2b8e2498089091d2b8606b854706f21b842854adf8bfe192256ec71b07612b6e36d874a95b31b5c36d862315af26641bb4ad58dca1c22569c899106722344194ad1881a0e5a567c6db0e5d2b36562807f1597056c21283c0958b0b145624ac988c618d2519c15d14652b1e40f84aa958b108c1df4ac38aa21c22560c36107092afe1318218957b0b1c1e24a6f883629ba55dc5cd0e952ae60d28ab787820f1454bc1a9152d2ad619d807e95670f6c39e4ab18ff61c6c557c5cd0eda22843a54aad84fe108c1d14aab8cf628f2554c6f30a392a9e2db83e70e792a9615b821105712a8e20c83a6954319ec54c4a9f84fe01fa54dc55515352a764ea850a953703d40a54a998dfa1c2254bc31b00fd2a56520843a9527182431a4a9187d62a3e1208388950f090454347a9912e1ea2546c43b151729041bf4a89899a132c39c4a8787d60e0a542c5590e152a0e38786a50e592a0638a872e94ff1c2453ec6fb08fd29ee373863694f321442f44a5d85ba29743964a7790fa226a53ac4630c7129ce13d836b075129c64cc862294df107403f4a6d90c621f441a4a6184fe298420f8a6b8dd60eaa534c27b06d60e8a533c8591139299618a8a63835201fa530c41f0745297e3b387de8f5b1dac3d64a5d91361f4e43e87d294b70cfc03f485f912e217a52cc23d0705295e1b2838294ab0f841c14a5389ee1472528c4a50946131423a4a4f8eca214a526c4ed0a15292e2c987308f4322443d047d1912e1f42524c3e10709280e5018830948f0d9c0738384948b243c1a0895294871adc39d4a4187721ff23e4c8910f9126de4db87a8947f0d8c1c14a3d8ab61c2a51dc551147319ec3854a3789da1b8a51ac5570e1528ce27c80be90c322344304a31849e0e2a517c6750e15190e32187488f7721dc3dd4a2d93fa10ca515c6fd0e0d28a637d86690e05289e33b870a93570fe44d54a2593ee213a511c6e50e0d28864d387be943f184c37c4a1d825e1f963f288a30f29286e03b84ab0ef6224440f45c18962170250cc3a5075206cc0914a17942e1f92288c6f30a2218e250bc76d0ff610d250ac5ab0a39283e2a68a0e94271c8c508c5b70e79283e2d4851c941b1bec3348704941726cc21d4a099006215e42c8856940f15543844a058bca225644a8a03912e2142500c403086927fe1b380ef070927f63a489db93b62282435c88d10d527ee23585208fdf1dac3f749f98b12073c2f249f7914622824fac103071527ce435888d114d27c61b083a693df1c8c37c49ed8b9a1db441d852e93d717342f249e9914e1fa644687e893cf0d8414083a50cb2196c30783230da5279629789e3914e2786446883e93bf13dc37c49dd8d361cea4edc8a30ff51f8e3b587e293b304c43edc7db13af225c3cb49d58ed21f824e9c0e909f214724e8c5930e5d273e0fc807e939b21fc371476f80ee00fc3bc888f0edd1e0e08083888ec701dc3b18782939701a403f49c98b1e17924e3c22706ed271611a8376938707a40fe807e938303041c249bf845e0dda41bc98b11311da63b48836937b0d441bc49bb89da142216ac2f905ea084c16a49b9936610d24dbc8970ff926d639789b38ffa26c644b8894935f155438349ad90ba21a6451886893570cbc1368431072a26a63fd89a791461f924d2c009051602bc1d449a38006001c12f49a1911a1ffa4cfc17502e6017c0aa8153133b000403b875511221dea3acc0010eaf1d643ab499b8c4226663ef899790fa218a4cac34f06f120163b588049327225c4184991800212ac3ab888b1041263e2d48738931b0f8439d498b8eca1f724c4c7150e59261e3f283968773225c3ed41f387ae0ee417a41e383e6078c03f49858232173c200852f0dc20e5a4c1c57d0b9217924c0c4630a35) (q (ReplayFast.packedGroup 6 0x30e64d48b5c986f071c068832f08761ffc3cc8c35822a04ba619c6690c1230c631c8637185f13342374c2d857e2b72615c0d1038e30ac1fc890112760cbc01d843b165204d2615c4350ff61ffc4d38799025e04d4017803b006a24ec6118357172a09941ca4c25927a246c45f88f112d624b446c8907184a252c215c3e10886112418a842b185301e41a44a2387c2288c39e4c2784560a92612c1c7065e2e6a611c35704d20e52610c1ad016a049260fc3d700d20bc260ec6ef0a39306e1b482c7047609ec10c86e707520e94090842300fe012c1a182b0823b03a408f811d028a2ab4025807e98330d0421f4acd88d600a435e82f8958f0da41d183a70dca1bfc1df82c70515279e16387a3096526ae1b8856f0b6a057425987250781228e1a7886d06f2225e1dc87e68aeb1c9c2ba489186e20dbc004488f85ce0b94015488d86a60d543ac488b9112302c17a84cf0a41222626884cd0a41221e3938849078122160ad8425077905861e5833d068a220a08ec37109f204740b080be910729bc03f815b077921362b88727109a22061b783c490fb1bbc28f48778dee1482436c34f072d21661a78394909b1c9c004884906e20f1232bc6570dce196a424c16500111ed61fb87518b9a2f4211cc7510eb21ed441086a30471211e37f89e690870f5c56647f986ae26aa3b0c7f90ec11f3e3fc87ce8f4f1fe43d347738ff21dca255c84d095501de426807680032134000475b90ee1d6a3dcc88b0f711e4644587908f17222c3c5480f9116203a403c891158d1d5644887548eeb22443ba4779911e1de23e3c8070f8d1f5640387d48f0b22343c24815911a20523c0c8970f011df644b877c8fe7225c3f940ad90b202b2412c8591085206642c8818812321f4048481790fa21b23d9c87d102d15a64518568841f228c10746e3910a1b8a3d7c8870dc51e1e44486e28f0b220c371478191021b8a2b4c8470ad11df6424856889572094255420f8f66083a0d1c7af034502b63c380ac81231e1404840778f0201da3bcc77900ed1d7e3be807680031d7c000475b8eb600023b0c76100012ff629e8bfc963b01e458e4acd86d22b325f9c34517e5305e29d8c16964f1acc5934ac586d22b12556c36915592a461b28a9095a30d5c56849f18dfa27c2543c365150d2c2e0bf8b0a982f13b408a852e87870f0c03b4aeb80022bac3c74ae78b262b9a3bfc35506a608b43ac44178efe105a3aac7550001305613682a098270b241794c1187661fd640387f48fe3228c3f84a65813e29924e6c8a31399303e065899c981b0b1c1df47a38e4a0efa3abc15900021d5c3d1481f89561b3c40f889110e9297e52f83789817134426982f4981320dc1bf4c0795a61cba602c3690e4a0b2c1df4c03845e25da600c5d70ba6286a5ffc5030a0d1ec63d8807697fb1784241852c83b301dc0ec87b18ef2223c3d84bfb80f601e42154ae781b62b9a3fbc70f0e5d1dfe3fb8076878721dc3bf43bd87861bc41de4bf9845e242a5fbc34f164115be2b7857107812fd62e6893e97e701e40fe8b1d079611225f8c1b908892fbe016814a97db1f1414e45038dba140c3114beb874e0e940908a9e8fbb1c3c3ee4be983da07ec2df49ed93da224a5f3c4cb098e127a5f2c443089206cc52d4be38842107c03f4be1846a089c47a4bdf869e271a5eec34714b52f6e276853097b31a944bb45c5803605122dfc5c5095a16fa581c04916052b9e1bc87dd8fba2b9c3974bd784760b1c1784bd5858e08625e9c35106f9172627985c90a592f46387874a979f01a40f5818e8ea3223c3a880009017222c4054bcd821214c23b8c88b0ee12f2e247852d107620425e4c115039214bc527c5e5107f293c41f4b0f8dde1cf439d856d161d050e0c481850ada134c2dd4099813200640a18052978f0d042204bc5813200640a180548fcb1f940994bc386f22f064ea8508904f209c2554bbf86c60f441c44bbd82662ca421d4b598bfe198c58b8b590c412eee09a8bb98fb60de25dbc6e90a352ed62db851c9767137c24a4a6387520e9c18f8a6297631c941304baf8a3e2eb637b838897570e1c37b851e97530f7c1c54ba78db61b7c3988ba590c618825d1c4ed0a7211442858a6d0c3d2e862ad867b00a2128a5cfc6050c0e26425cec5870a112e6e1fc8357086226a64d48b8a97331b642844b97869e0dda5cac111021a26725c9c22f17230d3c1bd4b8f84c60ea251bc451146d297e37085088f8b297c3e24b8d8e622b4e5698508971704541cb4b898cee18e25c3c4790c952e161a2833d00fd29de395886394ee218a5c1c6e5167f15343834a6787ba0e0a3cfc549167d1e76533879c8f3322343cc476b8ed61e7a3bdc77b00ed2e063ed813496ff0f8407d838496fb26641be498782020e123b6c76d022a261a5bdc7ff0fd22c825bcc66f0e052dde03682f696eb156c38347678ece1f125b9c4e100ee20a4447877896671aec59942d386220b4a5b8c28107492dbe1088a18934b1bc43728007015e26941d4831f074d2db626484c70e812dae378838296d3268415247c3911a1f0a5b3c24f07052d961fb83a696c70a9421c89a193421f0a5b0c9a110292d7e2bb850e904320842554b5d838e10d24ebc7c510fa1e6a418c9d710612d6e3138b5990be1f0251bc5ff0c3d21fe2ff84ed0a1628dc43f882e96af) (ReplayFast.packedGroup 6 0x326e32f86fd08761ffc3cc87c31912326601d895e992f1f1c3b58c88992b1bf438283610e821cf463883850e3e1c8431880250d82097c26a8007042204141d48b31031510ae4898929144610aa62ec6fd0e0a0d84481874118e231741c24c938d6a1abc2594c918ff6323e4fb8c8d8e360ffc55d4c8b84561882644c361054a0a8c10d8263070e0ea406081090261321e1d283a9036632160578122990707540e388da99031ff44c98c7898ff13b42a28b4f0a5e20ec3ca4c7d9326143a63dc211051531e62a280d10b12142263bc31f051531d630486690c6d31ce0038005020931c61b0838298df194c32c83210da531b6225862298d7032c06e899098d31d1c633c9e30a593196228862298c71d84630c5790b0a209a62fc3b90ffa0ffc2194c0f83ae087c1168c0e98bb00943188b6f84be001c5b7405b80b625fa407c11506ae1f643f089a710762cbc5c583990a6204c4205840904da00ec01a875f101e11ea5a9c11509da15143ec87e110762cbc3b48b5298b709b4623c5ff0c952d4e60b8b530a111e9633384511691016e02d8944876f225c1bd437580ee0f0c3e687a5058605641db4073806a074c09a405b80b6231c623840d00e5043615f8607041d01d601782a080e701cc62d405d8662017416e407386ae04340398907044e01d43f38b8a80eb0ee43f9837500ea033c46c410d86ae043461f4c5b9296316606b8c57822a228a623cc4712a60e34215892298ab0d5c38d8b8b0fd2229c55d4c47944601cc48b4a0191761cf245cc72109651d5e35d80bb8d6612ca03ac3e70e821cf4386871f0e420ecc0a8818b09aa12ca039c3e51205016e02d834f00e625ac46480bb128d01ce1a78073127a22e403a8901187e0cbc1dc87fd15ed01d61a7890307de30fc46983b9038e1ff45004073869e0fe403a8c470eae30fc4838c2b044e1fec1ba89a70fe227dc06780d300e5311e4598c41985630de3fe83b9138d01d61a782d7118e30dc3ab8c3f11b2033c1ba822d00e930fe06b83788eaf0fe4086c76d0fb102ee06b8379188e1f6202dc05b128e249405d891118822322039cad1021a1d5c03989a8987301dc43c86ce81770fe41ab88c9017630e447140bb87d230fc1f480bb01d6314e0048c4f86ca312e1208382817706241c280bb17930d94004479b8f661e6a02dc05b186e2f2261fc06b01fa063a61bc3ef120530961b380eb070901d61fc835711b22d7438d87fb134e1fc44fb8ad113520e5456e8749021a01d41328bf58d1200043e682c297932f2402d45fd85822642114c6fb16f1016e2fe805b120222e448a840307da0cbc39e87410e1a1c7c39084b3099213540c7818b01d605a40d885f7127e075421c87fb13ee2fd43a5405b984a22cc45a83ed07f230ac3fd89f70fe2269c1ab816b0e7a1d04386869b186e2b4402d80ab033208a43ab4c2587f230944d387fb187d312638d8aba988f269c6124c3f9856243a61ec3571715016e1978c37086605443fe818b0fa2016c16e4c37865e10cc1d987f30ff930ae1978432984b0d5c2018b8a8bfb0e342fe49a9881a0d5c4d48ad097932f244648a231169308e55787fa97932f244a38a2312292f2661d88cf11c6288e1f5890293532e541ca49038e7a1d0445dc71f0e4222be35d84b28bfb17f447388eb11d2232c47d8c3f085623b22feca23184a17f448888fd116623fc457842b120522be46680d1120214d41fc8c2b16ba155c3ff89090f3204545a745fd944630942fe8913126e22dc46888af085624a2457c0d10a6a0cbc0e3843b0ffe200c3cc8857026a00ec4958557188d17f65118c251352232445c88b5115e17f421588ba8bfb0fe419784331006215c29a85fd0aae2304577c589039e27aa2fec3f906ae0cbc21987fb134e2c8446286fb08fa13b41ca826313ee1c6c3a486c70cba17f44e649a9984a26a45774b9584d22e52577caef186e0d5c29a88e301a2308c2ab89730b12072408a812f0f2a1e5c62a89a70f521024627839895df30dc29a8c3d1846155c2768aef0b1217345e44c3d919e10ac46a4c379272251c21589149847034429a8c2318a62582611c0d10a6a30dc6118c50986f04544a4803b1891308e01d842b12312e6e2048c2295df2534215891c93530cbc29a89a90aae30dc46988db03aa2e6a4d4c32f0a6a30ac4d488d28eaf0d5c38d8add07661d2c15f85670ead288e6128c3d1896315c62c8aef122624dc511892895df14ec5774c5991ce23b451188fa98af244447e8a231205312e46488b5144622ea577caef189531561ab87950f2e269c3d483951846313e0ba826500ba267a622c2bd13392bbe5778c4e972b09945ca4aef92fe1c1c37286fb0e721cf4622869b10ba1c2c32f867512a60f84490891f04562bba629c03b18a304546244c4b989e312c46788d51446238a627c939128e288c48a4c4b9896258438383570df625f42068b2108f213b408a8c4d8fda20942984c4b81a204546228795026200ec4a48a231231311608a8c44989304c43ca8c45934e2b4261ecc25187a23fc47488b7124e234419781c708761fec4fb83ff1889311e497858913d5311638d874b0b8e17342fa892e987b30f429d88c6988714dc4604c3d987a233446988af1196310619789a986ae0fe44d48432987b30f44758c3f987622c261ec8c7186e240461dc35707f2))) (q (q (ReplayFast.packedGroup 6 0x35f60e184349af719ec3844d7993aa0de26bbc1b9029d2b4e068859315a634426bac4510cce2d1453686269ae30c646b84c0d86de30326b9c37102ba0f02695cb8b1a56305a6b8c21705a135be20188a29adb0d3c20183969ad7091c1b183d1070535a61dc899315c12a8e01281048eeb0d841d2419b86d22a8a056c22f015a1b7c36e8a9d06f5018e0b981750336018c3ba877a815b08bc0564d678b1207242a289eb0b1203446b34c358b12034461a8d229acf21446b2c9931a4530d62a288390ed6072461a4d638b5603d428e4d6184da2c843268d5f902e1faa6aec51b0a3a356e0138470816f02dc092487d90fa132c60e4d59805e033409a4afd97c60e941d3828715f9345634f8d149aaf13cc27a89908bab14c429984f50eb217526aac36b06da00222eac8210baa1d7a6a9c113021e26726a8c35906b61d526a7c6651a9e1b7c36e8b211a5614b26a7c26d0c9621c443787ef104a2c84370852c9a9b118c31c8d4b8de6147a6a4c545149e305a6a3c3df11a535163cc88529a3b0d841f48d1c9a8734ec352889b932e226c3964ca3907627dc2968ca30e8d35061b08133026a042406083a91a4a098c10d829a9a7f09541f48c709a7b20dc5404d3b8d4a322a69cc3df07090c8637d86590ca60a2619082889a6f187c36e85069a6b0ecc05587a787620ecc34181590f4e209a699c0d1038e2d02698c4ef0afe346c3974d2f8cea28d2696c6750aae2a62695c8250fd926961c2838b06ce0d9412c80088c5b0d8437e866918e22b0412c862d020a269437c4d2999ba2342693c53b149934961b083869a4714ec4dd4d218d0a273262ac40d18a9347e5f184429a3b31c465cc38504a6090465c4b9d8a8a2e722b4c1570ad1346e44c88330a0d34661978a0a9a2f13c42854d158c02322a1fec193034217920c8c3fd032210d243ac8750d9d0d7e1af84f10f01344e18683030539344638a89d0832306441d94d0f832604c2686c303103d09de13b82a088170d5c088840a9a171b743254d099042180c3ac4d07865a10142194d058f921dea32ac6ff0c220a1432a4a6784aa299a5a4c85f132611641188b48860f0ecc18382c299ef33dc1d843398fae0ce2355c6ab095621ca681c6cb0e91340619a81d1087533fe47083e9121d208e46d83e91211165e411859699fb06641d94cfb86c22b041c1825904aa091400480eb119933a63018ce8972b0e545ca839699f307443af440b88160e5a67bc35f0eb12d764fb8b5d0be933d60ea843499e71c7c3908cf199da25da677c3310549071601a81c5026933b635a84b299d71054209877a99d308843104ce786a60d541168ce58eb23272671c71f117133860e7843499bf03ac66ec0fd0011336e2bc85e499b312e425b850e99af1adc4bb44bd8a1212f42854cd5965e04d2669c1c107fa10d2668c32d07f610ca667c6b70e7d15a627785790b9615a2666c195032e1d2a0eec7b103b9329e38d85d1194d016e02d88f899971b1c32a4cc99152205c32347858f0a229a663c0fd198b094c1c54c7f822a173463f4cc38d361ce22aec5db0ab9330638d89cc80b7016c4bf4cbf83aa0ffc4edcc8d13b610d265ec03b191132ee1c28211004a32e60758008996f155c1144cb586a230fa659c5cd0e8d32c62768780994f10443a54b5d8b8e1d2a59cc07d00f20d2a02dc05b12d124ee52083768c330ffc615442b87fe2d72030c3ed0e79016e02d88c7085624ec6538caf12a6018416ec227121d01860308944815b188c43388650fc61da41bd86e11671018632f8351187e1f643f087df0fc61fc45978767132e0184056866f12ee25ec2ff86230c4213b430c40ad86a230fc3ec87f10fc22cbc3ef876700c2265c3b480d712be32b44bb406186a2197c06b86750cd224d4487895f12f61bf401d854716820a94150813101160c9c194826304ce04240c98449088e0ea43bd83e707ee0db41b588e100121c6c00583b302aa1d5202fc22716221f7c3e987e100ba0b7416c806100be02b230cc69b0c321ce43868786995f24fc49a4ca792a60f9449a810b8892110c2108b84815b035c1a882bf057a0b0441088270eb21d8c2788155021602b249fc6fd0e0924ee49d893f194e0cbc4874cad8a8e1e92653c0d7194e2fe458883b90ffa10cc1ff8944994f197c33a8945121e257c4de832f044e00ec3e24c79948210ca49dc0d7194e24ec197893f12022fe447f890b137a1bf43ec87e10fbe1c0c4fb8769132e14d43d289050aae3234484493f927e251462fc0d7152b26f41dc87fd14030ffc21a494189da31e249fc1c7127e32ac3a0493f9956280249dcca701ae2a540ea8c5f124e250449f86fd045e1c0c2ab8b1112761f7c01d86670ece0a925fcc22717f132ae1f788e0994f329c197890f0d6e1ce4376863704362c441dc87fd128a1adc3a083ef07fe32a65ae88e0994f317c4a24a95952a25041178a8c8f8b1f141524c5f81ae317a652c10f0eb12a5654a89bc994711dc36386529943205c3ef4c9f844e2a3264ec405080e1d7a62fcc5f137910ae02d842b1245326e149843a992b324421d4c818bfe198c3104c5d89c21d4c4144a238ec220b2215cc5d0856288c1f089529447288c64a4c5d918e24d437e87070e0a14d462e83eb07da32042ab890f11c20cbc0e38c9a9903320c4b8890f11c20cbc2768c810875) (ReplayFast.packedGroup 6 0x3ad620286cd0e913ace26484e89b4f073c2c48da6946b19ec51a4ea9984a3aa40048a5986ca2962754c0fd1d513ac61e983849d5f112c6934c9587aa32544a24ead801203ac46e4eab8e460d8c1ea83c09d5309341c547858e3632341ab87849d4f15dc39e4ea5899a11d2751c6c70cad10be21788a49d430f3472c843e864b10fc1928e589d3f1a8c4134e9d8a3a03bc0044e9b86360b4274cc83b15c93a5e20c844098871c3c2e68c429d2b33ac3bd85d10e95369e6d385e49d272a941474e918e3638d2747c5cd1d1b162471a479d87d20e2a096c79d0259310e2c781c9140910be4d88a8285fb0bf429d853f12c50bf662188be840f075c21783b1040e0bf44ce4e7383aa39ca745c1ad02453a26069803102693a1e1ab8b2115e61cba742c36b050a0ea2741c05702993a060a48019029939fe2c98d229bef151c3338df69cfb0acc04d82b49cf7173473cc1cf1bd71c3c34ac58f140902e61b683a506460ea405c8deb0d2a1b4a73bca030bc102f61b486fb0c1219a432c8c6f0ca60a14392868d0d2e1be463a8635078e02f4634c029001129ae37d86710e110e8e53583a290d711e429e85cd10d61b5c36e8c689ceb06943c44e738076152409a4e718e4e12ca737c31b063e0862736c24514ad23165908b8b1189390672083989cd72e64395478387d21e0a734c22f06aa03141bd4d098c0234221d5c347067e2f8c03f81210755399e5d28a829c2f160c70b4afd8dfe2bf2732c1210299398e0a781a70295398628e851b0182112c538837e819303241bc4e5f86ee1b7c3114e5d844a1d6272dc22f0c4d39660f881e100fd134e0c4818509a601c272bc1ed08913956685852c9ca71b6c5c54e518db21cc2388c7110d421cb2727c1d5087539362c385451781276629d8115069e035c4ec8c3e9c970d3c38781151716228c3f387e9019e26c44538ae90e5e2f443a4856109861a042cb4e498d92286a723c5d717a1391623c85329c8709a4132899c9c830a540984e0586f238143974e3f8cca357e08a854108f238f429886e10dba0e646af864a9c7b211442087ef102e0e6436f864a9c7707542a285870bc938e66a8877a9c6f075455d81330ed622b271ac74b144a1792719c74913d20e6a718c11508f22f6a717c101142938b606380d50ea938ae2bf8a1a9c530fa45d6c101175a2852713cd5107313896060812a9c4709b4201870f069e216470987e7113e22b41dc872d0e5e1d245e88dab138e130c36485610d55384e1a788050fc61fbc70984329c4303d42914e1f8aaa1c2a707c7130b92383c3974e1d8cee1c2270dc1ed01ea052270cc6e90a3d385e389872e9c2b1cbc39684c30af62082709c39505260dda2efc70f069e384c1ca829306ee1f644c589f71132177a709c70f0fce1fa44d888a70bbf1cbc2ef8bd0890b09b458984850c952fc61fb8bf09c230cd40eb843a9c1f26c441e483f907e1782706c8171069382e10d8d249c13033c0e38b8197020dfa703c6fd135d381606085770a39380e1bf83771c03034c4464dff8b5617d26fec77b0ebe1d5444680c506f1373e0f881e117c6373a6fdc6fd1bf319dc3824bc181ae2f0444f88990fc620cc52f4bc181ae2b3c3978c3f0db22f026fbc451015937d6430889915d1226e117862715b2226a54eca9d06fd34e61b08d389be710142038a1a9be319ec5614def83aa27aa3bfc37f0efe0de2502ca050e5d37b64fb8bd09bd7183c3694de9886a2ca40994de78032009415a49c98392272232dc6710cb5379634e8ae89b4f369c4284de393622ba24f9c9f30c993786052811a9bbf215c5fe8506912b1cac44a85e0907f20fc2964ddd81f609545d54ddb8aee1cba6eccbd113c614ca6ebc58f0fed375637e8b3e9ba72ba420189b89b1f363c2994dd18bfe350a6e7cb85088111be23786b509961cfc37686369b9b28744364dad9b5a33d26d9c7ed0fd220944538db2941328242f449e5874a0ea41fb810913ca1d326d8cc751b6218d26e5c14d029e02bc0924a039406141a5c7c34d171d371638b8dc49b9313b42964dc7821205326e2c7191435370e38c8aba9b8303cc1c24dbf8c1e1be26dec0f90a3e00740a54dbb822a14fc5c586e10a5d1e7e067879e9b731b743124db78d3632061178c809b6b14fc67a87fb107627dc6d9c52f0db22aea635c5790b0a31aa6d8c02908dd21be33085ff10dd36be37d86710e0936b652083789b570d3c4df4da98e42168439e4b798df6240e2a88b789203240c4804da79326142268fc1d50871275e08a89d7054a06e43df87c10886269c42f83f70c421b7c5c5479f86fe1f6c3cf486f907a210442f87b3102e188c24982950c9521ae323886f10d62094453852d0db232ca5b5cb6b0e75296e6d28d1f17c6078452d84409b4b07c41a384489b470f845604da18b12367e27685090a5a36764c9883c9b37035c5a98b929b331da43f64a6d94da141a5a8c76716a102b606b80ac9b2f27343ec4d958cea18d25b3c3e116cd364e0e4812e9b2318dc31e86e70a2e1c226a7c4791a9d363e412886e9b1b093c33b83870dd61c126c5c73d0e7616746494d898b521cf24ebc2a513ae04ca6c3c24d1b0b08f400448558f6621526bfc24304ae0022151c9a105452eae1c38bab06ce0d946bf4d838c1219625b4cb690875360637b851c9aff11ac00444018802)) (q (ReplayFast.packedGroup 6 0x3cf453d8f37090922c647988ef11f623a447b88b10b9a11e408a8dd8890b121447c4f37800a2a945eb809300a9304e120878294f7090c6098a7b118b1ae425944859e761bec37e88c512b225b4460891d125e25bc08a8484918b1bec37e85cd1e6e25f4499892117a20d3c45687ef11893cde37e895f118e21f671f893482fb0b1c0028abd07ae0dbc3e28f370966279c30988810e4a0fdc0d786f90dfa176443e8f3d02fa3cfc17a821b04821acc5eb817d1396112c37d86fd1e8216ac50a81770be93d067a382f50d363d0c2bb851d018223e47a0870f12ee189c42e886713ee1f8c7a48b93157624727a4cabb125d060648f893112ea388c4a7417d830205f428e4f3d862a3cf27a1c2f50d363d0c7a3c8f912ee3d16331897a9e8723e47a0870f0e56224c44c89a710c2189c48f893117ee25d27a0c92512f224dc4be8627069e3b145904f3f858e0f5c1b78e6f05e23cf60b084289397146c0bf851e90fb118c79e47c5858e001455e83d706de1f1443e82430c1a39bc79e846709661ac444082f7035e272a79ec60d0486146c31d85b50d6212ca43ec7c5058e001455e83d71d7221f428d85b502fe2dde44084b290fb0b1c1eb836f000a11c426684cb099e2ddc17a821514ca0c540b0818b077606bc37c86fd08511f161638005157a0f5c60689e710fa16d403680c101ea040428d84cd08ce2ddc17a821b04760c9c47c87c51e7725dc333895e8f8b231c491895f00761f141bf4f399a0e3c1a79bc45f0b6a146a79ac46501fe147a799c0cf038e2a32798c55b08f93cbe2198a411b553cb639d84d10e793cae01c8bb29e5310341ca4acf877226c456783789e4f0d8c1c245c1895e1702792c0d911193c8e3ed837e957b0f5c0af872711222af24c0c55113013c8606b8508969303545a4441b88360ef278fc5cd1c693c760118070859f0b3c4404f1b8e960c3c3a34f1983a600d40994d378d4a114469b4f178dea1a6278ac6a5046a3c52440c72511013c5638a8bd3106e1cc2789c72702be0f023d1c6930f453c460f88067031d3c3e2d2873c9e1b100c4984f0b99ea37b43fd4f098fc6380a783c70f1bca2ba439786a30af6286a782c3b913620dfc1bb8e011d9127f64fe84349e07163c0e785cd0a7a38d2780c6fd16793bfe76083a504320c6c2134eb181e63ac23d8c22d043e1d620edc7b103b53bf61208efb84a6002277ccadb16412f561b7861104762f52613c667184d121611785ff069e09b41cc87e70fd6217c3b38817090a188a650c66319413b163f78866994317fc1368b931942192a665c263199538c60af818c9a97162406d84ed0a6e2f0a564c6f30c69154e56484630aa6352a6dac04b028936c63758dc097fb1bec6d8479b88d21e6a239c03708e51b162c3870f0e5e224c4fb8cb30a6e20ec27685cd113220cc283889d10ae2ff455d830f15ca067c2f285e1011a12dc5b946bf8d7e12bc3624d418dfa3502316c6770c5912163328484959b17346da479b80462b32239c5490f3502e637f80b888df11bc2394dcf87c6373a581c5411d89279e1b789e6939f2c0c4e745179bf6145a698c5391c611c4e3898d308ad31c742b4410d86ba0432609c6b1182505963938164946f198451b465b8df6196a77bc757121d2ae603c8ab89ac7153c6b14cd799ae243a738c7251ce1304e1218c129deb085c1454e39806a00bc71c43b7869e035c1db83989de707b42214ef18ad61762777c4510dca1cec39e869b0aee29b451b4e0d8bfe13b423c853908a2192c706850a9ddb04240dc81489dd714e423c84ed0bfe1984228862310ba219441d88190ed214c4249850b021200b4060814a98631b9c6184ee9939a2172773ca511dcb03dc12683869dc71554771479b89be074c24a879b02653b8e00186fd0dd203e40228dbd1cc60492770c6e70cea29d2743c2cb078938f6359873a9b27045429f8d929a170e6471e87eb0a62205c6854a17942e21621fcc71507f23a1a76fc25f071138fe1368e3e9dbb00e4019899c9db701e40258ed9824a053276bc455046e188a5dcc541177204ba6b1c6e91ac536666cc8b8a9d3717fc33086209a57106c1e2821305a1221e2e68d2a82cb05941b88007000612c44438e9b078919b614086ff0cd9360e20c836907492c0e33c8b028cdb19b46c14ed38e3e1abc39d4e7d88321c8c7694db18c12194c63784af0d1a36c215ace7d00aa0ad276ac36904fe108c1d24ed3879e0da413080b5074d3b461f385b90e8136361f38a5a978f0f945e34c2f8882110c19f8e588a2f19dc5138df9049e3634373828f0c7218dc28b8c2e851f001400c8de7004e0ae431c83130c120a3a5a5c0d11695311e3308c469d9f20ec2964c658cc217fc6324ecd89be17a2765c3d702ba06325c3c6610bfe2e1a764cde51c293b1e227845513213b162ff866108a238c475f86229d87173455d86d90a593b061d481b307493ab646e80fd1d591ebe29888250f5d3afe41288649a6f1cc444c883310c234da57fc23506f9220e57f846b1106182c75ec5b51d77168c2594eb98a3e147426584709d430d9c07583869d1719842ff8451106621845a286230182086c1c34bb18566006c15b4b3786d62cda441caff01fe1bcc29040b5816a3a2a13dc36908320f341d383a504fe09ec7508341068e01fc44181ad17620b4275bc20904e5) (ReplayFast.packedGroup 6 0x3041bf87df13160c743b388990d3a0a9439780851c5514160028007020e14140dc818e8a0b254c4918a8d08761ff41dc885f13620ddc39786df1276188c28289689277259406b88c28c270f5c16382ef01460a341fb8c0d0dca0dbc17883bb84220e92146c3d705de0b1c0518885068604e425a84af13aa01640028abd118a1b4411d828d064b0904638428d87ae05f4146869b05ea0c9c4a9897712d2248c4da869d0afe208421987fd07720ddc1bf80dd11190a3647c897712f61954491423b88320a32051c139095e01641eb8005157a0b1c17788c5000e08ec0b08bd705ea0bc4605869b0992086c12086d1051a0fdc53781f10146063c0608107009a24d447c8f4712ee248c5c987d90fbe269c4cb8bf70c4e259c228895c851b0b1c1eb82ef02c20bc41088324847704e41eb82c705de0a341dd861314ca24ec11d834305ee056c5ea493b851a23e2440ca411329184e5eb88f887770a341eb82c705de0ef40ad834311f10a364ea82c707ae0dbc14883bb051a184c60686ed0432090461143bb8522275402c83d7000a2af416382ef118a0bd4178869b043609047a389770776248a309c2c705222ce479e44999c7e257a146c313051904e61eb8005157a0b1c17784b313ce184c392849905ea1a6418a81390da919765108b168273126416383d7000a2af4259888102b604e47a54499800a2af425983d705de0b1c440815b068623e44ea88c512ee1a6c24c892302f625ec32acdf5190112661eb82ef058e001455e84b31102056c4f386130482347479f434b934e0e6a175c2f104320c4c1a5417b87ae001455e82c705de23144bb89d5027205ec175869b126a2bd46d543bb9e6e226c18e8dab06fe1414496431d8fbe262c4cb889916310bae37d82ef058e0f5c17b8211127505ee55a88f882730f5c163813906de1844142821905d6001455e82ef118a1bfc55a88f9127625da09cc13902f60dbc1638611050a086412086ff07ae221402c82ef000a2af400384fb0df23d3c21183bb00fe06340f5810682f70b1c0028abd07ae302c0bd8b7682730f5c0028abd058e0bbc17a8139181612cc3468611050a1bfc601413987ae0014163836f0c220a1410c824105de0bd437f888500b2001c0c5818f020e3d3c21183bb00fe0c7432a865d075204e423e849901453d3e37f828507493d366fb892a853f0c34181829e9e8722943a447db8fb604ba49dc3d7058e0bbc17a81611e860b1c10d821504820bd4193892312a6300c3638317180a0fdc2198a2d1275300e60186549e870b1c17783d705ea058419382411e853d2e16382ef07ae0bd40028abd1e7a279a7a1c92312a624d42018f2e93ab001455e89d50eae25fa7a0c6fd1b05300e32e866f08f92f56268818a93ab2f544bf46d38a1627545c94317862e1b4a5eac3d70e461cea575caeb1bc126d638789b508650bbe0028abd07ae01b417789e6956b09f45ea434397ae0d0c55a417d91f2300c491405982fa01642a887069bb316ac2f94c239246129c4a9494d93ee1d423e2c923094f25ec250ce23126905de25384a10cde11fa02cc2c707ae0dbc02c854d0f8a1bcc37783bf078a0bbc0d7817704762f5c1a18e6f00fd05de1eb8005157a0b1c1b780590a9a1f1437783bf05de231437985ab02fa25340bb48c58486231417b494d86de0b1c1df83c5035e17644a68a65062a17cc050807e929b0b1c1b782f505e208446ec41778a9a253202cc17d06de0b1c0028abd07ae016407a85550f8a1bcc37783bf078a0bbc0d7817711160bd417888c50422308a79bc733113e1f8c1bb834f174e24c2611c5551bb2253633e8708911706bc532831500fe026c0a7417785de0b1c1eb8bd718363cf202cc3d7000a2af402c89e7181a0dbc0be82c7077a02d4377815b02ee1c344a9888b074e253259ac2430d722cd24a6c971129a28462018934929b308c219488b86de304c508805907ae303416383bd0dde001455e89e702b605dc4a9806d0e1a0c9c4458bd705ea0bc406088c5043625c44bf88c7124625dc7a58f050f2d05de5c2888b02ee10fa02cc3d705de0b1c4a682f7042201645328f41035e0c540b0817d06de001c50c8428983f1d444bf494d80b20bbc5328f41035e0c5403f8343077605f40028abd07ae23144a68c1f0cfa1c1260fc36f0c220a146ec494d800a2af4462805905de29947a081af062a01fc1a182c702c20c9c1fb836f18263cdc060894d1e9a307a4a6cf4312993d3621987ff0f323d2e47c88c71ce6257a7a1c8c7124624d44a981150a7e07546e64f41858e001455e83d7031622042da84b2918b1ac44624f37858e016453282ef07ae06140d78f3c983f25b4479891d125e3cbc4a64485869e2e2a02cc2ef02fa0dbc1638005157a0f5c2428c1f00b20bd417886310422085433e8f37096616d42668f41099201ec03c80a31cb237640be836f0dde14842148c8507513d065378dd90776062c0d482009bb30c746ec4f378d1a376623e865c85df0b1c0028abd07ae0dbc0368069096629bc30988810e4a06bc42184291cde0c8c1778698983f0b1c0028abd07ae0dbc11d8bd7183e01b42598613110239bc0d7807e94f717347854a11800a2af41eb87230b6e1d5c39f44858e0a05f61b78c13058e001455e83d70dd21b9437e817d077e0f142a685550aa21c041fb81af1422)))) (q (q (ReplayFast.packedGroup 6 0x50a18bc6590cae183c18b41439246050c4a985550ab614d444788f312b2258c46d84ed01b63f0411784511539223e2aa8535111e17343628e7911b1223e29a85551f7e156c1c681271f922be4447894507b2397c4ab88d9151a241a72fcfc51cbd3f267e4896a911f1554798855b17fa25a42ad85351cbe223c7e4cb6511c5397e5b288d6911f049c1c685350ab615547df8af9128a3f1c79d8fc5111e0fdc228822f1cbe2b6455d488f8e461bfc1b485550ab630341d383bf0782047c090813b0282059c5848009095a1d04236888e9f8f2d9446e4fc5921e2384546c5cd15193efe47888cb16cb17347dc41438aaa156c29a81270286254c4918b6512e13ede689874896cb2d943878d350d8a3efc48383d7128a0d441ff8c8d115a22943f187f513620ddc7db8adc9a6b1b144784b658dfe0e3447c8d3506d20f6c1eb8b651221050e0a189709a27207c68389a11a253f0e78d881f0e8d397e45688a50fc6217c72f4fc1941a25b27cdca4115e1050e491814312a5378636289549bbf13b445288ab132620946ef4bfd8cd22ff20a1c8f90aaa14d41c68127028634d64a28af986a21c6c2e68c8d115a22ac40287e30fea20946838a010322075c4b483c315ca1e4c6f089bc827f04fc69a41438aaa14d40a18af912fe243c39183690dfe041c42185bb00d207ac5e781850b4a16e40ae84fb1b7e12ca57cc5cd06d21bfc16b832f16ca2be41fb8e9988661fec6edc7fd13ee0ee456d89c696cb17344b58ce50ff61ff441d89f707722b944e3810916ca2b6a672c32f0b9a10cc21d83f703ae0e9c05481091d312be639183690dfe35cc7c383a5077e057c6728d7082870da42aa855b0dfe1ca438786c51f7e241c08385bb017e050c00487fb0ffa01ac4fb89b10ea21cbc1fb8577074e04fc0c745bb81ca3e6a0a1c1070aaa1c3c39483690dfe02fc004800b00d6050c1fb83a7074a048409f8141050e01fc0c780810aee15bc64e872f0b76223444f84cb0fc62be401541438e1e1d4421a88a5037226c46ed818e817f0da408f815d017e34d40a14fbf92ae3ed450689649f7b25147ddc3ff192332446704a8d839e0cbc113843b151a1fec3fe880301b227dc1dc8857138e17a456d888d09be32727dcc4ed1f51339627d8dbe8153089c19787d90ff6271c1bf843301520d4c06e8ce49f6f2a04574822f0d0615ec2c586aa9f6b089c3338d430d4a1b7c7c14fb38066223264fc32f193d3ec61138af1148218627d7c18f005616e42364d3583d6298a67eccfd1a693eb61c3824d1d7136fe38f8dbe9f3318447cc4f81800e3e027d5c0ef020600227d4c0db1b4d029e05382069f4f0f945214fa589ae123a40ec46b10393e8e14083aa9f430a041d582b6974b2e943964f9f83ee079403f4f9d87b21cea710c5b71c413e6e07880089f330a1432c41ff80f607fa7cbc5370a7a255a7cac0f1008301040a74f93809a3e4a103c1c3040d3e4e0f5814e9f231a046864ea393621fda23bc26308ee3a8a7c7cd1b0fed3e360e08dfc9f1716947c4c5b909652ec61408bb11aa908060c4818d034e02541004f8787b60f027c2c467096511a62da84689f070c741bb4f81850a28626e7cdcf02153dfe2d284b29efb258452189049ef7067c0994f7982123dde13183f70745330e66186209eeb16a45444f738aee148a7b8c6830d553dbe2a0895c9413075450484349edb2f845fc88e49ed71bcc34d86369593379450d498188c62b244c0499b93360dda7b4c185031e15c40b4446981fe11a42914f67980a12ca7b2c5b71e7e0b2c4664f638896148a7b0cde5044a08e27afc0d7169d356e351859694270f6c50940278a36009c28e4a898a3614745448d5a9ebb265c30f4f5b813a028415b47dd8fba0dda6fbc9771bee257a7acc097031d3d5e337895e9bef37dc4b44f5599ae25fa7a9c9070eae1cea7a8ccd70e7512e62f284b90bd13d2e7a58f4f92d63af44714f4b92d23cfe2d085b309653cf61b483a89e6f19c437d8a069b6717346d94f29889a141a792c3cf0e7530de1f68c369d8311e42964ea580d60632695cd2b078137d60f6843e9b8317345724c4b9e4a0dfa61bc0f31581308e1228259180713e40044bf181ee0e2a5ebc66f18f52f561f68dc0945b28b461b843296ef30043a34b398ba614b258cc1090a652b562018f0a958f089c1bf4abd86c63ac23b8c3d5070900f601e87710ebd2ad612a8bbe954709b41cd49e786ae3ca24dac1011a7126ce1f08c7115462b0249dc5cd15762fc42f248c5845e0a82442c1b9066a10da309c333143514161a78403072912d657b89b315d10eee1178ad719010d0e2d8873c86470c8c36a4325879a36945378c2e85df2b0c23e42eb9d823b5403f428d8aae11f211dc43313662a0a083c0a302f6248c1eb836f1895028e1eb80a3064a041a09cc19f025d041e4ea83d7058e028c1778139110a12bc368823b0c260a341fb8c0d0e1a1b940028abd118a0d0c25a805906de041c28284d107760bda083c2c707ae001455e82ef118a028c44283430272184c02c84af0da208ec14683f7181a1bb41b7800704360bdc1758ea509a2132403d809b013e063c0838ac702762b540bb867c8a0b0c9c7a388f912a6080c4bb896912461014203850512762a3421d8b690182003406587fd031e1d644d881ef1d9225c249dc1b9031e) (q (ReplayFast.packedGroup 6 0x6362aa853512d2173467288e082371bf41b683a904fe193c0a282ad0e09008605386fd14e615540a1853500420024022811b027f24844b38b6511bd046e01080a70dfa0e340a2818d03fe0e9c1a689450e3615542ad8535024e37e409f85ff191a22943c084ed1236255c08d88d883ff06a40ff8426831b029c0a280210dfa29cc0a183691e7a0e9c5318a65012a0634004420d8b9a33920c6c5550ab614d40c6802b057219dc23684ad095e13ec30a86f90e46280c4b4418d85521c1209fc91f1f8e2592010c0a70dfa29cc2aa81430a6a10944a2871b07fe0084490896700120d442768e5f0b9a32340058943115a22942c285790fea1e041d983b10d16083405589908043029c37e8a731e06029c37e8a73084a25146ed8535028a06e409f81df069a1bc454f84271a6a0e7418a865f0cee0ac44bb80090bfe086c1ff871b049200842e68c8d1c6a22b445285770fea217c1d98151031a330c1f844259bb62ab4534842500fd3d0e21a843301160cac0ed464f9bb6193a3dbc7550f6e09ca78dc9f71e35038600a80e09d3327dc41d8bd11d32258278dc83b10d214b436c86dd0e963ddc325478f808a03c46ed81450c9f077c03f411b839e173423c871b07fe32341a88e35115a22ac454858d0afa20143fa882510ae205c21b83b30a6614b40e6815301561b7408d878f0f26201c1e186c905fe193a534cddb14d22a7c0ef81451e0701140044e9988f23b0a6edc04b03d6051254fca9f074534d61b4839d084e0c5415b4ce58b12073c71a86d91f51250e4a18009008a1c6c1ff8145037238d2053c0a712a5325612c82450011029e0538970964717fc2288a6d0c45029e05381430a6a2c8c47b86fd0ab6155447788f10b9a13b423c852d13c2229c646894518ee34d2591c0a7028614d437e855b0aaa376c591895712ce1734332886b08f21b243668c9512d61c3c672869511b133961b08eb11a3a25146728906992b30dc1f588d9120e073c1978c949bb7156c29a8ddb0b9a39e4362897d12c2238c746c479039e16245278dc89cf30d847588945191a1b14455897d12c2209423c8dc89bb7156c37e8535186e31dc4a2871b07fe173464688ab104a37247ef81cf1d1933961ff8c8d065e22b445288ab100a26c440c8825086e3cac2e481c31436162c3fb4b2386c20e141c180e701ee04ec0048211164531de1b083d5070a0e0c09d8b2304223f42053c953014e25c23c8c6050d921e047a140a99b2e2bc2053c923028602a405340bf86d23cf463b83a6814f195c2ad8535071a049c37e855511e2259c4b589570b9a11e43328e7910d6236436486cd0f22241c4218577017e251464688ad100a1f8c3fa80a6817f0da409f80be90871c3c2e687f7140a383c44e81c303ae215c50d84d90bc11e462e6870f065e089c0ec8407108614b429986e109ea046c1bb87911316226470a4843844e211441e87e30f8e26c44e382a51f663852054c8f90152210c57cc55512d1297e3918f9c908714d4305c5cd09da3ea44704423884621444f544238772264c52f40a9828602a42118945191a22b440287e30fea155478144238b9a1c8c1ed86fd10862f3c1fb81d88153050c05441d9865e3a62054c535071a049c054894509fa2be2054c6fd06d20f6c3918acb179e108c03f808107ee14d40ec860b0b9a33946ed80a883b31bf41ed8723179e0fdc0ec832f08661fec3fe89f70772271c36d8aba979f0da41df83a506330c6477a41d987b60762421c5550e46241c42180a30b763d4c2d28bce8c1713f41b48723159614d448686fd0ab6028c56285cd09da2574145807f0752042408f813b15ca2f3c41e85770b4a16e44c984fb0966141c37c84510c1625d24f2c2cb0d31076639186fd121e13b42e683690a6a028c5628843051602041d283a913ca0fdc084813b0d9a2b945e7883d107627842bb8993109e229c2f085e50a0e2aec25b81c31b89023678d85e50bc2333404681d89fc310cc21a833503b502fe1eb80be9fbb1c6c1a88a0119a206440ed83ff011610ca10bc2171fb93f7e46f847911ad317621c84b90bd20cd462e4217875a085c1df4f699ed206bc0c24fdd875a0efc18c828a9fb70cbc4844695839e1a527eccdc112d53f5e197843a9fab0f447e9c433086a0cbc0e788cc9fa30f5456080e701ee002269acd3511f526ee2c480db13753d661b48f3d027e0bac09d8f5887f71fc44e683b3076a18041fd8d059a0a0b0a766c0a501c107360e68ecc9f9f0cd464e4fcd837a072c3af4c4b8f62312a7e5c579100d3f2641684e09afb101c6be4dc98b9a37227e2c3550235312e625837691a732344694fc1991a251a781c0a711e102fe08385bb017e063c742c06b0011029e49e83510e360ffc5008af1137a0ecc219822d014d2ffe228885f132608bc5ff4c6b8dfe3a12607cc0f1379081e103843297ff188c5a287a50c02180c6354b4588a2217c4c98bff168917160e185e4828736bc2e281429407173427686c511c625844bc81cf0b12114450185e4953b1c3c78145c592a625c42aa89690ab63cc42aa8bfd0a6a2a7432b8361070a0f544a283ff0b8a042472fc5cd1892278c57245c586c20e141ea83eb1a4a1bfc59189f1050e0a14213825f0352171254ec6ff01ce03dc09d8b23050a0022546c8630c4d223e36289608caf1b144bf41439b5e) (ReplayFast.packedGroup 6 0x14d40108483125223b44a588d50ab63cc44a485cd0236245c3b885cd0b1220346ef893d12aa312455d874d105e20e4419893910761f1c429836307aa372457285e1039a0e0c1fe84d9090e122410d829f1b891dc61fb840d127237841b1872307aa1dc41c183bf01ce03dc4a7c2130011046e4a4894b11da24a44dd80db023620e423c87e312a22e4c0ff894e927b20344aa84ed0b9a16246ef8c49127226ec284893d122d120e06f85350042120c47488f11196100c2c481cf0ab63efc47788e70b9a13b44068e3511f6259e38d8da7128a24f60608c608907037c0108f310ab614d44708a11127a073c57789570b9a353c4b381ff12ca199c67087fb0ffa200c4d3883b13ee217c42b898515763b0c56d81cd0bd2368436b84830462188a577cce11006215c57749b981b6265249ec1cf125a24ac2c485cd09da179471a884f10b6214438b8719107627dc40289931b921d3421c850708f21134686488f93721fda3c6c2550705037e2aa80de8f0b2e6c57b83351e0d1d6e7c2852088e3008c23840df81be25c223dc32f0475037e47c802112a63cc42ad8535126a100c06f847b01e61d6c4b58751115a2014615890707d230941c2838b06ca3bea3adc88f080617344068d4f12fa07fc4bc875b07d21e323adc403101a13b42e68c25070a0d8c1b289451f82002472f87851bbe002c08b86030c02318a386c89f100a30aa23dc6571b0a246a0ffc6fb0cd211ea06fc93508063cc42ad816b0a6a049c0ff837301e60fb4612838507160d34378836306ca251449e8c8d115a20143f78c2b1642269438680df12b51c3677d8e8c83ff25a4201870d07b6251464688ad100a30ac0ff470d8806248c3ad870d1576384c456475b8a6a3a2c4af8f3b080614d43ad89769d1b14d448586670eb53a2e201834f18821ca45fe8f7d080617346a7897a98c30d8c3b8493d87da31841c287fb06c627dc646893c98c30fb4612838507160d940048c2b04a6241a214c1a90851075e0eb87631b8a31842f084b70a0d29b639d873d0d3615dc5368e5a851319643298211051139e610d86229bb718c439d49ef86c627ba6c2c40312d6384c456875083ff0f6c1f7894503fe23f2619c3db128920362e685871bbe1d423c6cd8512211d6e22884ed0b9a1cf439d85770d36377c2838abb106a1b5c7ae447b8c120c8432c8005042230ca047c6b714bd022e045808e81bf13b42e68c8d0f0a22b445288ab0c02264c4128dc908f61fbc06f880d0b0a3f2a06fc4ed01be116428340df872a0e5c13281170eaa1d6c406878d08f6037c6cf4da1872a0e5c08b8e429b1f01ac7d74d858cce1144197822b08661fec3fe89f710be2d1468a86230b0a15e436b8fb69a7711643114d35934e27dc77c4ce588060ffc4934cdb9d7200a428f4cc3858a3bd2409c23506fd00860108a2a847b0d8411e881315d508f6028804501f60e1c11e824f18063ae263bc0c1168d2bae07d83871dca3612409c0e7023e052a285c4790cc2049c276853908a23bac2498225046e2044409883b13262f6c296850b034202945754c4b8a7a257a607c0f5029605246ed80451aaa298a5dac0f900112d96231867909452ab607a8bb494bb2bc43ec898b0fe21ffc7ee40838e1e0cbc54186a514ba08ec44f8407080a201421d808303b52a7e2c98425113e1fda054c3510151266e36d86d7133529a61b086fd13e20e940848263128527e629b89f8940720ec58c8f1a93bb25e421388dc92872e1c29e84791b1d20fe21a87fb0ffa27dc1dc8adb06ed093607a824c8dc70904004468b884a227a30ac227151630aa2ddc97d084f10942134437991a2452213c89f1bad10963f1880507e20326625835501910fc66838fcd086a3f3c21d42b78972260c50d42ad8bfe198c69d42a987aa0e0a126c5b707de307439f42179afa341c38787f70e5a162c2bd86ab1436075c7eb408f811e17a2106c369042d07fe64688ad100a1f8c5008d071afa303c578418d8b96336a0a1cf9b140100860108970814f205c3714021814e050c01089530b9a15542ad86fd0a6a083469281ff047a091c126824f12ce00240c68a03023e237c63b89f1039e16244a283f71d21083637e80e701ee04ec539800883ff15542ad85351a4a091c127818d12d20d842ad86fd0a6a280c63b894512ee323445388e112be1624745418d86c230dc7588e79128a241c4b2896b028310bc64640218aaa156c37e80a7028614d4010813b14e6050448b89511292252c2e685bb08f2046c46a41418aaa14d40a0892112ce13b42e68fa90b76237a0a0c5550ab614d42dd8140827f0394004402192a615540a18535004204fc2aa855b0a6a05060ff860b12d100860a1897b0042155405389690b9a04242ad86fd0a6a2b9442089e1102e229c646894506d205041d282630e0a197c33b89770bfe192c23c895e8283048437e85350212173457289e1114e32344a28ed500fe020441e885f108a201427681410ab60fdc1cf8abb0e9a1c5c38c86cd031a0adc1938c1f12be0f6c23c8f59086e15dc0e1883f09b2286a0c6cabb0dae1c3432f867712ee307c4af84510c3e0f6c4ee40218042254a08dc0db1b4100862aa86fd014e050c29a802106da0e9c1fb811b031a24844b3820d11bd063608d86fd06da0e9c1fb85550ab614d40c681ff9232246c46785cd1d19))) (q (q (ReplayFast.packedGroup 6 0x95e33b86b70496095c237863c867703c419d45bb840a09d226ec5d10b89081e38d8a01040e2bc2236ca59148e00246c38bf088d31c6c78f433b84920114035802b0676363a21bc0cb1a2d0ff657888a119190cee327846d06762cca1b8c7d90ff626545cb843301ba088c199832b13390bde2e686d883d707ac7c980e51db509f62e685371f71093613e865883ff0114078814b9cc604940a540e786c60f441c2838301ce03dc3714047808e25c20f9cefb0715051e45588a901bf209440b805880c30dc437c4047808e254a02cc53d0cca11e472a404780420164474840300c223ec02388851195011e010805911d2100c03088fb008e13f406f812702d61d4445688050fc61fbc0a38abd128a2b4421a8109037207fa0a3c8e7069e0ddc6b68505132a0386102811701c10166030804701be00840a38059126a100c0f987fb13ee1d444c285cd1a6907ce201824d19c2233c07d875103e622b44a287ef15a23bb421a424d924a238c64880fb128a07ce7ea8f2680b3051c030804701be0084126840309ba01644a687fa80b3037c03081470042011c126840309ba1c3c0b58c2b00b2251466884331afa0cd40f982f707d21e144c342f786ae100c21b85cd0ef622b436987a10f921fbc3fa826515a20ec41d9811707f907ce2018adf12a2243202cc70f157a23f43a888a5136201641eb80f503e6147428f85770b6a168c75e872b0e4a0b2c34d8949001201ac01482f683e701641eb80f50dee1bbc27b84f909520024234806b09660b2c1e2888b03e60bc434d80291ee61caa26ec925130a173455e826d0da62512126c93712261c3c55e8ce51e9222b44528805136230ac2198d7d1a0e23fc19a8ddd1e0e24c20a3c0610042051c2ef8403004201840a385df008e13f406f8127049a1fec3fe89a7077235b42828dab04ca2fdc4ee84dd145216ea126cce1049a238a2efc937084e23420a3c0211422051a254c05907ae1bdc37784f709f200241df8469059612ca0a3c04701ea05ac03084fd01be0084093814709521fec3fe89a7077235b4282826509bb0d3c1bb8995045a3b32254c24d12fd0ff60ac84a90585093621985df0869051e49b870f0ea2173445688a503b220144d884331afa341c397872d066a15dc2c5857b1e0e147429186ab126213dc33f8f8480c3008412688e90806011c06f814711ce19ac4a28c9100c2232a0a3c5cd11d2100c0a388cb039e338450b87fb0ffa200c4d389f70772215c6b68abb0e9a045c08c87170e320c345cb8995040a00543ac899d1042163426e85e6828f23a41a7840301ea38842db8a13128a1c6c64688ad100a1fbc3fa8a011ada0ecc0dc810902a2051c0c48187003a024c038c3ef099e01c2126c04701be00841fe8a51128a339412687571922233c07d83eb15220e2c4ff8efa8eaf323464888ad119a201430c424d928a2ab437b84f717aa10dc45688050c3223f43ab824c95bf09b42e686d294a3248c335c0fb18c10ff602380df004224f433589450806384c1fe466b9426100c33588e1039e338450b8e130ff61ff4134826d10b622b44d383b91ada26540608a510a3a15dc2e6874b0e9a179c38b871902322692528c3d90e461bdc27b84f9161e1dc2457c3d90e461bdc27b84f90ee23d9416588af0e7d1dc61df8771078919ae1a78403188223347e981cf0ff6173469a883f121a086c7b6866b08fa259a4fcc4cd0d812696367881f10f613743b14061955a16dc3778060910b073c44249678cd2182437d828918de1abc63a4047808e254a48bcdb310d91b662c481cf1c6a1b644b347858dd61c1a023c8f9008e1e1449e4885886a1ff44d88dd68f0b25a420188848ee306bc0b3442981ee3312023c8e1127a100c023842912d61d444b58403115a229440287ef136230ac4838e13123603cc55e83e9128a26946be878512c910a62e68047127a100c06f84290ee2245c4c2c97d12a31bec3834771880609b43698945157a248a369c71b13ce27a43a54429885225fa243c7e7077236aa23bc0dd08b21b4a214c4031c2622b45e84047808e25a21fec8ad1919011e2e6893d0806037c02389450e361d2c45688050fde186456881091c260ff449180f3071630941c2814b06ca006c00443fd87da0fbc47e41ff81e60522023c93d008e1dc449141c388fa07fa023c0df0042254429b840307fa041c0c28009001603c42148481008e070c427897b134e20ec4fb8f5710b2372423b874c885325dc79d895f17fe1ff43f38486830b1c8c1ed80e506e205746b983c505960b142148185031201b47bf495187b61c8c1fe8107199e095c2dc85a5001225261b8815d1d0e12ca1fec40303b2243a023c72307b6011c2bb873f07fa1aec359815f0965011e02380f11aee179212bc72307b6333c2d285b900d6095c59384b2927b008449a49298e460f6c16582e51f161cfa48bc58717a23a8c45248ed84da2b7a3ebc26d13cd0cde03b87d7066d2216670880310ae17344fc488181b6220421a480d94a200a4251477181e63182244c2311a75121e1a784031ada042408c8149110a3682241c585103d070e2018bf70fce1fb44d387e91326215c3fd88a70b9a070a1fec0f11d49075e04485ea83871d2c3a686d90e2e1c643668c5d0386075a06fc55501bd0a7e1368b8681bf037c4b8411b866a072c21c40df81be) (ReplayFast.packedGroup 6 0xfa0c6c3ed07aa25141ff81d5086a1fec4fb88d282a31624068803f83aa151401f40118a5207542a285dd031a075c1fb840307fe25147558151042603442c484c102e60cbc3d587a90f3220cc42881350022143a12fcac10162184a109c3630e460efc7558c610162184c69482130705075e0ea854504be03442c4803f99c2075c01f425f83aa097c4ed894484bf31840608c7f18c203042a2893518e2009421c88f900e6097a21cca590bd6002212fc0c10e460b5c0ea854511f20cbc21c87ff007e1e642bb812f0e7e04241b186fd18e20ea4012821104be002435786b502ca12ca01fc80310ae07542a284dd007d11a65ca84e10db63a520c6c5dd004206341fb840307fe251439183631d560efc234816b18c202c4309810511fe094c1c1446986c61c8c1df8eab08d202c430988ff181a34a2309cc71004a253a234c3631582184c1c4407383aa01cc19a8b2a831b14a42ee818d08d21b2e5588cf48ce7315449a44698aee05d20ebc7ff10061e6442b81d7026906360c6894503aa151423445eb81d6238226ec5d109ba38d4428899317310636339854508da213c42889f713262e6455d403f8a8a17ac0c687fb0ffa1ffc4fb89930f32151409a850f19b200fa339c3631381184e47f892911a113866a88b94898310ec4db817282eb1cf43918900807f122c01f406390b6201467a403f89c220ac41488070ef21c5c681400d801a1dba008c011007d004e06887970f321ea44c987ff02ea143c21d84351a0e340400984c1065e018a2eec27d124502261858648807f151428785eb026a022466c848b09c200fc3b9882c84fb254c13e896881231c4430940658e1e0754701837f0eee32740698d01066a00d43fd87fd1002282c4fb89b10fee38542c587110d0201943a385dd012119ae4c588991e0d197611782270d5509f613e89708c87164c44745998e1e1f644c589f70ffe22643a484351a0e340457487f703821dec26186810afe201a13ec27d0c8639342a281d518be25142cc83f7080624dc37e8369074e04247af86598f2a20ec7ec46578d962082327c02f0269190e01088c10c7b1b14464427d84fa25a2305c115122d0f0e40188570ff627dc25c83c30bc9179e4d3848488470cbc1138a8b086109f64b8852903aa317c4a2842307b609f447044238a52075462f89450e46151406b8ea70845171649a890f094b1c8c25283691f0e057c7b3459983aa035c21a8dad0ff61b6c55742b38ce20a0415945298042231a252c5b90d761cfa241c72315650f0e6e1859910961d7438b874b0e92174436583c288df3274340874888db15146f7437181e61e7219dc6ef0e4e1c943ad42f788c62ebc611851e84f329c45cb424d8ce2184412642578072390a0f5c65d1641077e3528dd281c31c3c20189a713ee0384436852917a1061637a838681bb1c3c1a78ae708061e4407087d90ff6224c5cb899501ba2ba43fb8015019615fc2c88239173e08143c387ef0a0903861a78403134e27dc4e686430a09037620184351e86064c66689e91ad9029e2ff80a6804325c44a980dd008e0084038c0fb0aaa26bc37586e915560732010c92301ba011c0388021080603844428aab0aaa23844d7870b01ea1ba477186771d71038679b855512fa2aac2e6840312c214f407089171d32238c08487fb01ea2bec0a44021808e03740388f370aaa008449989af15561ba42e689370e1e24ac29e84790d2a234407a851d0aee3af43fb867f1126210c2028e9880e30374023802100e2155479b81eb030a248c0e786eb135d073e07d8aeb09f207361c3824f1f5901c606e80470042155479b81eb030a24d4201834f00e223840e78ce1142e1fec3fe8803134e27dc1dc88571ada173455d81170e2e1c6441f8995040a036462584b9132101c62aa80f5155a38842db81cd09f23084092807903be398c0c48187008a01c20e6c55501ea2ab454d81490de61bdc37484f9008a06e43278a07001210d413c82af04321fec15d82cd0fe22b744a241858aaa014433d8ba1094a117c0c240e18806245c08c85cd039903760238aab04ae252c010892d080603744b5804701c2246c3a888a5136211b44ab8a9d11b20fa44838a830a2e2592070c25712960084496840301ba25ac093834f110a1d4445687e30fde26541bb839501c235b2103c2071131095e06e8656840f21844198db90a0d07fe523800881bb03744b441eb8ce629fa0e6c1cf19c2285c3fd880313ee215c55d874d039a1c5c18682b6830b13a403d80a11d263d6a06ec9530a6e24f420180dd039e220417b892281bb061449e81eb01ba30cc30541eb92460fb447040dd88060d3c06e41858a6e011c236893d080606140e788811245061649e80470042095c491893d08060d3c3058207008e29ac23f893d00420614028867b1742129426281eb09d106160c2847d06750616394890f13aa06140ff800884af248c201834f04ae081e4a280dd922e323408b88ad100a1f8c3fa89bd01ba081a12bcf310ab60cec12b88e08677100c48b8119022e0cec1b88403122e04642e684ed134e20ec4fb85051b922aec3a682630e2e1c64363830d0c8a196c4d2895d12ea11442418e768677100c48b8119022e2ff41b884030b9a269c41d89f70a0a37243a6864512f5095e20189170212156c394890f13aa061412b833b0011)) (q (ReplayFast.packedGroup 6 0x65c4a282130e1a1cbc3fd857f1a0e34046698a1a832f0d8c1e9810706bd05ee201870f0e5a374c25a8893113207040e8832d134e27dc43087630ef613843a4887b08b208c436786850c49004e27e85af196e25dc4af8f3b0a8e114432c890f1a3a23840e38593002634ca079c8f90e1e00442ed88c70ab203cc4918a9f11c207bc26081970e5e15dc37a808391c2248c47c897702fa020c487878d14ba25141eb817b0312063c0ae8e84832f224c44f89f7100a065c5e844c18df60fdc1ff8403128a24d41b483a5074e0a1c1428121023e01fc7ca800881e700442ac870f0df618fc37a8709196e25dc32f895f08a2196448780e7128a0ffc26089350bba1a8c34e870d112627444708cff01e60dc4523801b0dc51c361ab870f134e1fc44fb8b9b07661d245e88567103d1776387872d1636224c44c89a710c2279c14986268b5f1bec5148b43051b0a345fe459f886a341c6808f8c88df035c387872f159e227c3fe84698fc6340461f8ce716210d7e66f8bbf04a600240ae84691d9606240368069156e1c9c1af44698b3e16bc1afc9490e4a12ca051c97f014623e205fc8e507d23094234838307160d9466e40a3817e1f144bd8935080609b4237864311c2028c30b8191128a279c1fc83570fce269c2c8857f0fe626c43fd8c2b0e1e0ec47b88ae883230d8c1e98383070a309473685dc8147100c4bd846f0c862384136870f12ee1eac2ff890f19fe028c4a289e707f20d5c10987e7134e16442bf87f306be1fec3878ae903221e9a051cc2506c6028c1c185dd070911be13684030e1e00442ed88c708de251436989e707f2269c2c9852b8ff6065a237cabd01ce2384487870d13a1065e6838435032e3f82229c4030ff6269c4348d35154614ac62d425f86c6097a05fc8f912f61e1437e801112fe1ea449187c90c2e2d0c4af8665017e251465a83ff0b3102fe2a38bc10afe164401d8a9f11c2035c38783690f26243c05180bf021204c43ca87970f3227dc1dc89b11ad21ffc1bc8ae908a63404355888d08dd1f2649180d70e1e3d1c4bb817d06fe262c18e85990ffe226434e86a3080a101c6808e2b0e5d1ea638786fd0f5225141ff864311c23474487832f18561eac3ff8d2d0f321f0c4af85470cca32f2321c1c70c851ea609386fd09fa1ea4487832f0f5634b44af85470cca00ec64b889f13a223843ddc3d318e239b45608c250bb91eae7a38dd112ed1ea637e8d1d07a231c456080250482041405780be8f3b0da43ce825f119a0f4c67d479d91ba242c1e980a31d5a2b023c9c32f0c2a089c1fb837f074a2d443ef478d91c2231c06080f101ca0dfc00487d91316041c3f887ff1fba25123c2c0110eef1bf43b9c7070ebb1564463475b9bce0ad23a6ceef04360f541c3874d128903ce0f780f3029d1d5e33d8d7b00a21bac53e8ee68e9b030438d835710fd1c6654186a51132218451b46d78096053a139c5ff08f213b41c6886913ee273438c8c471d6a0d4c3c987bb04e5193e36b88690c9e280a3a1c8690bfe311c5c789cc8e3313b41c6883b140627345ed85d71f891bd62ac8a288db329ac4bd46898ab2196e514897a8cb32a0c352822b1519195e4bb88e108a2164c68d89d08c9f1d0c323463d8d46300218bc4ed0a723b0205cc2810ce21bf4535828d0cb60c5c05c8bb11431184e3388a6b051a211a2f5c9ef007e318405985dd804a00222c2c4ed180214e479445798cc23832294c8eb07a6232a26ec5ff0cc6322a0fccbeb009607e40a744c19e020042236c6ff16e111a66c38efd11c90dd6641843486b707443bd42a9934e27dc4f38ccb0e91084e4498213134e09944f3421386ae1c3c449889f134e1fc44fb880515a22e6c2058add07662f443a48d0101561a242b38374802300444b8420786ae25120a8cc7d0f2d018e66a87ec807f0d8c1544011885a13f400882130042232413e8207007e0d8c1b08ce508d224da01fc42d09fa00441098021119200fc4a283ff0a5233d201fc42d09fa0044109803f11f6008413e820711920d6c471806302a10d6e1e98ea880c7084c21684fd002209f41038021119215141fb8403126e1bf41d383a50212130447180d10cb22d3a01fc42d004213f4008827d040e084c4648063128a00fc47184dd12220fa41ad846c89bb137461585298ff627dc7e0446d87d232e41c1435b984a0d94039ccc70011018e21684fd002209f410382130042232426e854503aa0d8c03185890af2161447183d3098230941c18385004a0304004807313aa24441978d1f165a0d6c08489370dfa3cf2031c42d09fa09f400882070426008446484dd00c610b427e80110426008423688c889bb0fdc1ff8403128e24dc1b186fd074e0e9408484c111c603442c48b4f1a8a11b2260c36307a632ec1c1425f87a21e32109c42d09fa097c10985871d462142181c2ff060638ca234c5cd110e305c21cc9e315b50d6e2a287fb0ffe0d6c3cc80d50c9d0d6e4fb89a7172a11a436d835b06b21d243ac865684bf0044010863c840f081c01088b507fe2514201891306d21bf41fb8545074e042412f884f1076370212fc9250427173471d4207924a161c3878021116a07542a28f1e83af1144103872a831b25141b0872307aa3aac12f83be802325c42ee85290a8a075400883d5128a1c6c1ff8e8f031900fe2c480d107fe) (ReplayFast.packedGroup 6 0x11e405d871b0c9e25144178c7718c102ee27684510dfa17fc05d80b90182217473c8d2483d70044009802d146a257c27680110eee19842288539126a248c46387730ab23bac375874c839702ec327882e817713b45a3882f017311e441d8bcd0e85028e3f1837e805b004c00880a312fe25dc491802d024e02ec4bd80b901b902ee05d80dd88de24d205dc5ff00260a4400881bd0176257c2a3866108a21c4c2348ae1086e1f7c4c58997113228dc76b8f610c4500b6387897700260044463855914d625ec2ff80dd126a06f40e5895f128a13b423c85390a160d4432b87af005a07bc6e340dd8022004c14885db01b9072e0098011118e1564535897b05220e3437e8ed5037a2a640f3895f0cbe14e42858273005a20bc1af41bd8aae2a820bac1c106b505461a78c3e819714e45a340a380260a4400880a312fe25dc065894507fe190c0a88a830176227c4bd88050c26334c13a893482a3238467f8ea881772a0c44989a7107627dc05d40cb92ee004c14880111ad6243c5418bd91126269c41d89f7017625ec30989351ba6070413a40bb8e1e004c008871912be155c55089350a760454201839b17b619143a440a380260a4400884fd0146251438d83ff12fe25dc46385590eae29ac4af897b0e32243c123837111c234442c98893113e223c4fb8805039606f475a83370865028e27e80a30aae1d5c46340a39ad61d74535897f12be25dc4bd8719121d004e00988f880b71c8c1ec8a5f051a1acc260873c8027004402d8d2f0022016c00980bb0aae08a43948f470146032c4a2871b07fe0d4465a89770fb21f7c11787f1132e2b744bd83bb0bfe1a0c05484890c4613bc2788457104e12ac3b08873057e1ab2065c0110026028c05d80d706e6016c2ab8229090625dc4bd817d11c22c440e387df132e320434d8a5f193e243a051c0130022016c051894507fe1c6c0088557045225dc515897b126a17fc1ab8b2119621f9a05dc01100b634bc009801100b6155c1148175128a0ffc05d835112ee08bc57888c712f61f6478089a7164224d205dc9450aae248c4bb80cb017605420bac483014625dc0ba88e1045e036c1bf87df132e243c4bd8db714bd05d6470822701b60dfc3ef8767044e0cbc463897b1e022c5c49a4151921e231c38386eb07062a1c5238efa8197032c1f5890e819725144bb80bb865e0ffc11588c71e021c1c49a86fb06ae07ac4bd40a38e46120c051873d0e763cb42ce815102ea02ec36086930195054616b86c10d26248c065c363078a1dc4001800701623b7a051c3d51245016e4af80cb0022004c051803b0a8e035c093872909fa054413c894506a22eec0dc81c711c216c402d42798906023c470803b0a8e0b74704415189fa37da051c0cb0022004c051892312be0544149894504f223842d8834308ef1d04218c72119250a4e3918d8a82a30fb41ea894504f22382051c95f1e76032c00980110146248c4bb815100250a362d686bb0e810546228803b002205444a2828d11c216c41f683430e821c8434d8ef7065e08ac5ad8c26851b100c0e380d11a661e543cb8799134e264c42f87ff13ce32b4149843082a3151c39183d509061cf4470857701a2054469942799a66076e594842a814725dc49180a31269031e1fb8ce50e460d8c75583bf0e7a1cec79685711619028e37e8f3b024e176c49f83610cfa3e040ed86fd0a8e028c4878d1d11c203446998831168d028e228803b0a8e0cbc1158c270146325c3e087ff103620e44338b490862125c69386230c4e074425d84e3018e180c51141db8dfa0d841fb83ff074a251432885ea8237121c5fb40cb8022004c27e811b0196185c0ed88c71e0224d44bd8403069e2fdc3f383b9132a271c06d8cd7121e23842d883ef0e81076e1468a288197257c4638f011e760dcc2ed893512ee05f4201834f08a236ac13c8ad90fb21f7c36e86030c02269c3f889971ada141472d82690d36032c4878a5f128a0ec41d982c301561f2c3ac853908ed032e1348dab13161ffc3ef87670fc21da4228832f0d4e309c21880330072064c72181db1436032c2c0850c896b36ac3ec89a70a0a09a42018f2f0e961d2419a81a11871046e00984fd0f0a12d40e188c712be24d420180110ab2248c4bd8b3d0cca09b438586eb0dca15fc5ea894508f2238438d835713ce1b4c6b087e7134e1b2436687f313261fec1d98435023605b42c2457f807e0f546ed44b58022231c25a84e18df62cf20bac8fd075e1c8c52f81751e5a1acc26044838b62120a260c59d096512d633e8a8488df100c62c4469907220cc3f18899187e2c445748a831bca0d4c1aa82370471037627680dc86bf31dc0a743599126227c4fb880517a2340468385d70ebd0c0e38787dd0e5e1b7c44c88610c4509d608a84030e1e08ec54183030666224c3af89a70f722e2c1cd835904e9084e351869d1a1905ee1b483a5179e0ef43928cc31ae1004e009897e81e7070467c40a38f321f0c6444013814623e40798013124605ec2cc8c3f16220d4c10d817d045a31d434d8ae9113e20142cf417b9246035c47c8405080e11bc2c8857f02f619a41098839113e2ba434d8eaf1525084e402846882f7248c47c897702fa2c444c587ff1132340456440138c7e004427e8013126a16bc201864311c21c3c008897702f62f64351869d121e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c503865f12be11e40cc8039121e0dc44e98239128a0a7418c86f304ae35fc358863b08d600242bf828305921b5434c429d885a08e460e82eb01820c9c63c89bc8473274c1b481f9053a08e436883230d2e184c1d343718e1e169a18cc81d1aaa08e2175c9d30dda1bbc60e881d0a3603d4004862f0c660fcc2bf831905e50a764e9836903f208e437982570d62279212bc4f71f0a148c07c800906e212ca11cc51b0c561be20fcc6ef0e4a1c9c0f7cf850a3500e61978c2b044e076426087fd0ffe174c2eb86c90d9a26c43e18ae9054a1aa401c8a1a8333197c216863f00420fdc1ff894506d20e9c1d28121023e098c18c81e7121e184c1e3819883cf0cbc113829d0f7e1f0443483b90c961b7c1bb41998a3a146c07a84670c5639c458a416f93e61d22073c3f707fe0e941b48914806700cc4bb4041869e16a44e3899519ae030407340338082231c342842d00421004019897f010716a451a852b0e0d00ce02388c70d0a248c020842d0042020c703803309c223da08ec7d903722d72019c42d080210b4010811d128a339438d8351045e2bc43ec87f107620ecc4d387df0ece25fc49a897b0b5221644368b9b16f20994055819912be3cec070860100660a9419783351a0900ce0198256823b10b4010822f12fe24d44bd85a90e46284c201834f1b562de44c7873d11c21f643ef895f1e761a6c1ec89a70fa6265c487886d00ba396c08c84551b41020e02388c70d0a248c703808311f1038605484eb1cc1020e508811b126901064bb8047118e1a1449180411e6e25ec216870f0802020c49a8403069e03843ec87fb1126265470284350fee030437481b902de15dc2918df1029223840098c21030d020e216802105221c3c2ed84fd071a1bf40de8a9912be197c041811d128a079c57487f71bca1a8c2bb81f911c2165c0f780f5181e157c2918b310026061a0fcc70f03ce1fdc2bb8ae90d46379454183510bfe385c41087b903f2217476b82eb044a08e46ab815518221e1a175c85d0fb22f4c31180c11ec507e63f8886913ee0ec45c38eb51d6d079e1a885ff112622643f8886913ee273443083b1170e3ad427a8ed704121eda08ec42d0042020c76a81e7023a07e4541890f1836002402280f9029d07e623c85ff0e1e224c44c886913ee21845c386471d6a2f4413186c90bae174c17580811436113c30f408387ee0ffc59b894506d20e9c0fc811f176901064bb8047118e1a1434588f9124610b4010840112f612d437d8935196e3cec02086ad11c216ac04146ad845e1c3c212889f115a2ba470b87490d46379468940838bb623840f7808280830fdc1ff894506d20e9c1d28121023e0a14143800903ce01fc07c80408d17011c4638923085a100447c8e230c8b28ac49a45a78aee16ac397868b11c10f1e2cd85a70b562c242598725078d184e37986ef09522c52295c6e90dca2a2225ac70f080636ac70987d9113e22b44d38de5096a21b2229c011123510062ac802087f30d3c38787d911262e5c7028ae904363daa14dc53d02db1014332847910d605b4364858b0c2508f607680ff001105b623c886b0a161b246f98f2b16c23842073cc1d131d01c645688a5100a26c470884011e71011e4638685008e01c447c4047918e1a14216829101ce011c07d897f167a1ba450740e78522231c2168047118e1a142ed80e712f61bec4d740e7918e1a1407d8555047a2844073893502da3774487416d84da0cbc3228433128a1fec3ff8363134e1f0c1c38aa3043604245f7829a81cf18fc3878291118e08f47a387ab126a25dc073845304da251421a89e707f20d5c29587e702da1fcc1d94685802225a2341c03f18c203bc6c34659870e3a845e441478ea217340a3423d8022231c21689690aaa08f478080468caf130c3d346518cc617fc31188630e5d193e3318dd081cf039c487464586ae2dec30c452b86ae09b459084cf134e14aa30fc6a30c3d06361fb83ff0319190e1fb8ce51d560d8c39183d5007e31841df80250162253a0f1c1e3031d184e29e884281230cac04845eb8e2e1e422eec543168917163308b228b5f1bfc7d042eb86d20baa2cfc5371375166629b8dc8890f1bfc243459198b2392a2c2c53f1c6d15fe1b58efe8a1715ec707450587b61712267c40d0da513061978a2c851f094414744a587b6129225dc66311d9125e37f8fa2890f0dac7c0447186d22b2a237c7231f0d11a633a8980886f07dc6da43718c1a2cd2126c6fb04990d7e37f8f9886b7185c7aa42ef87c2296215ac7231e490a4e53e82ee84eb0d94609402d87be36c2009c4cf08e1004613a8013005a19dc0088a85118e11bc009802d04f337ec49a4275802600b40088923039728d428b418595e62b4206ec677049e0ad43ad8185139d02ee1278c70805b25dc13a80bb005a004c0e580dd118e2aac4af41cb8022004c0de895e805b00b405d845104f235a441e81cb051b34c449a41cb817600b413c80d70a8e198437e847903962d1a13cc4510cc2004446385590e0e13b429c8eeb1dde08d413c89450e360d4443f890f01b632aa13cc3d9121d02ee05d8275802607ae6d7897a817700b405d81ea84e70fb41a140bb8026004405d8a3512bd02ee05d8923126a04546988b03108a086c3f7803f15a2251205dc011002606f44af86fd0e0e14d4382865f1246) (q (ReplayFast.packedGroup 6 0x84c29689591e0a173421387fd1e1634046838d7d098114b6117870f004214b44b88cf51e0a1ff2296c021007608bc2a08e090cce076c387897103aa2da419a85cd140a15ec294c22f0a5237ca11cc03b045e1504704870f047207542e68a050af6199c117803b03aa2da419a8405080e076c50d852980ca1a7418e44c18cd6019211cc541047225ba109c21312bd0fee7998425066a227c70b8df284271a142a685db00e208bc1c6870f004213f40ed8fb50076199c294852b098218fc1b8890f11c2000410981e3128a0d440a180e115e207040e883fa83c70f5c08380e70dde13e4562800901fe01ac0f144c1898200821fdc6010c061f642cb856507f5130627e85db098114ae0e380cf151610d2294c02100761c3c7da854d045e0fdc1ff894506e2243c2a08e0911c2138608384a901cf039c28e44c18a8208e44bd407180e225fa0ccc1991b66394a25ac32f16d1128637e8b3f0d0901c6038897688cf36cc4f18dba804f009c74e43f38b9215ec52743c78bd2215424a416d8b562854073c027017f03b40044071817e01c4342802101ce0504196827102da14d44a88f6e865b23cc47483238b9a2b520a0c8f90a9a1b62073c02101ce0504477891912b20c0e29f816c828300842a0814102da09c6489891d030b100c08a8acc82db00840b6827119060754754892f07a6208c08a8945030a2a0a138c30314f609c2181c40319ca23441b182c987a6261a138c92f11b6077c4118ea884df100c442414191e607540a040e792be198407381b9038e248c2a6826f065a238437b84f90202361c1c3426f8a9a232c2a08479020216ac71785230bf617d4275844b09ae171c5e540e78cc20c0c49a8031006e150408a84790806374c6af84350d461a74137827101cd050633088e90a82045423c84031ba6357c6f484350d461a741378271006200dc073c7fb1076175205fc685017e24641b0870f004237544ac85cd0a7e1a5478588d707fe261c1e98944817f1bf4038868500420b246ea85410646050405f891d11ce173414080e71e1502fe1b08daf11e6232c05f8987150614a464788928283248446f896f06c2261c1e983e9128a05044864323864636bc73d88f2864739ec4b742c98e1e00843308dd50a820b24191891d08f2173443581d50a1628145018f0b0d92162c3fd884f1be6022c72743238cc217fc19185cd14d20fdc78543238646236c05481011c150b26010854102db39ec4b8407192be05b40108685059201c2196c9231c5e2382038c03b0e1e0cb41e38071043608ac1f9819912e10fce489892f11a223fc2e68101177e339478540718076199c49a807112e10f1e196854d007624d449188e10606100c08085ab037211ec2918cff0026063a196c03b038e0c0e49a8403022a15046f442c982da1a1418189230dfa008409383610592086c692810301de04046438009050a237a164c361004237541648021130e0f4c4a283ff08f629ec41142c98a82199c01d8c8311b62da416485cd065a0cd40848f0b0266101c3cb89b11e0d0c0e010803b0a82248c1818021024e086c11580471a4a243408180ef090e0022181c1c70cce00ec164810906050b2637e836113e20ea41fb8263086a2684150416d80421c3c342816d059224ac201811515461f9c4d387e913621fec453872d1bca0c666808d070c7a2f42164c0210e1e193c1648e3f122623fc468829b02020fa413a892f0a9a28545d684f91df50b261e382c882db1c3c32780210d0a1bf418c821b02da2464482836118e21e0c59f83d111ae3ef44ac4303838e1c3c6f48bbd02660cd43cb89b106061cb20b6c0210d0a0c64387864f1baa15041f983230b9a05b478543f380420f1e38784790a82088411881c7078e1cb46f28e170c3a1a8c4108d5710de1d640878530878f224c44f8869100a326c5c343198e1e193c6ea83c7123224144ac83610b9a14fc34a831911ad0f1e01d870f0c9e198c2a082c908f20c8c0ea85cd10d6142c5b48f0b140a1b242c583351be50c8e48e88db10460d844c3429b853629ea18cc3e9130d0c0e6f28e170d4637ca175c56109e614b2164c4790a8200ec33185ff038e2da419683350592160c2ca82eb0f2a1efc6ac81330542099c6a942eb90d227dc32386c9180237cc5e842c9838e150401d870f0ca21fdc22a8893113e21a4402876b170e0fc4099826719490a76201859085071a8c10940b98e1e1f743fb86e10172224a13bce2309690006333822f0fba0c0c3fb835306aa115444f8001100a1f1c3de8d0704ed095e701888d1b2d08e6117866703b600ec70482130caa1a7423c82390b2e1584296884513c220143f188a71a02380c64e8bd08473199c11783030fba1fdc1a9835511263b1c41d8b3884271b847c187dd0d3a158c2cb41db8cce113c351889a80e3100c0ea870f00e23c2c6e98b690e92172c1094199880604542c240c98d4a3462054c6a51ccd011e01081c718e234941e880c1128a076c09a40398e1e109444f88ad15d21cbc70b874909861a0441080c913161ffc61586aa80671c6c0544021885a231c01980390cee2a1401040398066231c01c842d0d12008201cc047118e1a140198923085a008420080391c0e23e430b8041926a100c5fb87e70772010201cc97f11f2011c46386850066248c25089230c7e10b401084010dfa) (ReplayFast.packedGroup 6 0x38e4ac896f03b600ec332847910362114438889f09262ba43fb84bf05d6165c34086050c8d02e673d895911e6018601d813480ab1bf423e80550cd218241af86530d8e01840f3870f038e27f2030c3690a6a13f438783f7017208040ea806102ea2464473803b0b9a32cc45688ab0ed6215c73981330bd20304052810909be32743c580e3001628cc00440618a6a233c465825f13e2018446640b982d6093405c406182120182126c70f0b9a32cc51289c880ab0154126816b03cd093602a8535190606720f3ca7b0401067621a87fb0ffe1e643e1894d11e6256448e803b04be3f6c6a040558a6a01540b5820103aa05d448c88e7124200ec33285cd08f221ac1f983c70d921364141417586d20b2202ac3f706d214d430b816d0402233c465879d065e01520b6c3f71cf602e202acc830dfa015421d81090ff627c41d6883b10d2246449082630b9a016205cc91d11e627c412f8109121201861978055990610ec5de87fd007626c44ac8dd711ad011e37d824d18de00243928060807300043428039008e00842a6867700aa02e41a7876d07f102e62a68677153224d202ac54d0cee2a645084039808e1a142a68001004201544a280b9025200e447c88e11f62243c23e86090cd2153437e835f18de05b435884f91afe31d2094c1c7019e2a5201cc54d07fe185c47c897b12be00e447081590cca11e4094415986a20ffc38787fb0ffa1fc44fb83b913620ecc5e889bd15d22a040ce8567018a195a094c54100760ffc683843519a606e40ba87a102b22f4445688ab0fc620944de81290a6505662a083510e1e171c2e98dd909ae1254408881b0fe21f8c1d989bd018a056202ac0470d0a15340008055017328a425388f880ab1534514854d004223e44bd895f007619942a08479026a078c113832f03ce09ac26040478d0a15340008021085a011c33b8a990172251467280551226153461e89a70fd21fec453842b086a2f4446781b90b8e37fa02ac54d0cee2a6409380dd049e098c5d58e1d020603bc0808d910dce1bac31c83830a3200241fa82ed154a2f1402a809d0be6171c2678934817302e4491406189f2018205cc54d0cee2a6409380dd049e0d8c13183870182040449a895f11c2100c2a08115038e28741cd40478d0a1534000802101722514023825511ce28a40fc892084ab23e41ff854d0e1e095c37d86690c1224d415487fb185610ac48788e104aa38a20fcc4991269011e05c86850a9a248c47c80011532197c4a2802103f2243c69f825511c200844af803b0a82011a0fcc6fd065e18643ff895f0f321f0c01d8541191102e63428001004202e449182a311f2153437d86690c1207e43878935121e100c19784330ff627dc3a486c708fa194a0fcc36304aa2ad431c85130a3207e437c42a391f2095e4af823990fa25ea05cc6850002248c010854d0dfa0da454c825f0cbe23e411c82631e7a0e9408483f712be02e4487803b038e30ac1978b630ffe086c3cc8e251a4908e60108c9904be02e448781c7065e0a8c21d4201923a1eec46d41db900a1f8c6808c9d02f7380c3d880c50efd04d60e380cf1c122eec09a822d07e102e6491819111c1024605a817a80e3033c4514001800225fa006ca830666227c784875e800301c434280210002003411c895b0042150447a870f0dfa37544b681d50b9a29ec50283f707fe101c202858b0af625141b4846d074e25d408484790a66211441e883b100a26c44278e4f012202a60458336801b01c4010800d0abe02a4495832312b102a60ed85410e1e100c2038405125e07542e68a050b1615ec0548237044a158a054c0b9063a095a006c00100e21c3c01086850dfa128405488ef12b2075429f85cd14f628141fb83ff080e10142c5894506d211b41d3895d021217fc00689b11e0a3b246f28237044a22346ab8780801b07543fe879710a2393c099812f01160032054c021015208dc1128213004215041ff894506d2101420383f70e1e15fc10081d50b9a28142c5857b0ac7158c6f2869d113e227450587e310ae022c6fe457f8e1e11e4330897103aa1734285886b140a1b242c58563904237cc4468759006e03145dd40a9804202a4109ca7b12e102a601083ff128a0da41fb85410152080405c8256840323cc236896e817307443878f050b9a137c53c40a98cc217fc05483f706d2150437e84fd024e10b418e88f31212084c59b8e0901720e9c46d8577016a0f5c11e8200863b198423c870f03aa3c142e6886b0a16214425c85e90d920a0e26f8df284af1014203870f193a01dc70188790fb2262c4fb889915d2379435186cf16ed078e48788e10b56078a109c6610bfe02a420284070e1e00c401b8337193a3ccc701825705060c72000c0710d0a00841098001047324c47868a7b0b21000627e85630abe00040edca7b0b2224ba000c03b045e150470481db080608e4497863f00ca00042bd852c8ac709dc495455f9422176c2c889348427084c4bb452d8b9a1c3c3ec898b13ee226426dccb31f861a04574421f8e1e11e4332821f045a150401d84351bd21fec3fe87ff022627dc1dc89b1102a1d243a58eb51bfa2ba424a86c90ba6136c32e43358e1e10d441f89fd16d21ff42eb86cd066a0ee4701875e87e31e6444687ff07e113065b482a501e61f041dc8e02842701c43878021045e))) (q (q (ReplayFast.packedGroup 6 0x4546b740618d260f1202dce6d19bd010601880010042018402d894511f2010436589708083023c342854d0b5202444c786af1452185c491897b19e2010427b86fd0a3618bc38140918dde1c7c39081ee811f05b43428dd5026a05044af405b91f2016c047895f012205d43918617124625c42e6811d044e066208ec4fd0e46185c394811d0333243c1ec8f50823b07547eb8a090a56137c1e140918e46120c4c7872912462384048835a80b70f541b1895f08fa049c342805b12ce08e2030c03100020084030811d1289063613e891a826708bc578411d82660474491897102fa07540a1411d82661a142d4854d0e36248c0be8143023a2bc2099c95f026605b6342815982b20fb40808ac10ce625c20acc9711f7623820a0c8f9126a238401d8541022a071c3f28ad082671a1409a8dd50266232c61d88e8826b153413986ef1c5d04ce6ea8541007624d44708115038e37a2063c01112c502e60678b8080c31a140308a1302fa248c29588e08123071c067842280c3257c39183d50d0a3624093836300b624d40ba897111f200ec08a819880b71bf46388ac1190e08447d54031800200841ff8403128a00c413c802100020ffc4a28403126a0fdc018805b011e248c39181270dfa0da4099809102ea23e4030895e812315344c787030d6a1abc31489df0965023e008842d11e2246c13e8483011e236448381c7008f033c64f403192be100c018805b0d0a248c04189350dfa100c49a804712e1020e2a68082808f0da46d7804712f5016e0c686428063100c1fb80c70062257c49180910a0a016c47c854900c30184470405b8a82016c03080b882671bf4252814080b723cc02d88e481731c8c46688db115e15347ba40918a8204ca018c0c70e46100c018893111d224ac48982350cce00ec2a080b91c120754468892f07b60d0a018c2d7018e00441fb81270dfa00c4477891912ae0cbc5fc81411e66235a018c12707ee0b5c37e80c70a8204cc0a08405080e02440ea85cd026a2f840ac88f51196033c7998e0906fe0ccc01887e10fbe2cbc42b8997025e12e42f48983056e043c684848b0d3e18920acc03b065e38245b4866711b904d6473891f0cce00ec05c4091824e0fdc16b86fd018e15040998141026a02444b688f30cce00ec64180b882830da439185b707b611bc39f83bf016a1e8c6b883ac8123031c2a0813306d21bf4391854d0b52120c4c787031512197c27b809111ba232c01d80b9037217d42fd85d9099201e4273409197c2150437e81c7019e327c1bf88f50fb202440a0413591ce247c48e8667007602e424181c7119d04ce008842d11e2246c01d813504fa120c46c40c7831a0f54063412995d21fdc26185611f2103ce6158c4103b218543fe835306aa174c06989b10ec22ba435486a1104d038e1ab8b8b01bb0ffc38787e7134e1fa43f989b10ff6229c1d98de515d21fdc2158bd10ace356a006ca83046a08ec449832b001a27dc72340c5880a101c5418235113e003440287e30876380c07940b9845612d2054c7791052138a048c3f708f217fc41d8869170e191c131874516320eb202ac36901220e9a023c4790b9a15240ea83f7074a0e9c13181090a662114420883b0ed6205c4278133025e3a242f48037018a123464e864b0c0e1d6201cc7fb19e900064bf800100421a1401c8055008e25146fd83ff14f60ffc33b892f06ae0a745c5891d134e093c3fd842b11b6220c0808658808f37ec0ba80b9008e145c06e404794f611f433b829109fa185c2018407080a24ac73d88d1110602a44998609008d02a638780a881bb1c3c4898403022a17342338aba8173049c4978403022a0a7448e80dd0172098c1a587fa8173093c1b1838307a60dd202ac0390d0a000401080550172070205ec12902b102e605c8a2902ea049c05e821f116102f60ba8403080e1014474892b125e24cc01d81d5017902e651488f902ea13f40b680b901c505d62a0853f12b105b60e881d50a7e0674202840703a207540b681751232248401d80bc82eb05d4470416d82d605b20e8c959123a08042a08175038e05b40ce405580721a14000802100aa07064a283ff0425015623e853500aa07040e8832d01c6085c20181e71255074623e8055038214d409381d1049a22c20e0c6fb0cd218243298289064218dc31c851106de0702126c05503a2087e53d821792b224bc71f896e83a314d423e8403080e10144748913125624bc1b1803b03aa02f449986fb0cd21824329828918ea144431c81c18d1a1be43938f84817b173423c866507e60f1c43584d909be392202ac47d0a6a1c3c37e8055017a05bc07186690c12194c3638749115a20143f18d07086a05ec079416f94f623ca071ca7b0e1e25644b784790cca038c0e086cd04d605ba0e0c1d1038200ec0798779105205ec3f0898b10322264249849515d212fc27140e38cca00ec10f8334817b14d427e80b908fa0fdc05e40b9880a101c3878617017223bc47988f7015307542e68479140a142c2c580e30d921d1c45688a5115620144d888571c9e1c4405440e39042286c405803709be17a442d88530ed62054744845d092102e605c870f0c2e038c0ea85cd140a162c2bd81e712ba076c44f88ad15d232cc364865d042e290403241e78e1e07542e68a050af6162c2e6870f03b60a6c44f88ad09b5) (ReplayFast.packedGroup 6 0x34047800116f21bf4020870f000200340478551004200bc093804711e6239c47a81d5197e14fc2e68a7b128a37ac50283f7018a232c2bb88e5017a041c0734047808200340238020817b1bbc27c820d08e2048a023c70f124625c44bd897702fa075453d853f0b9a19547828407080a2814351869d0ffa15ec6808a1a801b000465b897f1a5e1c3c00080210d0a155c02089231e8e23e44bd897702fa0dc42ff800d01c22512020c0010d0a15444a880010d0a15440208a2b004200bc093847f017a008402380dd12e5011e010832d008e04d44b640478042011c2018115030a25bc55187e7134e1fa44d887fb114e379418c8ae8808f1c3c010892f03aa14fc2e680c9197e39ec7858a0511fe251446883f70aee09d425480268083000465b8021024e000401780410d0a154427e847f008e02f633a84630946127c04e82f70206014a023c97f11f2176c0108047128a339449a80e312ed011e387897b126a25dc327826d08060454487839b032e05b2020c6fd18e20d845608cb7190e31ec019c6fd06c2321c03e831f190a27c2017c02f000200cc0208a3b011d00ce06380bd006623e401081d502ea0f641ed890f008e2382063c041124502f6017897080830104019802f00420f540a04041805e0104047c42d04fa114a020c02f018e008401983d502e900ce0178001004200cc33d808f12e601042a8817a811f0004019867b017a154454c8021005e1204047812b04e20564079889f113a07544028857086a10ec6be84050a7e17342f484b901162dca047c001006619ec05e855115320084017808f04e203cc0ea81350a7e17340c28a7b1bd6031446888ff07ae3392079c29d125d023e00080330cf602f42a88a9909fa0084017808f060604d2047c021005e25b44978115011e35ac1e989091906077a019c02f0066050c4b9804100021544010818501e624da0a1c001017a00cc2a88a2e823b061449a40f38cea2a6205ec02f0042049c21682fd0022258c0c68cbf128a0f4c73d88d8806700cc4bf40a3884a00d442d87630bd212e47e440658b9a327c7eb80c10ff61ff440183b910ae0ddc2f286db0dc215dc5548ca2806700cc01780648107375c0678c0880cb0084041806511ea05bc65f853f018a251473d88e507ae232a032c0210106075405189dd084e32fc53d894507ae3db4485806514823f5a051c02103aa1c3c1178143128a14fc2e68e7b140a162c2bd8a7b017a18fc05140bd8a7e1c3c0ea85cd140a15ec2c58e7b0a5a0192051c22f0e1e032405e83d70146243205ec22f0e1e237c051c6631e0a14a43fe8e1081071c3c01088f312da08bc04180f30a56242446d83d7017a2512041c22f00420ffc06281db128a242444f83d715d2379408e88da80670084000802f00661544041897314560372041c021005e1c3c0418033000200bc2a884fd1456028a0bdca9901bb061449b4083923e239c48e80c9004232fc29f89451cf6020a051c021065a028c09a80dd02eb32fc4a240dd87a60f4406e41359e1a29ea06ec70f019223fc13788cc814700844b6892f022a100c23d890907a2023e4a2835701ba2b42019c02f085a09f4017802108a600cc515808e806714d40198040811f0104387801112ca258c478892d0192100c483888507d22362020c01112d500ce01780210e1e00444b2896311e2032465f8e7b00822512017c0011a5e00042ab8135005e0044019867b037a1c0c3748969141e0304010808f126900ce0008557026a08a4017801100420dcc7a3817d11f225a44bb897b0b5217fc73084eb0dde00cc4c789450d360f6c64088e110ce033c051413592fe000409a81bd005e157c01041358d0a00840178001026a25fc47c8159113e1f8c0ed817b06b1056657487f70d3615dc234413580020084342802f06e6155c4bf88f912ee05f4387800d128a0ffc05ec351017a04cc3ee8d011a0e334c3ec898b0ec61fc444c83b315d237942b28e9e801b09dc49a81350a5600340f1413584ee24d40ed80c5113e078c5748de5023b1a8c1fd402f92461a14000802f16f2155c010811d145604d41ea83eb128a25ec47c893511c2243c0e387f8805f1a1449180010aae00bc2318159070238645a141599dc22d0a095cd7b049e3b82017c021000213f40ac894507fe1c6c0ba897f19fe25dc21587fb0ffa269c4d88de50e5a385c35188270ea620843e78809196e00bc0de8c3d126900be47c802108561ffc3cc87fd10be1fec4fb87f1038e25dc38d83ff000212044bd8f471d6a17fc3a58199005e356406685270255066622d862304420b0c67b417582b225141ff80010aae10b416b83f51c5e1ba46bd897f12ee11ec47c415987a623841e88021038e243c000897f12ee1c3c0ef8935037a32dc47c87ab12f5020e02088cf07ae23f2020c3d307a2233201cc71b02a6174456d83b2806336cc5c584391b7500060ac80410062008401c8001010605d40cc408382ea11f4336895f12e225ec67a84790ff620ec4fb8ec28003010401c81590d0a00c400080210a9a19dc38186e9141e03044918c5704f100e60ac8041006200840418daf02ea00e40ccc93512e2182c491403992ee05d44af897112f617343308479140600e2041c6850082020c000416d934e1fec6544159804200040208685023a1a0c0a0c159128904760e58082811f)) (q (ReplayFast.packedGroup 6 0x1c1c382855b0cf908e634d8d74842701e404d8ed883c70b7c18882d0838f1124221842117b90636115818c8073104401c41298e1e2f44094874882f70f5c0e3818a818f072405c400f822a035c1a7882f1072269c41d87e30ed612141cc8bdb06f604c409780c70616390400780850ede01dc23c87bd047105d61a88cc082a7112422081f714dd052e126874f0dba319a052c71b07662b740a9815518890136052804c828f3a047414119885e1d4208bceb90a3e000c0f1404d92d2045c5bc804c80cb0ab43528a76809b23e408b81190bb625ec2aa847f00ca051c06080f901d200240a584630cea183431a84a3093e0134759414b924623e40be8e07126a2fdc44b8b90828f019449188f912f615540a38bf70c89051e032811712f615543f3885f0e1626bc32f86750dd225dc0be851f0bfe31b2032c11711f203ec0328ac1028d019607d8065023225ec1f083df12fe23843a8858f114a217c4d882ad0e6625dc34d86750aa5051e07d855505ee051a032c90f07ba01941c5414781f615544d7870b0dd61ba41c283870a3e0f744d1849b029504662aa8971167e375469781fb150a1ba408c892301f605d424d851e823325dc49a811b12f5045e2aa88f912be045c38589af1c0e1bac37286fb126a25ec33e826d16fe248c5fb80df12e2263c317817a81bf17343f580df0fd9045e4af855511f225fc4d78e070e161ba437d89350cfa25ec136811711c2358c0a38970822f207449a895f11f2045c28f86331756248c5fb82130fce089c4d8890f1bae25c40fd8bf300ae053a08bc0c101f6248c5fb88971329029605289690aaa3cdc55589af1c0e1c2c37586e91dc6197c33b897b039e3ae449a897f12be25dc49180c101d21c3c004820311460d3c2ff84790232045c4ca87d90fc21f7c4d38869139a20644cb86470a4a13cc76b86c915da3b1c571424f970e26b474d40a5814a25a2126ccc90e9d02966d78aab0aaa26bc703870b0dd61ba43728ee30cbe19dc4bd893512be073c7ba8eb912ee2a242ff8479124625c406080e90b6616841a7853d0b9a002425982030cfe02944878ef707ca1cea052c23504160df422784550fb2355c7674015833200542068ad113ce2b743a480a5040a2fd2077c36701de0732073c0e706ed092608a807084831bbc390871f047722242594239852a16ea111c0151bf908867c1899b0dbe2e9210bc5ff04da085a10fc715139908760678d928347173c0a9853313c2068a10bc7870fde0e62109c4790cca09b41a783770fb21f7c4d388690ece2c841cc864b1626105420981170c0e3b72106caf51329082e538837c83b726540e9c98b03b506a61b28a8e81ab06a47b4402184220082051c5870e1e1734276802f022a352460b84150826074c422883d0ef61fbc4c98b9d01aa028a100c3d311a904ae0178413082a045429f85cd069e1c3c23c8533108a27843f187ef114e04ac1cc8cb30c8211ca0f7c8630559079e0e48dea83c700740a541df9066076e44c8dd683b3173429941d7844e0d3c1368bed06ed075635281d683a30d444e241cb94de1e8a0e3c3d71cb20b1420d41c18cea2d52019c3610dfa00cc64341bd81a2364a0cec4791941066620783b106121d220cbc4ad09621b020cac7230e7906360e4858f0d4a1c54398889f0f5a1f5402e899f030b0af419482d883031c943b8417b8dd216a428d41698e461c840b44123834e048a0bac0fb0a9e053a0b7c22f054905b60ca8f7a82b3168c7184143950220dc4de414189a21b0a09cc6a5026b08d474d412b972e088c5cb82331bf9047611b8e5c808704546e6402b80860924015410d8ae61762079c0d11cfd039e1a78351124d038e6498976806700cc14540e186a22f0a06ec57912bd032610e82670219031e0ca8138818b032c6ce8316814738b46a880a30f0102f606b81510a7604543ed40a384160e62047c35d18590186392806080cb094c523801080a7084464340478dbe1892018c53f13d500be08a853f005d003600086850aa228e4006402f8b9a00c2010c6fd06c2309450c400d80021a142a8822900021a14010812700a60034023847f00322844047400d8d0a1bf40008903008e000400686850dfa0084029802f024e11fc00c8065011f00844b881d5124605f42e6883e80cb008409383f707fe25143918369078202d410640538042049c0008685005e1544029804700c900662a886750031019608e897080a71bf4638836115822a64643803317ad011e006802f00021a142ab85a91b121bbc38f87210083146c22f84b280230024120890e801b0034023897311f601044928021024e0004047801b12f208bc1fe89450b9a14fc0ea8551002200bc0c2883f126e0fdc20384050dfa014c33780651222301405188e31e961382051c02103aa000424080a31c11014e47d822f07fa25140108185126e0da42e681d5107e0fdc000812712fa198c2ff805311c602f479a8e6113563d3c0048725143d014e20284070b9a14fc0ea8e091e66109401a829710b621c432486c9056d011e010812700020104006808f008e006e2a886750526006623184a3093e0274029801b00323532023c70f00020104006808f0aa20084017842d008e09c419680f30e0e25440c080c914f61bac37486e507ee100c67283c1077e177c47f815d058e3cd400440478082) (ReplayFast.packedGroup 6 0x296c4da897f07c6248c4878bd9046a093c74d826310ba0e8c4fb87b4810f0454657406792d2042438386e90dfa24d408a88c705a236f41c783931c3e1ba437586d90cee19ec4bb8eb912be073c5c380c1124621c43f1837880c3110c18981a70f1100f61b9861702fa23e403088f9060617fc1b9861702fa019c5c8819d0fb21f7c4d38767132e122401e406791f236ac3ec80670fbd00f6136834f07322fdc0cf8b17118a0c04043803c80cf23e44d38bf710d212ec187826d069e0e640cf83030bfe0dcc30b817d0ece265c58b88c51902188c2818087097e37144e6406184da04541db404384ea054c0f28b848053254c1418970803f03dc0ff4005928a00ac0024011800e0b1c0838770800b254c002897f003e224434d8011124600a4004804309661af436187270c1a090c1638c0d04f208641fb893504c621646f187e6808725fc00288910022248c4a980290012010c03085350aa215542a6895f118e02d44b885cd03ce2384083890f0d7e019c15b86fd025624d2033c19b126a04ac14a4061899a13445db87068087133426a84d112fe1a6c5748893113e22744fb87e310ae010c29a85550a9a231c4b887510b9a0fdc4e483bd11c20b3472c818a8087146c29186ef018209844ca8934805322440088923003e001c27c802909f225fc27e806107ee10641688935008612cc3618727078a0b9c03385a30b3623844b880cf03b5019e2ba817b0b8e238406789951bda1f62021c4f909a21334444851b018203b429a854d11c2010c0e4897080c313e419b83c10e4e2e0c2598971099a222428d80ed01d214d44708c43118d00461c189ff192a004416b86be805725144a98005003e03e2014c009109202c411d401f912213f425886910d261e8c1fb802901c63bdc1688279126a007c491834f04de2712014c8910f460fdc03086930d2209e449a84b109fa0b4400f89230052057412488e080531a4c348827909fa22443d183f705a212c400f892312fe072c04089350d360024101834f0e1e2ba4449889f134e27dc3f1886d10b21d241bb899502220c34111401f93fe261c3b8400592a600ac00f869104f200141e283bd0dd60fdc49a84fd12a60b440178023967e25c2002c9530056007c2588003000a008c0148167034a06bc033410392e216a40ca40678886254a014c5b701fe040a011c4b1000a3bdc071868d0d1e000c34d844b08ca284c2588181069a1bac1b18923046a2b5c4af86271d36197c149829c800b1a4413c89350d360014491834f00ce112c2358029004611944bb86bf05e20d0447c817d1e760ddc4cc862680cf1a6c3488279126a25fc0028923068e1c3c33f800300ce040c2bb85ab12e21cac449889d107627dc42b81230dee272c4bf870f0a6a0cd42a8855512be231c08a8c1f0b9a076465984130a5e178423c84f31349048e4bf87b50f45040e43b8f110395019e25881810dee21dc28f854d0b81007e015895301f2019c1de8123003e009408184ad02c6050436141038056254c07c8067077a048c07f800302ce06b408182790dca066a081c97f0d36040a091c3bd0246056437b8877111215c42594159877e1bbc1a14067800a248c1fb8a6f0832083447080ff00ce3c440ac84d109650016002800306c63eac1c48c9504a61afa106c93512fe13f434d82d1019e0832168c04d118d05065c282f08057254c349802b01f33cfc138402b8d26254c07c802b0282134475d414181fe03e449a8693024625fc34d8f1110ee148c5378f130a6a12cc26a818f03da07d446389710a4213ac574811513d903e6349812306d2106419b80f8824711ac26686bc81f3000c07c85230aaa048a07cc00301f2048e20c86930dfa3d040cd8d7102460b8c21f402b92fe1a4c00280030d36254c49a802b08d60d2c0a086c305a212b403e831b02ce0cec081c3530206248a1a9c935068f2bd41a3433b867621dc1e0434b88d624d438786930d360b9417186b9147e12cc49184f715d2224c44f889d13ee1f8c42b83470a42147c2bb859b0a6a24ec4b8402b92fe1a4c34d89770d7e1af416282e505c60b9c3cd8a3f12462bd42688dab11f20d1c43b802a868f03044ca402b911200ac3778a6f00fe2ae421f4343911212cc35e856f13f50cde268856f096503f61f385b7154e33cc3a040eb921e0f8c07e80eb19be004452b43358ba233342f2433387aa0652197c0cf13290cb62c980db065a0df43f0898b0ed22264735432d8db61b845c6432b8e161c1c16f82b6849b18fc12640338c7e00ca02ac63f00a908a6114897a85670acc4bd41c3838625ea191cbfd12f50c86635897a863b36fc4bd4319892e25ea188c48712f50c2e5d8897a861316bc4bd43038c7e3d1217ec63f1e8d0bde5bc897a85db2bf44bd4287850e25ea142c28512f50bae308897a85030a044bd42df8c7e19f2164c66912f50ade37d897a855319c44bd42a38cde25ea145c63f05150a76329897a8537183c4bd42978c7e11fa14aca0d12f50a2601d8c1483f3231c0fc88f88507270c5c2844884fb0f3c0a98443068e29ba13cc41906d20efa13bc3e51c7909d62248443068a29ba139c4770e7909c639183cf0e79074e0e9837684df179c3ec42679c020dfa12fc3cf1d2d095e1e684191be909561a883b4825f04440dd812e807f0d8c630803f083a2c2c0308d2a849b)))) (q (q (ReplayFast.packedGroup 6 0x8fc00440e9809603a415985550a6a0424026821b12ee25a423c8bdb1d7e3192074c04b0902013410d82b301f203a408781370dfa387466d89771dd625a207cc04d055e2a62074c04b05620e84383404b94c23e7c025814d0a6a012c2aa80e903b5012e02682a700962f8c1d140e994c23e7c0a289690dfa29cc159804d004a04fc4708589018211e42e68d9e81bb257c4b4857912ed013655580f901d2098c1598dfb02420fdc5f184370182013406e8976824303e415586fd074d03e6074827f024103a609e81c701f22f7421e80e8824304841cf8b0700fd04f619b813c8563111c7328bdc85570bb415582b1027a0e7422342ab8dd60eac155870485db0db41b58f0285670c6415983190612012c157830b05d90c26154830881f30ac409e804b01f1040e1e7810283ff07fc1a1c24309650cee2ff897682c3238448781611289080619d83c904010cee6a38938866f0cfc7cf4195879e065415a856f01c50cd6370838f0a5d0c8e387871b1192251c19183c9148d0c8e47d89551b0e2c144a3430d989e0c32178c1c705e207a45ee844083c70f0422083bd0e4a078a186c9ff0012094c4fa42818d4a0c32116c2811e81034e11680d3172108c61e5826f03d207f45c28a6f00fe0b1460583bd0ae2170a03ac23100e90c3611a8220834319e453a40a983420c34054430383ce1ce2164c2c9158239b401943018cf60be60d3870a85e700ec4eb42f197c607f40e3415582aa055c4c842eb8882110c0f48bdc85cf1b04258828285c3112414ec2f905e6025454b428983d207f403f425987c6373a122c26d06ae0a24510839481870f2c13a844103fa29ba05ec155018605ca043c3df184902161f0838a81030d441bc87d9134e102c5a98b8b017a2764204808503b9001e27685390a1100063728df9001a254c0438007048a020412c843100021c8438f86e50e0e12cc1f080090246291c2ae4007800225a4003816881031c8438f80810965001e4918723128a001c2188b3b010e086c390871f053a07fc671429d853a3e24470429d86a2070e06d82e0800f248c38f8721010e12cc00384310dda0a74634863502d20204164865f00021c8c4a28431010e086c37286f11da223e41a881c312be238406d837d0fb21c1c41d88c704b6076a0e1c95f01ae0d441bd87df0ece1f8459787d9134e00ec150826305d6070a14ec8f9053a243a0e1c8cd01b6241417388b30076151c0988109075223fc3eb81c2853b021c38f87210966001c14e816885cf0d44173429d88623b4404382110e46251437286f1053a0bae59283510fb2269c3eb82e7143224d2173c70703b6352c470408188621bb404042e186fa1f843b4859e84b711e42cc40078006001c12d42dd83fa2f8a043c7210e3e185c67882dd0e421c7c376863b010e1d0216ec00112d20b7437687370c761c8c4a2800d0dca0b844a982e387ce2382170c44b06a2036c3838d790a6a036c526423386a21f8c3fa837d07660ec4047823302ae05542fe42dd92461bc452a8168818f0f84638409180fa30a2000c7210e3e1bb47c282dd19c616cc5ab8631018e120400089530e8202441f08922859b145438340c78e3e1c847c280c705990b76676863a817f02fc47040918e3e1c8430b8cf11f0a1bb431a80c70cee0b8404888f8818f19d44af40918122185c17180c701fa2382063c54900760b74063409183ce073c04842e38e3e1adc79f8b3a85c31b944d788c6859b1c8438f86ed19da18d214fc6df0722192a101c1e900fd06ae10681fd04c1048e0ff8740821b080c39e810d0356048a101c2430406048c2ec429d85921c120dfc1e70e79068e0df81a283331c6c0cc42898cca0a2201bc549006d0a0e2ed85bc84f3176c274426f8bb616fa130c5f912e1097e2fb8970849f17d44b842498bf625c20fec1fd12e107a60f48970848716744b8423b8bde25c20fdc1fb12e1088e2f88970841b13944b842038bda25c20ffc5ad12e107de2d5897083eb16c44b841e78b5225c20edc55912e1073e2a68970839707d44b841ad8a9625c20d3c55712e105a60068952813f05a403f809f0315010e1e58042817308bc05c41a58fb2269c4f3419f8fc21da40794159974e05620c0c3231e62196a09ecf9f04fe04f4530417b86820f74220401586a21c5454081430fba224c4d387f113ee00520b3c1f70dad058e2ff8ee91d3505860b08b8505c2056c0bd41598eca0df20a5c4510cce189c43288610ed22264728850c81f7291c07d8555070a0e2c37b836518d2147a053c4ed014e0a7a0a0c2b705d6277c008412b856e1c12091c1b7088504761f08383149200945b741118e460f3c12f841904c2110c19f8e74814b023c052410f8dd21bdc7cf81f7083e2faa083c3cf02a503e65f1844681d304841d140b58cea28f2043c4cb096502062308d9480cf13f408480670a6a15542a8854d118e257c4b88113022a043c04389350cbe1c0433b82a912ee02d447085ff0336251423c85cd01ee03a441d88690b923b0432586470dc2098c36483a307522f8c1b0808112461d7c50d80cf023a113c10540e988f203dc38d81c90fb2204442780370ebe03a4364814b07ee0e9c4f8834d1246033c08e837c81ef1c6c20786cd029503a607485e309b2286c27985c902ae1df441e40e98afa163450d4037806e2eca05ac9771b1a) (q (ReplayFast.packedGroup 6 0x58c0b3c6c503b5058e38a8a270e1625dc5ec865f055208d422885ff02c6047c27f85011a6d011646381ed008a36946178e5717ca059c19f878e82cf07b46d28e5715560d045ee895f035e06dc26980c10292150c362897f03d611e42e68d9f018a15dc13989768293076c130824f098e139a022c8c7009607b44b482d101ea15541fb81670292053c60c8c21008a134a081c3df1d51036e4a98103126a02660dd859f069e036c4178839106620ec3f188991bae25fc2e6817d11f22e4c1378ac712ee0264487417d955607ac18b895e825b05f430d8a4a8207254c0dd86fd020625dc00381c1105e257c41d825b0529040e4a9804b11f208bc30b81bb01b613f40b5810310721f8c5e989450086243c096853712fe2f6419641bb83b628ac0ed870b0cbe24d40dd8977000e289c32d8675105e23e44af89a7107621a4136831708f22fdc3a2864c837724d40ed870b0cbe07ec06d81bb007a2aac4af84510196031429c8479106a171c3d98fa504c106ee15b870682071bf45a68b7512bd001e0068953000e25fc02f88c70b3e076c51388f901b6254c003897f00be052c463890f158e0a543ec859f134e076c51589350fae040a003c00701e6231a003c007016a257a003c59301b6001a0c1c3411bae030a0bec833113220bc11282370e2a0d4452589cd0d3a1a8c10c4171801a254c02f8977106a265c41c87e3019e054449a893f02e204440f5867b128a257c5e98a37043608d434d890f148a0f945e3829d021505c61b9817d06fd017e067814b121e017c41c87e302a224d46fd8ac711f1017e2cf80cf0e52017c4af81a7024228ac513893511f214ec2768103101e054202fc14b121e00040678d271a4611342bb87390d36017c138894480bf0d4402f88f903d637ec23c8935081a060a02fc3510b02151c067803b044e271c02f8bbb0fbe0ca419881bb02e21f4c50d82c105b5052e0008fa681b305a411a869b0d3e1a94353897f056a25141a881c311c2052c3f180d917a6103406d80cf126a25a470388c683870f9c7688ce30e75052e34d81690d4a25fc15a89450e360d4411a81c30dca0adc37e85ff126a1e1c276840d12d20b440a5830283871a6c0b486a512fe0ad44a28351046a0a6c47c87070a6a070c4af82ab12d215540e7879f118d0aae433883901b61e920e1c1a70aa2070c4b4429b90ce21140f587050e0e19ec29a895f18ca25a40e785cd00ce391213ec2c5121d041e13e8106820725fc081894485070534057814e8207040c1e78969007a25dc1398ed303fd09be1f289c7121d01de03b8338848f03440e28509097a160450d423196023cb41414223947e04b415a827104a61aec172884d0505014e0298032843b2f8c22042018fce0ee44dc411f86a2047a0d5c55b035507f61f081f3948e39b464a801f071507a64a282011e4d06c608a853b026100560d88014825709b432f812a830713b408a8b8b0a76313200acaf1002a15ec0c14119881a04620e9c6a7103d06c61a781d28307262c44c87d90fe2269c1a7870f081a2a044c48ad10b1633f20bbcd3d15e1052e10e80cf1e4503560e781cb03ee093c124852314a613142ec8079036206240c383e31e3902660008a4280df0f742bb80d5055625a45f4818304de08c414d81e903fa0a24111823b128a2e1438384410dd60adc18d838314ce0e1438d8c0b0436091c12980c1013211d4037817705ea1a6c0a588b7118622f4276835702c5052e15781f3126e24c40a5892a855f23bc47a84ed0a7617120f9c7d71aca1f9a0c1c3dd189e021c0c181f285570f7418640d587ba0c341ee810b01aa25a4627844307ee09d449a82ab010e01ca155c94506ae25fc4708d9901e503561ee8443089209d406a826f055503565c283dd189e021c66f80d505d20e2a155c3dd04ea08fc58e84490682110c5c281b7118e0a9e0ed814d028e098424e870a85370f74515823b02150a3e1ab840d15b9097620a8ceb1c86389a0f2c3cb121d06d603c81e5036a051a03ac6630b9a14fc08a826d07322a8c19a88450ed61f1c78c80751aa233aa0eac70f0a86161c11581d484830bbc1f08b6714620d9c1478008847f110c2248bfb03660c5403f423d87ca243a119c0cf1025044e23c8ec10a6613cc0898a1a843313c4277899081130c3c04440d98e361fd411980d903a31c6c1d9808f02a9068611f81a081fb25a407e8953154e1b94383855112bd04d62a8804081fb25a407e83e712a503f64a980fd026a040449140fd92a603f409ac5b70e82090455340fd86e6254c2db890f01da09c44a282730e821a6c11e821901fa1f7c0e8897681fb265c09a80fc843316dc55387410e3e1c8425984d50de21bb4139827103d6097414d82d301220864189809e853711242208e6f1cb109f619b827c84ff13e409242518d0e3482105c1bf0e821bbc38f89f90a35080e0e58448838f3bc4124406180c211020d0c60d034104fe1f08b4b106a265c6328a3704361a6c5b540c780020f846ed80c6823b0d8408e413d898a092209bc1cf145504b613882b509a20b9a090c1a7045102961ab80a4821f043c1018446823f08d4105410f83fa111a07cc53f188503a60e4812d1bad014614d8698809b1c7427987ae80970134025895e809b1bf402682b300a219ec6f881c10ab60a5c406404b8096047c02680e904a2) (ReplayFast.packedGroup 6 0x1d3c3f88569132e09441d88627057a074a031c16b09fa05a41f0800f11f207f414a82730002231c11880d10a8a07242b68183128a064433a862d12be24d401d80630fad064649f8c351269060e1f080010e7609cc0a5861706c600fc0ca404d809a243a025c04b121d052e0a5890e80df01bc487417d85ae082a0bdc2d7032d030e061890e82cb0c34487416384b2243a048c2d70121010e021890e8283050448740118022243a08ec2d702390546627890e807f0b5c01f414384ee243a09fc275121d04e616b89a2825f06a4487412d85ae0592085c10b121d047e5c2890e822f3014487411185ae2c7a083cb3b121d01a6034890e82070cf448740fd8596243a07bc6b3121d03ce16b86c080d701ac48740ef858e243a075c3ef121d037616b8348818b0b5448740a985ea243a036c06d121d028e35d890e810f094c4874085868a243a039c3e3121d01c61eb890e80c30f74487405b92d225fc362801680670f7c02d8087192a2ea2016c9770e1e161c00788f903aa2f644af872b03de0a8a014c00f11f225dc2768115042d005e4b48169001a13b400b89350dfa28ac29a81db118e00b44a2802907be2b4c47040299456076c1b0893f0dfa003c5608c71004a321c1088009006602bc1648287074e268c2108028805b10646c1819b0792018200bc16912d2003c47c8017118e14ec08a802d128a0d8c1e48b05070a0304012807111c231cc08280f3016220bc41c81e3134e1dac1fb8397073606c409782691c7101c6582821b07920d8c1c2800f11f2064410180eb12ee2f641938b590242257c79d82f2805b003c08a838d075e2b443f3899301e623840e5808707be080c221831517f60d246278072802f05a4276870f001e23e40ed804d0e161c1c487802d056e23842c9806512ee07cc33a83c912be251429c8357081a164c3878c070e5e3e3c2f58017112611343f881d0809b0f74025ca470852314a022c03519dd00de1f380671dee070a007c169085a00dc00788c7008a238406d8923009625fc1f082ef148e007c042404b806e003c463842d008a238406d8923009624d414887290b2601340ed83010db2289c4af897709da14e4775832308a217fc283821b105e2c1410389cc809b00dc007804511c2164c463842d01b6248c025893509fa07ac555895f0a2e3e5c4bb84ed08f217fc22886610b8a141c10d882f160a20ec43489450a620a7c10f400f801e248c02689770cee145c6fd8241060201c44bf404d801e248c01b810311c207ac06884fd0c2e17fc026897f0b26028c180895f0a7613b469180dd018a11e42288661105e20d45d1883b10d21ecc35185310c8e2b8c054848e814701344bf8617001e248c01b810311c207ac216807112be2d2c41a899718ca28dc10d869b17b2243c522817b07ba0b82038c0370cf624fc02fc0a3126901360078923006e040c47081eb009a20bc41c883b0ed6017c09f895f0cf624fc0de893480bf003c49183e1006e07ac18082f1051a257a026c00f124600dc08188e101a2250418080cb12bd003e01b804d00be25dc007807112fe03560b8859e80e300dc02680f3009a017c4bb81df001d017e01b804d000e37ec41c89350fc60542007c00f128a00dc026830112be151c06b845100be25fc2c9850f107220d441987e3132e22640a88183126a243c09c822c80bf035c0b88b5f04e1003e01b804d0602257c2a380d709fa10b4007890f148a017c4bb845100e225fc0b880ca80e31c542c9850f107220cc3f18899025a2f4a02fcdf90cee092c37382b9186200745c4400f809a00dc180895f0a8e035c02f897f0b263c544bb80071bf6003c49a405f806e013406b805f03d601c44bb404d806e035c21688e1009a0c04192894501aa020449a40d5864a25144af80371bf607ac12c8977121e01c62ff84510cc2047a026c325128a0d4401b804d12fe0f9c61783f71b1a221c49a40678e423c3a026c325128a00dc06b8587028500de026893512d200dc4a280d512460d3c0f58067118e15544d78aab0086041c51386e912be243c4bf8977022e04e411a80c116f9019e01b8945064a23844b480d51246033c0268935069e019c21680ef000a0ad44bf80f900e20c041fb895f088606e45dc40ef806e251419288e112d2035449180cf009a07ac49a83cf079625fc48780f9132a073c18087df144e257c4cb813912ed035658283c913fe361a026c037128a25a437e804b022209ec463897f11c203e4011403792d2035449a804b118e1bf46f8895f0a82019c14881eb1bf624fc011847912ee197c0ec85cd0bfe250c07b883d10822784131885f0f66205c45380370c8e1b24026892301fa03bc4bf404d8bfe11e438d893506a23b5c3d7804d09ea1edc1028e9b0c46036425f890f1436096420881a311c103be3da877481ab0354470835712d2019c20682d102c601c44918b8b081a1f9c3f587e90fe6205c453828f0ea20aec01181cf060207ac37386eb0dd203bc513895f039a361c4bb8b87157e3eaa0b1c06712fe03f4038892281fb0bbc1f089ff1f5602166c3808481ab25a4033842d0206248c2068ad10fce1fa41dc88a701aa25fc07e8aa71176070a06ac9bd01821d4406a4045918e012c49a8045079a25140b1840d05a1058e02283cd128a0f9c4bf810312460f8c48788c7009624d41a78aab12be))) (q (q (ReplayFast.packedGroup 6 0x41607b80e5089100961c18a4902720094082408f881a1c6c3f889f7051e023c3a782c1057a1d5443a40cb85c6032c3a0412f85c61d02096c27112a504961178ad71cb502de23c85410925013e251849f009e09e2038c07101de004405b83c48223151c01d8d0f1681014e5608c7106c21bf4029410582d60412087c18911c103ae07588e0821b07d4470410983c22382034c06911c101ae03588e0820305fc47040f181e2238207fc0ff11c103ee0f888e081eb07b447040ed8b6e2382072c3df11c1038e07288e081bf03b4470406d80da2382068c5b511c1032e2dc88e0816f057c47040b582b62382059c17911c102c60ae88e0807f0f3c01f40678b16019a040c00d01010286139817c813f0dbc0a0403d801e00f204ec00f03f102666fb802680a31c94028401186de004204bc1e5027d024e1218721160101c603888e080a303f4028408d819e2b1a042c22b0c060afc1ae8ce9041e0a6416c40298a3a3604014407d831e238203dc5390076034462840798402279a039c1e5077d019e25f84b71129001e30b806711c205c40034057936a2382026c1a51b55012e332895e808f169447040438b46238201bc3b107660b0c0ab807a805b180434f8620803f0404470401d801a254c06d88e1003e25fc0b3870b0cbe07b430b80850136028406c802d029e0924060857702b1000e0068953003a015c001892301b6238400f897f02ce1c2c0f6800f0d8a00dc023804d008601cc0b1804a809b007402b800d12a6000c49180db11c207b400f897f02ce1c2c01b804709da1c3c007802701b2024406e831508860f344a28351009a0a8c2ff8ee909b901360068953003a000c49180db11c207b402b801f12fe059c362804d006e052427384ad0bb1011e0068953001e009c224844700e62f8c06c893517be00f43ef82a3132e257c2288110806f0074006895300ae000c49180db11c2007c4bf86c502ce07b403c804d041a0274050895f029e112422880c100e6011c065401f83da003c013861707ce070c01b844308920c5404884ed01ba025c050801f0a6e01f42ad895f1e76114453687350316063c058809e80fb026c51582830425007e0ed81f50491000e0068953001e015c30b801d09fa002c02d872907c2008400f81db00fa000a03dc4ab0f99012e221823f0095015e00e84fd00ae100403d897703fa016a03dc0570802076c2ad8535003a13f400681271246257c4bb80db030211e42e688e10b3220ec4f0884f114e019c4bf870f0b0e0232033c1c307ce019c071405780f6015a03ec1fb088611240868315012206ac03f407b816a25da02bc01d09fa003402b872900f6009c007805b12a6257c4bb892303f61c2c32d8a2b0e0e197c053893500fa09b429c8479036a1764685856b021209240a6809d028d01f60fd86fd0292098403c809d1b9501ee00e86c500af00744bf805702d228ac38382b7126a009c010895f04da248c06f809917ee23841fb83e71de5015e006895312fe28ac00780038e0e0adc0fd870b05be052c02b807d024a0a0c00180b300f6026c5fd810e80fb01f40d98091021d015e0fd8147029a01ec04d810f08920f3c5fd402b98420f141de81b3016d00764b4801d024e00ac7038934805700344a982d112fe10344a282b5079e00aa00ecaf9003a0034093802712d2254c1688e07135e387c0fd83f7126a0adc32f8447081a0c9c4a2804300ae075c491401d801a049c4b48e07004e003c4a982d1126a007420689450086015c491834f044e1f7202bc3c901f500762bb812d003a163c470401d81ea07b470d814f0a3a294c00e86e9140e126c02b80790136024c13f818704ae2cc2096c5770b1e148c07a88e0823b01cc470411b83ee2382070c4ed01c103de0e588e0818b04cc4a240b3856a0f3c0968c92815f103408d40a7869e24d204ac26b03b9011e11a86a5107220d43f18997008e2bfa040c0d70101021e11d8b0080df089c3cf40038006015c141404d838e098200dc00f0452006c19d4027801e23e2005c00b009a05a2005c8c7004e01bc4b4800b00b501d643b80290a4101be0b4806102c900a60978389010e300a013c0270051012e08f81b7054d009e02587070dca1ba40b4806102a206fc037802680c700cc1a1404b839e00a6006895300b600cc0ff802880671c7c0a14029820e2c0405180f7117100864bf800f02d20f8402588e1006e008400588c703da2af4221844917f60c5406e400b82d2012c4708021126a00cc4bb81c30d3600dc00788f900160adc03a8ec509b9002e00788f902d2003402588e1004224d401b803312ee08ac1f08c250e0a197c0318cdf001229240f4800b069a1bc438d80290e7a0a8c2bb895f0bba1f9c3e080451351018e27e816900962384010893507c2019c61284fb02d20f841b28383042a27bc4a28357081a221a010c3e11a7230dc638802119bd012e27e816907c2003c47c816b0b12018c4bb8223009624d41b0893f18e22b0437e821b0182007c4d98c73023a02bc059810b07520e9c5328a63063e025414582a3063a257c11c80c4803f1bf45608a2b001e04ec00f824d0641012e27e816902d60f840318223128a25dc00788f906ae103444388c70096029c4af8b750dca1cec0bd8230814f173429b84ed045610341ab871b0b12029c33384510bba141c452882f106a) (ReplayFast.packedGroup 6 0x10b408e80050066004400780fd0e4a006c017801307ee1b1c78b8072803f003c014801b00560074007811d085a25dc1178935014e00544a280050066007c07f80df00121f7404f80ef0aee1c9c392816100da12ca00fc01f002100ce08e810901f6047c537807f04fa02cc0544011801e004409f8042803f003c02886c70027006c38789770a7e00bc08a8cb3115a1f8c3b587ef01a639a478c825c8023003c00f810f00fa1544058806b002600240088520803b25a4006c01d001a006c00789530016248c4bf8025000603544634025806603ac3908ef7019612ca00ec6c50037007400d8968803b000c0068953001e007406e800f001a254c00e80e30016248c4a288c7010224d200ec00f001a254c00e81e50186040c5328096803b25dc013801d004a248c062819f118d00764a2802705221c6c4bb800f118e00a411780c506a21f643f087df0fe22cbc3b48997007e32044bf8133024a1884674845708b21b74300801d006e01047908535001a254c007823d12ee08a4085813a80830d442c084ab0f9a05541838254806f25dc22b871b001a254c007828905f600dc208853b048d00fe007800d12a61a6c4bf823d0e82048c0314039806612ca012c00f001500761a8871b001e103403c828f060a007200dc01b02d1008e39280228037000c00d401d841200da008c6ef09ee004200dc027001e00740d6801b0236047407b80251246092408582f7041a24d401c808f128900e608e83af14de0584222402d980604d200dc137001e00a40078027118e24d400e81ad12ee10b4117832f0fb21f7c090801b134e21a43b3866317ee09b458b8089082a231401a8076803b003c00e80298016248a00ec00f005a038c01388c712be00ec4bb822f1e76007449a8029128a2bc420682450fb21f7c4c589f70ece2264094816e805324d44af802d01ee003c08e811b004e25dc01c81cf018203fc06f8029033a0024377809e807303dc08e811b00fa043c03480b514de03c2016c977004e08bc79d842d118e257c067803b06fe1f7c3b3816f05420bfc2a080cf12ee08bc1bf87e1165e003c0e280b90262064c03b401d801e00744bf40298a3604f46ae4025801e018407b8028803f3074038801e80471bbc3938040803f01f4087806b0162002200ec23d037e1b94011400f92ee009c00e8025003e005c007870f0006073c195870b0036197c6a14025803e00344a9801d12fe0f84013800f000602844638969005a021c012803f0dd60d844a28707126a069c03d895e805b007c007801d01260f8407b810d020a2c04048871f0bb204ba00fc01d12ee00344a98003118e009c115801f0392013439486a50e1e163c01c805b1bae01944a2889f1132227417b83c91e4e1eb4430885712be0404060803b0a9200b4674862702e603a44c180ab1d8d013600188c7003e07244bb8027045600344a9801d001e25fc01083e1027225a434d80050a7e013449a8da300a60c447d5404d804e0e341ab840d028a1f9c3f687d10fe62cbc02e8d590149007e00e800d12a625dc072804d0e52016c00f8ac103d2046449a404d92a603944bf802112d2052400f86f1149100e64bb8a83113e1f54352822b00ba226443087ad112627dc3f8858f0392021401c80bd031a03343aa81850ef5007600e897712460134013896901b2000c463808d0fbe265c26e82b7029e008a047c0af12ed013600e89771246003427e802701b60364463808d01321f7c4cb84dd029e048200ec923004e0074026896912ee1a94394814d0caa197c79d82b715850136491801d004e13f4026814300550136726802b8006231a00ec027052200344a9897f05c600ac49a801d12d2381c0a48a2b127e03b4377871f0aa21d0407982df11120c4401ec0ff017d007627e802b126a00344a9897f05c6009c4bb8923046a1bf4515893f0a6a197c00e88c7013202b4151845708b239f401e401d92ee03d42218449003a2f8a01ec9770bfe248c4a28b2506a20eec3ec869f019208640ba402b804e0a444bb8923071a0d3c026802b026600f406c8969024205044af404d869e0e34006895312fe03b41388bdf000625143ec88c7081a269c0a2402b92d20e34006895312fe0b8c0138291124625dc01e80d9009a1c8c15a812d028e1a4c0158d9b118d00ae015809a809b248c1a7838d12ee08d44a280e70e36103402687d90fbe04ac13289a70fe2265c0928ad10766345422b8459015626442e5808e816702cc1de4043808612ca01ec969007a248a0a7c8c700de08cc4af87e105ee1da42cf896881b7036c4b4414d850225fa0a4c0ed0e7900f601e893481d703ac39d873d008e3bda0a3c2b51e5a03ca097c10d025e097c5b680f2828b2e2c49a414392ee08d458887df132e0ab4090809882831144092413b9e9a23a2099c2fd02423cea080cf3b004d01b603680a881e3047c21f40e3823a04ea06ec0f7012d01c61b78070813703d40a98443062a037404d814501e2038c08082cf001104be086812e807f1c8c199803f056901d608582dd020500a600f8029023601d40d68132827f0344036807c8277042c08480fb023e0872081c4410886040c144413987c2002c4c687410de21b9452482cd0049021e00583e10142000c1758443004a1bac37880870e0d02860f381cf014100a600f8cff023600a2099c01300f9)) (q (ReplayFast.packedGroup 5 0xc0028001000e0f84008400792fe001c0008005026e005a003c00300020014003893f003625fa003c001000a009c003800b00ae163c51585350e1e231c0e4800880171ca402d8000801300c4006884e800b000c0054001800600540038001124600242168027118e012c01d8013044e003c4b4854701ae00144bf8b8116221f843ef8b2f0ece044402282a1003e0252007c00f0029004e49188c7000e000400e897f002625a42a380d70016038c03a859303ca03844a24013802a0004007c009026e0272003c00912bd00060098009118e003c003800080270074007c0150012002c2168027118e257c025801508f217342a4802700760e344bf886b0e1e1b34364800d0f2a20444498f2b016e019c08989e1114e2aec0b68417143615ec540400d802a11e42e6883b10d227dc02c85331ef22aea005c015013a002600787290012002c3858551034e00844b4400b80120be44918015001228f414b800b0012003c51e8969000a231a000c00105c61cf439d80470019003e007800905f1003e001800f003223240098d6712d50066007801301f21b1445f401380120a4c005c0130aa2002c004804f1be22f9c5db400f8006002400782f8802300540088052801f25fc00a8009052e003c49f8022801f002400585510026003c0278019009212b425780d10059008e4b4805f118d007e0cf8b10800f257c013806f124500160038004803b052c002401b818e001200cc1a1000900060008004802b0a54002401380320012008c0bb0009003e5b28004801b324c002400b88c60012004c675000b00344b48169001e002400188c712ee003c0058923004e08bc002801b010625fa004c23d001236a401c400982d2003c05185b3020d00160b48005001e0092002c97f001200ac0078977004e00140058011124608bc0bb89450522049c0078419023a1bf402a401192ee009c007800b124608bc00286630442003c004800b1246006c2c5857b0aee25dc01380050cc600ac08e869b0d3a00444a28161083200cc21f401192ee208400987df0ece1f8442b87d913ee1fc4117801b194e0d440cc8a1b006a1734152853f011500160068969002a009c4bb8009001e002c491822f02ee2514007811d085a0014007811d0832045c0198f4100220a1401e401592ee009c007800b124608bc015801d0442006c2e68014803b002437e8027001a197c79d8ac312d1005600d858b0af61c3c4bb869d10423f0c4508013845e099c4df4009804e25fc00e800f003e00a449a8977045e006c007834f002a251400980c101fe037c0ce800912be1f7403885510aee008a009c00f003625dc117802b002a) (ReplayFast.packedGroup 0 0x2d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3617,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z809,Z1559,(R u57 Z2493 57)⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,Z952,Z1818,(R u37 Z2703 37)⟩,⟨⟨Z485,Z4001,Z485,Z485⟩,(R u7 Z1137 7),Z2124,(R u124 Z3086 124)⟩,⟨Z687,Z1331,Z2336,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,Z868,Z1585,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z994 u28 28),Z1866,Z2762⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,(R u71 Z1174 71),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨(R u7 Z723 7),Z1386,Z2361,Z3443⟩⟩,⟨⟨⟨Z178,Z3721,Z178,Z178⟩,Z895,(R (R Z1654 u92 92) u128 128),Z2601⟩,⟨⟨Z440,Z3953,Z440,Z440⟩,Z1032,(R u37 Z1912 37),(R Z2802 u120 120)⟩,⟨⟨Z581,Z4059,Z581,Z581⟩,Z1219,(R u43 Z2232 43),(R (R Z3210 u122 122) u128 128)⟩,⟨Z764,Z1496,Z2379,Z3509⟩⟩,⟨⟨⟨Z267,Z3778,Z267,Z267⟩,Z916,Z1750,Z2650⟩,⟨⟨Z462,(R (R Z3976 u56 56) u120 120),Z462,Z462⟩,Z1105,(R (R Z2034 u39 39) u56 56),(R u57 Z2928 57)⟩,⟨⟨Z637,Z4112,Z637,Z637⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3327⟩,⟨Z787,Z1539,(R Z2456 u64 64),Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3632,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z823 1),Z1564,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z341 7),Z3841,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z964 u67 67),Z1825,(R u37 Z2716 37)⟩,⟨⟨Z493,Z4010,Z493,Z493⟩,(R u7 Z1145 7),(R Z2140 u58 58),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨Z701,(R Z1339 u122 122),Z2342,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,(R Z1604 u127 127),Z2568⟩,⟨⟨(R u1 Z395 1),Z3884,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1000,(R u37 Z1885 37),Z2773⟩,⟨⟨Z547,Z4035,Z547,Z547⟩,Z1183,(R u43 Z2183 43),Z3158⟩,⟨(R u71 Z739 71),(R Z1391 u92 92),Z2367,Z3452⟩⟩,⟨⟨⟨Z183,Z3735,Z183,Z183⟩,Z902,(R (R Z1658 u92 92) u128 128),(R Z2616 u59 59)⟩,⟨⟨Z446,Z3958,Z446,Z446⟩,Z1056,(R u101 Z1934 101),(R u63 Z2817 63)⟩,⟨⟨(R Z595 u92 92),Z4067,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1231 u120 120),Z2241,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z771,Z1527,(R u43 Z2383 43),Z3519⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,Z922,Z1756,(R u124 Z2675 124)⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,Z1114,(R (R Z2061 u103 103) u120 120),(R u121 Z2937 121)⟩,⟨⟨(R Z651 u69 69),(R (R Z4136 u56 56) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1274 121),Z2299,Z3337⟩,⟨Z794,Z1543,(R Z2460 u64 64),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z840 65),(R u63 Z1569 63),(R u121 Z2529 121)⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,Z970,Z1840,(R u101 Z2734 101)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,(R u71 Z1158 71),Z2145,(R u57 Z3110 57)⟩,⟨(R u7 Z707 7),Z1355,Z2346,Z3425⟩⟩,⟨⟨⟨Z156,Z3708,Z156,Z156⟩,Z880,(R (R Z1627 u28 28) u30 30),Z2580⟩,⟨⟨(R u65 Z418 65),Z3940,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1017 u92 92),(R u101 Z1901 101),Z2786⟩,⟨⟨(R Z570 u28 28),Z4044,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1194,(R (R u43 Z2194 43) u59 59),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z746 71),(R Z1469 u30 30),Z2371,Z3469⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,Z906,Z1726,Z2624⟩,⟨⟨Z453,Z3963,Z453,Z453⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R (R (R Z2853 u103 103) u120 120) u127 127)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,(R u57 Z1242 57),(R u124 Z2263 124),Z3317⟩,⟨Z775,Z1531,(R u63 Z2392 63),Z3528⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3792,(R Z296 u69 69),(R Z296 u69 69)⟩,Z935,(R Z1761 u97 97),(R u124 Z2682 124)⟩,⟨⟨Z477,Z3990,Z477,Z477⟩,Z1123,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨Z667,(R (R Z4149 u56 56) u120 120),Z667,Z667⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3353⟩,⟨Z798,Z1548,Z2476,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,Z859,Z1580,Z2547⟩,⟨⟨(R u71 Z365 71),Z3876,(R u71 Z365 71),(R u71 Z365 71)⟩,Z977,Z1850,Z2748⟩,⟨⟨(R u43 Z512 43),Z4022,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u71 Z1167 71),Z2161,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u7 Z716 7),(R (R Z1365 u28 28) u59 59),Z2354,Z3434⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,Z887,(R (R Z1631 u28 28) u64 64),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z428 65),Z3944,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1022 u92 92),(R u37 Z1907 37),Z2798⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,(R Z1206 u56 56),(R u43 Z2225 43),(R (R Z3205 u122 122) u128 128)⟩,⟨Z758,Z1487,Z2375,Z3501⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3763,(R Z191 u67 67),(R Z191 u67 67)⟩,Z910,Z1732,Z2644⟩,⟨⟨Z457,Z3971,Z457,Z457⟩,(R Z1098 u30 30),Z2022,(R u57 Z2924 57)⟩,⟨⟨(R Z621 u5 5),Z4107,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1250 57),(R u124 Z2268 124),Z3322⟩,⟨Z779,Z1535,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3563⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,Z944,(R u43 Z1773 43),Z2689⟩,⟨⟨Z481,(R (R Z3995 u56 56) u120 120),Z481,Z481⟩,Z1128,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2330,Z3382⟩,⟨Z802,Z1554,(R Z2486 u128 128),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,(R u63 Z1560 63),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z336 7),Z3837,(R u7 Z336 7),(R u7 Z336 7)⟩,Z954,Z1819,(R u37 Z2710 37)⟩,⟨⟨Z486,Z4002,Z486,Z486⟩,(R u7 Z1139 7),Z2126,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨Z691,(R (R Z1336 u92 92) u122 122),Z2339,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,Z869,Z1590,(R Z2565 u58 58)⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,(R Z995 u28 28),Z1868,Z2770⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R (R Z4030 u56 56) u120 120),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,(R u71 Z1175 71),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨Z728,(R Z1388 u92 92),Z2362,Z3445⟩⟩,⟨⟨⟨Z179,Z3722,Z179,Z179⟩,Z897,(R (R Z1655 u92 92) u128 128),Z2607⟩,⟨⟨Z441,Z3954,Z441,Z441⟩,(R Z1046 u5 5),(R u37 Z1913 37),(R Z2803 u120 120)⟩,⟨⟨Z583,Z4060,Z583,Z583⟩,Z1220,Z2234,(R u63 Z3225 63)⟩,⟨Z768,Z1497,Z2380,Z3510⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3780,(R Z270 u5 5),(R Z270 u5 5)⟩,Z917,Z1752,Z2651⟩,⟨⟨Z465,Z3978,Z465,Z465⟩,Z1106,(R (R Z2035 u39 39) u56 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z641,Z4133,Z641,Z641⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3328⟩,⟨Z788,Z1540,Z2457,Z3570⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,(R u1 Z827 1),Z1565,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z966 u67 67),Z1831,(R u37 Z2719 37)⟩,⟨⟨Z494,Z4011,Z494,Z494⟩,(R u7 Z1146 7),(R Z2141 u58 58),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨Z702,(R (R Z1340 u92 92) u122 122),Z2343,Z3415⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,Z877,(R Z1605 u127 127),Z2570⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1003,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2776 u56 56)⟩,⟨⟨(R Z567 u28 28),Z4038,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1184,(R u43 Z2188 43),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z740 71),(R Z1392 u92 92),Z2368,Z3454⟩⟩,⟨⟨⟨Z184,Z3746,Z184,Z184⟩,Z903,Z1712,(R Z2618 u59 59)⟩,⟨⟨Z450,Z3960,Z450,Z450⟩,Z1058,(R u101 Z1936 101),(R u63 Z2821 63)⟩,⟨⟨(R Z596 u92 92),Z4070,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1233 u120 120),Z2260,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z772,Z1528,(R u63 Z2385 63),Z3521⟩⟩,⟨⟨⟨Z290,Z3787,Z290,Z290⟩,Z924,Z1758,Z2676⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1115,Z2064,(R u121 Z2938 121)⟩,⟨⟨Z652,Z4138,Z652,Z652⟩,(R u121 Z1276 121),(R u101 Z2304 101),Z3339⟩,⟨Z795,Z1544,(R Z2461 u64 64),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3653,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z843 65),(R u63 Z1571 63),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,Z971,Z1842,(R u101 Z2736 101)⟩,⟨⟨(R u43 Z500 43),Z4017,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1161 71),Z2152,(R u57 Z3111 57)⟩,⟨(R u7 Z710 7),Z1358,Z2348,Z3427⟩⟩,⟨⟨⟨Z157,Z3710,Z157,Z157⟩,Z881,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2583⟩,⟨⟨(R u65 Z422 65),Z3941,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1018 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2788⟩,⟨⟨(R Z571 u28 28),Z4045,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1196,(R (R u43 Z2195 43) u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z748 71),(R Z1470 u30 30),Z2372,Z3477⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3760,(R Z188 u67 67),(R Z188 u67 67)⟩,Z907,Z1727,Z2641⟩,⟨⟨Z454,Z3964,Z454,Z454⟩,(R Z1073 u69 69),(R u101 Z1940 101),(R (R (R Z2856 u103 103) u120 120) u127 127)⟩,⟨⟨Z602,(R (R Z4075 u56 56) u120 120),Z602,Z602⟩,(R u57 Z1244 57),Z2264,Z3318⟩,⟨Z776,Z1532,(R u63 (R u43 Z2394 43) 63),Z3531⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3816,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z938 u3 3),(R Z1762 u97 97),Z2683⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,Z1124,(R u57 (R u43 Z2076 43) 57),(R u121 Z2942 121)⟩,⟨⟨(R Z675 u30 30),Z4151,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1288,(R u101 Z2316 101),Z3359⟩,⟨Z799,Z1549,Z2483,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,Z864,Z1581,Z2548⟩,⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z991 u28 28),Z1860,Z2753⟩,⟨⟨(R Z514 u3 3),Z4025,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1169 71),(R Z2164 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u7 Z719 7),(R (R Z1366 u28 28) u59 59),Z2356,Z3436⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,Z891,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z430 65),Z3945,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1023,(R u37 Z1908 37),Z2799⟩,⟨⟨Z576,Z4053,Z576,Z576⟩,Z1209,(R u43 Z2227 43),(R (R Z3206 u122 122) u128 128)⟩,⟨Z759,Z1489,Z2376,Z3503⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,Z911,(R Z1734 u33 33),Z2645⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R Z1101 u30 30),Z2024,(R u57 Z2925 57)⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,(R u57 Z1251 57),(R u124 Z2269 124),Z3323⟩,⟨Z780,Z1536,Z2435,Z3564⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,Z945,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u124 Z2693 124)⟩,⟨⟨Z482,Z3997,Z482,Z482⟩,Z1129,(R (R Z2112 u97 97) u107 107),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z682,(R (R Z4158 u56 56) u120 120),Z682,Z682⟩,(R (R Z1312 u28 28) u58 58),Z2332,Z3384⟩,⟨Z803,Z1555,(R Z2487 u128 128),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R u63 Z1562 63),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z339 7),Z3839,(R u7 Z339 7),(R u7 Z339 7)⟩,Z958,Z1822,(R u37 Z2712 37)⟩,⟨⟨Z488,Z4005,Z488,Z488⟩,(R u7 Z1141 7),Z2135,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨Z699,(R (R Z1337 u92 92) u122 122),Z2340,Z3395⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,Z873,Z1591,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z996 u28 28),Z1869,Z2771⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4032,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1177,(R u43 Z2174 43),(R u121 Z3149 121)⟩,⟨(R u71 Z733 71),(R Z1389 u92 92),Z2365,Z3446⟩⟩,⟨⟨⟨Z181,Z3724,Z181,Z181⟩,Z899,(R Z1656 u128 128),Z2613⟩,⟨⟨Z443,Z3955,Z443,Z443⟩,Z1051,(R u101 Z1932 101),(R Z2805 u120 120)⟩,⟨⟨(R Z593 u92 92),(R (R Z4061 u56 56) u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1222,Z2236,(R u63 Z3231 63)⟩,⟨Z769,Z1498,Z2381,Z3512⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3782,(R Z272 u5 5),(R Z272 u5 5)⟩,Z919,Z1753,Z2657⟩,⟨⟨Z467,Z3980,Z467,Z467⟩,Z1109,Z2055,(R u121 Z2935 121)⟩,⟨⟨Z644,Z4134,Z644,Z644⟩,(R u121 Z1270 121),(R u37 Z2285 37),Z3333⟩,⟨Z790,Z1541,(R Z2458 u64 64),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z830 1),(R u63 Z1566 63),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z968 u67 67),Z1837,(R u101 Z2729 101)⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,(R u7 Z1148 7),(R Z2142 u58 58),Z3105⟩,⟨Z703,Z1341,Z2344,Z3417⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,Z878,Z1606,Z2571⟩,⟨⟨Z410,Z3886,Z410,Z410⟩,Z1006,(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z568,Z4041,Z568,Z568⟩,Z1187,(R (R u43 Z2191 43) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z742 71),Z1393,Z2369,Z3458⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,Z904,Z1723,(R Z2619 u59 59)⟩,⟨⟨Z451,Z3961,Z451,Z451⟩,Z1060,(R u101 Z1937 101),(R u63 Z2824 63)⟩,⟨⟨(R Z597 u92 92),Z4072,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1235,(R u124 Z2261 124),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z773,Z1529,(R u63 (R u43 Z2388 43) 63),Z3524⟩⟩,⟨⟨⟨Z293,Z3789,Z293,Z293⟩,Z926,(R Z1759 u97 97),Z2677⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,Z1117,(R u57 (R u43 Z2067 43) 57),(R u121 Z2939 121)⟩,⟨⟨Z656,Z4147,Z656,Z656⟩,(R u121 Z1277 121),(R u101 Z2307 101),Z3341⟩,⟨Z796,Z1545,Z2465,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z847 65),(R u63 Z1572 63),(R Z2537 u97 97)⟩,⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,Z973,Z1843,(R u101 Z2740 101)⟩,⟨⟨(R u43 Z503 43),Z4018,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u71 Z1163 71),Z2156,(R u57 Z3112 57)⟩,⟨(R u7 Z713 7),(R (R Z1363 u28 28) u59 59),Z2349,Z3432⟩⟩,⟨⟨⟨Z158,Z3712,Z158,Z158⟩,Z882,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3942,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1020 u92 92),Z1905,Z2796⟩,⟨⟨(R Z572 u28 28),(R (R Z4046 u56 56) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1199,Z2223,Z3192⟩,⟨(R u71 Z749 71),(R Z1472 u30 30),Z2373,Z3488⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3761,(R Z189 u67 67),(R Z189 u67 67)⟩,Z908,Z1728,Z2642⟩,⟨⟨Z455,Z3965,Z455,Z455⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,⟨⟨Z605,Z4077,Z605,Z605⟩,(R u57 Z1245 57),(R u124 Z2265 124),Z3319⟩,⟨Z777,Z1533,(R u43 Z2395 43),Z3534⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3820,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z940 u3 3),(R Z1763 u97 97),(R u124 Z2687 124)⟩,⟨⟨Z479,Z3993,Z479,Z479⟩,Z1126,(R u57 (R u43 Z2080 43) 57),(R u121 Z2943 121)⟩,⟨⟨(R Z678 u30 30),Z4153,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1309 u28 28) u30 30),Z2325,Z3373⟩,⟨Z800,Z1550,(R Z2484 u128 128),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,Z865,Z1582,Z2560⟩,⟨⟨(R u71 Z367 71),Z3878,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z992 u28 28),Z1863,Z2758⟩,⟨⟨Z520,Z4027,Z520,Z520⟩,(R u71 Z1171 71),(R Z2166 u122 122),(R u57 Z3124 57)⟩,⟨(R u7 Z720 7),Z1378,Z2358,Z3437⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3718,(R Z163 u3 3),(R Z163 u3 3)⟩,Z892,Z1634,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3948,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1025,(R u37 Z1910 37),(R Z2800 u120 120)⟩,⟨⟨Z577,Z4056,Z577,Z577⟩,Z1210,(R u43 Z2228 43),(R (R Z3207 u122 122) u128 128)⟩,⟨Z761,Z1494,Z2377,Z3505⟩⟩,⟨⟨⟨Z261,Z3775,Z261,Z261⟩,Z912,(R Z1737 u33 33),Z2646⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,(R Z1102 u30 30),Z2026,(R u57 Z2926 57)⟩,⟨⟨Z631,Z4109,Z631,Z631⟩,(R u57 Z1253 57),(R Z2271 u107 107),Z3324⟩,⟨Z782,Z1537,Z2437,Z3566⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3830,(R u71 Z330 71),(R u71 Z330 71)⟩,Z947,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R Z2696 u120 120)⟩,⟨⟨Z483,Z3999,Z483,Z483⟩,(R u7 Z1132 7),Z2117,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z683,Z4160,Z683,Z683⟩,(R (R Z1313 u30 30) u58 58),Z2333,Z3385⟩,⟨Z804,Z1556,Z2488,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),(R u63 Z1563 63),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z340 7),Z3840,(R u7 Z340 7),(R u7 Z340 7)⟩,Z961,Z1824,(R u37 Z2714 37)⟩,⟨⟨Z490,Z4008,Z490,Z490⟩,(R u7 Z1143 7),(R Z2138 u58 58),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨Z700,(R (R Z1338 u92 92) u122 122),Z2341,Z3408⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,Z875,(R Z1603 u127 127),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,Z999,Z1870,Z2772⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,Z1182,(R u43 Z2177 43),(R u121 Z3150 121)⟩,⟨(R u71 Z736 71),(R Z1390 u92 92),Z2366,Z3449⟩⟩,⟨⟨⟨Z182,Z3733,Z182,Z182⟩,Z901,(R (R Z1657 u92 92) u128 128),(R Z2615 u59 59)⟩,⟨⟨Z444,(R (R Z3956 u56 56) u120 120),Z444,Z444⟩,Z1054,(R u101 Z1933 101),Z2806⟩,⟨⟨Z594,Z4063,Z594,Z594⟩,Z1225,Z2238,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z770,Z1499,Z2382,Z3515⟩⟩,⟨⟨⟨Z284,Z3783,Z284,Z284⟩,Z921,Z1755,Z2663⟩,⟨⟨Z469,Z3981,Z469,Z469⟩,Z1112,(R (R Z2060 u103 103) u120 120),(R u121 Z2936 121)⟩,⟨⟨(R Z647 u69 69),Z4135,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3335⟩,⟨Z791,Z1542,(R Z2459 u64 64),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,Z833,(R u63 Z1568 63),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z969 u67 67),Z1839,(R u101 Z2732 101)⟩,⟨⟨(R u43 Z497 43),(R (R Z4013 u56 56) u120 120),(R u43 Z497 43),(R u43 Z497 43)⟩,(R u7 Z1149 7),(R Z2143 u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z704,Z1353,Z2345,Z3424⟩⟩,⟨⟨⟨Z155,Z3707,Z155,Z155⟩,Z879,Z1614,Z2579⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1012,(R u101 Z1892 101),Z2784⟩,⟨⟨(R Z569 u28 28),Z4043,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1193,(R (R u43 Z2193 43) u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z745 71),Z1447,Z2370,Z3463⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,Z905,Z1724,(R Z2620 u59 59)⟩,⟨⟨Z452,Z3962,Z452,Z452⟩,Z1067,(R u101 Z1938 101),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R Z598 u92 92),Z4073,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1239 57),Z2262,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z774,Z1530,(R u43 Z2389 43),Z3525⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3791,(R Z295 u69 69),(R Z295 u69 69)⟩,Z932,(R Z1760 u97 97),(R u124 Z2681 124)⟩,⟨⟨Z476,Z3987,Z476,Z476⟩,Z1121,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z665,Z4148,Z665,Z665⟩,(R u121 Z1279 121),(R u101 Z2310 101),Z3351⟩,⟨Z797,Z1546,Z2474,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z849 65),Z1574,Z2541⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,Z976,Z1844,(R u101 Z2742 101)⟩,⟨⟨(R u43 Z509 43),Z4019,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u71 Z1165 71),Z2158,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u7 Z714 7),(R (R Z1364 u28 28) u59 59),Z2351,Z3433⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,Z884,(R (R Z1630 u30 30) u64 64),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z427 65),Z3943,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1021 u92 92),(R u37 Z1906 37),Z2797⟩,⟨⟨Z573,Z4048,Z573,Z573⟩,(R Z1205 u56 56),(R u43 Z2224 43),Z3193⟩,⟨(R u71 Z751 71),Z1473,Z2374,Z3500⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3762,(R Z190 u67 67),(R Z190 u67 67)⟩,Z909,Z1729,Z2643⟩,⟨⟨Z456,Z3968,Z456,Z456⟩,Z1076,Z2011,(R u57 Z2923 57)⟩,⟨⟨Z609,Z4105,Z609,Z609⟩,(R u57 Z1248 57),(R u124 Z2266 124),Z3321⟩,⟨Z778,Z1534,(R u63 (R u43 Z2401 43) 63),Z3550⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3823,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z943 u3 3),Z1765,(R u124 Z2688 124)⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,Z1127,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z679,(R (R Z4154 u56 56) u120 120),Z679,Z679⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2329,Z3375⟩,⟨Z801,Z1553,(R Z2485 u128 128),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,Z866,Z1584,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3879,(R u71 Z368 71),(R u71 Z368 71)⟩,Z993,Z1865,Z2760⟩,⟨⟨Z522,Z4028,Z522,Z522⟩,(R u71 Z1172 71),(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨(R u7 Z722 7),Z1384,Z2359,Z3439⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3719,(R Z164 u3 3),(R Z164 u3 3)⟩,Z894,(R Z1653 u92 92),Z2594⟩,⟨⟨Z436,Z3951,Z436,Z436⟩,Z1028,(R u37 Z1911 37),(R Z2801 u120 120)⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,Z1213,(R u43 Z2230 43),(R Z3209 u122 122)⟩,⟨Z762,Z1495,Z2378,Z3508⟩⟩,⟨⟨⟨Z264,Z3776,Z264,Z264⟩,Z913,Z1749,Z2647⟩,⟨⟨Z461,Z3975,Z461,Z461⟩,Z1103,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z635,(R (R Z4110 u56 56) u120 120),Z635,Z635⟩,(R u57 Z1254 57),Z2276,Z3325⟩,⟨Z785,Z1538,Z2439,Z3568⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3833,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z948,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2700⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,(R u7 Z1135 7),Z2121,(R u121 Z3040 121)⟩,⟨⟨Z685,(R (R Z4163 u56 56) u120 120),Z685,Z685⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2335,Z3386⟩,⟨Z808,(R u63 Z1557 63),(R u57 Z2490 57),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
