import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 11806208975238511067168) (lf 108203214782563297027211302)) (node (node (lf 1433745) (lf 3490133) (lf 1433745) (lf 1433745)) (lf 96768164659336) (lf 6241755149) (lf 130307497500845)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 5839167561) (lf 679987)) (node (lf 88521223397517) (lf 12282282134) (lf 12913288357932669026334) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 46734412128261) (lf 128108608659657)) (node (node (lf 14026940553) (lf 3342691) (lf 14026940553) (lf 14026940553)) (lf 129204361732267) (lf 62128917192781) (lf 13503584176538450182190)) (node (node (lf 118209782161559) (lf 1409068) (lf 118209782161559) (lf 118209782161559)) (lf 16174686381) (lf 8255168603) (lf 8523849851)) (node (lf 2214846491) (lf 12617998490) (lf 6510338141) (lf 3211529))) (node (node (node (lf 84122371432581) (lf 3375425) (lf 84122371432581) (lf 84122371432581)) (lf 15369281699) (lf 179226167279687) (lf 7181459499)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 11068532859376786292772) (lf 132505178546321) (lf 62129856946225)) (node (node (lf 720660063086346376) (lf 125358687682646) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840803) (lf 68725987057741) (lf 17249050845)) (node (lf 999887088878043286) (lf 106115557073053) (lf 1153045214564941984) (lf 3178773))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 42334217805837) (lf 42334217805837)) (lf 1324114368627269666) (lf 1044949476249747592) (lf 68727060930605)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 12544200348022960848916) (lf 132507057660081)) (node (lf 120409073885339) (lf 34638441930775) (lf 139103322218701) (lf 17114710238)) (node (lf 87046200935750735069642768) (lf 69823350956063) (lf 13134568226422340206660) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (lf 8265006124671624773776) (lf 141300197630113) (lf 130857454854310)) (node (node (lf 1140957193) (lf 3342681) (lf 1140957193) (lf 1140957193)) (lf 127555161342088) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 47830836387863) (lf 1245208) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446929) (lf 5839069209) (lf 2072757)) (node (lf 121506572230797) (lf 35737953558553) (lf 140202833862875) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 117111747322053) (lf 15638257865)) (node (node (lf 7674638256168252833928) (lf 3457381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082649251) (lf 53331750363153) (lf 140203907735783)) (node (node (lf 819742003801809042) (lf 116560312827956) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953460881) (lf 104576584825608357357961242) (lf 8523833451)) (node (lf 2080595991) (lf 106115557187765) (lf 6510338081) (lf 3195149))) (node (node (node (lf 110511187370117) (lf 3506497) (lf 110511187370117) (lf 110511187370117)) (lf 11611185285) (lf 15436792007) (lf 16040943787)) (node (node (lf 29139004465171) (lf 3309935) (lf 29139004465171) (lf 29139004465171)) (lf 130304812884139) (lf 6107603027) (lf 62129722499121)) (node (node (lf 87971199107208) (lf 138553498501216) (lf 87971199107208) (lf 87971199107208)) (lf 11363446580124630417428) (lf 51132995575837) (lf 69826438225983)) (node (lf 53328528793629) (lf 139100905971885) (lf 6913040483) (lf 3375385))) (node (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (lf 12282355879) (lf 181426532859980) (lf 68726792233005)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 6376054855) (lf 9445818464107209818288)) (node (lf 981886983952621714) (lf 65425170161687) (lf 139103053652125) (lf 141304358904033)) (node (lf 123705863954589) (lf 69823216705567) (lf 13134568226422339960868) (lf 3244321)))) (node (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (lf 2617548835) (lf 1153027620096835744) (lf 130857387475110)) (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (lf 32438613270563) (lf 13758931085) (lf 69826572574823)) (node (node (lf 47832447049751) (lf 131951865233436) (lf 47832447049751) (lf 47832447049751)) (lf 11879702701) (lf 6510157849) (lf 138553767657652)) (node (lf 121508719730837) (lf 11584834533905444192282) (lf 140202833862815) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (lf 29140078338053) (lf 125907571875973) (lf 16175145161)) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 1053944579064422562) (lf 12396716473473078722576) (lf 131407411994799)) (node (node (lf 18143619768341) (lf 1490998) (lf 18143619768341) (lf 18143619768341)) (lf 8855301943827497320592) (lf 122060556427418) (lf 68727732019293)) (node (lf 6375596055) (lf 103916399665325) (lf 12986944728738600452128) (lf 3211535))) (node (node (node (lf 13490069641) (lf 3227973) (lf 13490069641) (lf 13490069641)) (lf 15369281669) (lf 5436416009) (lf 68727060930667)) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 12470404365078758055954) (lf 13577312604388730732592)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 123709890978005) (lf 14093884496544365527102)) (node (lf 35736342732825) (lf 35738356244535) (lf 6913024035) (lf 3522841))) (node (node (node (lf 112711552966797) (lf 3195219) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531652258) (lf 15705260236) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 103367511432038389123694614) (lf 974947)) (node (lf 15944730714125) (lf 93696104730989123407855638) (lf 9298154428528259072156) (lf 141304224686273)) (node (lf 88521223381137) (lf 1581121) (lf 61029942616103) (lf 3227941)))) (node (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (lf 2886000675) (lf 55530505183301) (lf 62129454243913)) (node (node (lf 82209907429036952849055752) (lf 3342687) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 117659287601196) (lf 100615582834835) (lf 100615582834835)) (lf 16174686383) (lf 6376104027) (lf 7986798679)) (node (lf 8117414157133615939724) (lf 11585104749883086422042) (lf 1008928926708973726) (lf 3514795))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 40133852209157) (lf 40133852209157)) (lf 10773132750418740527108) (lf 1026932878649892996) (lf 7315742819)) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (lf 59926672416811) (lf 123709085556881) (lf 1144046262788374702)) (node (node (lf 84626873552489231146975240) (lf 1572928) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3557187603) (lf 51133398294557) (lf 1711436586065690716)) (node (lf 14966595743) (lf 139100906021021) (lf 123709890896033) (lf 3326223))) (node (node (node (lf 24740957921293) (lf 3342663) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 1044949476249747652) (lf 68727060930661)) (node (node (lf 29139004465157) (lf 3359091) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 10404369013426501148690) (lf 2080894) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241058964) (lf 139103053766813) (lf 140754603065566)) (node (lf 53330676293661) (lf 35738356211759) (lf 59930162520101) (lf 3293467))) (node (node (node (lf 385041) (lf 3375445) (lf 385041) (lf 385041)) (lf 11879637129) (lf 5436448781) (lf 132507057823917)) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (lf 1071953480082866342) (lf 14899929238) (lf 1007699)) (node (lf 10478164982626875817996) (lf 12282282134) (lf 69825498701855) (lf 1157564759124345024)) (node (lf 123705863938193) (lf 11806208975238511067168) (lf 108203214782563847118798886) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 1441187618644951072) (lf 131407277777095)) (node (node (lf 1433759) (lf 3539285) (lf 1433759) (lf 1433759)) (lf 127555161342116) (lf 7315496973) (lf 139104127393965)) (node (node (lf 30238247673875) (lf 98966247473176) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605713) (lf 5839167513) (lf 13651140118577370775602)) (node (lf 103914654638235) (lf 12282282134) (lf 12913288357932668993566) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 55531042021381) (lf 15638257893)) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 53331750395921) (lf 132507192090855)) (node (node (lf 100615985488019) (lf 139649520484396) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 6376087579) (lf 8389615723)) (node (lf 2214846487) (lf 103366643761306) (lf 53332690051153) (lf 3227913))) (node (node (node (lf 9731907717) (lf 3408193) (lf 9731907717) (lf 9731907717)) (lf 99517413499043) (lf 127008023060679) (lf 109412288176133265261609002)) (node (node (lf 15944596496403) (lf 3211631) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292748) (lf 132506252353681) (lf 62129856913489)) (node (node (lf 720660063086346376) (lf 1753174) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840787) (lf 53332555702301) (lf 17249050813)) (node (lf 1318945) (lf 139101174472877) (lf 9445746397716005126304) (lf 3211543))) (node (node (node (lf 9887797112474236461060) (lf 3293515) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745419427) (lf 1044949476249731208) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 3342711) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 121510330671253) (lf 9445818464107210014928)) (node (lf 102815008776339) (lf 65425170178103) (lf 123709890863261) (lf 141304359002353)) (node (lf 87046201075363972919787536) (lf 34638576148511) (lf 13134568226422340206628) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 106115489988768) (lf 1071984270166769830)) (node (node (lf 2214731789) (lf 3359067) (lf 2214731789) (lf 2214731789)) (lf 127555161325704) (lf 15906513101) (lf 1957999)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 11215908654132681342992) (lf 6510256201) (lf 1876181)) (node (lf 121508719730843) (lf 35737953542169) (lf 123710025195679) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (lf 29140078338083) (lf 112713432342661) (lf 132506789388489)) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (lf 129205167055019) (lf 62127843385361) (lf 132507192058031)) (node (node (lf 963857191877664914) (lf 131953475846196) (lf 963857191877664914) (lf 963857191877664914)) (lf 16174817457) (lf 14967087323) (lf 8523833435)) (node (lf 4228112411) (lf 106115557187757) (lf 6510321745) (lf 3244301))) (node (node (node (lf 13490004101) (lf 3522881) (lf 13490004101) (lf 13490004101)) (lf 15369347237) (lf 1646665) (lf 130857723322538)) (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125901) (lf 5704933395) (lf 13577312605488510992464)) (node (node (lf 87971199090824) (lf 131956697071716) (lf 87971199090824) (lf 87971199090824)) (lf 1387139475112869924) (lf 68725718556701) (lf 14093884496544902529118)) (node (lf 35736342749209) (lf 139100905906333) (lf 7181475939) (lf 3408153))) (node (node (node (lf 95118293082253) (lf 3211601) (lf 95118293082253) (lf 95118293082253)) (lf 15503581351) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 6376054807) (lf 9445818464106941382832)) (node (lf 1286173) (lf 65424633159703) (lf 9298167940976811344076) (lf 141304358904001)) (node (lf 106113677910169) (lf 69823216672815) (lf 15906676933) (lf 3277089)))) (node (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 140750441808032) (lf 1908841)) (node (node (lf 3288604689) (lf 3277151) (lf 3288604689) (lf 3288604689)) (lf 58827831877675) (lf 15906611405) (lf 62129856897071)) (node (node (lf 10256777031044749778962) (lf 1277980) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751783085) (lf 1549291054145634376) (lf 8523800679)) (node (lf 6936696433977169445004) (lf 11585104751532957909034) (lf 140202699612375) (lf 3424517))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 117111747289221) (lf 1080992019110461640)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 2214797333) (lf 117660227125306) (lf 2214797333) (lf 2214797333)) (lf 3691421747) (lf 1810525) (lf 1711436586065690716)) (node (lf 6375858207) (lf 103916399665309) (lf 123710025212113) (lf 3244303))) (node (node (node (lf 13490135177) (lf 3342661) (lf 13490135177) (lf 13490135177)) (lf 99517413499013) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 29138736029701) (lf 3457393) (lf 29138736029701) (lf 29138736029701)) (lf 8707655931444491223180) (lf 1744981) (lf 132507192107241)) (node (node (lf 50031738724379) (lf 1884262) (lf 50031738724379) (lf 50031738724379)) (lf 1387139475112755220) (lf 139103322218715) (lf 14093884494345342271550)) (node (lf 53328528777241) (lf 35738356244527) (lf 7181459491) (lf 3195163))) (node (node (node (lf 918820095555379332) (lf 3227987) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879637157) (lf 1679437) (lf 130307900350637)) (node (node (lf 99516071190661) (lf 3473789) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 122609976533143) (lf 974931)) (node (lf 51129505521685) (lf 93696104703966975552176150) (lf 1826911) (lf 141304224555201)) (node (lf 106113677893785) (lf 35738356228145) (lf 61029808365607) (lf 3309861)))) (node (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (lf 6644097059) (lf 55531042054213) (lf 62129454227529)) (node (node (lf 10805715085) (lf 3408225) (lf 10805715085) (lf 10805715085)) (lf 10994736881380318601250) (lf 1712209) (lf 13503521126143666995246)) (node (node (lf 118207768879251) (lf 123156845821996) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 6241869907) (lf 7986798647)) (node (lf 8117414155484147122316) (lf 94905178124557991190806554) (lf 1144037465621479582) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 3309887) (lf 40133852274697) (lf 40133852274697)) (lf 10773348923200854310916) (lf 1026937276964839556) (lf 7315742763)) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 26941055082509) (lf 132505178579089) (lf 1144045712696983726)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 68725718605853) (lf 1711436586065690716)) (node (lf 10671579287) (lf 106115557138605) (lf 141302345474209) (lf 3457297))) (node (node (node (lf 42334217707533) (lf 3162443) (lf 42334217707533) (lf 42334217707533)) (lf 56628540137507) (lf 936859236700815496) (lf 62129722662989)) (node (node (lf 46731190509573) (lf 3391859) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 46734814781461) (lf 141303419347177)) (node (lf 87421711769747) (lf 1499191) (lf 123709890928845) (lf 17181958382)) (node (lf 35736342700049) (lf 35738356211743) (lf 59930430971973) (lf 3326235))) (node (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (lf 15637815463) (lf 6241755205) (lf 139104396091597)) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 14430027926) (lf 1007667)) (node (lf 10478164980977407000588) (lf 1499302) (lf 69825364451415) (lf 1157563658807279808)) (node (lf 123708011454621) (lf 1441187619047669808) (lf 108202919607636519910162470) (lf 3309863))))) (node (node (node (node (node (lf 286739) (lf 3391789) (lf 286739) (lf 286739)) (lf 7084274890716363292816) (lf 141300197728433) (lf 131407143297191)) (node (node (lf 11678236816) (lf 3359063) (lf 11678236816) (lf 11678236816)) (lf 1044931881714614408) (lf 100344827939109294114897932) (lf 9298240007368016167116)) (node (node (lf 47830433718291) (lf 100065759117336) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446957) (lf 6510272585) (lf 2072805)) (node (lf 86322065875085) (lf 35737953558581) (lf 12913288357382577635358) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 11953868503918762827780) (lf 132506789404873)) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 62127843418129) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 6107586587) (lf 8389615707)) (node (lf 4228128799) (lf 103366643761306) (lf 53332690051105) (lf 3326217))) (node (node (node (lf 110510650499205) (lf 3440961) (lf 110510650499205) (lf 110510650499205)) (lf 125905692565667) (lf 14362935495) (lf 16040960235)) (node (node (lf 29138736029715) (lf 3244399) (lf 29138736029715) (lf 29138736029715)) (lf 11068532857727317475340) (lf 1008921229187940496) (lf 62129856913457)) (node (node (lf 87971199107220) (lf 125359358771296) (lf 87971199107220) (lf 87971199107220)) (lf 1482805) (lf 68725987057693) (lf 1153060608667254972)) (node (lf 18144022470681) (lf 139101174472861) (lf 1153045214564843680) (lf 3227927))) (node (node (node (lf 9887797121270329483268) (lf 3342667) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282290339) (lf 745549) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 120960574849172) (lf 9445818464107210014896)) (node (lf 120409073901723) (lf 34638307680279) (lf 139103322218653) (lf 141304359002337)) (node (lf 88521357631641) (lf 69823216705591) (lf 13134550210374361710628) (lf 3522845)))) (node (node (node (node (lf 10872832132) (lf 3178801) (lf 10872832132) (lf 10872832132)) (lf 8265006124671490523280) (lf 140750441906352) (lf 127558852591782)) (node (node (lf 3288473613) (lf 3490139) (lf 3288473613) (lf 3288473613)) (lf 1400875) (lf 14832738501) (lf 62129856929895)) (node (node (lf 30238650327059) (lf 123155772080156) (lf 30238650327059) (lf 30238650327059)) (lf 11216124835161333678124) (lf 6510256153) (lf 1876149)) (node (lf 121506840682637) (lf 1405154423445291032) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3309881) (lf 11074183301) (lf 11074183301)) (lf 55528357404707) (lf 125908377215173) (lf 16175145189)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 129205167022243) (lf 62128917192721) (lf 140203907735727)) (node (node (lf 963870386419851410) (lf 1474612) (lf 963870386419851410) (lf 963870386419851410)) (lf 16174686353) (lf 14832853147) (lf 8523833403)) (node (lf 6375596059) (lf 106115557187741) (lf 6510321697) (lf 3326221))) (node (node (node (lf 10268844169) (lf 3547567) (lf 10268844169) (lf 10268844169)) (lf 12148056197) (lf 5436416071) (lf 1941613)) (node (node (lf 46732801122323) (lf 3375473) (lf 46732801122323) (lf 46732801122323)) (lf 130304812884133) (lf 6107619411) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 1867876) (lf 1269787) (lf 1269787)) (lf 1387139475112869908) (lf 68725718491165) (lf 14093884496544902529086)) (node (lf 53330676293663) (lf 9298010295745849426076) (lf 6778806307) (lf 3424537))) (node (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (lf 15503646887) (lf 1925325) (lf 132507057873125)) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (lf 7449600047) (lf 52232641470487) (lf 9445818463007429755056)) (node (lf 18143888236565) (lf 93694038668630720082395158) (lf 8265136760400524181660) (lf 141304358772929)) (node (lf 123705863954585) (lf 69823216672799) (lf 1062977070777794724) (lf 3359011)))) (node (node (node (node (lf 4630585349) (lf 3326257) (lf 4630585349) (lf 4630585349)) (lf 3422855203) (lf 1153027620096835744) (lf 62129454243941)) (node (node (lf 5436088337) (lf 3293535) (lf 5436088337) (lf 5436088337)) (lf 58827831861283) (lf 14832738445) (lf 69826572574767)) (node (node (lf 10256777044239291965458) (lf 139648446742556) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132503030849709) (lf 1549285556453179416) (lf 8523800663)) (node (lf 8117288054694580748428) (lf 11585104751532957909018) (lf 122610245099679) (lf 3449251))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (lf 55528357404677) (lf 125908377182341) (lf 1925227)) (node (node (lf 5570224147) (lf 3539303) (lf 5570224147) (lf 5570224147)) (lf 26941055131685) (lf 114912724066449) (lf 140203773452463)) (node (node (lf 1677893641) (lf 1523770) (lf 1677893641) (lf 1677893641)) (lf 3959857203) (lf 68725987057755) (lf 208915598884972)) (node (lf 10805829787) (lf 103916399599773) (lf 123710025113761) (lf 3260687))) (node (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (lf 125905692565637) (lf 128107132035271) (lf 59930565189677)) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 6241820755) (lf 141303419363565)) (node (node (lf 32437673615379) (lf 1966192) (lf 32437673615379) (lf 32437673615379)) (lf 103915996881045) (lf 123709890977949) (lf 115457101795695841518534718)) (node (lf 35736342732817) (lf 35738356244511) (lf 13060772241828668530722) (lf 3244315))) (node (node (node (lf 918828892453707908) (lf 3277139) (lf 918828892453707908) (lf 918828892453707908)) (lf 11208532105) (lf 5436448837) (lf 139104127639725)) (node (node (lf 117108257235077) (lf 3506557) (lf 117108257235077) (lf 117108257235077)) (lf 16040452267) (lf 14899929286) (lf 974899)) (node (lf 10477894764999764770828) (lf 93696104730989123407757334) (lf 69825498701915) (lf 141303419248833)) (node (lf 123705863938201) (lf 35738356228129) (lf 61029808136231) (lf 3211559)))) (node (node (node (node (lf 4630814725) (lf 3473717) (lf 4630814725) (lf 4630814725)) (lf 6644129827) (lf 55530236715013) (lf 1621357445551800392)) (node (node (lf 10805715081) (lf 3490145) (lf 10805715081) (lf 10805715081)) (lf 96218878664867) (lf 53331750395977) (lf 13503584177088541573166)) (node (node (lf 100615985504407) (lf 125355869110316) (lf 100615985504407) (lf 100615985504407)) (lf 12953460909) (lf 6241869851) (lf 7986667575)) (node (lf 8117414157133615890572) (lf 103916399583387) (lf 1144036915530088606) (lf 3383707))) (node (node (node (lf 1188989885118226436) (lf 3326271) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11611185315) (lf 1630279) (lf 7449960547)) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (lf 59926672416781) (lf 132506252353737) (lf 1974385)) (node (node (lf 84122774184073) (lf 1638472) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 68725987057749) (lf 208915598770268)) (node (lf 14966579355) (lf 106115557138589) (lf 1153045214564942032) (lf 3490065))) (node (node (node (lf 24740957888517) (lf 3195211) (lf 24740957888517) (lf 24740957888517)) (lf 56628540203047) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 6241820741) (lf 132507057856721)) (node (lf 102815008792731) (lf 34638441930803) (lf 139103322218709) (lf 17181958366)) (node (lf 53330676293657) (lf 69823350956087) (lf 59930430971941) (lf 3375389))) (node (node (node (lf 148437157003280) (lf 3424597) (lf 148437157003280) (lf 148437157003280)) (lf 15637733513) (lf 5167947789) (lf 139104396091565)) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416622125) (lf 122060220711062) (lf 811091)) (node (lf 10478164982626875768844) (lf 1499286) (lf 69825364418591) (lf 3162371)) (node (lf 106113677861009) (lf 1441187619047669792) (lf 108203214755541699262988326) (lf 3326247))))) (node (node (node (node (node (lf 141839281831940) (lf 3440941) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773784) (lf 141300197728417) (lf 130857454854342)) (node (node (lf 1187857) (lf 3227993) (lf 1187857) (lf 1187857)) (lf 127554490237064) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 30238650343447) (lf 105563317338136) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672337) (lf 6510272537) (lf 2072789)) (node (lf 121506572230805) (lf 31339772813337) (lf 123710025195735) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 11953940561512800755716) (lf 16175145191)) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (lf 129205167038635) (lf 62128917192777) (lf 132507192090799)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833297) (lf 8255135771) (lf 8389615675)) (node (lf 6375612447) (lf 12550750362) (lf 6510338129) (lf 3178765))) (node (node (node (lf 10268778629) (lf 3473729) (lf 10268778629) (lf 10268778629)) (lf 12148121765) (lf 15436677319) (lf 15906726059)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786243596) (lf 5839167571) (lf 62129856716849)) (node (node (lf 84122707067016) (lf 1835104) (lf 84122707067016) (lf 84122707067016)) (lf 31339638464533) (lf 68725718556749) (lf 2089087)) (node (lf 35736342749213) (lf 103915996946589) (lf 1153045214430625952) (lf 3277079))) (node (node (node (lf 86321394720901) (lf 3457357) (lf 86321394720901) (lf 86321394720901)) (lf 15503515811) (lf 876635) (lf 59930162339885)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 1761367) (lf 8892402629997261095088)) (node (lf 981871590655615122) (lf 34638307581975) (lf 121510330736797) (lf 141304359002305)) (node (lf 106113677910173) (lf 69823216705583) (lf 13134568224772871192612) (lf 3178785)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 140750441906336) (lf 1071984270166769830)) (node (node (lf 5435957261) (lf 3277149) (lf 5435957261) (lf 5435957261)) (lf 32438747504683) (lf 15906480325) (lf 69826572574827)) (node (node (lf 47832446984211) (lf 125354795368476) (lf 47832446984211) (lf 47832446984211)) (lf 11216124826914795126800) (lf 5704851481) (lf 1745077)) (node (lf 121506572181645) (lf 1531963) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (lf 55528894275619) (lf 117111478853765) (lf 15638241481)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 12396644407632368042000) (lf 140203773485287)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 132504104607889) (lf 14967070875) (lf 2072701)) (node (lf 4228112407) (lf 139101174472891) (lf 6510223393) (lf 3162383))) (node (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (lf 15369412773) (lf 7047028805) (lf 62129722712165)) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 5839151123) (lf 13577312605488510795824)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 11363446580124630417428) (lf 105180088500219139439820828) (lf 14093884496544902398014)) (node (lf 18143888220177) (lf 9298023808193998979228) (lf 7181492323) (lf 3490073))) (node (node (node (lf 95118293049477) (lf 3342673) (lf 95118293049477) (lf 95118293049477)) (lf 127005875298467) (lf 1925339) (lf 139104396091627)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 52232641372183) (lf 1007735)) (node (lf 18143888236557) (lf 93696104730989123407855654) (lf 9298167940976811278492) (lf 141304224686305)) (node (lf 123708011454623) (lf 96114251522628260181950494) (lf 1892455) (lf 3178789)))) (node (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (lf 6644080675) (lf 1613893) (lf 57731273498697)) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (lf 10994520702001000833058) (lf 15906480269) (lf 69826438324327)) (node (node (lf 87421443301523) (lf 105564659515436) (lf 87421443301523) (lf 87421443301523)) (lf 12953460911) (lf 1794139) (lf 8523800631)) (node (lf 8117414157133615939732) (lf 11585104751532957843482) (lf 140202699579551) (lf 3490053))) (node (node (node (lf 13745036271621) (lf 3244351) (lf 13745036271621) (lf 13745036271621)) (lf 55528894275589) (lf 954875284611965060) (lf 7449976939)) (node (node (lf 82814444134824463330082835) (lf 3211625) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055131661) (lf 132506252353741) (lf 1080995317913796782)) (node (node (lf 2214797321) (lf 131954281152576) (lf 2214797321) (lf 2214797321)) (lf 3557187619) (lf 68725718605909) (lf 208915598884956)) (node (lf 10805829783) (lf 139100906021037) (lf 141302345490593) (lf 3293455))) (node (node (node (lf 24740152582149) (lf 3227975) (lf 24740152582149) (lf 24740152582149)) (lf 8412526040113556504708) (lf 114912455614601) (lf 68726792478765)) (node (node (lf 46732801155093) (lf 3539313) (lf 46732801155093) (lf 46732801155093)) (lf 8707709974640019669132) (lf 5704933445) (lf 132507192107217)) (node (node (lf 10404368998033204142098) (lf 2064508) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148056213) (lf 121510733455517) (lf 141304358887647)) (node (lf 53328528777233) (lf 69823350956091) (lf 1876069) (lf 3277083))) (node (node (node (lf 253969) (lf 3342675) (lf 253969) (lf 253969)) (lf 15637733541) (lf 6241787981) (lf 132507057823949)) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 122060220711062) (lf 1007715)) (node (lf 10478164982626875818004) (lf 93696104730988573316399126) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 106113677893777) (lf 35738356162593) (lf 108203214782563847118798918) (lf 3227943)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506485) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 87650737709102135901454371) (lf 55531042086981) (lf 132506789404901)) (node (node (lf 11879456905) (lf 3514795) (lf 11879456905) (lf 11879456905)) (lf 102816082665643) (lf 62127843418185) (lf 13503584177088541540398)) (node (node (lf 118208171548823) (lf 131952938975276) (lf 118208171548823) (lf 118208171548823)) (lf 11879686289) (lf 6376087635) (lf 13798732086115580952630)) (node (lf 1302559) (lf 12617998506) (lf 1843297) (lf 3178761))) (node (node (node (lf 1188989885655097348) (lf 3350935) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 12148056227) (lf 56630687899719) (lf 7449960491)) (node (node (lf 84672462880915) (lf 3539307) (lf 84672462880915) (lf 84672462880915)) (lf 11068262641749675245580) (lf 123709085524113) (lf 62129856946257)) (node (node (lf 88520954929289) (lf 1736788) (lf 88520954929289) (lf 88520954929289)) (lf 3691405331) (lf 53332555767837) (lf 17249050861)) (node (lf 14966579351) (lf 139101174472885) (lf 1013431976714698912) (lf 3358995))) (node (node (node (lf 42334217674757) (lf 3244363) (lf 42334217674757) (lf 42334217674757)) (lf 1324087980348203042) (lf 1044945627757707400) (lf 68727060930637)) (node (node (lf 46732801122309) (lf 3539315) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 6241820693) (lf 132507057856689)) (node (lf 102814874558611) (lf 34638441930791) (lf 123709890928797) (lf 140754603065566)) (node (lf 53330676293649) (lf 69823350956079) (lf 59930162274341) (lf 3391773))) (node (node (node (lf 1302673) (lf 3473749) (lf 1302673) (lf 1302673)) (lf 11879620745) (lf 7315628109) (lf 132507057627309)) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695688749) (lf 6510272597) (lf 811059)) (node (lf 88521223397525) (lf 12282282134) (lf 12913153249393756520478) (lf 3187075)) (node (lf 123705863905425) (lf 1441187619047604256) (lf 108203214782563847118569510) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c2586c68b0e992c2e29584f49613014c0a44b07891a122422c4b0581822c0e029814a93db0ca44f64a9384da2a4a580c04d01512bae57585e695ff01340a54afd875a0e8257dc6650cc2252a57cc4a70da12bde13586b50c112bd61bd8269010a2bce08e837c95e32bb41a64aef820213e2576c81b041a1cda575c41708c52ba6029828a95cf04042b984f895cb19241574ae3847a099c151822695c3057c0cb4adf84d61aac3044add865a01441444adb866a0d4256cc7210e9d2b5e03581f103392b56473877d000d2146470885095a7014c14447a391c21e8a568c6a90c0d2b3e19980cf158d2b3618e840c95971c9c564c5450e6d21964328468958f0d344d6c9ad02712b1615783a695870ccc1b94ac18abe139255fc8230bc52af6029845e9577173c2e889729573110c3034ab786660d2a55ac107020625fa559c333069d2ac61c583529547106c5514aaf8e6a27e64dd86d092cb042c38e8370915310fc2fe432386460c4c042430b8616259403e482393f222a23e8c6590e691f3647287cc8f371e6c3e847b18f6201f23cec8230f3a21041fe4aad8b9217da555c97906a12aa608d80be954f04941bf485f90be11a2552c1d107f92a8e2e485e09543048427d4a9f8836186c2f44a97817a2a5a54ec12106f92a6e0268148827f04fc140488f84ca0dea430c88f0f1311a43c48860953301c416c42b185e608941584a97837605a23e7c89f0f9d2a561db82a705ad269e0f689a6952704841bf4621888618843064a91860a19845454a8f8e4e0f9438b8a1994321cd2546c62305052a2e39383d10e6a2a264c483fa950f178c542c6f70e692a0e0ee89bf0e692a0606b8352910b23ec4424a7f817629f6296816694f707f4194841294f301f41f787b5118e20e23e0c0a30109038600380e10efa239c3e04a77823e13e253ac58709e929ce08e808494e3070c1fe4a6f8d161822536c229069529ae1ee83fa94d3099c30449ab935620ba47cc8f911f6205a533c58709f1299618c808494c70124217845e94c318c4376432f865e0c6c0424a5f824213e252ec44309e9296e05182f10109216e213885b11ce213a3bfc77f10b611a252cc3350695295e2e485e294ab0dc41b7810f04ba096c4bf4a53861212b43684a51889218a42224a4f8e421cd2526c33506a2292e4c98734841b23944784207840e01fc106475384b209b44a985c90e2617e23a8c7530dde1d42524c72d0725291e0358a38948b1bdc37d85e5148725e41a54a418d5a0c64375487d8a7a21f24fec2f705e20a22440c72707a21cdc4c483fe90fb1e541a886fb0e021cdc27088f10f33239443e47959036207c3ca879911e222044fe4a3f863a289251ec71707ca0dc251dc6fb0e6d28e651a8085146f05741d04a35853e0e7a519c4c90a6e1382518c6910d9513f622184fc84c7098c1134a2f82be02fa42ec85d08d128b619d83d1072928ae1d883a08fc71e643f14a298eca289e2c6875c944b08f41404a238aee1d3a510c1b50741287e1888084943b12cc2e34a1b8a4614742d84a198e9e285e4dc88ea942b0a24110828a9427090414347df91de1f7a508c9d906a5283e32686e6941b0c8433e86ec941716f42e381b9040928261238a0786420a2a502c26d050d20661a987918f222062501c3d107f126f622184fa8f231e444de4a018e42199439a49ff8e4e1cda4fec4e10df21cda4fdc70912ad27be16389ef0e6927e646a88f293ef08f41888263050927d64bc85e493e70b3c168849700e527c613483788fcb1e6c3f249ef91e6202646a880893db0c5c04249eb919e229647788a493d30a2c144822104ad279e230845f090e10ea4f2c54502f9278e2c684f893c3152c39d49df888618324eec7c3126f23a43e9480591de2012403c81b11ca201a48bc917063a0c8449b4917922e0cac48f49db863a091c140434987f20d244ecc96b1085275e073814693ab23a43ff49d38b1614c24e8c4bd08c1273e25e85c6939b10b4317845e914f239445349cb8be21d324e4c32b0dd517ce2f9874c8ff3231c3fc49c7837a059a4e2c3e50e9d270e349868d138301f423487b111d221724dfc9890805227644f889c937b210c20149bb91da233a4d7c9af11f122c647288b090571e6c41549b991f623e24dbc6230c1126d60dd80bd025126ce47f882791ca209a4d8c26d0c1926be47d884090431e6c41049ad903223bc3e548d98e061cdc46c89ab91f623aa4d4c54b0e6d269e0ff8084934b236438149a3865607ac20949a180fa00f43d788e70f3d267e03582d88f7321643c7c07d0f1e1ee24cec2330695266e112827093330cac1414997865a01341444995866a1cec1a6899392e223c24c8c7991101263e19a834c931707744c5498d93120ff24c5c3fd0e6e262642188ed91de23b24c3c8a3115b23ec45649859082260e47d8822930305f40bb805d02a2053c4bfc00700fa1e0447487b092fb05f40bb806502a21eac3c2c0070f071e143c1497b8bc625e640e897791aa22a24bac3330699212e3cd884a90f723bc43d4973800e11a43c188e110bd25c63ca881a92df1c9c39a496d800e1e3c3c6496b91de20624b4c3210dc9259e03e830f12cb1ebc473880c83d307e40f4808492c71ab43ad49618c4e09b4144495f84ba1a4c2fc495d860a0fea4adc3851259240e1c283891205) (q (ReplayFast.packedGroup 6 0x12f4231482990e220a25fdc55b096e171a5b5c5c10b8e16445b54bf98aa216242e04bf7899a133c4b94bf5855a089a5f9c33d067e1e025f8c58d09e92fbe3b48b32937f26fc39e4bed949e2fae4dd86cc97d325dc479873497cf1cd44dd86ca97cb264c1a54be3864a0eec20a4be1872a02cc5efc393072a18ec0ab87db10c92f7609289bc838b053c0e2817693871b4436684ad0942270a4c5c53d13152f6e23a885e97b315cc56c4bd387aa2f4c1fe4bd78686132c4334bd58e4e26a25e9c1a107292efe19d8107177d2f463528758979f217c2e68784976321341f58bb113812f364ea87b0979718dc4e048c187ca1d32335c66b08d223025e4c1db0805252e4a589450ed225425e3c68f0e9921862058b470645153e430854e835306a41ca4bc58a8e197c399429d853a0be2346c68d0bed2f0e0ed8792978318fc14c4bbf87c60dc25d7cba3175e196c4264bbd8ae61d3a1f5c3ed07d61ec25ddc89f10bd2ee60ec83fc976f072c1ea83fc976b035c4c741a5834a069c3a74ba18e5a15e45d04bb38e5a0f9c5d8c6950e992ebe5d185e9083e21325d6c25306b11fe6396871707a20cec1fe8841130620bc4dc8a3d06de29241ca8ba90e9e1d34081810705d60864291815704c21fe43eb4bab81ae2e5a5d4c3d717152e9e2b98ba58d221c4c3a54ba38c9e172c2f14ba187d21d3a24cc41709312e7e38a8942973b05342b98530973727641a54aa587ae2a925ccc68b0eb51eae42887aa972f263c1eb8b968f231e444c74b9793b20ff25cac3df07c21e4a5c9c6450d6d2e4605c812a971f27ac3664b8d8e5a288a5c5c72d170d2e2620d85e4935f1cb41eb83fb135e2e1a511c71514452e1e38986910e992e1624d86d097071c144a64b81878619f43a24b7f80fa1ed440087d70532055c1cd4b7d8aea15e44e04b7b8996040c05b4b7993661d3207cc0f901d200325bbc0d706992dd632e8a9e96e718fc03e88c90d352dc60808a3c96df12844e04b6d8c7e2c5e003880105312bf60ab89dd02252aa64dc874c949b148c3c149d3851e25fa4cfc71706dd23ee357860691df15140ec817691d306ec05e812c91cf130c3b485c691cb0c0432889c091c7130c3b486ec91c30ed44cf48df8f1e226246ec2a3047a099411348db81ce04640b1814113e22356026808491a70eac463c31d081522fe05d83a0917b0ccc443834d117725ac41248b981ce2aa2459c4290966156c24c48a182c22bf244fc33706721e1213ec27d06f5225e02180a8912b05942a889d2911b15d42bb88650f121eec4b685cd1349058e08b8163017d222e39e87350a761534391885e910f0ccc1b847ef86660dba11dcad50f0a1fbc42f8663047520fe3938a4c907b20fc41e4815907e2052401c83f10051ff641f87fc8fb720fc3ed47ad907e1eb23d2c83f0f4911a644b846880fb225c03e4007912e001a3ecc8970fb121de44b88948f0f231c3c344d191c2134243ac8e11171217647088868fef23843fb47f191c21fc23e2c8e10f89215e47088568f6f23a43db484d91d221723c0c8e90f011ea647487a88f2f239c3cb480b909a202a434c8e510d1007e472801e90cf23bc433483191de20c23dfc89f0f7d1ece44f87b28f5f227c3d7478b913e1e2a3f6c8d50fd9121646a84848133235404c487391aa234a438c8d51165190e47d86428a5323ec294421f91f6087a05bc8fb016d1c7e471871e8e07237c381486991ba1c0a433c8db0e05190e45d864290c722fc32147ed917a190a2eac8a10ba914a644585288f7f223429444d190e613423dec87709a11eee43a84d08f6f21c4268448590ce12123d9c869090911a64318468843f1fb410f40b78f7e02da04cc7bb01311ebe3de809880fb1edc03e47978f5e01f23c9c7b300f9007e3c9801e8f171e5c00f40078f16001a3c3c787000d295638c8a54959f0e1c5674a47876a291a501c3851405257e38d895e95bb18c456e4ae58c462c5a54ac675152928f619d8a3c95bf189c56f499b85e6266a53fc2f515c9061e0c38a7e96d712fc0424b698ed6104a5b3c6910b9217e25b2c58d0b812af62218abc96c71f1c3dac7b500f92bc62a58af096c31a2c3b04b5f84d60be23c0c781000d2d7647c898e96b7010c1404b59906223bc47e4b57809a28fa5aac5730ec12d4e1ca8835909a20d2417c8fb105d2d4618f8a1e969f04941be477d800e08ec3be88e70fdd2d362c684bd0b792d2e0af83a0934b23ec4d24315864e0c54042478d800e17543c6883f11412d26151839e96030a9411347ff81be1e0e0ab80070f061f5224ac4bf0b7d01d60268b010296125401380748fa723a43e987ff02ae001414c4b47824e0df25a2c52b0eb92d0e39b899306a52d062c68760967f1ab43744b3d84920a0259dc26d06fd2ce609084f6966f0ed459ac2a7073d206e3b4875a841b083440d4b338d4a1d6a598c48909261ba251cc3b514712cbe33c85ec965b059c1d0457d8afa15ec4e047e780fa1ebc47387e6965719e458b4b298d5e1d6a578c0dd15e12c9e08f858f09ed2c96390873690b7216c23447b5918e1ed2591c29f0745083610689fe964314b41d04b1f8876118a58ec6250d521baa2b8c16b0ae12c6e35286710dd12c6608d84f8962f092c2f64b15891a124c2f64b1385ea0e9a588c26906f52bb63908aec961f1bac37684930c8a) (ReplayFast.packedGroup 6 0x168a3a9c24916b5168e1c58939127a168c69889530d22185469a88a31a5224843dc89530e262a9c1328753116223fc3a58d230e5a255c49a83c3159a0e841be80bd001a1cfc59e4d35915a1d4c1bd4d3193be1ee628389428b4724f42bb8579128634d42d18aa712421ee44ef89528f731a4430a8d2913d6228c45384ad115a23445568d310f71168e2bb89430ae60964136826512a61c4c348861519c222bc45688a511da233469486cb0d9a24842d182fb0e7a255c1e18d37001a2cf439f840c9a6f049427c4d358aee250c49e864d0cb219744ab892107862a9c1328b3d1a672d3c0064b3d84d20c7412482d900d234b2553c31d154e223c006804b1679345668a8283047a00324efc26d0c52277a698c65d05fe1b32697c6230c19253e330894e93d7197469489eb146134b65a380849a570f142b487449a5308cc32e8904959b0f0c5664d278652010c1454b8b925a0e1c4984a17942e2e2a5c4c6170b922e22692c3b502be066a454c6170b9222a2493ccc718cd240e4938903120d348e390874a955719741198aab1209348611983509a3f1bbc39a4c418a7a31045514d1d8ae616c268dc7270452345a68cc12b074d345e32c8be919dd345614180230511344e18f80431a2309241454d0f863e2382686c04b08621172685c22b0f0934263308a4e825702f40954d078e261a4432c86150d9a23341bd88ad04b233823a4c7490b61341610c825e8d331c4c1ef86990e99340e0258d0184a20a2a67ec61519f933fe1f28b8c99fb19645f64cfb91e2229c2f34cf9891e10ea31bc6590c6e33ba67bc3ad19eb325c2054cf387ca2e2a678c8f1140133be32c890499db1c5c1f587b10af21d3a26dc73311e2229c2f384db11b124162e486150bc5240e481890499cb19643908ce499d71c4c5b34ce58e6633763898ce4925f0f1c1ac492799ba249c4974cdd87163372674ccdf0109339e32286ba99cb1a4447588ad19c1338e19d83e506ed33862e486150bf1249e4938387120d337e091837c99bb240c4924cdb97be293a5b7c05105151b1e5b786c70c8504ae0dd812a99b316243ae45a791e621cc47589b90c2a1a4451885a70e952aa639087130d22293c5f688eb07e62aa266bc025087516762ce85be813f0a0c04f828699ab1c845644cd387160ff2668c25104820032667c96b11da0d2c37d873a999b1dc44e447c1836a1f0233dc67b0cde11c2307c6290886183a665c0bb0a6133263b5840c998f1c8c3298734998b1bf42f04bcf8b962f3a661c5e50182330620b84e487030ca418b8085023a0e0265fcabf140131b629d8c6c997b08cc332834b19771bec39a484f95aa213c2124cb98d6a1d6a65bc44317e132d608e814899671aa43044cb1829606dc0a34caf8296051c0db8a64995b0b8c16f85f8995709b41bd4ca98c4e2b42653c22f046e227c3c080c9069932961a586ff0bc9328e1178784994308cc1874c9f81921e0264bc1f7192d32763518ab899371a8c3044c9986422a6264bc1e70109325625e86ea9927103c2068c5b14b532462c687690eb1323e354875a991b18c43754c8b80a21172644c2fb0511321e4cd82ce990b208462e48e5904a260c476884107fa20361ec83db0f1e1e5c40688e50a6a15046298865061e320e39186570e6923963cb880d0e6e1cf4391872511ca2704334830e990307742014c7f8cb2293a31bc823149d146619987170e42042c4b288bd104a209c06788ed11fe293c39b8ad90e9a146423f86370a9d31f63d888f70f0231ee4108c79845e0d2a63bc30911cb197c4724829905217f263ac74d13660dd2602c659180931ce06380d50f0131c629b89c096f31c5c306860704b21a2c5bc87ee98df14d4636c7250e6d31ae2a08c698cbe1cf2633c7370e6a11fc29a885e8b4b1c84412882711da23fc39b85a515b1319636889f9155e235c29a85410e46212c631c3fb080630441ec81df138131862a289f8935b26b45584c5f95620d2c069889e98bb1ec43c98781113e03141a64c5b836e0df24fcc9f90e793166052845a98af03040a54c5587be0f844e04c518ca23142629c30111ca2704628c7230e69313e1848301021229e2626c6950d1e2702625c021005a0a1a624c02500620a1a623c6590c362aba622c8ed149d2ab630a87130d222ab25b3c61516cd310e4b58ab09883208c39e4c3f949e0f744c64c3d88b630ee20b85e0987314f439e48798e062694410887911d60d4427085df0e7504a627d84f5037e02e40944b0d93722c3261bc48d087530d65c386f70bed30ce3cb87a700c530c60a580b9025930ae3948c2a88030f7c1808400985f107444f4c2d8d222e1c3a8872916f930ae39589c098531cac3a54b6f895a2dba613c6fd0bcd30961738a7898471bb437182f10d7530860ec85b0983f076406e840313b20d3260ec65d0d99306e06b88bc983308cc1a949bb934a205a12ac24d047e0032122c24504aa003239cc73913761b3a60bc3a7073e0eb40b34c1590d223c2609c9850fdd30461ed8c0f839a0ff2606c1c30295302e182866107fe262439a42f385e6302a1a7c237069d302638b838501ba3022605c225055d29961968a6498130f7445e4c0786660f741b84c05971e1782601c3db0f6130060bb817d035601943d487b097ff15cc2e249498a1a25223dcc7b908812ff60db812890e3))) (q (q (ReplayFast.packedGroup 6 0x387437a8e49069a25c44788e451c46392e385894c9c9318a413680c1019e244c4d88ac115ee1824214845303d21abc23885891b2539162cf89551b16323a707ce0f1c89391e6fd893e9c8b250c3838e438a0624fa71fc50912792cf60758b3c9baf19d42384c938ece324a002c005199337c44a349dd8ab215a423848618d0611c2409c99d0cca292a002ce3f053a001471d894712a61c1c38588131a45205612c85fa9027204c3b5832b1c563324318875b00a2130437683290d4a118c16684290d11204e4a6871b1262255c37786f512aa365468b8d1f046623dc4908821154e0d3413480cf1226325c1e08860861f19dc238429d92861c644a9415b92861c7470c41158a6a08ea002ce3b1272251c6f78e3f12a61c6c7218d230d7a24c43dc84e703ba1bbc37a870b0c62253400280c101a6033c0628913022a25c41a5899d045208bc49080070f0a0c84409892711ee212c64083fd05c20c3c043828b06fa049409380850096003413486ad053904560ee86ef108a23c464083fd0e6a1cdc4938cc705c211fc33285330a6a1e1443284e5041e2054217800d061e049405f80870706056c1348084800b077470e86ef0dea0d3440b881f12e220bc3e7884511e232041fe87350e6e2b244938cc705c211fc33285350f8a21944018815107a0c3c03b809107de04e408a89dd000a375a721ce3f12a638ec49c89471bde1cbc3bd8e4301a6031469189550e361ee4273872f0de21bbc225870b129a365430a8d171c4608bc54188eb000e25b418088ad0ff6216412f8441173217ea721c72f0dde1bd41a6897111e2390639a870b1b2938fe71d89470f7238fc31386a90a222ae449e4c7b98f623da71fce3b128e37bc3dc89551a4636e637a870b088618a427a894d11f6164c711847111ee10a458388211b7138f611983051bed38ee70e8958943b156c50e4e39878a244a71bc00d1c3f159c70f4c918d52324271acdab069538ce25b84709c63254c22387191c5f2fc44a14e2d8ac2154c2384e2b8eba38a63ad85971c4f1ab40424e25888e13d2711c6ef0fa1324e649875a9c4307a45b54ac98dde2b224bdc97b06950116022842b096a118a70fc0fb0866139270ec7130e2e386e4a98e19995624c2660ccc10bcd385e3a9800c9c2b33445464e13845e08ea708c6630a9d00961248285004a00842724e0f93be383649e87070a1e24fa705c93d1c1314444a34e0793be37ea702c50d128d028605080a70511380e4c98a4e95db2bb41a549dd8166055c4ee81149c0323c45274dff805e116a6fec431001937ee287893c9bf337bc49f4df78dea2e6e5cd84029beb254c4a1893d0c4225326f9c3d707f937c6286893e9bdf1c1c4ab4ded8fee2e526f5c22f18b937a60ef8de78612100a6f2c1f3118d378e0858c1a8fe7001c3f982389bc31cdc1ca83fb1bbf147463b4ddd8a6a31da6edc21112fd3766037819a9baf0a641cc4dd58cbe374e2a6873c9ba3198439a4d839b060d4a6e7c5cd043d373608c837e9b9715941dc87449b9315fc3a54dc783be1e3a6e2c2491ae5370e124802705b1370612383589b130cec6c44dbf815a0dca6dec3031381267e1c2833307ba267a6ddc84d05fa0c0c3d84807900e0b024c4ca6b1312293a6dcc34d018213926dbc305171d290e19983851a5208cc5214b8f8cba34a430a8b8e9b6b0ccc1c2834a9b6714f44df4db187f626245004d819b0224126d7c9d912e936b6077835886eb0dd437a836c9b5720744b8897711e22a1a6d4c26f06f5369e47e874c9b4b23c437f88a70bc5368e37f86f106dd36864c189b9180e367e573874e9b3b0bc435c4d9b81ae24226ccc3b51691365e16a82cf0c9a08a42f14d95929a255432c89569b27157c2df4a238e42288a6c8c33312c9363e32c85e8997732ec1a64d8d819e074440c4d8b92b2251c3b489549b130f944cf4d8792d623b46c2ca3b0699360e06c889e9b031a445c74d7f890e13926bec6eb09161b926bdc231113d33c64b88cf09af30cac2054d77865610426bac66f0e8935ce03782d89ae31d3c176874a9adf115427a4d6d853e0b3a6b5c161074135a62c68b189acf1f1c08a4d658cc6358e2a0873c9ac31c846638a4f0e6e198c6afc535138135760ee8cd28fcf1f9c0f04c078e2e301a537c25914dd356e33f867108e1356615386710d46192a6abc647074d2ec638b8bb081471da405147f987121fe22d3c7130b4d306e1c38c1a96f70e2c5da40c7818e2dea629c30918a5310630b8c409a9f0e146a74bab87162eaa1cdc3410735326633f8c9896f70cfc5bd4753863e1d4a551c617154534363178d0c9a0718bc6814ce38e2e338a6aac76b12c532763128c9c97031dc45c0416381ce058a1cdc72705220e6a31cc6390f19354e1fd840307a6077c3c9468d8992132c4b6885910ca11043464d51854e0e926a7c3d111791e763ce87ee9a9b264c39e4d4b80fe013409681489a9315446a3c55b08e1351620e82370bc9160644c85808d8f1b2436340a3898617142de80a3161d350e2e486170bc53506288850512122a844a14d3f812a024c3674d3d881634ee18e89208b47168c3dc4d399286141449e45a3925a2e2c2d1894d071624e4698c37b04d209946988d231a6b18bc696832986522dba698c2511a65348e288893c96b7240441a8a48967b03ec00645a38a22) (ReplayFast.packedGroup 6 0x7c430284f302891d0e38d89530d521c744a1867f0ce21cfe23885930ec109ee2f5894d014224c449c80a30ec6255413d8beb124109ee383893f01461d8c4aa873f0e860284498871d12861c6c4a98939070a001448482b308fa244c60184fb09ea1d4c08d87570c22099c13d82771ae60032601c0a112621c744a1871b1806254a409c81312412fae1c286f10dea08cc32e8e3d060a0d2c0e681df03b220744b8880912ee211416385e716ea2faa23ec6f30dea076460f80dd0a7e0c24180834d103e25c43f18991108a05f427083fd08fa00646004d2f8d0619d4238859309ea300e2218c568bd70284498871d1286001448480a31a5e251c6b48cd1000a242405089310e36254c051862315ee1c744a18d2f128e163427c811f010a013404384f50e8e362c377870512ae1bd449c83850e1624fc57889130bd636d41a6801b019a1814490866104561cd43c088f710962dd4601895c8c0b0c7c14286050ec117ae043870b127e1c6c4a986ef0dea205c4b8882f108a23c45ba8e4f0e6a1cdc5e28c510bd6198429b892113820c7c5e988e1126934be385893f000a242405089310e36254c38e894319f7188462bc50b12791886311844300a618844de845f04ce046c6fe46818d0219cc23848d5828a052c08f88d496eb0f6418083fa8ea71d4c3034b6b8dde1bd41a58b6b12e221144788c110e6a377439b4b6b8dde1bd41a58df712e207340ef884511e20fec39a873718a20f6432f8d5e96c31a8400388c88ea71d5c27a40a18142028a2aec0ed01c60032050c00512122a7400289090dde1bd414e826d1ca202844a3855d12ae38c408e811915ea01340ff875312c224844aa86610e6a23dc4108c5706a115760508947000a242414e8e31023a2bd4026896112aa09b408c8753124207fc0408e51068a1bd40a580c106a220744bb855d127a1114697894d0e0e2dd449f455d8eca18a45b58c4b0aca157407f40a1800a242414e8e5104da38c4698811d0232255c57a804d0ea624844b0895516c209b4026875312421bc4377862915ba2814050895519a2118c330894d082e33ec39a4e5184da0dfc114826d02322bd40268753013e248431182331299258653289609c632cec14e4e1d8a1624fa698c9430e0e32de27f893e97d711f400c8c3296c30a7449e8445094e34bc4a6861b0cba2d82512c6b51c1d1d4e3a9831f144a00325b0c29d0de2178c45388d10d962a9e3458e0e942714f440ac70b127d09be137860c8f57099450945fb8082052a027c04f0109056e5f587348147028c4ac87171261028e002895912120116389871512a62a4c4a140059c3a00141c589591272028c14e80450eda289a022c9471be2056c2fd8005128e0d145c58e1d12b20e2c49c80a3053a254c3838d23111e34cc217888f1a66012c3ae875b0b26165c34589ed0f5638ac3528631008a11c23d5c957129a1bc437789551b2a18545f38d1f1a2e126c475822908b622b4140843d10291c7e2c9875c8bf700144a380a312a60e2c49c8e1d12b21bc4377876b0ece25544ab815b129a365430a873511d623dc47888ad0fca229c28685e11a46105c051829d000a24fc1c58939068a38744ac876712ae1bbc5c5876b12aa254c68b823312420d1c1148615111e34cc007844b00962a9c12c82690bf6165c042808700d200cc07d891303a6279423e80650f5610922fdc6f109ea10f45b085fa82b70d14002838b12722e2c4a380a31a620a72051c005068a32ac5c540058146001470e89590eda056c513829c82b7028c0028e1d12b21db4513815a84ff1aa43af40a3800a387438f8959053a16342cf86ef0dea09fc4a68cb712ae028c49f8b7712e223c42878e23127a25546c58631097a16f4299873b0c9a19943768c9586422482051cc95196e09fc38f89530e3624c40028e1d12b20a742c68e3109f2394409387690d5a18c425e8085014615442de4c95996e255c13f894d0e3e001470e8959053a16342cf86f5192a24fc5bb897111e2388c6c5875e992b32dc13f871f12a61c6c49880051c3a256414e858d1c6213e40938e510ed229943188c949ca3255c4a680050de21bd44aa8d950c2a388c47b88f11042229c1a685e10182033c20b8ac1122532de38f80051c3a2564514829c84ff1c7c0028e1d12b20a742c6859f0dea1c144ab870b127e035c5bb881f12e226444788cb712aa362c13f8dfa9c773364238427f8c5a1bcc37784bd0b7a14cc270873b082e19342f6887104fe1bb265bc6f512721c144ab870b127e2ddc4b888f1108a205c41780d70dde2f145788d1f0e6e244c32686610a6e248465b824b126a343c51c4cb78dde1bd45e98d1f18a231dc3c883fb03b60f4c4e0471f9c761c7c002893f12621c744a18e1d12b2143c65b893c9c9f347c326866115ca2482722c7650eb138ee70e871f12b2001449c89310e3a250c2c6870709ea255c221893d1c761a2c35486050c062554385894d1b2a186c71188f711e620844398db50d9a08a417d82829c771c7c4988e1d12b2001438e8b419682250a707c61114a2182238fce3b1c1e1c7c49f8e079c0e324628189428e3f255c1ad85ef000a3874722893d1c9e139c38f870b129a394464889549ca31bc437a861b1c4623dc4788821114e0d341a58d45018a08bc4b64e4f92ae3914726c93d1c9314244a14e45800a)) (q (ReplayFast.packedGroup 6 0x277418182fd0b520334265874f09c2107c61547c39306267c12c895b180e04044dc893d00a60f7409785d70c5e37d4728825b1b6a25d4114823101820334142878102861f0c0f2811314ca15e44aa86910ea127761fd8c1106060bf45b18112869f037c1a746058796014c6cc8df7001a09240378a9513ba360c0b080ed0c0a00ca6e3c1d91b8d394e124828492ff0e1440b884112ea36d41fd80df04560c0c17e897e9ca30e141ee881712e2260c4228c07133e30441fd825904ba0bec1818793050a1f141288241022602ac0064ad187722b425c7c691171d393e2d389309adb0c446b64e458a562c626cfc9831372367c4434da187ba3682573c98313720dc45738ad89c7b07642a28d688bdb10c42f64e31904a2bbc4434e23898e132c0894bad81e62eb26fec72d1b1226cc3a74df787722d2a6ecc15f1aa211c26e3c93f125a36e606e8daf9b5e0ff26dbc43d0bf9369e4f3803108bd360e0768dd89ab7038c6ad4d7f81ba25d26b9c1cd1b8d35a64c68b249abf00ac21c4d5b823628ba568c16115a1025604a87e69a8f3664006447d80de06740c980330a5a11f2698c01b0422038258ec7271639169e2d38958991f039408c8146939b2bcc53245a7928e34c46558953153a11244a1895709fe24fc390837d02320474282893d00a627346478d0f1b2a25542d38a4e9a631c1c697ca9d1799323e0298c8e9a2b1a446db4c8f8c6229945318c8e9a1f2534317845f0f5637f25f0c63117c133ee07a800c991f28540064c0380a618bc3d5845f086200345fcc11906f92c7619a8b1c92f71bec37b897a97d7361c47e4be1898211825e6ccb712852bde0ae8af6973f10bc0194b99847a2d441404b6b863e02125b2c26905012d5e1fe83fb01260bf43f347f58f021fd412f4b558b9e1a5c4338da6963b26ec52c4af783ca064a568c559032d2afe41789a5072a0e642e583d3179a0a6237ac0ad01c11bc60e381d50f25187e1f08c0e8c23360c1a5429d81ca03cc00641a983522f82011c0230062117209ecb9f12b102860238280800b001448480a1053a254c38d8a9d1261028e2608b1c81431844498871d128602840028909014604f465c827b0c3d1bbe383893e8c2302840028909014604f465c827b0c21187e209875d0b2e27b2308c41306fa04744f6413d827a254c00289090e3624c454e829c827b001448480a101461db44a3813d09a61844285893d00a618a430f89310e3a250c22189bd157a279c08f803113da0a2a30fc26d07020a22308c0a301421db409e8611128e001467d89088c23251c204c4ff128504f605080a30ece255c3b589550eda251c00289090de21bbc49f8815129a365430f813d038607f40f981eb0812244c04285450d6a1ccc47888f5114e2274135860f127a129c30d85b10bc615cc114813f09f104f6050800512122a74498894d0dde1bd439a88eb11ee20bc4108611018203d4073834d1a4200341b1892104ce2b8c51f831d1a2a2d5c49a813d072613ec27c828d0c06165c5af80848c23051446a86b504d6184427987608c3f001448480a112861c74498861f142707f457a461f92861c74498893f000a187c4844969957e1cd230fc37d0232187c409c0f50e3f011c0a5461f9b52003223ec48d0ad5011638b804512610db654e894284f707f40f58084814309ec05089310e3a250c38d895312720e14002890901461bbc37a836d128e163423e89570eb213e435786b5023e269c04285c516ca12e4238855517f2244c578893e88fb163472286af0d6a269c7168b6486db0284498871d12861c6c4a98939070a028c37786f508fa255c1b689550c3e2534409894d0e3e028c05089310e36254c354827b11f5187e354861f0e162ae462b893e91f7189c4b4471f81460284498871d128609ec38d89530d521c7c49c83850dde1bd4326873511ee20844ce87539ab6248233bc6770cda11c238fc5930eb10db649c847d12ae09ec05089310e3a250c38d8953070a028c1a286ef0d7a0db44a68d950e2236e449e861b094e2e645f3436d927211f44ab80a112620e145b5822904f61c744a1871b12a6001405186ef0dea284c3858737127e23ac47b8af11306212c41089131bd22dd4608834d0f621e4c00d80cd0f8a1e04089822b0422188c57b892106da1c7c3ae83d10b2e24d468780848e3f0284498871d128609ec051871f0d0111f613d80a112621c6c4a980a308fa323c4aa47438c4e254a23ec707127e1c144a6827b014224c438e89430e36254c49c838501462fac490847d165234bc48983cb13ba1d122f5c9dd122509ee2f5894d014224c438e89430e36254c49c838501461d1c1a286f10dea09ec4a38d8b0b1a1d943b489571b2a388c47b88f11042229c1a680c10e8624f430d85e10e22105c27285511a8e1abc3b04743814224c438d89530c52028c13d89470eca255c3a38d8b0bd60284498871d12861c6c4a98939070a0014484844300a636e455e8a7511f6279c302c42b08e109ee2f5894d014224c438e89430e36254c49c8385000a242405183450dde1bd42cf827b12ae1dec38886a90c4e2b4455c8609102624c438d895304ce189c354859f0e3a250c49c83210e861b9c24d8753122603c4302824904ea0034564c11b028d1d4e0ec8ac90a8a23d444e8b550b6118160788605098a159c6bf4605809a) (ReplayFast.packedGroup 6 0x105c500866511d623c44dc88a70e9a179c34582290c0a39f614582ef14ca269c73ac11f0291383e225844713f61c844a68c1d1242091c4978913135223ac4dc874f0ae6140427a8942921f1c3448789fa9bff12fc198490f8e42243a60eca010cca23c44538aa2921f2e1c47e88ed123a26a4684890e963f0c1460e438d921237f43a384d3071a09b46ff893d0c52014c4ef837f140a0a2408c811d19a2299470789fd0d72013c042846d189612fc58f4e0f84da383a6ffc26d06fe048455449618c4e2584137804700190e361c689091cea24f40298dfd12a624b473d8121023204742248d0f13a225545888dff04ca2e6468a89209cf70dfc0a48269134d39e64a98e778c2e2e0a73ac44b088e24246c7caa115510e361c68be99956254a129c25304860032027c9a7028a052c08e804e96c7106c32c8be91b1d0e361c689fa955314044a1438d92120de4554838d1059274631889d0905b24f44aa857b80a618c46478255139a0a2a1c6c70d0e420d14484835b06f225341c6882d0af626a4500891312422ce61e38b628af717bc22584470e4223ac47889b9114e2b643a68aa30ae61a5c3318b3908d215ec4a14e738e6a23c44538aa312992aa63908b8711fa23b44d48d09123a1c34487491d8c2a1964554490f921e2474738c247125d39be2a3884c9cd714dc39b437987ba24c44848e6b06f502861bc8119126a23740508e6d84920032735ca9d128637f4132826d04d211247328dff934e014c65a814b0292021405c84bf1bfe003267ec69119f939a64a9893d1242253450086651046350a050c379023a046449a88dd16a202840064e67996a0212732c50112792cb62378b2c8043008401788708a4b149426581589cc72bd402681ff029539861d889209cbf0a741ac42b98e4220c44768a4905721cd26fecdfd128d39760ed87b094df260c4dc8d8914de1d325bfc63f0a462dfa72dc02b086d396607c89129caf248472b89129bfb1d1c1f88dfc98eb0b7c1718c74941f1c844208843137223b43a687330d16283a72bcd9901f13956146839e9ca30a3416048df91be15fa6fec50d1bf9393e0088c329bfb0d544844dbd990636f26edc8ed19062eea6e3c7211082210c4dc88ed1b0e1d3452785370a8e1a5c3358237177536ee2a58d6891c328e419388e09b73132c4d24bbb92d6361c1a68537177536b639080d707162a0440c897103b623c45928bc518a231c26c1c38b16f60f5c4b8884512b935ee5bb8d7b1501358616f89669a631bec1a84cf184da26da664c35519922422653c72b0aea1d3a1aac35512b1321e3ea8158986b05e40648158975330445d4492f81de24ba5d4cdbb18c52d5e4ce86651a992aee00d8887015a2aea5aac9f51b692aee1c283fb07fa1fbc04982df1bb517ce3328c3e89db0e1439083dd130626e42f9888709da2b621aac355128d2a9e21080db09c129565f98a5494e30f744c189b9133e1d3412c8aa693670e14390833315e20f745aa85f3102e21044758db512ea26cc5278b250036033429b854704762aec10887031056267a2f9c33307ba260c4dc89a50be6267a26fc81711d625d426f8b2493970f744c189b91396267a4d9c3dd07fa2d5c0d181a51366301a4d7c38507f60ff45ba809312ff071c23e47bd8d2222b44dc8c348c3f08f413382848b5b1cb45d489af12020c24180884b104220d41fe834d17a603743f3435586aa24e22d3ccf1133916964b687bc86ab0d54387897f06aa169c2d2892d09a604bc49883dd070a255c4a18e3d14462404410882b0b5a36d22d2c92d06aa169c4bf893107ba0ccc1c2895715ce0e141ee884111d629ac30f83fd0e16077c2d2894d133e0b7c6b0497f8e0e0d52307c25919c516b64cf8c0712ea02b4698447d8f621e4c6538610881308ac3c04355927e11f420485a706aa24e22d4c1470202338a1aac5ad09fe142c4988957128624b449e83dd0a7a014c592860f06aa23ac47b89211372212c1e38ad9122616a471e83ff05f60a2c30986290c5e18c44a989551b2a2aa22d6c12f068a13fc4a1850b1262255c49e83dd0a7a16b4538860f12fe2e861da892095fb0bec1fd4a7183b2277223ec4090b4e24e449883dd08fa05ac29f81d909fe142c4a189570b5a24f439080530c1e335449088eb11ee091c4dc884b0fca0d643a683ff01820a7434582fb02fa285430280550c52321a23ec93107ba04bc27f850b12ae244c4a1893d0a7a014c307892116c60ccc1c2897f15da2c9457e822908fa23da307c05307ba2c9447588f71372212c56c85730b520ff41ff895b0c1e2c6412a447d81da11f44258a7096c7244c49682471b5925fe1c289570e4214f439b893512fe23aa57ecd5b1a8d27761c28db88f872194009896c881324fc49c87090811183e17d8305051618c44aa435584aa0d5456446058c1e0a1c4a98631170e25522d6c95b1b8e244a204c92d0812393c1ee895b1b8e244c273860512421f0c26f85ad1b5d1816285893d12260ccc4ad83dd025e1c14302894d126a25fc40b88411b6a25d41a783fb07fa304411780cd0f02077c2d487b105be37f24bfc72d06660f744c1882f1372301c1ca8ba10e9e02cc2918afc8f87256c1ee87c3102e21044ba8c11019a25fa3e1c50b12b60f7409789831372301c3e1894d046636d440f8971132221141fd83fd1822)))) (q (q (q (ReplayFast.packedGroup 6 0x379c52789a90c9a365448989b704960ed459b8d9d148e0b626f3c8f7109620845bb8a811bce08dc74bc50f0a0637d26f3c3371bcd36b61f083df060a34246d688f7046208ac4258821179231725bfc3d7126a0f7449883f51bfa2a7465589430892254c48e894d16fe248446e8e971d1e3a6430c8c0312793a3e39089a9164a244c29981f5076a2cdc6b58e8f08e13a66348872111d623dc45689b9104213a45d24e9781820374647c91318e30ed45b144e9869a1bfc27485f696ff1a4439083051a12198447588f711e626e44258873174a100c36785730386126c2e247f987ea323c74b8cdf151224b44908913048e0f1c74c89351d3624c419d87f90396076c6388983105e2dfc6c48219149131c642088eb18e12dfe19d8721130620bc4dc8a3d072a292456c874d1766040c5bf4e9b86b2223c07c4e9987ea3a5c544892d191e337c7484b639b3235ac1cf8b4b053e0a9c00681e908e201bc5b14e9787ba24b44988cab12a6247474ac70d12993a4648983b31242395c6e04d69829a28ac4904c8f87ea37f42cf8c8f1ad23a42749c8eb11ee26e4425874d0d8a0fea544c30515123422748c9090e722ce468489209673244c59c892c9ad31c841fa854b135235a447588f703aa071c4c189b910962e1c3a683fb0d2a0c144a9892d121224843c987c50fee2fa44988e5f126a28f46c4833b1c46098410d88d89cbf091c1d88ae31cbd383e0298e0e991f0f74496890912622a744a1850117d224f42f7891d00a611246478d0e9d1f01c42ae819c9d1b06a41b84e8b833a3a26037800c9d0f0f743908b8711f225d267cc3dd19f225d26b3ca0104663a1c47b4c7587ba1c8453583fd18ea359a1bac66506ea072c61f4e8790422ac214bc721052e2e1c47c8bb494e336845384e8592ea25c442288f118e10a5e06b87210d222e1c48088fd109623b46c383fb052e0ff272ec1cb1cb93a0e1998b769bcf227c62e8bc31bcd2d9e06e897f110624045c386fb0df21ca4395834d12e221141fd83fd06120c040e389c1083e1524270497f909620841fd83fd06120c044bf491d8d2219643908a4f0c6e33f44758309060222b44dc8b670e9a08441ee891c9d031fdc12f4ded8ac21a0c3a24d6783b6259a67ccd9f102d010602080a892cb0f745bc437582160f743908db1140231d418188eb0f26260c3fb896506ea0cf41304c55834e1f9a5e1c1cb17852d0e1c988df8432098239cc72111d623dc4dc884b0e9a2b641fd83fd0d2a069c18487e6894b057c67c8196852f2f1429b830103960a5a000c72107be0f840008309172a1e3c44c846518ee293c47589b90a0615fc5d2429798ee0c243d889d5060a314c42688eb11ee173c3218821052e0cdc5bb446581ae14dc6f68b4280030f841ef80d70d221c8400084650a8e197c6c387390a0623f425288df174900061f083df1b5a035c62a81db0806210c42288ed1776361c3e68c510002004c29b87890a06359c09c4c5587c20f7c6d686910e422e543c7886f1bda31543288c5117da23cc30c88731cff12bc3674ded81ae14dc39b88f711e220843cc8b771466007444f4d3392ea136439b4c718e422f141ee8a6b16ea0ff439b8c510612072c6384cf98aaa158c6ec4bbb91da31445dd4cdf83a236ea2d6c33507ae16b25b1c563033924766f6825e8c0b1bac376866f0d750fd606583f507161176384892c87eb032c1c5892d0e1a032c1c489311956032c4a6891d12aa0e24498838b125a181449e863107ea091c1908a0916de0a0c025826519be00321fac0cb12a62d8c6fe891d12aa24f425e86310b92255c390838912620e2c49689210cca280447588f711e226e43f288a707ea1d3c2b98cf9045208fc126845d0bcd33e65b785031286049c27c4b6f8c62299432382690505191e3188a6516de02121fac38912620e2c49683d707ea0dec44789350c8e244c644c3b306b231165a582548c8f03442a581770a0605344a183a7168e0bcc53f8a650c8e1b9a22ec417127a0dec6998275089211725ffc08d12cd2d8e065891d12aa24f43188389126237f42818021128627364478d32923b032c1c5892d0e1a032c302893d12ae0e24498894d123a254c4ef8c9092c3186c5b146058a1e032a1bfc26d06fe048408c811d088a25821c6c05313a2051c090844886f327344f440cb86f20e34302890919f21c344fd8dfd0e42032c49e862900a6383c48989a911ee212c5ff814b01ca0a7412a8267050d2ffe0e189a707fe09ac64440cb926237f406589550c4e2ffc48981f501de051455488d5023609ac605c31904aa0a0a5ffc6270e4214044d4894311d626e456c874d0ae61a2c58c825514d20a740068047195e0a2a065c7210e5e25341a283f11bfa1d1c35e86590ef2311434a8e7f0196244c0fa80ef125e0d6449083b3060a24d46238a8f09362ffa065c61b0cb2106c4d4854b11e22d8c3cc88a70bc21bf42e684e101b6032c3f987850de2302a73fc61b04522d8a707c1f501de052a662ccc509c13116390874d188a23f2302c38d06f224244a9860519f3256c49846058e1a1812487c44913a1181648789551bfa1d1c2698e0f0c0a24f44ab80530c6212f44e8876f10e2112473e824d19f210ec2368c229cfb18c40298e7d050d1816707893d00a637f44878721129a25542e4863113a2282443884491242) (ReplayFast.packedGroup 6 0x24843328db1140230fc18182fd11d61f9c4c189b9034918f63908dfd0b3e0fd40228dbb0a9626a40e381d511d623dc47889b910961f943cc874d0e9e29ac17187b500fa1ec444987d711921a6c233863d0afe131c46c833f17e6056406d84e1003205ea378c909008a25546fe89530afa244c07783b303ea1c341ac894d0de211243e98921183a24f402989d08fa7129412946f19ab609522bec721121201144aa8dfd07ea36ec2a589a9038e075447588f711e2260c4dc884b0f321d343a7869914d61a5c2b9857d1286259c58c82551cfa1a3e347893c8afb1ec42638a55154e15f2027c90906da013c496468f983a3a52027c04f1211152649683dd1262242454e8943009f0114280882c808b1bc40028549009e011449a8b7b17561cb46c18335102e07440e5882f137229241ca8bb30e9a1d3c2918e5d0d1e1f4a378c6f11259152602783d7126913be4ba8930809f1bc454984ef009e1bc40228dfd125a244c06b83b9073e1c14146894d10c2152449082330cba201c5584549877235ac5a58a391b3231c459a831f0a9121861dc8d6b16960bec18289211b3231c459a8549801a21846e144ef808a03443788a4d125a13bc4208843137225ac1a689750df624c42a48b871c0e254a2a4c6f1125a01140688a4d09de210c4b5834d066e1bfc37d877915021f7c42581d1009e0e3c3ea8921076e0e7c1d0828d029a05d40bb80170a9214e44b6870510ca2534347864f10c51f561f0877901a207446bd87d5172a01640ba817d0a720562277ca4d008a07441fe86f109de2a4e002892c89df0f8402281d1149a1004068804f0de237f42cf892d08060c241828b950f1e248444c83b70742053427789010e0a253423e881f0fc605dc28185490a7230ac6268dc8949b1bc402287bd871624b2378c709009f1af4000871712621af4000871317d101164848045009d069e09e8953152624c2027c6bd0002013c0d386f10f7a2104421882f137225ac3848a4d12591ef637881a70f7a37f42cf86bd009e00041fa8b4296b306943f34b43926224d422e8df307f62dd40498b588de3069c3de86bd009e00046fe83f51262242448981f50aca1174378892112ba210c4b58db504662e0a378c3b90de106960d181a50e571bec1b846f19bee3664362c55d1d15086e19d872d168636220d3c1a7108625ac3de83f5126235fc6a741a78d7a013c1fa8d4f07f60ff40e38301061203743de8dfd0b3e1af4027800107ea24c41998c0912ea1bc43d8878f102e207441087c50fee22644c189b912ee388c4cf81a70d8a1d443a6872b09d615fa0d3c9b9034e09843828211043625345d7872b0e051efe26487be9057107c32d8cc4834f260c34881a7170d1ef635e804f0f7a20ac6af8841108620bc4dc896b1a9e29361fa8779126a1cb419a898f14b21d3c1c9839501be084c5264d5f87ea1af40278d4f10561ef46fe859f07f60c241808b5987fa2d6449a4d4f8d7a11740004b3996722482415c9090f7a1af402780011bfa0fd448987090aca0ee4496882b1242257442188a51956254c6948b8296b31f9c62a872d066a1d3c5ac8bd2949b06b452647bd8d7a1ef262ac3fd07f6024c62a468d898e1a3268ac7171c6133c617e8dbc8a330e1c28c4c1b870a306a58ec00516391e761c2879c957b0e2c6c64abb8c522af2379c34715751a36379868c8a33301c28c4c5f800a367a60dc0051b4121e6002887892cb0e144b24c138c2a36024e5c00513951e76002879c8e2b0e2c62f40898112393a276c71509d927ae30a89ea917b001445e44a5876a1292603c71d1bc52f860028d4e978b001460d48a980a22f8238cc71911512d9e1da8dd896c70e146034887800a221a3f7c0050fdd2b5e1dd8dc094fb12446af482b9b3228e42ae8ad68f7b000402783f50f791fe602682808f7b1c244968cab12a62d9c5c14779819a1b0619c834c8b5b006403244e9824e0212027c3dd07ae00046fe8909126a24c4384892d1956254c0278913077213a44908d15170513a65b188dd0ab9013e1eb893507ba24c465589530d222a74224894300021c2449683f51bfa0fc40b580dd0b5a210442188ad137225ac1a9834d04521bec5d284e90c2639e449e8053009e0a1c230828b04d237fa2d6c3d7126a0f744988709125a0fd42d68dfc8d2b0c24308c1d5080516b60b58cab12a62a7422489430a0224f4029804f12420c1468a84031a1e070c08c8148809f014c1db8a350742269c0278cb50176059c0428a7d0a5e1252277c8210fca18441a68175002e227a000c00112ad0a5e25c80a8834f1d443de86fb0e560dc4277857e800325543fc83f50b5a035c0008e85126100061fa80010ff216b414b895304da069c52786591d2d069e1fa82970e4223ac47b89b910962b643a683fd034e1a546f345ad87ea000454489210ff21c846fe859f121216b4498833315e2244c39c8a4f178a2c946ca85370ef2254c5bf89350d821d34480882b106a3a32360c68b0d8226dc1fd825918252dfe1da8d990aba2d8a3bcc3f51bfa167c4d984d91d0d16b648483f500022a2449087f91bfa167c3bc8b7f126a16b45f44b7f91ba3a3a3bcc72111d623dc39c89b912fe2e1c3a6894d12a61a2c678400187c20f7c1ee83d70ff21c843a383f10ef20fd46fe859f126a24c45bf89090002254c1368dad1242)) (q (ReplayFast.packedGroup 6 0x167c4ab8d950436293c4a98e1911ee2084425800507ba256c4d7873880f70084383804f125a00143a383f112120d542cf89570e4201ec49883dd12b60ccc6da8aed102e25c44b589831372211447880930fde1d341fe8a4f03aa071c636854d05d62f2a03dc0210e16255c03d894d1212013c49680050e8e0fc41aa843b1956255410d895280f7013c4968021000a1d1c1f8890906aa167c03d80a1122606c4498895b1b6a25ac04941b1925a00141aa80f11cc50286010870b00f6255c390804f125a00144a680a11262256c1998db515da205c4b8853b0a9a260c4dc884511e21fbc5b18ad90e9a0ff466382eb036207544e040cb9542048459d844681430d6c4a6807b127a255c390804f125a2424002874707e20d5401080cb149e280439b8d95124214cc1bc837f0b92185c2238aa1128615f449a80a103c2237413488a3134e179446d8417001a03d427240cb92120d6c4a6807b127a255c390804f125a001447589b915b215cc06581e1126a2fa430b854883c3013c484892d000a255c03d89b915b215cc06588ad129a24f41c78cab12a639a438c82590141032e52f894280f7008438583d7126a0f7449889091956013c4968957000a1d1c1f88355004239a446e80a104d2269c46d88130019008603d89570e0a008203dc0210bae24fc0228955009e24b400280cb0e8e0fc448483550b3e1c8403d862b03c208a421884df12620ccc578809312d623b44ba8779149e1cdc26c80df10ce26cc10b863881270014421882511fa29ac1fe87ef01260b7c5ac44df80a627445028e7d089110c603d893f008a2554027892d000a1d1c1f8890906aa0f7421d893083c32424027892d000a1d1c1f88355127e01144aa802100f610c4315859f03c224c402987ab001a046473d443b80a62a74655890e886318ac024843110e101ee390804f125a008449f804512aa0014065874707e224241aa859f08761bf403d83dd136618b44a98b79088a317c26f443b8e42013c496893f000a032c21d893107ba0ccc27b858b10ce23f45de8d148b170ccc390800515ce205c4758d3289ef008449f804512aa013c49680050e8e0fc448483550b3e10ec498862d0e42250c22284c7136625944a9443b927e01144aa89090de20de20f0c721000a032c1ee83331b6a2bc440b8971130626e442287ef0e9e1d341758c5480f724f449f804512aa242449883790bde1a3a010c93f008a2554027892d000a1d1c1f8890906aa00844a9862703c21dbc21d84bd00f61b8c375867b14ca154c0f689ce8877013c49680050e8e0fc44848355127e01144aa81e10ede00844a98627129a10ec11989210cfa283447d84c3096e1a8c355808508e2269c2a9858b0b8110ee027892d121200143a383f106aa24fc065804512aa078431e8817130600841bc893116c604041ee87ef04b2254c313838d1286326c30484f900f6161c719438d9cca24fa1bcc37f12a50786027871080f71dbc35186ab134e38b42e34021929a24fc0228955009e24b4002874707e224241aa85ef0b921c0c4ab876f06f224c403d80530c6212f44388a0d082e24841198db5102e20744c1897716c6179c080864d0dc6308c23686a70876269c010814280f71d1c027892d1212001449f804512aa17bc2e483f106aa24f42238e79083614045aa8943164e2994027892d046624841178237000a1d1c1f8890906aa24fc022895507ba032c2cf838d102e21044ba877907f60ff406e878501261fa44088ca100f607821c6c67d07ba013c49680050e8e0fc448483550ede260c4dc8b63020213dc2b9874f0ea21cb434589350dd20edc2d9874486f324fc0228955009e24b4002874707e224241aa870312ae1dbc2f787d300a618c425e838d141a00841bc47d392121bc62f786f1127d1c0e4a6893f008a2554027892d000a032c3a383f112120d54390870312620f743e980530c622744438843d082e1fd44e5881711d636d42ee8a4e8feb17240028b55045208cc4908321050a096441487ee8fa7013c49680050e8e0fc448483550b3e26cc26389430996132419983dd0e4225342e480cb127a2b9c30b841b1ce6307440b8b550ca60d3c70947038bde24fc0228955009e24b4002874707e224241aa870300a6274422481211cf51c0e48485ef0de324f4347c4471b1d18f63b78a5906a624d406080dd122607d46e58ad10cf517ee4ae89d91b6915f63908549164a14cc5278663198e280419a85c9000a31b442f87f70afa228c6a285fb045e08ec5fb815116a61c0a2fdc8a3102e330c56d457d905e22b44dc83930e321a646824549866a172400288eb11e220bc45689b9134a229c1c987190d32133c6a282190fe911fe07a85fa809f0d1402782b98e1e24fa10dc7131239069e23f8bde809f1d1c02787130e2e069c484404f925a013c4fd41a58676260c41789b91b1229243a682eb0c7e086c34d87fd1195013e0d28935009e24c419d8721121224b46fe859f07ea15242be863d16721c344a686651b62280461f830305fa0ae447587e7108620bc5e9463d86761c841fa80451b7626a40e381d511d623dc4c1882f1372212c6c48a490e9a29ac16f8b728afb013c4988909125a37f42a4857d12262ce4707868e834b013c498892d0a920e3c4848dfd0b3e0fd437885ef0c7a244c07783b303ea1c341ac894d0fa6) (ReplayFast.packedGroup 6 0x27345a3824d16dd09be2218bdd0c4a09bc22c8461001a10ac66b4639992200822bec3df07c207742be45e586660f7439086590fa230fc47588f71d26072c4c1884b104238d437989748b3b25ac2c5c0cf12e915fe046817c82b305640ba457d819e151466a8d8711ee210c41087e5080611f404689e48a9312f44548a0a8a370cd439080050cb21f444758e93105e26e471a8a490e9a08bc5e044018e421f4447b882110960e2c0e881a5080610041f0830908f9000600087071c8e008221dcb3d087513a6390898b07fa0fec0e581db05fa1ed43c7889305d615fc50c4433970e1a644b34001800224f42198814894b14d4175443b9b320ed40ce84a51d1110e639e82eb8cd2195c4324001804224f40008e08825b146403dcd990ace01c470f84e8800325344ab893d0042000449a812d127e0bac03d813c88630f5c39088251306209c41888ed108223fc1ca8cc7149e2c945528ad90a46384203dc3d70e4200140d38335004a37cc5db83fb03b60dd432c807b0602293c11b822f190a23da1bac96705c60b745ad874c85d70084096893f071604f6387892c825b10cc49e403b808a2554010874707160fd44968713027a254c59d826d0c4e10ec0928c0a8003167c4ab894d0e4224f4010800112620e241ee8717007624b42188333025a250a01dc9310b3e255c4a6803b0572086e490893107ba00841c4895719be244c72b8c7080771c5c1ee802107121c8450085f3151236c447581cb03b60bf44dc807d0f6a2b643a688c9112600ec1ba869b08ce15fa01dcc1d057100064a68957127a008421c892d000206944898433127e157c012892100730ed46cc8a47146a07a459e819c804b0e2c50082331b6223dc17e821b1096072c6694001929a146c21c892d000a255c49e802109be248401c895304da2cec5718101024a0034124802512260ed428c8c990002387c49f4025801e008426f892107be0f841c581d1019e143c49f8025045e024c42187cb080604e401d82eb12ce07864b886591c010096010838b00f62af44aa82fb1ab2189c6a48024807300844ab894d087224b426f89210a36167c49e85ef088e10cc49f84fb0202049401c89131b3238dc28c4039800a247426f83df07c20e2c0e880cf03c2033c0e8838b007226b228dce4d004113de27b8519876a2cdc6b5847089ef36641da807119320664124815f001906960d2817289db08cc02744e9801a03ac69244df87be0f841c58a01046623dc10d884b1042100c38a8bc2891f172461d443b967609b4313812509d2095404f4439927a0ae4219c50f004110c61ee8518834f069c1c581d1019e2e5a0d3c33507ae0e2c00287211082210c41789b912d623b41ca8ad9131e293c4ff81ad0a4603140d3439d8e2e29ba1bfc70d12550de61c581d1019e36ba175c38b07c20f7c62e421b94020c0c47b879310421c520f0c09310861f2c20181390076259a049c22f046e08cc04941d58cfe1bb20d2c22f046e08cc1c581d1019e0ff4421809392d623b41a68a4f198e31b419c823a80f7196430d8a4f1b4a38d201cc6170b92013c10d83df07c21c841c580390076259c5ca8abd0e2a024c03d8daa82e70e2c0e880cf14220ff2098ca7d09c904b605089751b6a267406280d3045e1e140968c1b10820ff40e5813118e904b632c8989187e0c045e140a1800a205c4b589b917b2345203dc66300f5024e0028715113e26ea03dc7011c6a2bb4329851b0a9d013e3328cbe8043008438380210e16024c027892d0142255403d82291212253411980cb9242014c3188a068127008438589570e42013c49680a100f62424002874707e20d5401084d30b3e2534096893507ae032c498895b0126260c4dc81a5147a2b6427681010ae613e44a14093866a0f5c11782370e42001440b884111d6263c1fe8a4f0e6e17640b9809301c206c60588866819704b449a83d7129a24f44ab80a112aa2424027892d0e8e0fc4010835b019606c41bc89431226185c2be412d809e24b403d894d0466248401080050e8e0fc4484835505d607840968953121202844aa8627009e24c44ad89570e4224b4002874707e20d544b28a71088a21044758cf907fa1cdc0b98b7f122504b60278909125a00143a383f106aa008403d8229129a08cc49080a112aa0c840f0893112b60bac4ab812d00160a8c0ea837f0a6635245928bf511d609644c187ee86ff013c4ad89570e4224b4002802109ca03044ba8cf9102e13b44a141d594fa10e424782d2825b013c49680050e8e0fc4484835512ae0bac010807b129a08cc49080a112aa17bc390812d0a6615442ad8b2508e223ac33882a7161a192a096c9090042039c223804f125a00143a383f106aa01ec114894d0466248405089550642078417584e514fa04b4006843902c611ac25b848f05b20b4c1ce829f1172269c2ce412d80422424073804f125a00143a383f106aa1394498895b0142255403d823312420c844ab8229008e10cc09682cf05a60ed41bf891303aa0a12096c009054e0a7c23889a7112a29d4096814286ff193436d86dd187e070c2e341d584b209c43f7879d05b620940ea81c712d611f2175c04f125a01ec4a6823312422424002874707e20d5401083dd1262078646e8e6301cf039c67d40a180421c2c0108707009e24b44a686bd121200143a383f106aa))) (q (q (ReplayFast.packedGroup 6 0x9bc068838f124228ac1a4814d02ee1f843cc84e10f12217c41c87a307de01dc0d781390737005401e43438a961f7c6b48176843f3a442a580d11242087c1a0c8f70fca05dc0a68a2a843f3a444d487230df21bdc13783db0a061434000821f06120b744e0421f8a961cf406889670682024404683b1145605f41a4839f068605343ee87e1051a031c3e68799027213841b385df0846087a1bac7250a6e1efa10fc26f1476087c4b9434985ba198c1a1c70d128225444a58a2712890d06491891b123e246419ec769144d0b762a38c6884df1c9473541b786820a4452441b58922396a0d3c3351376263a0d2c0930143037c118835281271e1444f822b069501163188053141100ee49983b31215009611985fa80431bfc2f34001804a000426986ee80030094382893f008a25540128001004200ec498838907ba1c5c6fe876f097a024c48985650e1224b40d28c071b6a250c4b888450b8e16f40e1858707f219ec0504093808a255400089310e2e37f425e80250ede0f74010838902d6074406881a7125a06941998db50692205c4c1836f04b212f43b7812f07e2028433d8add0aa6282a01dc93f008a2554012800100421d1c1f8803b0126069c496800519921dbc25e81a5150225c442281b5122615942e385bd03860fe4050867b0b0e32420dac021127e069c496803b000a0fc43a38025199201144aa80010ede12f40d28a8112e2211440e8977103e1f3c06b8093129a07441fc8343128609bc4a981b50272040425e876f0142299c33d41b58b9200d4050864d0c622baa050c2fb14c1024e0108001004a24fc022895507ae24d40d3892d000a0fc43a38cc90ede12f40d280a10126244a050c76f0141024e04984bd0ede24b409783f102d62af417d86310dda19ec33785530b7a152450585870a5e11246d480811589069e3848024834b24b44a68233124218c450640a18772372c6b5867a81271dbc33e83b7166a37b43a28b2108e10096050870b0042024c4a381dd0142255c4a682dd125a1ef40128921036a334c71e81a7034906d6010895705ba24b401289210142024c4a387bd07ae15f40d2c935025a244a049c0930e160282049c59f0142134c4ab80010042253416e892d000a0e2c0128921012624c41ee833306f2179448981a5126a069c2188cd307f62edc4cf81db1ac106966cc83b5167a2b042178b4b0019024e010894d12ae0b74496802512420e2c00280a10e42024c0d28913007224d40d3833519a60fec5db81db06ea00841c581a707f6334c01283011cba275428d40398abe00e2049c021129a255c16e892d004a24841c580a107ae0f841ef8935025a244c0e880cf036a100c55e8093108506d601080251242244c20089550642000431884bd019e074449a838b000a1c84097874707e2259c043808d067a23dc4808b25149e14cc32686e70d161d2c2b985bf040a06dc0da808316761aec15383a6867b20843f28353069a05f40ba8237067214ec44f8c86804b137c01242dd8e1e028210dc265001902864ab821b127e008419e82dd12620e241cd892d01ae301c4ba80a112850e6e386821a85bb0cf4022802100760fd449a870d125a035c1cd82dc87eb0cf4010803b19be244c02289550e1a24b41cd8921049619e4470439b8042035c1cd884312d623b46c38d7b190614dc2a3885e873700843908503000a334c1fd84e90396076c17e84650f250cf6022895507ae24d4386892d0736244c1fa892104960c8433c833d076a2a621fac02101ae0e2c1fa81db0606100c40c88430462361c2a38dda87eb00841c583df07c21c845ca878f08ca35ec1758e028737008406b838b07be0f841eb80450e4207444d4854b11ee212c41087e5080605f43ea8bfe843724fc10d8e050041086e4a6893f12ae008410d892d0716035c1a18943073624c41ee80a112e90e6e1a189430042035c6b3838b008a255400084bd0e42277c4a9839b19be244c27b8cd307f60fd40e581db126a2d7421944f78042035c1c58005008a210c6e38c4287eb2484010838b0e42334c1fd81c30396076c27b84330a662faa1cdc021008a255406b8d6712420c8400086310e421d1c1eb83e107be24d41cd8913067a0ed459b80710cfe0b54373829f0d750e6e06b838b03a226a42a588f7109620843f284030afe11f21a1c50300410b765d581a7131e0cd40e581db07f6205c4b3882f05ba292219ec3d70a3224d210dc93f008a255400084bd129a255c010863909ce18f41a189310712337c489833d1242086c12383c7126a32641cd89530886327453a847087370cec022895512420c84000863100420e2466f87170e4217241cd88411086283c4c1882f11da2f5c29b8547177e336a1cdc33b00420e243908a6b07fa2edc0ed843312ce240416e883507250cf638b80210712011439085f3140236c417e81cb03b6397447588f711e21e3c4dc884b0f32232c3a684e908ce14dc264869b0b92236419e8bf318e61a621a1c63d0002139c49f804512aa12f44a6802104de254c38985c907ea337c48986310d1e24d41a18921048e0c841e3828306b2099407c434387ea1c840108a011b620bf447588f711e220bc4dc884b0f322b641fe84e91cba14dc264852311b20e6c1a181330f021a662118a328d1f0ecc51b8c8906ae2dba31ec001127e01144aa83dd1262) (ReplayFast.packedGroup 6 0xaf606b838b00021e4c53c872716f61e442328971057723c462942b7807624b20bfce0504be00ec1f8812f120624c401d83d907b624b47418971108a23c40bf429788e211cc4e0425f8b3e000428180d4844b1a04490421f9a2e25320c3c7690eba1d6c2c88e2682ff09bc074cc5105ba27046298bc8807700ec047c00112b100ee01d893507a224d439380011262023c48981d101a22f542a588f70fca05f428180551c0a250c2cf80d502fe061435e824719562c4469686b7063e191432482d2811f38144988935030e0f1c0b5808f048e03a41ac41878e4e0004648817f9242167c273818501aa1a2c33083050e6a23cc43986cd025732ac4a986151d29023e12a888f1cb20d62044c52f138d01de095837c80c7151c1ee403b80760744748803b07ee07740ed81cb03a20004047812f05660224330838f14f20b9c0bf826f19060b74426877f10d61e9c0318805119e01da031c2c30582005c031417f85ce0bb433088f711e6202c43982c305821b3c00b847900c61ea443580778a1e01da047c03b07ee0f64281800103a207740ed81cb178639743c787b51126160c0bf86610566017c1d0839f029a0a34047820f14fe061a0bfc2b300be25641d0839f07620534146820f011e0bac137837511e9023e047826f190639bc39e408f91d623dc063880b0f0a0b0c00b82c080771434000821f007601e4047850302fd088e53f875a82ff152c068816b056605fc330873d11ee1f940bb814d074e061c4478a7e82ff25641be837b030a05fc1d381bb017a059c2978d8b0eb905fe32482f2811f017c1cf805706f6089472c4079871224c203bc07905da39fa02bc34906b100ee01d854b01a2087c02b840302fe26fc42186650cae1f7c43d88ed02fa09bc4d4805d0df21384287885a80af087c181803b0a9603441c7800100ae09bc4d4873d07c21be415e82eb035e05f43d287e10a1e1f343cc81390736138202bc2e10a96034447588f711e21e6c3f2879902ee05f40d582b705760174030878f0f621e5c53c8853126e2fcc3cf852509c2143c213803d02720d9c6e78ab48077087c01d8403108623b41378c8302fe015c3308db30a0600042018843100a017c1cf828d05860b0400b838f011e21943d6883d00ee018a047c4031086201402f839f051a0b0c1608017108e21cc1ec83db1866023c367868b030f25640c2cb41128d05fe2a38669137d01de03c807707dd03566c580b7944e250a02bc503043e0acc000812f00ae1434044c959128e02dc6c58a2680af14341ed83d90002017c10f803b0806210c4768c8304de21ec4028847108a2104159895907420e7c0a6828d018e0ec41078089137e1cdc1b486690df225cc06a805709c2007415f408980be0e7c159895907620aa41d087cd0112021c07ec08501770574489403b8a0600ea05bc05f07420e7c0958959044639641128383126100ee01d821f05c20c0c18282fb0566000405b850d00be0e3c269812f12b2251c1d0839f14f2088c0cf81af0182061c05d8e5900160aa415680fd010a05840c2817f08e212e4054803502721f2c43d88ed0e6e1cf437c864d0932138205bc05f05c20bec159838f068a134c09785330a7a14dc2a3895907420e7c53c819f035e088c05d836519062134461869d128e143c26e84d5016e0d0453f82f50016021407e81f911ce0dfc57d40b79906213442a8441128e22dc43287fd017603040a6812f1a3e1cd437d86f7016e003c00180fd04be35ac0c2817f052e04e43e487cb115a2294300861d0bc239641128df4852f00d472c82a9055a11c414b8084816f21943d280c1007a04e43e480b712e6083c72c436580be0e841598959044602ec060839f09a604bc47b88f30f36202c09c850f006a0d941a08a7f05ea1924005808501fa35ac0c2817f07ea11c21b2c05f073e0a341b2801107bd0d9602f839f051a2564159803d0f420d9442643f5815212d425c893a8447017c1cf83b104460d621d8c05f07620e7a1a4cc45122500ee10f82e106060c1400083db06920f84281850d00750f861378cf107bb19a439e436980761e3c137843880bf0ecc489403b91ea00ec3c783a1073e2264437814d0b060dd4175850f09620da41ee842100be1eca1eec95911d600ec1d0814d018e0e7c3d882b30f02083c1d8ca7f07610da63c7850f12b222642c188f5029a0dd4175828d11e60acc43283658c6a1c8c17983dd0fda1a2c1d8434987b6087c1708303060a000429b854719e223ac47b88f111e61e6c4058503011314f401d80890742053406340898f1e232c3d885470a6e14f4159803b073e2194175828d0c6a1c8c17983490a1e13541b483dd0fda1a7c38d886906ca04e404483df80260b121eec5cb0b9e37d21b4c7b117e61e044d085d302720da443443b19b161d6a1a4c0d509b231cc5f985d310d21fb438d869e868319941a0881b0e1a25121a0c70d15f500ee1c783b300762454488833d1219087e74880d10a96087c1c4892106821c341d8854b0e5e000439e839f053e140c286850f12b224c44a18947127a36542c68b471a6e0954323421f9d220d24421821f05c2100a1a4c0d10685087e1c78e910a96034400083431086100c10f834911ee1f940bb817d07af06ac0468a788693000474880d10a1a140c1a188430806087c3e5850f13521be4391854b0e7a)) (q (ReplayFast.packedGroup 6 0x159c2ab8ccf128e11c4421889b03ba0f7431a8c8119a62d5c39e830305fa29e40d581b30df61bfc38088eb11ee23c429485b11042229c38a8bdb0bcd060e02d892112ae0d0c4968383129a08cc332803b127e0d6c3a3818303ba0f74173881d12e225dc42288f11902334c39a8c830e7a0c0c17e8a790df61bdc3928541035e179c42f841710a2144427284250182005456342e78466199401d893f133a32f41a986ff11e203044538cc0830724844ab8343125a08cc3328183126a1c9c5258a588307255c1c78921068624b41198665007624fc1ad8747064e0b9c40e897110122114160840303060fea173c2330cca32f438a88f71096202c20183fb05820b9c5e14327928e24843a382bd060a1d6c4aa86ad064e07a45fd43df90be1c946334093913e024a1eec3350e4e1cd454188eb11ee0c0c17e882f109620845e9898f14b21ec406980c508110f3e4df84031086211c47688730e6a3144367872508ee153a02dc3b100b50ece1198db4876300ec3774093869a0314049410787b60f646f4810711ee20844ba8db501a637aa15bc2110ef9041e6408de91019016e02d81dd124224c44ab8343125a0014199839b06060bf4472838906e20ff4083884312d60ada1cdc1dd1902210c4b588ed156e25d4641822b046203143c2896d18ce1c9417589730a8226fa1c4c3db07b20c0c4068993056d0d0e01d82b8861f19941198d42856f2adc115834280b700ec49889470472255c490893f00b61d1c387892d000a0ccc1878d8b057a198415b83d917861fdc1c1894d148608cc4ce8817103a260c404837311be0b021c1c03b10290c3e0e1803b127e251c387892d12ae248418789551c9619841998a430466254c71a8b290c3633642388a1d12790d263178e3e86872adc1188c5c856f0adc4ae430f807624fc4a3870f125a08e41a1830f12990d0e19980050cca08cc4ce8817103a260c4bb834306e50c3e4a3803b127e1c3c4968333067a0c3a1a1c2590eb6061c3548add12a6350c49e430f8eb633640c386a5065a0c3c471433d8c62189c316893d12a625343328233133a25e46a141358466345a04cc305163e253c366405b807624fc490893112ae251c11c833d060a19842018843108e25ac476870f0e7a24b415f8db50e6a25d462883d907b608ac1188725026a031462e897308ee016c04c433d8076251c49f855f0e8e25546c580d50a1224f425e863105db290471042bf87fa0ade4c288868473040408589e31285057611b8ca282571d743ad80890d6e02f459d41258c8e1a1207ccd9916960e7c1d0800d053e05745b58dc4816f164c27c403b8002256470285030b3e00ec3de80b70e1a0e2c074872f1b2a01e45888001128634b4513807f12862554588837d030a32ac4e681250d1604ac35b8b93049a11bc32480f9126a1c9c0ad82fb03aa0af207cc3a7073e0ecc0b340b79c0a140c3b480b681d327ec496403b992200ec27380e9056e2522074c03b1452255a01dce05067a00ec49682bf01d20d0c1a4403b8e12255c702858d00760e0c4a9403b867a2554176870d0e1236544a683450076172430a89050bc208a421184dd0e7a23dc42583fd07f607441828301122624845e183c70fe20d6411c820f01f10bb601d88ab114e212c47882ec870729746fd437f9082210c4c188ed06e21bec3e8433d867a38120c5c18b07f90d0e1a18e0486eb084c1c9434381a200ec0e883fd10860dd44aa88ed0eca255c2a58bd50e7a361c49a8661068624b21bac7691c090da62608a6086cb2a8c49e43498a0602da1a0ccb901090c9e5f78e3a85bb05f4241873a842b08cc54f41a78e4e069a074c91312aa140c06b89430b1a34dc074884312d623b45408b7b05ba24d45dd800f0462351c49040e980760ff41fd895d03960c0449080e9178625c438a877916ee2dec10a8785126a003c6a342f38ed22d3215fc03b125a24c41798bc512e2041c42282be85e724b47418930857f24b449889551d062dd415f42f1931a1cd2176c3fd07f6072c16e826f18a50af649083051b1500ee047850300760ade28689431452251a01dc03b12ad097e02c89a083b7192417a86b683ab01a4169419f8a7e05da01dc08f007638120c1c1cb03b630920bfc4bb064e075201dc5030b3e061434589430b1a097c0bf850f127a277c69b8953007611bc3598649056e0af40cf83d5126a0e7c1d3818302cd0ade15b80d707160b841e98935073e0e9c0c1891303a2152c201818b9b0e210a0c1c18302ba062c24a8084857b0adc15e8b7b057f25c4074c8f104de03a215ec2b70716167c0bf835b000224d453c83ef074e076c184883710760534201885710ee2124220858306ea0afa01dc58d04be143c49e817f13be34dc15e89530d161af415b835b00761cbc1f8812f08e21adc28b8a7505b6020404182f705ea0bc421e82bf07aa24d41cf83a702c214b410283cf0b7e115422b89f71ca6003215fc38b000a0004074897111622ddc5bd86ff066e0fbc3008e81106d03a61c5884511e203a215ec25f0d7a11ac23684b30d6e0b6c040808305ea0af41ea8935073e0e9c0b3818b030616fa15ec47308d6097c15b80d7071605fc1ad82bf1226059c0e883a7057a24d41848790857f11cc06b838b06b600042b185bf03860af418484030f22210c49a83ef12d628e441b8d7b1241) (ReplayFast.packedGroup 6 0xd0c496813300fb1c9c49f898f12e223c43e88e4a80ef041c4a1895712aa0d0c49682b30126244c0678507128e01dc1e983d500f901de097893502b21d6c4a1803b127e01b43248077074d056614f8d1913e104ae3c489730fae005c0ac406d8eba16440428cd908e204ac03683a707420b244598e3e81271d74083894312ae25541a1892d000a00ec49f82b3022a24d419a83d307aa01f406080d3018a024c4ab89350e4e1d743ad89550b22061c3ae859119b224fc2af859f126a05ac3ad847100e205fc04081f90d6e065454b8b3a82ff255c393868b12aa02141a0831105ea254c10383cf0e6a0c2447587b10f0217440bf89a5099a0a5a103c64d1b2a092c169407d866a1c9c002898f04fe1e4440b8971061220bc478807d18a21cd44008c77099a14740d38399043a0a6208aca39076a020403f8d6b040a1662083c95712aa0d0c496835b020e244c06787470eba289c2b989470a8a361c13f8843113637a420185b106021b2453c873d035623dc3f288ee820f255c01d893f12aa0d0c49683f1025e1d6c3ae8a270b26165c4a3812d126a1c9c1e983d5020e030406980c5022a061e59486490c8a1acc4a9808500d60c7c16982290496087a08ac935066a1c9c4aa84710ace01c408a80870f621e04385894d18f61f420bfc72718a219442e982950c8623aa08ac0850416065454b89f0820f263c13f879112e2150429a82ba8147255c097803b00b6027c08381151286024c3ad86a90892250c01d893f07e204bc0518e3e822b05ac19083f104be081c3ad875d1c561a942c9847100da12ec0bf827d0151041e02d809f068624b401d893f056604bc48980f9126a041c0c3894703ba04540f4c3350e4e0ff44208843105e25ac4768393072a263c52c89ff0e6a084c31d80af0a3a034c11d418781f21d740c3859117220df208ac05b013e244c07c8935020e250c1a1892d007624fc08a80c10126061e3ad86ad030e157c0f48cd900d6065454b837c822b0f541e986bd00b60acc3c88967010e0af2083c05b068624b407c8935066a1c9c159803b04be251c0ee810707fa2104421882f12d623b41c98395131e29644ff8735042618ec05780d30229041e02d80f9126a0f541e98343125a0cd401d825f128e077435e893f056638ac043896719021e4442180d30e1625ac62e8c79129903e61da85190cfe03e204fc3b11262027c4a18107068624b44ab833312aa042c01d893f00b60bb40e181d103960774489894705ce0b0c6c88935104a260c393883111da21046f0873485db255c4aa82bf07b60b9c48980cf12ea25c442288f1080631b463b8dd318a50b9e1e88935007624fc02d83b51b322d2c59e800d00de09246b68205128e144449e804b173d08160f482c2820f24c404f8343040a24b2051c10701450b0e2af8d9908750816199805b0642250c085871d1c9a08141148db5102e260c1b9825915ba0af60c38092840b18c4199810b0e3a00ec49f828304b20dcc412896b12ea033c4898093020f18c425e855f05d90356318824b085a2cba051c321097a152458d8d48813f255c498805b068624b41c1894d144e251c05189551b2a144449e8205013e041c06a88430b3a244a04fc1dd06660afc3ce8d5d0202096442184f912d6165c536809f143e0a0a06aca27128e00ec49f805b07a21d7406a89350b26185403d8953165211c2102c1dd0666184c3148e3512a608dc11780d5057e1e746ae825d108e2ad44398a5281ab0ccc71a822f046e0f641ed81071086211c4b5887314a63172051c33300b60c841028971069608a406a80a2840b289c4a381dd108a23c46408cd3101a1d740438e2881ab18c414580511c55028e5138e0a80b70ec402d40938a0e251a02dc2051286016c48981d1124200ec49f874712ae028c387892d0a0e362c15e80928147255c102894300b6244c0e88921007624fc06a870f125a141c4a380a312aa0c14049c66108062af4421823112d623b4049888a814700ec49f8913019e1c2c0c3894d065a19941198353103a25dc16188a901461122161c93d088a350c4a986271361081602d80d5076200ec49f891303a224844ab8205060a1984201884312d623b4387892d019e32ea102c20512ae244c0e88921007624fc1ad87471b161514387892d019e361c0c5884308060c0c17e827f14f206ac47787e10fc625c447a8d8484ff27fc4c9898e840b255c48981d112420fc4097827f060a1984201884311da1cf42998545128e16342de84f90b82049c052820484ff244c4ab803b12aa097c4a38545127e0744490870f125a033c6c3884308060bec288893d0c6209fc385894d0cca3534173427f968a15bc2448b0e84bf139c49f8e2f05e609fc22340d58762016c3a389211262244c4ab81d10706253433282c312aa0d0c4968005019e0ccc1d98233064e0cf440b881f103a251c4c187cf101208e4443813906e60f641ed803504b20a2417d80d5058e142402e825e858719940e883051522100c4df88430a8a153429d880511da251c6638d1f047221941bf880307b20f6c3c78059058e0b0c116829a84ff163413f42f38b1a0bcc5e88d48864f033c4ba8971108a0e6c1c48bb883070ff44208843130623b468f872b0e69016e01d893f0e0e248402d835b0e8e255c1a1892d070625340c182330cca00ec49f85330abe))))) (q (q (q (ReplayFast.packedGroup 6 0x11c20cacd2912f203e20c5c01112b1061e71a897b0dfe25a20c2c72d118105fe39389a482e708a41198917051505664fa83508267264c4ce412d8cc21cf2095c85110d904561f48395035a1d3a084c30906021f9a083c6cd0da21a4c04a410598da0fec1fe81c718a503e619a899c81ab004448440b787ce0e4c174874c816b189c65940a38cb2345c6d58d30813f11ac237868881270ccc57840918e961d441708c2a80fb09945cc407b8cca2a1a036c26b1449019641185e880b708841bd403d87b20bf41fd403984460e9a00bc5f50d9500461d88010802b01540be40138d06375a008c06d00b60acc1f88957068624b40088013128e1dec0ee81e9126a03e40498912802700444ab805b00da0d0c496803b127e1d1c2cf8d8b0026070c0e881cb12260b0c49a8133020d004e03687690022255c02d8343125a00ec49f82b303d2334c49a884312d623b4051895702120d32008c95700b601b41a1892d007624fc3a38011038607440e581dd07ee244c4a38d8b05861da449a872707a62f0c72e89370026030406980c50f0a00544ab8727127e250c7208335000a23ac47b882f104202dc52c40158abe2fc42c6870b09ca364c4a6849b08a6311c49e401380fa255a008c957002a0d0c496835b0e8e00444a38013019e15146c3827f1086100c170801711ee28ec1a6881f0fc627941eb88ee802f0b8406788210fca0d4c1a689e511de0cdc00b808d03563172009c011128e1ee402d806d07e200443bd891301f224d41ea83d312ae1c9c4a38343125a00ec49f84e70026034c062803913fe150429a870b129a249c5e7878509a208bc58e4039818a034c19a86bd000a00ec49f82b311d623dc47a882f1096208444e840314b2259c04b8511127a03544a6822f0072119c50d8b17073100e63c3882f0f061eec1cc89a50b962c5a009c4e707aa0f4c4ab872700da0fc43bd86bd128e016c1a1892d000a00ec49f82b3131e09fc3c8881f12e214d44b385110f9e23c4048893d0272035408089bd129a254c2e48927034e02d4268401192ae016c0368015068624b41ad82b30e8e167c3b48d8b0072033c0328943002623dc6288c6d020a00442018abd108621144b58d870f9a0d342a68139066e0ce43e1401192ae0acc00988f718a231b408280cf00f600ec49f8309013e06ac08a80cf158e0d3440f87e302ea05dc2848481002221943d2803c822b255c084c6fb1c810416067807b020a042404f8403157a210c3ef896b1b0e0d342a683370255004e067807b1096004c6278402813f0c041848a7880cb255c1a1892d0072033c03d89350b3e1d1c273858d030a13e4345810100c901ee4c783d504fe1e444b8854d0a760aea032c4e70b3e0d0c496835b007624fc159838f0e16255c00988f718da314446b80cf007625346ca87d10e7a222c37d854d10ba2b1c1a68865103e1eb43f1851300ca1144367406586020c2453c81ab02ea00440324013819e212c410879b0fca100c1a9834d02720c0418483370672004c53c8ad503561e9c0bb81750a9a019201cc957068624b401d893f025e244c03d80d3018a00e44a1809f126a1c9c1e983d51c820cd400288eb11ee20bc425882108060d2c18487b118ba24dc05bc217042626941cc84cd02ad00e6489859f12ae24fc273870b030a00e44a68d950d1624d41e78727066a0f4c1ea830918fa1f4204fc159040901ee3858039129a24d4393898f13261f4200ac95700da016c4988015007624fc3a381c303a2072c0ee8913128e362c11c82c3126a1c9c1e8833b0e1e24b4083888701a60314412896b106223b46da8395072627fc109851d0f050056498895700da00ec49f805b05660fc400a8343125a07a466982bf0f3a0de449a8843020208e412c891312d61dec1da8d99167a36d41908a2f04520a0c00686db1b890056498895700da0fc400a89470ef61ee402d8321007624fc387892d07a224d4036807b019e244c1da8d99169600341248dc5193219c436a873e80f7016c190833307a224d401d893f12ea207c4b887e3108a23c4201880d0122023456389e50202244c03d80b7076a36645b38471001a19c46e2401580b600ec49f89310e1e24b41e8893507b60f644ab806d0e8e167c11c87691b16027c4a18015014703040678c8e802b0ccc0028975158e205c40e8971006a260c4bb884506e6100c12c850905f60c2414489a10c260d240098015129a36542f4409f807624c411c859f025e24fc387892d07a224d4273858d17e2061427c89b5013e033c48983b51646081204fc333000a25d45638817103a25c401a898312ee21141b9840304b20bec14482810c0608a4125895319de2532036c3b100d901de12481d480db027c01d893f00b6255c1a1892d0146255403b806d038607440e581dd1226251c2af82c3126a041c06089350e4e255466c875b0eba16440c3847100e2065454b8b3b13e21ada083c3350e4e263c13f881712e220bc42288f1072a0fec6ef873480db016c04f80a300ee255c4aa8343125a00ec49f82b3025e07a41fe893510861f7c4b588ed0eb61d7462881071286056408a8913019e141c0b98c6d069a062c4a383370672153403689730c92005c1d3814d02e9041e01d893f025a163448989470127033c2a2818a80ef00ec49f8077038607744a381d112260b0c49a895712aa) (q (ReplayFast.packedGroup 6 0x1d3e2a789548e7f039c49f4739925a24d44ab8d95107d1cae49e87159286140449f41a583fe07b4042406391da06940314711897e16da381c30305fa1e4a1dac3b5169517c612c86130d1617c41a44701897a16da37cc54f1aed1bce13582828de30c5c13d46e784ce0032371c54f0d93080420946c18a361a8a35fc32b0a9e103235dc0c11a410f7e0c3865312d62294476834b194a30bc1ef46b7800a2b0a35ac6650e790bbe17782708d67153c5f146b189361afc61e46af8c6212f423141a58ef206921f0c10107c10bae1758d62892b160c24a46ab83de163c2e042bb865a0aea354c63106562c3a248c49108191a9e0a8815312e51a8e206840f03de27b234fc3d5181d0c5618a86e88d3307bc10180848d27161c2dc4457897a11821b3c10106ce115c27c468f92f20c3a342c727132917d631885f48d0315f43ae467380a20a12335ca650dd5195e6da881d12e225dc4788a850bcd19462a28aec8c870eac2064339800a05742ec8339134a02c41a6463d918a1a6a22cc4bd06fe0f742ef84590b6e11845838cd68bbf153c10181ef0bbd18261ee84f506fe1822061c151018605da212c42510a2217a31dcd9b127d18e625b85b68bf7146c2fd46338a1e2422314c4bf08b5189e2be84f48c4b1dac195840c8c4707bc0424621823e27b230fcb111a5911661ee84588c2312f422c460d8356118a305c55b0b6d0d4e375827906a5182625e858707ba0fe40d584588c0f08040a2460584ce0a1a301c57d17a117ee2b087448beb12f437645f384ce14622f7c46108be121c23845ed8afa1d622f2c5b90b6e06e410185df810a0cbc1eb86ea8ba708042db42d38e2e0b4a111c727044502de39680b6822b1cb408a42bf870a0afa012c3850049069e00281a68b9f0e146bf42158cba085227ec63109f9061638b818484fb1c5c13e45c7870e3a0a2e2c62d1655167e2cf87768413167c104456d8b3e15b22b5c59f0ad5170e2cf877a898b167c262459b8b3e166a2ccc59f0b3117062e289468b7f16fc4a345bd8b86251a2ddc5c1128d16e62de89468b6f171c4a341ff83fe251a101c203128d07b60f6894683df07bc4a345878b0e251a2aac555128d154e2a989468b6b16ec4a345518aa2251a100c201128d16ce2dc89468987130c4a3459d8b6a251a25fc4bf128d12f625e89468b2316cc4a3458f8b1e251a2c6c5b7128d16262c889468b0716244a3457d8b1a251a25bc4b7128d156e2ad89468ac7158c4a345618ac2251a259c4b3128d15be3b489468abf157c4a341f583ea251a2b2c565128d153e3ba89468a931dbc4a345478eca251a29dc76d128d07ee0fd89468a371dcc4a3451987ba0d0a28bca4b0695144e4f6841289fb0cac569408f811e24e227bc96f12690e761f2839c89d30af433542a987560aa209fc27b04d204fc4f8421d8836138437e821c89bf0c741dd840c89bb0eac51a42f187ba04a20e5c3350e4e00144ff827f15da23ac4c1882f1372072a0d0c7271516088c17881a1021113663188ae889ab0d341a580c902b91346153867305ad05d602a8174899b08fc1338743133111d613380b4825711d4212812b095d12ee13382108973076c3b0417f867605fa25ac1fd15fd1236246848908c512c66aa8084894b0cf43ad421384261fca24cc1eb065d07a61ee81e8892b0cf43ac44918742103c18b87c089071d0c3b8832b0cde0ec437241dd836e0772240c02f029511e6136821088ef0ccc5828d2088db09ac04242a9881e10340f5832284c70aa41314467810a28842054139806a04e2232c6310982322a22bc5730ea911561d48934857717bc15d41258bde04920edc5ef03b5114e654895280db01b44a942118422254a05ac0b512a50e761ce895288a317bc30244499cbe254a223ca6912a5110e30f8952887718844a94439936e254a219c8fb12a510c655d8952885338544a944279ab2254a210c4fd12a51026571895288032ae44a943f9993a254a1facadf12a50fbe5af895287d32b944a943e7951a254a1f0c9bd12a509ae135895284cf099c4a943dd8886254a1ebc6ab12a50f4e35a8952879f1abc4a943b18d46254a1cdc6b112a509b613689528713188c4a943838c52254a1bfc62512a50de62f7899a86ab17bc35b42718bde09c21a9c60b12a50d263048952868718344a943418c0e254a19ec6a912a50cde2f78448864f17bc31943218bde111a179c31d08210bb641187d085cf0ebc20742e18e4e3742169c72d0395006e396801a8587013457a42bd82ba217a018c03108c50aee26080810c621bac6738368855f0ebc2064297808e340214ac7250a6a1cca13ec72d1389031e0a880c6839f073c0be425f829e0e52092cb4713da223c5a783a1073e2cb40b38089055e11ac712812505b108ee0ec840284731fe457a4223872a26ac39a421f8e6e129439a421d8cb2186c2f04217818a1b02108c0530c520a1a031cc8300c609bc42f420b800a13d453a859306a9081e31785ec840b001419a872d134907e61288d2683d3046c27d412d8a8a04b20eec72d072a29240a7815113a5075651188fd11da33520e8c719130e350a0d7c37306de06bc089401b816e006c52483950e9a18fc10980af162d072e05b801b07ca28f46c48a490e9a02b41088b6c838f31446368dd51382314c308413b827602e45fe41ab8852) (ReplayFast.packedGroup 6 0x9a405480a717d2008c48480d7127e00a401880391286141c02140678c5e0a2a021c53b04d900e61348d2d169e2734496800504d2096402180391926102c4ab8c970d32029448987510a8a033c49a89ff11d623dc456882115b61444114893d0652340c2178613129a116c2e48db68073021c4e6800f12aa24b401c82b307860f041d58d1300d2255c4898935019e019c3ae84130ae615f40e18545159623dc47a851110421f9444e893d15b616c468184a10eb22532033c53b080e2b2c0e98545112e23d424d889d0a2216c449e85731add00e64e6804300fe2d3c4aa892d04ca09a449080390ece14ec4ab8067079a01d43b084b906aa11bc60b406780862cf467b8067086a24d409a894c80eb24844ab892d122604b4288837d11e224f427988a71a52343a01ccb4f0eba104c2c98c9702ce00e438383cc8063035c49f826504d22da43b5862518b60214052809d0e1601d4318836916de0b34018825680eb24b406b893f0ed618941348b69192e316c042870b129a17244848913019e0aec002826504b224f430b8d39139a2d3c03b859301121d6c34586a50bf211c445a882100ea248401c823315b624d203ac3ab00e901de3b5875c80eb0ac433f80768053008c5f480a701520dec06b890903a200a413b81f90c3e01d20fcc62d03f2273403a427784ca340c00680d7127e10b413489cd066e1194674402984ee09a40148d23057500a601482bb8a9e09b2014c507128618c416182bb065213044e6840700510b0e283861f128509de496894d0d7a256449f826907e21afc38389571a4618c467a8913019e141c66a894311ee208420589cd009610bc0b9846315b60294233893483a3008c5f480a701520dec12c80d71bf225644aa818f102a25320c7ccdd18fd035e496826904b2242406b81d112ae0b0c4aa818f12b2143434c840b0a1e140c49e894304ee24d418883c11242198411c883f129a08a469a431192ae244c1e6854b19ca25341258d3484ef33dc4e689131a06152c672894c831f2424134818f04ed0b0e48482c30a1a153a161c90904d209de286826d8d32104a0ffc94d0b92106c0ff41d1921209a4286851b03a2188c209421b8c2e13b20ffc23302b10746101851b082506ee50b82e0831714ec2a789590c6e2552093c5031211048e4ab83bf0d81029e0118909014e062c49e82fb17d2008c195831d12aa2484091837b04b21c244968b83000a2e3c694895911461d9c456875b0d163382091c909024625644f6812706f904d63938134824f049c0df89430eba141c29d412386fa255c19589550d220c74490866113da0bec091812703760cdc1bd826504e60034683894d1a1a081c24d86cf119e23b424586871aae0b8449a418f8a1a14ea0c5c0a913da008c4848b471c9102a60118909014f24e403ec03b006604f449f40759c9a2422019c0010716062a011c07d12aa008c1368743031d008e019807d12aa0db42738337015201d449e80530c62063c13480a715e618c45328647010a008c4f440a780fa255403a857b127901d6019807d00ea029c1b6407592aa016c49c80011b1601d20c7c99715e90466318845680eb2bd419684c300e902a63168af506fa0134196811919a20a2a053c4e7066e3502011c4c1004501f6019892100b624e41b684e7060a01f41148bf906f6029c12a8cd104b209b413b892d129a0cdc30a8d290cba229c0e888d1127a2e14011407d80fa029e5fc821b06f501f657a836d09ce01f4222893d1a8207fc03e893d008e052c1b6800b0a021cfa03ec04706da139c23c833700fa2bd40ff84810c5101f657a836d09ce11e419b8047196e10bc62c847e8067223c0538bf9001a011c124831100fa069469780e7085e32c401980690109029e44780a702322a6c57a40a7801a029c006807d927a0db42738445008e350403e40a7808e09241888e6706da139c1248479066e011c05380a908fe32da08ec5830aa616f203ec11d03fe07b40428311049209a403e8dcd001904760c7814902320474042807d1cda0c420c7c07f00fa0c7c1b6814b031e092c145862f01ce0e320c7c765023201fc03e818f04da385a0c7c765023201fc03e800d01530c7c6898069058602a203ac1ff009a02a40a58075031e16da161c4bf0585115e0298456886b10d4128803281b71e1406d89808df7054c0a789c0872f1bfc37b839487230e4437d83968ecb01340ff81488eb308bc4be4751873e0e8404484b885db18542e486590e4e0bb42f040a79a06029c686431186222d921c0c0471a210b0e2618326805300a444b4239866a2aaa03ac0750b6d04fe100814a80b708e409f805b001a00b4588838080b7016c09f4239847224f408c89f104f62c2211cc2c3142608e213cc505128508e611c8be908960c846a0423986fa04fc0a5802d023a27b408c822917d21d64371851b0a7625544ab8959001a18dc120894c827f04fc3b28149047204fc3a8827908251d9611c82690ea2047453d8084827f1bc409f47598eb2104a3a8c23904d2099413d83810ea2250c3b487650a751da64ac823904b20994134838104f61d444a18be9066e1da42a7851b0e7e15744ab89551226152c2808ce5127a300c4a6476984720994134838104f61d444a1876589fe1cfa3acccb513d91d460908a9b0c3d0e0613d84b514e6051211cc3810471))) (q (q (ReplayFast.packedGroup 6 0x24c41958483085e0ccc49e850f1212080420a831f0e0a07fa217c32b0be905662a4867b08e215840ac82010c7105662a485fb077e24b41d789351a56244c48480cf0e0e24fc2b086830a921c144a68233066a0d4440e8977085e205c239811d12b2143c0ac8639127a08142e4837e88cb00a45c5442f8b9619542f1431b87260e5414786fa823b10bc3d4854909620c6c34c85b7096215243d4831b0d3204743d2846489631ea426185490eba1624258431b86362cfa3d4c5490f52158431c89630e12069448489390f7a00423d4c7a508e215242f6c5830eb910be2a4867b0b06154c383842f0b7224fc49e86d70a0217b23d2c549166517b62a485ed1285018e4b580628f470c5c205479f800a1c5c492479b89be09242bd4791800224e21fcc0530c620fe42f7c3dd041617ba31ecd710c791dfe06e8c188ee711a4400444380a62b4c221826b0ee60032363c1f512250ad615a85790d8d0d061ee868b06811dee69d831f082906ce0d9809c838f14cc2a284e501e303c44894105908a23c45ba8dd5038e0f6c08243c18782244a264c55309911dde37889128eeb30443c9477384f602e22afc55f1225028e30a80a281eb03d40a5476f901639423b6c37f0e0107ee0fd89128e3f0df41d043ef82ba048a125cd3b049507a603f81e9001903ce079871e87af0f5c14f83ee8cff080433f47698a9e11fa2d1c5a30d8b0ccc2d3455d8de2157457086c48317153c2a885870b761a6427a832107e904ce1ed83d90666259c099880c804308cc332888310fe20844bb80211a41048e4938d6502450446088818a843f35cc10f421b8b92086a271c64b0542021221ac435051100be271802f186d0c76211831c804f009c490424b849624821d5c3ab12410e061c08920862b0c5449043b5876a2482268c4d112410aa615489208ecb2eb449044df96a2248226ec4df12410fa61f489208887110c490440988122482213c427124110ce219892085e70bcc49042b389ba248204fc2b3013d1d6658089208eab37044904013802624822e2c5c512411d466a889208e7f39c44904045808a2482362c6c51241094e12989208dff24bc49046f19b322482368cad712411ace6e189208d4f365c490468996922482343cacd12410916122892086470c8c49046839702248233fc8d3124119f61598a7e8cf32a544904675947e2482338ca09124119464ed89208c8f0acc4f4406b80d62482150c2a112410b2e165892086270c4c49042a7854e2482152c2a51241190e159868685930b2449046378cea2482314c2b30d1101be037892085470a8c49043cb87962482198c2b306610b5e16b892085ab0b54490407180e22482312c68312410b46168892085b30b6449043cd85660f32311c6711241187e33f89208c0719f449042cd859a24821dbc3b7124109261248920847b08f4490424384862482123c24712410f061e08920878f0f1c49043bb87762482224c449124117ce06783871179177e06687fe855f020c0f588d4853f0a7c490426d84da0aba167c22f046e2c5a013c2cf0d6e04046f288c703fa27cc0238027028d174e140828300a60c9a2bdc2cf124115d63948bc68a2f23a41d040b9829202e40a54511840213ce359892087930f2449044d79aa60c043c944cb8002241a264c5870b75056637e84d70996132415e815886ff12f41bf85de898315bc2f644b98f020732252c67912410b8e36882e30d9510b625e842c849718bc1258ae883c71ed43f581e2892311fc245c52b0b8112061f2875488bf117c24043ab87ca10341d58934890329640e5853508ad11fe25e85d288fb1c84332873a88f3154c232c56108e1117e199865088af25c44788817105e260c199872107ca27fc4b78a3d0a8206a2175c6610a2d08361068a58843f320c10f872505d6318a228c24b124110d650a8270885f12f42b785b8885b06942e043c386760f94524439d8c8624821c6c53d0e650e2e32c8af8864b0c94490437d875624821bdc54518410d565ba81d110810cfe2a2833e814b11844f3845f014a120219fc1d9137d0ca63c083ea863f0f0c490431d8b92106c20f868c83770f940dd43118aea30a20e6c1cd03be1ec2173c72d072a06dc35342d397162422161c02912610aee11985e884ef1cb41ce426d8de20b9a134c26b15a509961d48490837b14bc0de85988393075c0e4830a84af15bc30141f9870610020e8c8ad1306257c12e83d91b45062e1ed837082cf2084425897f0d2a2dd41ed847c80cf014c0334135867a1d82092c2d314b1048e391872510bd035e19f8dbe813b1b3404e86ca81530cfc6dc401b94b2006c4c740a78a9e17d204ec097061501fe1c185f280ef15bc252405980ba016419d81dc80eb0f9422a840a80532fa405380a906f609a401480750d3201dc114824f129a048c0c5841280ef02a41bd826900ea010c4ac802904b22fa401189090e12255c018894300ee24d403f870d0d7e25340c7895480ff1c244ab80311286187c03f89590e1e24fc1dd83bd1242244c5ea88f1114e02744a68d351bf502760c7866512aa2a8c5b7893c813737c448440898ee2114203ac075005101de01480a90c3e0dec13480a717d20ea467b8b4f0e1a1c24205825501360492021c0a90052029c1bd8269008601d60118069921200e63878df080631c3c721402986f6) (ReplayFast.packedGroup 6 0x1ac21b3c36b06cd059e1c2816686e303742ef42cf84660b3a1a9c74306a50da61c3858a84230cec10843158c120c52088c71d02210cb630d838a808b091c0224067849e019a053c32b014d0ade196836884a30d14232420784a2081a10fc2e511bd01e603c893883470ccc0198005045625744208843130625ac03183710dea25d2072c333006600141e88727043e210407283fd17a6068c419882706e1087e39383d1066600144c1882f056e0dc40598a2c811736d44b8884516ea23c440e8809066600cc182895d058e2e6c1ed808b043e1f9a1fdcdb512e223c440b882f13060ccc00283d10e4e0834516896f06e2147432f81a8856f084454882b6820b173c4b8810485d30ba45b643d596ea1dd216ec54d05b9097e1ea825e878b160c4ac43b58e0e0ec649f8375807624221b7c54712b10bb606c80c912e50b7e2e48d430bc6179c49e8613082e1842158c27b01ce2352152c233156e264c23e401b937220bc19a800500350a8e04784bd04021242129c05315d2090e4f681eb1ce9084e27f81ae814302843bc8d0b069508461e8836e841f0dbc16f81cc83bb2e8448941cf854e192a0acc56f12b104d660a8734821315f44ac40e58e4e210447583fd07f61cdc4b78ddd021102d6195854f08e502964968931171625d2036c33b00b2073c0ee4045877634ec2bd4023928601fc1ee8383053a014c2188cb1014a07a42368c48803b0a8c1d2400f804624c41a2804512aa1c244ab800f00da0f1c1dd8e61122624e449a83d106763a54393865905da345c3e88223003a23ac0a8882f06ea1fca036c06d01ca1d52036c70912ae1d94387893f004624c4007871b008a2554129800d0dfe0d64107870d1226030474a8d950a9618542e4873d11d623c44568799114e20ac482821d0bc20074346817f0d1224d2007c0b5053a1b4439780b5053a011401189310f2224e44ac870f0e1a24fc6ca873f048e1124489893506760f440078223001a053405f811b022e250c03684df010a1404026893d07060a2a007c02312620f44393800f008a02d414e8955068a2f54475882f145a0e4c0a88135127a3a541098960826b011c1c183811962137a05ac2430dfe244c3848957008a0ec449a8727004624c419d870f0e1a24fc6ca854b0e7623ac41780b5077624e41da8393051a0f1205ac24306b2030474a870912ae090c37f8913008a0ec449a87270e1e24fc2a5870d1b2a1cec478879912aa229c10e893d078a090c1d882a505620842022c13501ee24fc05a89390a22142c022893c816b02d409a80f7127e00044ac804502b211d21dac3d1126a0ec67308688826b02d4121835907761c3c3c88939127e256402283b108e902d6022829d016a1b4449c40b580022564387893f076202d4229874304d61114338804d010a165c09a43b1800225640acc93d0642142c0ac419d833a244a1bfc71d067621a218ac54f08b10bd66c488bb1afd0bce2c385c085d7153c3b642998ab2244a12bc557122507d61d486be824b0ccc092898e82430ec421940d5853e1a64179401186661cbc2eb83450f2224e4021895912b625546ca8011024224d406a8233156e00941828b5705d6195c40e83db07b22e6c392872308f620244e0808b058d048619983d112de06844bf88f681ab24e41a2895b0f222564021895501aa1cbc2eb8d950666048447b873d0a6607d44898105111625c426a41f5974207d42ae4121868a256c199882102ce0d3448980c117421bc40fa83b50aba00342aa856300de11c457b82a70f3504761c983950532054c3b94043868a24e44ad808f0f222564090811d0086095c2be8471096e17040d286ad0981010e3c8895905ea010c49842f5823a0dfc19b82f5023224f217ac37f02420bd423884b7128604743c8895912720014047808912ae10bc30f843f116a208424180830d5a0c5221fc617087e17242fb868b192a1ba2241c1a5011e18e42ad8563127e173c489442f84661a3c55b437f8f2201de03b895885eb023c3c8820596662562090c79112b2023c2f6411d8f22256406a8938811f1af42a787911b15008649e84d30042047431d80dd122607d42aa808e823b205c49e8501128618cc2c384f9024213ba010c93d083602244ab89830a1e242408e85330aaa14ac4898021040a25643c882a9126a14044a184f90202048451e8930840b24f424a832102b3189c554402181ba1994119877f004220742708977184d04762878909023a1e444ac868115510476100808f8b76161c55440898e0e10bc484893f1bf604744ac842f12121c1c49f81590a92154c0478709125a11940448935176a205c382894d097a16dc1bf85c9040a131c3498942811305642a9808f0e1210bc484892d08ca1c1c3418705129a24fc044877f1142244a044c54902b2154c04783af0e8a193424184bd0d061c244968705129a08cc08e881d12ee130c52b83af0c260cac666808905ea0e7a261c549011e120c383893f085e242438284591921120e2178e0d121111fe06880cf125110be2a481590aa6023c383820108fe132439543c584ce089a0acc159011f047404741ff834a23520acc54902b2184c33d832b085e1bb449e84b708e239dc241415982b20f140ff89128963163c53b4473840210521e2c5490aca0f146ba41ff8a9205643378709125a1c1c49f80dd0052)) (q (ReplayFast.packedGroup 6 0x255c008892d02b624f401185930132362c2c440998a96253430a809882b704240ad8d8b0981056e084841b0cca0c1430d845b02b61bdc60241a58052255c0d289551b162aa449e84bd085a04642ab83370679069649c894d0cca0c14008892d128624c4263859b0a961ad428088eb11ee23c449e8885115a212c453805306c20cc40d280990c2627f42614099929a1ad447988730132116e34584c28663014c4a189310e3a1af43328b030172167c14e8d4b04aa020c198828105160964133861314a21724670836b13f10d86029871d0ae6120c2cf81c30b3a26fc1ff836109e210f4230845b0c26123c1c1459f80a630c4584459b8d8e03bc5818e64857b253415e89388a2312f428885f4857b166c1d8426f9b6a1de4663826f0579166e014859a893b077424e459b801e24b4008c957002224c22cbc0f1160510ce19e84328b271b1c0778b028b230f4c1e781a5010a11e4388442d810610b22c4c10909811276157849d0109124e24e82af092606722c1ca7b13460824042453796221a62288c0210b7110b6241842c873302ec4f642cb855e0212141c1f103ca02140ee82ae83530e6450d87828343157c078828281cb0f440198727066a0e141fd81a101ca197c06f898f17c209fc40b8537105e06a20ccc16103320b2c1d144f382c20e821a9c32b06a5132e29d8071033903f607e83a0892f07dc0424073892e01ca189c40d081e0c4c34c449d83ba02ec1d0449380d60212245c41313da120c260448581de0d62222c49d090910564aa894d0c3624f218cc33d09290bce19e844909290bbe23d8412855f0a7c1cf400b8016312c177829684d309a413d42a5896a0abc15980848263157c0fd813103390a8e1d6840a8507159453e819c805f099c5fa4021805e008424984710c8a023c24a402f8112255c0108677129a1d4c01785330f2201e4141892d054a150c70d4021811e00bc179879100f20a8c141894d004224b2179c52b011e1302151c0790112255c2a7802f0c9a14cc33b852b0aa2151c49f82a3050624b2151c0dd054625c4478873b0e421302151c975058501e604489570a9e00bc3268533097a01e449683190cee18ac385852d054624fc31d89090d0a140c49a894305e61aac34c832f16261baa18cc08912ae01e4496854f005e193429983190aa2027c151863b064a1a141ce89348633124c23886450add00862a88021127d0a0e141851109261114044870d013d0a0e15c80f79bf6242203cc56f0926191404484cb0db219143698493011201e407b82f7082a11c42a8893f049f242401d893880f31b6432286d30926022403c82f701ef093c1414079834a1b5c36a86d309260224338804d010a01e407b81bf028903de36b86d50b8101e607b80ef091615c2017c02f0da61b6404484930c8a0c64127828305ee00a4265800f00f2105634c84f2863300bc36c802905a61b8c2c1402f805210542c1856f06320c84249802f08e224f42a8893f0a022c2c4a145839262256c49c44cb8e1a18a220ac4150112124c017870d0995093e1278629048d132e314800e882b00bc0148493011201e42a7832b008616cc375862d0c521372021c32b0a9e104a017c02909260224237802f05a601e42a7832b06a6010c2b8435383f60ef420a4043805200bc38782d2805f19b4249846f0112132c36f8043005e0d4c363402f892611bc3368029005e132c36d86df0dba010c22285c10f2224f4084870f0e29111604484450169010e01486e30085132e265857d86561b8a2a1c957127a2534496847d10460c3a265c08f099616443c884908997132c3758a650b821e44241402f8c6215bc03c8543005d15be31884bd0a9e2722017c053160600bc357407980f22422021c92d1262010c4a644cb83da132a2a1c1ed0b6a132e2d9866a8633023c014849506321b842a14445877a0d4e387857086331d0c375832b0632299403c84cb034a17040df858f1612052422283528a871e442d98412824f049c4a144858cce150c0308419090915b619983508ad307cc20a45678ae60404210456581e2157c27245638cb21ccc30a85ab0d9506ce34888eb11e622b44dc887312be2e940d98b8689ab13ec0df84d48297057c3a84049809203b40a544b391d623dc410801a885712cc21584628ac3042427a455d890602122acc0bb03810f1e07783c70ea9155e5328c8c8413119424a416b82d608222aac16b0ad90f360b583cc81ff05ac07f407382d601ca0c9c193122506660cc89128337066c4894197832e244a1e3c3c712250f2e1e589128aa7159448945498ac6244a2a3c555122507960f2891283cf079c489406b80d6244a0c6c18d122501be037891281db03b448940fb81f6244a0c8c191122507de0fb891283e307c448941f383e6244a1dcc3b912250eb61d68912877b0ef448940e381c6244a075c0eb122503be077891280e301c4489453b8ace244a28ec569122505860b089128313062448941818302244a0afc15f122513be3a3859e89ab1d1c2cd44c98e8e1ae2261c76112b113063ae8958892b1d6c4ac44918ebe2562241c58912b111ee29d8958879f0f3c4ac44758b262562239c59712b10f4e1e9895888cb1ab44ac44598d4a256219ec33d12b1114e3ab895888931dac4ac443f8ec625621f9c76712b104ce1f9813287171bf4346436b8d86) (ReplayFast.packedGroup 6 0xb0c63780ab02ba361c1ef822f05d9057663787891126210c44d8c1118c62ee440684a90a0a16141bd40ab93fe24d463786630ca61934161877703ba057411484e905b202ac0bcc06f00190576637884d000a0ccc1ef8843104a318c0b383fd101a021c24e4113802e24b4161895b1212255464a8187045208dc11780b10e7a02b447588f711ea24f44c1884b10422274029863112ea035e142804104b20cfc5dc80c90d6e04cc4b6809711120dec27585148163005c496822f046e08a4161895b1212151405888eb11ee260c410804112e902c62a280f10a6625bc49a81dd032902b600b892d045e08dc11482c312b61cf447588f711ea260c42588210fca227460889750082076419f8bb9019204cc0ae84a9011a2244282837b02f2148c2c24041802e24b400282c312b624244aa8c9501c202ac06b80ad04b2221c1e889350eee0774006806f008e0b641428283093a1b740204007802e24b400282c30666256c4848955192a02c400386530cc6176c2ee834b10fa205c4b880df019a260c47884ff18de048c4b987c510ea06bc285825b0c39001e309853d000a0b0c199873d11d623dc4788983109620844538c111b6a1de41a78229045e001c3c384ff0ff61f1c0d7811304b2221c14283d900a60d9413040b1802e24b400282c30666256c4848955192a142c49e80530c6202c43298663030623ac47b8983104236d43bc834f045208bc3c3828509fe1f1c12c81ae830714f4161826f18de1cdc091881712e211a437b8857115a21144648c6309fe04320b3c3f7041d043649e800512aa250c22083f90bee32b434e40b18a7a001419981870e7a08a411b822f11d623dc1428983104209643bc87870f8e084a018c909129a00c430a8939002e24b4008831b002e24b432c810d002e24b432c86bd02ce24fc16185c3030624d405883fa8307099429d825703a211c20b3c2c30cb230e447b88210ef2212c6f48db502ba0f52018c939002e24b418d894d002224e400b892d00621964086c5450e7a23dc0b382c28063242449c894d00220bbc0868017125a19640c3822f046e134c01880f1129a24e40088659030e08a43bb893d00a60994299873d11ee212c6f4828f015600340378b9e821b253400b892d002219640c3822f046e134c0868031806224d2086c0110eee0b0c253844b129a19640c3822f0452001435e8c6505f60c04184810d11d623dc4c1884b10420f544ba87f702ba035c055825904c2003419380470509043618483010cb20a546358123198e20344268c5302ba0734086818286631de434f815d09ad0bbe00b892d05de0c6e1c282c285df196400b892d127e30e4479887314a623dc410884b030e1de4147c15d07aa0b0a132c1dd01e20652101ca1b02f107b621f8954838b0f3c0e741958506124a058c237045e00c600283350e4e25bc47588f7105e212c4108bd31bd20d3407080b1015e2afa008c94d002211ec018808912aa07141df8203063e0ebc49a82650d3214dc0f68b8b032a24b2132c01108f6122a101c011121207be23d8201091507b61e98494838b11ec07c8494834b390c4a140318062255a0b7cd3b03d904de69d839c81f3103c20681ef14b500c600880310221031e332833b0e4e03442a5873b11d623dc47a882f018e1f941c98395038a0a44149828f13020c6c3d8816f083e1e0411a81370f1500c6008848313da00c429b82ee80630cc408480f9128600c45c540f986620424008894d0586250c08582030cca09940d28503127e0cf4387838f090627b41e2847b125a0f3411980f9082220740e186990b3a25dc567836d006a25544828360867b0cc40848e4c834b25340088109090627b419882650cca250c23d81fb08220ef44968503046603e449f881d0abe25dc71f870112aa24140d242658cca250c161847b126a09944968503066608cc49f899d103a25dc284893d034a0cdc69482df12a9080e084894d00220cc44a182c30e3a042c24189ed078a11ec26e81ed125a033c281833306d224fc40b881d12e2260c4bb88f106e60cf449a87270a1224f41018085034a172412d817f099e0db44aa8d950c2a241434285e1046e1534427436d88ca15ba1b0c1d107061832101c203097e16dc29986a91b2a1cea19ec47b06fa03541cf43318906004423d85130402242215ec7250e4610920f6c1fb078210420e8c3cf0929069623d849509820f4c1e78483078a1a640428471097e182a0bdc3a9073d056e084811188f6130204cc4830b75005e00789088023005c38382c3002e04f41ad80111299005e04c8939127e00a449880170112255439780e9129a00ec4848a43076620744bb8215034a24f200bc099127224fc4a6836f0b1200ec484802902b6003c496893112b602244aa89430a0224f40d285cf102e001419984c70b92269430a81d1130604444b888450d2a005c3c785210b01005e2e78817000a0ccc26385c9134a18540e88983022203742808971108a20744398977103e26443f188850d2a1e3c3cb879310de1e9c00b864f0cb6270429c852702f616b427040178c2a172426380050bc617840ae841f021e12bc27880170d6d06961b781a5092216441e781ed08f216ea0d2c36f0906164424a415b86de0f2c2a987450c6e189423883c50981026649c893f06ea24fc15e81a50212139c1b68939129a)))) (q (q (q (ReplayFast.packedGroup 6 0xa740cf823f142a053414382fb04ce0de444083a71269017e3848012804b32dc0114013925a00cc4848007129a0044004802512ae004c16140258dde24b401282c3070a0ccc28584ff127a250c1fc8955060a307a012c2c3125a290c4aa81ed0a1613fc49e8943041202b4260400980121c244a68007125a002400880250e0e24e416183850766205c4c18071110e040440e8977087e08cc49f805f196e250c03e846509f202b621f847508e619ec15b808480fb10fc24a4071887e0f4449a83b9092a11642f587450742058433d405f927a2e2418c4025858624e40038955060a253432e892d0466002401283b307a2207449a8809077239541604009800e00444a6893912ae0b0c00980090063093c15c4009929a004400389390012255c16180130e1e24e44ab82c3002603bc4aa893f0a7a00c402f89350a1624f40298631181a220417d828b04aa32dc56489428063255c29e86b511d6260c161801301de19944aa835904aa00ac49a83d10676088c285814d127a02fc02986310202046c08b894314ca1c74144825906ed00ae0778056802724b44ad83b3066625c45ab884511e2150429a8cc71751002616180090e1e24e449f803b121224fc0048939000e0c1400880ef0026017c49a89570a7a142c440893d03862c0a009c00712720024077894d127e0c1432e801106b208a4126823f002624d41e8833b12ae14f43938223110227bc0a681c300aa064a009c35904520d14074800d1872057c47b876f07490026003892d0586253411989390cba0e140458956800f004400389390012004c4aa8603087e10cc38482c3125a256c01583b7126a1bbc38d81d90a7e173c06e8817103e25c44c187e3108a08440cf817d140609740a78bfe805700cc48482c303b2255464a86030e8a1c1c299893f0b9e037427f881f12861f8c0be850b00aa24f416c80530c6208f4124848d001a39142aa401392aa10fc30183cb0e8a147414c820508e1002616189390022001c004801307920edc49a83d103b224b44ee86ee802724e400383b5127200440048007129a003c4968385002618541aa86ef06660e140ec853f01ba27742e78c1f07a20f6c40f881d06121f8c4c88977033e20ac3d88c01126e108c29284e08027003c496833312720e140088009000e1bbc007892d09fe142c60f8943127a0bec0f483dd08620924015820b00260b62004c93900fa001c49c8031076a001c38383c7129a185400383cb1272004449f892d070a0d5400485eb01ae02b449a83d1016232dc12d894301da0404086807108e211d427c410d878e24b408680c10156263c11e897105b2211457e410d833a066c0e181e5029a0ff426f884105aa20bc1468390815b1ddc05580ac81af17ac1c2861506aa0f2c312847101ae24d4058825b196e250c23a8aef01db0f445f082bf01be033425c40d78eee02ac0ca4009878e0044496894d079618dc06b893501620964285893d00a603b43a2810f08de02ac004800d196e250c08d8b190286114c0dc81f109c50026004806f033a066c0f2816881db00441e383cb0c6e253449680d7126a02c4285893d00a6096465b89430e820434076810f847a1d62076c0ab01d90436037824905ae0b6432484df08e61242076c00d09fe250c08d8b19028606e40f8818d09be021415082d481af0f2c3bb80d70296003206bc06f049219e2056c3cb032900c600387071272005c49683b1127e00440188011079e02b2058c3d1070a00143ce821103be20944c1896b10820cc46da40ad8a1613fc49e81f9128502ae07680e3001900c628584ff127a250c02983830bdd001e49c807d12ae24e4008894d0062001a04bc57309850236035849c8083151439e400792aa242400b82c3125a256c1998005000e24fc02080970c9a194c33185dd0696205c40f897113061f8c42288f1182231bc432884d18c61f6c0b383fd07a2203449a808d030e151461a89e4812f184c00b892d0586242404b80ab0162071c20b86568157242449e8053002e24b4161895b12aa325439e88eb11ee23d44c1884b104222746da8975045208dc11780d6812f005c496800505860ccc4ad80970a82151429a80b1069625c44b588f1198e060a04bc017125a0b0c199895b0e7a02b45f24041800e24fc00b892d000a0b0c199895b1212044c3298663008214cc2a285350e620994426893507a2025c421882518c6059c1fe409792d620c46da8975145a02bc2744041800e24fc05581130cc6194c00b892d0586256c484810d11d623dc47a8983109620843f2889d1b6a25d41148237045e01040ec823b17720bb4099809702b904364aa893d0c62014c33186530c9a24fc1618333192a27fc6378737024624d423486f710ae23240c381d9036208a411784e9050a0bb412c8d87108620944578c630d6e043c08641b18696291440f84250fc6036400c89e4830f099429d825708e211640e740ab8226198c3298017125a0014161833312b602ac2a285350e62217c0c3818311d623dc41083391b69061e3318653000a0ccc4b583df12ea17640d884e883072134421882518c6059c1fe880d07a2021c24e89348157044c3318653002e24b4161895b12aa325405588eb11ee23d44c1884b10421f9444e8db512ea08a411b822f0082076411d8bb905da04cc254815d811a080a055c6630ca6) (ReplayFast.packedGroup 6 0x444a68027126a02fc69e4027804e255432c83c107e21c9c4b788eb11ee23cc47a8983105e2084439889d1a7a070c0f381f70646021401482c305b60cd400280a517162efc06280d3069608a41178c5d095a00c430986150de500c604e82e90351009e1e08449064a103200ac0b1125a242406b800700c2000c008894d0062000c0038015126a0df40384015800e000c00880610a8a253432c873d11ea22744798873000a1cbc1f880db127e01f400a893d0082129c17186cb0d16072404b85b0802b24fc16183351a76151432c873d11e2229c47b87e511d6260c00280530102070c20380e100b634ec6778229050209641bc80270af60d1c00a408180a60b0c3938d3b0a8a196439e88f1114e23dc3f288eb115a260c1f88b03029203040738101047a19d404082590b9217f42fc837712be10f41b583e3155e0c2c0eb857e81b7018400380031a7600442a2894d0cb21cf447a889d11e621cc47888a711d622b449f807d01b624f425386cb0d16104c24881c31a39036e69d80530196070c13d80db01c30e0c13440db8b9233bc114828104b20bdc2fe85f9092210f41b58d1c819734ec209407d800e000c69d86bd129a185420a808100f608f4073403192aa0b0c014893f08920c9401882a9126a036c0e181fd04f607ac23284910196184c3a18631064224f403e864d0dd21314244846b090e166427d813b09c901f62e48727000a151439d88eb11ee23c40bf87e5114e35142f18229045e01f41a3817702a2054c3c385050f7501f62a287270e7623ac45689830666112400286850182032403e878704b21f1c38c81ae81971b943758d7d059a032c26240db88920c9420940d79212037403080110a8a1cbc001800701ae24d41be82a90892365469e873d038609ec47b829f0fca0e8c0a6819e81af0184008894d0006001c06b89550cb230e447888a70f3223ac45680dd107e08bc11b82290a160cd439385451a7624f45748613105602042e4838b10f1035e2248325006200a4285893d00a618c426c82f3059a10d423286e48163000c0588006817f0f040f381f7059502c61e08909010734ec0f9840a81030e0c574407d806234ec140804d082609ec23282f905921ba4262848716621392038cd3d055e09ea030c9570006001c1f98686804b0f0469d856880331434484400380060044034800300c20ae2004c0af0a51000e4968071000600244a6801112ae00a416182d3003100264a682330012001c00889570586199419982f312aa04b447b88f111e62084453887306a2030406c80c900f624f420a8025094e2e8c2f182ff0d9617345b0407b80a60e0c5818cb113da09a200cc54506662d5a001c071129a24b411980070022255c33280190146242440e8971101225dc478896f0e6a01ec6b28cc7052a1434001401992ae253433282c30012001c00881f300c224fc0788597003224f420a8955094e01f449a83ad08160bec4f689f9017614cc0cb407d866608cc3328dab06a204bc393896f188e2f9c47588f105fe0c1c41788a705762e8c2f1841d0d42173446580e10f1e05541f1839680330024179800680071bdc49a88650bce01f440189550c3610940018019058e0b1417f829a80e301c4377806180120044285893d0706014c003801109a613fc4a183dd1b4e094a004c06100220024034407d86560202030c94d0012001c008807d0106017649682330b920b0c4ab802905a624240518665085e15140e980cf103e20744b887e312ee23c40be8df10bce1cec02e806109a60af2056c92d058624f44ab802905a610ba041c92d0466020c4aa8d2911562084051c92d058600a41698ab6810724b4119832b0586255c01482d30cca2adc4b888f109ee020622483ad0412104426081b9092d01f600480718056004202fc92d05860b4c31d8ab280571c1c04d4013877a1212004c011002600240154031881a1264207402b925a00444a6802b1a52229c4788031025a255c00383f3125a00ac018894d04da24d411c80dd0ddd00c64a68d29114e2344478865d0026001c00881f3006224f44ab832d12de0bec1518934808324f41968956806300c4003402b800e255422485828027253401589550c2a197400880070026016c2e489310e360104496845d12ae04b447588f1115a229c48285e1045208b4387893f063a05fc49a817b0752076c1bc83a10ba6130c4f684730379010602d8931002608cc69483331156229c41088f106a204b406e8df88057001c029805b065618c421a800708920822009c03103e6004c4aa8957008224b41de802b090a346c49a404184662c14051403183e60fcc71c840e80270cac2248412800f24e40098011000e0022012c6bd082a24f44ab84a718c1002649e850b0571001e009803100260ae40038025060a00444a6865d00be004c00481d909a60b0c4ab8041067e23ac47b88f111e622b442588a710e60ffc1ae836307b601c427f802280e319742e4861519de17844e1822d063a1c9409a402580260ae4008894d000e017c4ab86650012010447b87e511d620bc2a282c312aa18c4029801303b2134c038807d126a00944aa8053195e00a44aa863100a61364144843504aa0de40408083074e05ac05e814080fb1c9c440833b07a20e4c516825f05fa0c0c148815101b61c0a038c9570a8a00a416181d90182)) (q (ReplayFast.packedGroup 6 0x112c011801f00061c84003894d0fa223c4453865d0d22172430a8d1719fa2f9c2f08235060e04aa011c2c3002a01c40018721000e25343e8809d003f1c3c03882c30052000c3908007129a1f4447b8821000224e4496808106661aec03d401580ae01c449f80030e42001c4a687d111d626e40008939058600a438b8023002a24b40328383012e2424281894300fe0f7400f8935075200dc02c89ed0b1e108420089b50cfa0e8a02cc00112720ea435180750b1a13d201bc72106821d3200fc0d10a96000c3908007129a1f4447b87e511d620bc47883e500da031c02c8235084600dc00f40978706080402980f30172003412a860480cb000c38b8721000e25343e888eb1372172468b8cfd170e02a41168235060e0ca200ac3330029008e161893f00e2000c3908007129a1f4447b882109fe02744a1850d00ca008c48440719bde255c384893f00520b0c4ab80570006000449c8007129a24b4119833301ba0d4440b881d130625dc694838300e2146c04b82d30402014c1368b03161202e449a80ff0202183c62540978006000449c851b07060b0c04f89090a06250c04b8935075e03e4200409f800224e428d820104da2c245b88934812f0f8451e40818006253449682d30d89015e00180011272027c1de809703f6020400386bd0586164c48480a3070602b449a80571cb20d5c133844704c602c65fa84c8815f0e0c1ee82f10a320d6413a8da6815b000c38b80070e420b841f288eb130626e43a6868b0692100412c89430216338a051c003000224e41de80070e4206ec49a80a313722e1c03a83990741028e4a68007000619744758a4e813f000c0008939012e07ec00380810e4225343e888f7104224b411982c308ee028a04bc0970102000c0008939058602443878007000625342d1892c812f000c0008939012e0ef44a680070cba0204390893f071a1af439784ef058602741c184ff12860f7403f8e5906b20d0c139840c813b000c38b88f310e623c445388eb137222b40038721129a197434885c90c2a33bc5d2895f0d9a1b2c18882b4812f2534003865d00060204390893f071a23c445388f7104224b469484ff128601961ee894d125a08cc051838300c9020600180011272255c040851b1c7207ec2078938810337bc0404091921207cc2cb408193f601c66f8844b01020e0c0384081929a24b411980050006001c32e89eb0d2224145c784ad0942228c17f88ad13722ab41888c2d00fa11042bb809107da0b0a03ec85510b221343c787290af22e92038cbcd00d30f7448480658006000449c825300a6369a003c00712a900ae2a6841900ca1cea003c007057200ac49e850f00d100ae0158071127d00b62a781fb0abe1c02015c02d097a010c2a78069025e000c0158721129a1994003807d0a96049c39d83150d5623ac389832f13720b0c288856f0ae607d43458481126901f60168043000e153c1a940718e1e001a034c0431212001c15c802d009e24f400380b5077a00ac1008003129a19942a5847d11e2229c55184cd00c32aa402ec29d028a03cc08d800c809f1da403c80a680871e44001402786760f941e18027030900e64dc898304fa159c51e402d800e01a44aa80070572001c0018001127200b44ab803909a613fc0118c5680730cac4a686650572253427f8c41128624f4318805309b2285412a829d159100b6003834508b900ae4fd8006804f18fc1734011818204c2003c0030022253449682c300520ccc00382d30b4d001e013892d000e004400182c30666000449c895506561b8c00180011272253439080150cca08cc0028cd511d623dc47888f31042229c69080c101b2032403d893d088a00ac027844f0bcd00ae4dc8003129a172c2e68bcf111a1e1431e8310804f253449680070022000c39082c30666005449f802912aa19943978233000a000449c85c9004e017448480a3015a0b4c2a780cf102e207c40e856f014e22b44dc87cf12ee1a2c3228021013e0b7c0d58701087a0cdc35781c30c020d9c09c402786561b8c4a685c9125a000c3908333002a24fc19586650e5e08cc0028cd50a8a013c47588f711e223d42a18613130622b441088a7113a014c27e8d210bce191c12c80c1082e298c07a814708c610f40e18101093618043a48376802b199406e89e113263482008c9570dde255c4a68955011224b40038003000224e4285893d01ba08cc161856d09fe205c4a18983003218c41958771000609b402984fd04a624d43238259005a16a2003c003000224e400381fb00862552003c92d000e255c001872105860ccc000893912aa00a44a68233000a169c50082d311d623dc47881f3105e26e441088a71a42004449f8597127a0c3c00a8935075a35e200ac3e5078604540c280b7072a329c149869b015e055c3ec88c8802303040018721129a199429e850b09b624f42e4807a800f000c000893912aa0cac04487711c7215a401540038006001c01c80108007001c0018016800f24b400a80610006001c008894d004e151403886590e7a23dc4108369058501c60148251019e074c2a28955126202942248817103e25c43f188f10a0e05dc0a680710e3e24d2038c0cf03a615140bb80050e4e030c342815305ba193432984330f1217240bf850d0f7501060c083a2806303ec00640278006001c1e0801500c2) (ReplayFast.packedGroup 6 0x3c0188956801f003c00b8003000224e40038721058600a469d82d30776011c36880c1006a009c2a589350e7623ac47b882f0fca0f0c146804500aa05f40e1840a806b001c007801700520b4c001800112720eec69d81fb0815003e00180011272001c1008043000e003c161803500a2015c0038003000224e410080ca80af000c49a83e5125a0374199872f129a000449c80070a9e2f546ca873911d6088c1178237105e26e40a883c305d20612028c0070006000433f8938806b001c0018001127200ae1008036802f001c00b8003000224e433f8935000e005c007892d0006000449c820105860f9401a895700560f0405a8d95096625ba015c94d01ba35fc2a588170d0a20bc32986630055012e1e082b301f9005e00180011272005c0fd8007006f0f0469e4017858600dc00b802786b6152c00187210022000449c800706fa25344848d3b01a2009c49682b303ea011c34c89550a061ccc03a894311d623c44dc8799114e2e1c10e80af1279009e48480030e42000449c802706d225544b888f113c2193405380f6806f005c0038003000224e44ab851b026d005e49a894d006e152c00b892d01ba263c34288170ca6198c417802b0585005e2a580030e5a000449c8007002e091c1dd82c31a76011c39d850f11d624f44c1882f1b120f0c12c828d0ca20114168804b00a201ca023c003000224e4003894d0cb21d3c26e4043806a255a015c33500061cb400383e505ea0f0c172802a806f255c00180011272146c003831f062500c618f86c08057086408e40258cc600aa00acadb02a20b3a008c02500060044018879100a6001c001894d04022c0c6f780e7002a19d412c818e8063000c3c88025000e000c4a68909058600a4387892d171637bc32c80270abe07ec018893512de0f94259403186fa00c2013c94d000607841b440118086009435e8011082a001c001894d0402016c013870f0f3e00d46ca82c3127a255c49683330e4231fc47588f1105e26e44538037126a0f941e18bb3044615d40a88153059e1ce401585e301b22f3a01bc0070cfd00d628d877a8023000c0008def127200a438782d3002100c63bb802d032e06740af8178805b03ac0184011925a001c0128003129a31fc47588f7104200b41be82c3121225d41b48010805b24b44c189b9105e000c0038935024a0b0a013c0070782009a012c003004a1e42013c6c7034100960038955192a153c36489550a9e001c64a8047058600a4484870f125a2e2c1998025097a00b431880a70a22033c010875305d61c042c381c312860cdc0858461006a2b1a012c909127a009472487430a9e001c01b818b0ea604842384025925a0ccc4848b8b00061c5c2a78007192a1c844a684d30b92185c19085091286009c0128369019e205c40f881d130620bc4d287e312ee351402b89350df203540e183a30d4e05340ba405787ca28f46c480570729009e4a686170b920ccc0018721000e0f041be8027019e24d440b881d034e0f944c1882f12ee17cc3f783951a8a015e081825b02a61692023c9550112255a01bc54f0ab612dc2f240278b160f02012c1290261008e26a84f48013002404d4013810a0a7c1d140098006004c000893f0a16008c1618939000e34ec3978003127a00241c186bd070213bc0f48025075607544a140238586008c2858008804725342e480030e42001c32c861503660e32004c93d00a6001c007892d05860ccc29e89391a76000c4a6895509fa18c426c8221164a0e040b9800d11ee02e4410800903e5005613386748027387449f893d025e13fc009838300d2250a009c4ff00060004003800f125a008c06e853f0006000449c8023002a001c0098037004e250a01bc05b000e34ec35e8003129a08a42e9895704b20de418f8ceb05a215ec45a88ad0c9a01543f288cd146216bc0be40278006000449c8023000e004c3488015001e24b400280270c9a0b0c4ab831f006e24d41528d3b0d6622fc07f403795b623e40c24027929a17240018691120a304c45188a7115a26e44688aad195a0c445188441094212b403e40239272007e00383c1010500560038013129a184c30a8d3b0702110c49e401392aa255c192831f0ee21032004c0dd06a1001e009870f0012007c1618029000e000c4a68013002a24f435e8415000224e432e892d010208cc10d8333040236ac5278d2111d623c4060882f1372229c09f8607096a17a40238417083210742b284e5004e15442ad893508e2008c46a808511d2058c1d382ad0019008e18b826b05560e6c17c4009803e0b0c0038013002a24f435e8415027a001c25380030e42253432e823309da0ccc5278dab188e1bf42e585cd11d623c469082ff060e26e44538ced0bd2106420e8b7d109a1e0429a8008803f37bc009c94d000e005449e893f003e000c3908023125a142c00089390cba0b0c009854b0a1e1404527896100ca24244a188eb11e208a4100805d105e1e644538267043a089c060828d06b20f0c22a4013803e25340038015127a24fc0018721000224e4319850b03f6008c4968013047e0182011c23312c1007e4ab801f13f6000c00089390a3600a4161893f002a24f4003894d125a08cc10a8333114622ac417882100be080413689350e5a0f941a88395018203740a68e390aa6065a00fc93f18ae005600a84d300e2))) (q (q (ReplayFast.packedGroup 6 0x9a00fc013002e24e44ab893100e201dc4aa8007127e24b4001893512b6006c01d83cf003e198418280630116210c11881a3007a100c1ed87e7098600c4043855c803f004c02a81c4803b0044496895b0209006e0098007127e005c49c895700e201dc4aa8931002224b44ad810500e2001c49f80171272004c1e2854712ae01dc4aa8931125a000c49a81610a61005e00b80710026006c100847b0906144a00dc01300e2044200bc01300e2056c00381a51211004e0078011125a255c3c88931000e24fc038803500f6004c00b801b126a00fc00e8bd5132600b200ec3e506661c8438b80370cc20b84547822311d623dc29181ad130620bc4dc8821078606dc2ba837106a208c43c180b30152338c00e87fd043d006e49e86bd125a1c84003893f0f2201c400d8201003e198439a88f7104200b41d680250f461524238802f03fe2aa2017c0e30156011c017402d927a24c41998007127e01c406e850106a2250c11484b1006a27b4145802d009a11b2012c0710f22080401a83ad0f46009407180ab008e099c0588446804b0804039401f86fa015402840178026255c03d8035126224b41998721000e24fc3c88071003e24d41f2803f00ba005c032866105c203744a1883f044623ac47884c706fe08c41158151105e018432083c2803f00d44ab8071000e006c100801700ca014c09f8b090b3e02e40df804701fe145c574842b080a15c42dd401b926224b41998007127e24241698af10036198439a89930b8d006e02a80688027255c03d8035126224b419987210f22006c49e8025002624d41f2803f003e19845478b9d0445007e3c88935127a11ac003893f126201c402f8d3b00d600b4326850104d62a3c00f894303fe15cc665403f926224b4003893f12120b4c2e38277102d00964968931000e24fc03885470a56024c28082d312862c6427c8621003d004e49e892d000e24fc4ab893100e2004c330873511ee20842e389090a02250c2c3803f1632019a009c035125a24c4003893f00e2017c69d837d00a2004c04982d3051608043d1804d08cd006e4ab8931125a1c843c88007127e009402e890905a601fc49a8bb50a06006c40b402588de11ac03d86bd125a001c49f89570f2224c403886610c86293c01288f71042171c4848201002e014c03a813e80ff24c44968333000e24fc02e837d05a62bc4279407b80f61e4203ec00701ee24fa03dc007127e01c44aa807b0afa03da03dc955065601c43a78007127e12f42fa804f004201644848693192101d605c80fe806f07ec01b4073875a065c05d89ed0815002e345800a809311ec0b7401783f6014c05c8049001a005c25d403983ba124c01c852d011a064a01cc0390ad501c6003893f09fe14344a1850b1212019449e403187a600c2036c6611871019e4f6801e80a3001c02f8d3b00ce014201fc1eb023e16540b281c0803f00d401f86e7003d01ae02e8007006a34ec028803f086d01a61e0805f1a760b64035804a802705840cc81f703ce004a033c1b505b100c613580308067242401989388017021424184c28003002c000406588760002001c00301c90186001878c80bf1144000405d8496000202cc6770001015e122800080ab0894000405187d20002023ccd10001011603380008087000c3be404189a2000201fc297000100e658a8000806b0e24000403188720002016c3e700010096103800080471714000401f8852000200ec0030ba9005e1208000802b129400040118e1a0002007c705000100263178000800f1c2c00040038bae0006014800f001224c4383870f125a0ccc4a6801f0b92000c3cf8011002e003c4ab872119aa23ac47b88f1105e26e441088a706d22424000893d0642185c6a28007126a0f9405b83c3030a09f41ca869702a20b3c012888c800f24f4007827900061e44003837d001e0acc27a8023056214bc00e40018e1e24b40088957129a003c0018cd511ee20841b4890911d626e441788f5066615143cf8721003e172446c8001002e001c225802d126a0f9405b83c3171a06145c38395194e1a5c0a887b70f7600543d0880f19da1e2406c816d02e200fc18684a30f5d00b602980030f22001c69d800f06fa1034277863109fa0e0450a8379001a0e8c05e89d6803f24c4001870f125a1e7c6f78333129a000c008800f000e1cbc3908cd511d623dc4c1882f137220841b48909003e24d41f280b7078633fc0c2827d072a18fc4a1857302a2005427c80d902020ba410c8376803f000c3c88007001e0aa420484ef01ce01ec49e827900061e441fa82b08023000c0088790803700e44a14011806a00a44ab8931001e000c4a68007003e0044387892d07e20e1c018804312aa006c1e08777005a01140f381f7008202143a9829f02c20e8a022c3250782124c0228623054e0b540c483a28087000c348894d0c2a19642e4800f0e42001c0d987330ac623344dc85a1174900c600f800700221c3c4968387001e000c4a6804312aa00c400dc93507ca117c0e5853508ae006c10b88eb07dd00c619283c1084e10240168031008b124c265825708e1010e0038d3b001e1af400184ef07821032020c3c103ce07dc1918085053e010416a401f803e242201ac707002100c60f381f707ae0212013c7770156124a00bc4d300230024007c011127e000c0008939000e) (ReplayFast.packedGroup 5 0x41400b404d8142005a025c063002d005626c801280170054083800a8093005404a4045802a1f9a020ccb1002500fe3ca8016807b096c005403b8236004a01bc53d002d00d628080168067014c0094031819a005a017c0df002d00b60a180128057051c00940278642002a010c6190015007e0ee806f008211c200cc01302b210b400c8a65004217d200cc0130016056425e81190b72042419b4015825e004e0088001006624b2002c939000300440008005003207ba000c00b000a00644848001127a0c842b08e48800b00a400c83f1000224f40168201126200ac0188015005e002c49686190d2204bc00287211a12198400988eb17da12ac24f88ad13720bfc5c383ed03c6007c49f809306be009a00fc00b0e42342447589b9170e0fac1f680050d221d2c47b87e511e20ccc00f85330ab6154423886351762147c291886902ee174406c8c9e802b00ac498800f12ae001c49f854b164a23ac4dc867f002a24d2018c019006200b2015c00b12620804000893d001e255c01886910c3200ac0dd8661126a2fb41d682fb081500c62be8954805f003c4ab402d800201f2013c44d0bfd007e00586910e4219840098a4f093623ac2df89b9174d007649e850b002d006600b800118ad004e3308be68003003c4ab8011003a001c02d800b00320804009800900a62c0c0008074803b00440038019003a007c484401d800e004c013890908fe2c9447b88210039009e00380130a9624fa00ec9090052029200cc0190037250c0038cb68033255c00c801d00260064003893f125a0374004805300ba094c161822906660d444b888f119aa04b400d8954803b014c12180448037002c02d832b0892082421a40138036004c0fd8957003a009c23d815b03f600a4581859f03220262013c47b081d007602e800b03f60b0c014801d0012014c0278b0909ce02e44aa88e9008e06ec143893506f20eb41d140138022004a00accf30015004e00d89571212004c49682c3002a25543308007127e171c4b888f1149e007e0ad81a4802b07ec003808f097a029c03c80590b7a161c0d24013925a2424003863b001600544aa82c3005201241c380130d2224d45ae8184802b0054053401b8032006c0f984ff003b014c00489430172011c129401b825e024449f40198032005e003893e8027002c0048d3b00be0acc025877704e219ca005c029001e01c4009807712aa24c4003893f12ae005c49c801d002201c4003893f002e24e401d89090d8e006c4ab801300ee2554498892d12b6000c49a801f08e215240128661060a018c0458843119e08c40d1803d08060f6c3f38031010e002c69f402583ba)) (q (ReplayFast.packedGroup 3 0x52c02b801f00190026003800112aa006449e8027006a15844a14007926200540028957001224b44ad804f000e0072004c005125a0ccc4ad804b002e210c47b8de918222dd4410804d0f25001e004895700be006c49a877700a60154003401b800a00dc4ad892d13fe09fc10683d111d600bc4c187ef006200f4021401592ae255449880230182005400d4023800a00dc4ad892d1b0e25d44218971007e23c420b8c6f0e6e1cf401187230cd22ea200ac955003a00cc0158041007629940238014802700940094007800e00e202ac2830025014e0558012802f01b400b400180021e42001c003002d01463638012809f) (ReplayFast.packedGroup 2 0x2200a40078005000224c44ad892d12ae001c004804f00a2000c49a800d060a1984025808b10862094467822916ea257420183db0092011400586cf010e00842f8893d0d6e00cc080802d00a6098c04284830ab10036028877703ba004c2a3854908e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h95 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,Z803,(R Z1631 u64 64),Z2620⟩,⟨⟨(R u71 Z321 71),Z3713,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1914 37),Z2798⟩,⟨⟨Z493,Z3886,Z493,Z493⟩,Z1191,(R u44 Z2225 44),(R u57 Z2928 57)⟩,⟨Z680,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2406 u39 39),Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),Z1730,Z2676⟩,⟨⟨(R u71 Z367 71),Z3774,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1053,Z2025,(R Z2832 u39 39)⟩,⟨⟨Z529,(R (R Z4014 u60 60) u124 124),Z529,Z529⟩,(R u84 Z1221 84),(R u37 Z2290 37),(R u57 Z3106 57)⟩,⟨(R u7 Z707 7),(R (R (R Z1496 u89 89) u95 95) u125 125),(R u44 Z2436 44),Z3352⟩⟩,⟨⟨⟨Z178,Z3614,Z178,Z178⟩,(R u84 Z894 84),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2719 37)⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,(R Z1098 u30 30),Z2056,Z2863⟩,⟨⟨(R Z593 u92 92),Z4141,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1253 57),Z2343,(R u122 Z3196 122)⟩,⟨(R Z754 u95 95),Z1540,(R Z2484 u108 108),Z3412⟩⟩,⟨⟨⟨Z267,Z3666,Z267,Z267⟩,(R (R Z940 u3 3) u20 20),(R Z1869 u108 108),Z2768⟩,⟨⟨Z462,Z3854,Z462,Z462⟩,(R u7 Z1137 7),(R Z2142 u58 58),Z2901⟩,⟨Z635,Z1347,Z2369,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z780,Z1563,(R Z2562 u58 58),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,Z1652,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z335 7),Z3732,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1933 101),Z2804⟩,⟨⟨Z500,(R (R Z3957 u60 60) u124 124),Z500,Z500⟩,Z1202,(R u44 Z2232 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z687,Z1400,Z2411,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,Z1749,(R u84 Z2683 84)⟩,⟨⟨Z386,Z3780,Z386,Z386⟩,Z1060,Z2029,Z2837⟩,⟨⟨(R Z540 u67 67),Z4025,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u84 Z1225 84),Z2299,(R u57 Z3116 57)⟩,⟨(R u7 Z716 7),Z1527,(R u44 Z2442 44),Z3373⟩⟩,⟨⟨⟨Z182,Z3618,Z182,Z182⟩,(R u84 Z902 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2742 101)⟩,⟨⟨Z446,Z3824,Z446,Z446⟩,Z1111,(R u57 Z2070 57),Z2875⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4151,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R Z1309 u30 30),Z2347,Z3231⟩,⟨Z762,Z1544,(R u57 Z2490 57),Z3432⟩⟩,⟨⟨⟨Z285,Z3677,Z285,Z285⟩,(R u84 Z948 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2773⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u7 Z1145 7),(R u44 Z2175 44),Z2909⟩,⟨(R Z651 u69 69),Z1360,Z2375,Z3298⟩,⟨Z788,Z1569,(R Z2567 u58 58),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z814 1),(R Z1656 u95 95),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1028,(R u101 Z1938 101),Z2811⟩,⟨⟨Z512,Z3976,Z512,Z512⟩,(R u84 Z1209 84),(R u44 Z2241 44),(R (R u122 Z2998 122) u124 124)⟩,⟨Z697,(R Z1468 u30 30),Z2418,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,Z881,Z1754,(R u84 Z2692 84)⟩,⟨⟨(R u1 Z396 1),Z3787,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1075 u69 69),(R Z2036 u39 39),Z2845⟩,⟨⟨Z547,(R (R Z4047 u60 60) u124 124),Z547,Z547⟩,Z1232,(R (R Z2325 u105 105) u125 125),Z3166⟩,⟨(R u7 Z723 7),Z1531,(R Z2459 u64 64),Z3384⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3635,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z906 84),(R u44 Z1836 44),Z2755⟩,⟨⟨Z453,Z3828,Z453,Z453⟩,Z1124,(R Z2086 u33 33),(R Z2885 u64 64)⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,(R (R Z1313 u30 30) u58 58),Z2356,(R Z3235 u64 64)⟩,⟨Z770,Z1554,(R u57 Z2503 57),Z3439⟩⟩,⟨⟨⟨Z293,Z3699,Z293,Z293⟩,(R Z969 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2783⟩,⟨⟨Z479,Z3876,Z479,Z479⟩,(R u71 Z1165 71),Z2196,(R u57 Z2920 57)⟩,⟨Z657,Z1364,Z2380,Z3305⟩,⟨Z795,Z1606,Z2601,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z823 1),Z1724,Z2653⟩,⟨⟨Z360,Z3757,Z360,Z360⟩,(R Z1046 u5 5),Z1957,Z2824⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,(R u84 Z1215 84),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨Z702,(R Z1472 u30 30),(R Z2430 u103 103),Z3337⟩⟩,⟨⟨⟨Z156,Z3610,Z156,Z156⟩,(R Z885 u20 20),(R Z1761 u97 97),(R u37 Z2706 37)⟩,⟨⟨(R u65 Z415 65),Z3795,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1080,Z2052,(R Z2856 u103 103)⟩,⟨⟨Z567,(R (R Z4076 u60 60) u124 124),Z567,Z567⟩,(R u57 Z1245 57),Z2336,(R (R Z3182 u30 30) u64 64)⟩,⟨(R u71 Z740 71),Z1536,Z2476,Z3390⟩⟩,⟨⟨⟨Z261,Z3651,Z261,Z261⟩,Z917,(R Z1865 u108 108),Z2764⟩,⟨⟨Z457,Z3833,Z457,Z457⟩,Z1128,Z2124,Z2889⟩,⟨⟨(R Z625 u5 5),(R (R Z4166 u60 60) u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1335 u89 89) u92 92),Z2365,(R (R Z3258 u123 123) u125 125)⟩,⟨Z774,Z1558,Z2548,Z3447⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3707,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1002 84),(R u37 Z1909 37),Z2792⟩,⟨⟨Z483,Z3880,Z483,Z483⟩,(R Z1177 u95 95),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z2924 57)⟩,⟨(R Z676 u30 30),(R (R (R Z1388 u89 89) u92 92) u95 95),Z2392,(R Z3312 u124 124)⟩,⟨Z799,(R Z1627 u30 30),Z2616,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R (R Z1632 u30 30) u64 64),Z2626⟩,⟨⟨(R u71 Z330 71),Z3715,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1915 37),Z2799⟩,⟨⟨Z496,Z3942,Z496,Z496⟩,Z1196,(R u44 Z2227 44),(R (R u57 Z2929 57) u58 58)⟩,⟨Z681,(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z2407 u39 39),Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),Z1732,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z368 71),Z3775,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,Z2026,Z2833⟩,⟨⟨Z531,Z4016,Z531,Z531⟩,Z1222,(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨(R u7 Z710 7),(R (R Z1497 u95 95) u125 125),Z2437,Z3353⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3615,(R u84 Z179 84),(R u84 Z179 84)⟩,Z895,Z1799,Z2722⟩,⟨⟨Z441,Z3820,Z441,Z441⟩,(R Z1100 u30 30),Z2057,Z2865⟩,⟨⟨(R Z594 u108 108),(R (R Z4144 u60 60) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1254 57),Z2344,(R u122 Z3197 122)⟩,⟨Z758,Z1541,Z2485,Z3424⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3668,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z944 84),(R Z1870 u108 108),Z2770⟩,⟨⟨Z467,Z3857,Z467,Z467⟩,(R u7 Z1139 7),Z2161,Z2906⟩,⟨Z637,Z1348,Z2370,Z3292⟩,⟨Z783,Z1565,(R Z2563 u58 58),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,(R (R Z1653 u92 92) u95 95),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z336 7),Z3733,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1934 101),Z2806⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,(R Z1203 u20 20),(R u44 Z2234 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z688,Z1406,Z2412,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,Z869,Z1751,Z2685⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,Z1064,Z2030,Z2839⟩,⟨⟨(R Z541 u67 67),Z4030,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u84 Z1226 84),(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨(R u7 Z719 7),Z1528,(R u44 Z2446 44),Z3375⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3619,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z903 84),Z1818,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z447,Z3825,Z447,Z447⟩,Z1112,(R u57 Z2074 57),(R Z2880 u64 64)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4154,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R (R Z1310 u30 30) u58 58),Z2348,(R Z3232 u64 64)⟩,⟨Z764,Z1546,(R u57 Z2493 57),Z3433⟩⟩,⟨⟨⟨Z287,Z3690,Z287,Z287⟩,(R u84 Z950 84),(R u101 Z1891 101),Z2776⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,(R u7 Z1148 7),(R u44 Z2177 44),Z2910⟩,⟨Z652,Z1361,Z2376,Z3299⟩,⟨Z790,Z1571,(R u122 Z2584 122),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),(R (R Z1657 u92 92) u95 95),Z2647⟩,⟨⟨(R u7 Z342 7),Z3754,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1032,(R u101 Z1939 101),Z2813⟩,⟨⟨(R Z515 u3 3),(R (R Z3977 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1210,(R (R u44 Z2244 44) u60 60),(R u57 Z3010 57)⟩,⟨Z699,(R Z1469 u30 30),Z2420,Z3332⟩⟩,⟨⟨⟨Z87,Z3593,Z87,Z87⟩,Z882,Z1756,(R Z2694 u124 124)⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,Z2048,Z2847⟩,⟨⟨(R u44 Z559 44),Z4057,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u57 Z1239 57),Z2329,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z725 7),Z1532,Z2463,Z3385⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3641,(R u84 Z187 84),(R u84 Z187 84)⟩,Z907,Z1845,Z2758⟩,⟨⟨Z454,Z3829,Z454,Z454⟩,Z1125,Z2117,Z2886⟩,⟨⟨Z609,(R (R Z4159 u60 60) u124 124),Z609,Z609⟩,(R (R Z1314 u30 30) u58 58),Z2358,(R Z3236 u64 64)⟩,⟨Z771,Z1555,(R u57 Z2506 57),Z3443⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3701,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z997 84),Z1905,Z2786⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,(R u71 Z1167 71),Z2214,(R u57 Z2921 57)⟩,⟨Z665,Z1365,Z2382,Z3306⟩,⟨Z796,Z1611,Z2607,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z827 1),Z1726,Z2659⟩,⟨⟨(R u71 Z362 71),Z3759,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1049 u5 5),Z2011,(R Z2829 u39 39)⟩,⟨⟨Z523,Z4010,Z523,Z523⟩,Z1217,(R u37 Z2281 37),(R u57 Z3014 57)⟩,⟨Z703,Z1473,(R Z2432 u103 103),Z3339⟩⟩,⟨⟨⟨Z159,Z3611,Z159,Z159⟩,(R Z887 u20 20),(R Z1763 u97 97),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1088,Z2053,(R Z2858 u103 103)⟩,⟨⟨Z573,Z4107,Z573,Z573⟩,(R u57 Z1248 57),Z2339,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u71 Z742 71),Z1537,Z2477,Z3395⟩⟩,⟨⟨⟨Z263,Z3661,Z263,Z263⟩,Z932,(R Z1866 u108 108),Z2765⟩,⟨⟨Z458,Z3835,Z458,Z458⟩,Z1129,Z2126,Z2896⟩,⟨Z626,Z1341,Z2366,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z775,Z1559,Z2553,Z3449⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3708,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1003 84),(R u37 Z1910 37),Z2793⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,Z1182,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z2925 57)⟩,⟨(R Z677 u30 30),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2394,(R Z3316 u124 124)⟩,⟨Z800,(R (R Z1628 u30 30) u64 64),Z2617,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3528,(R u1 Z15 1),(R u1 Z15 1)⟩,Z805,Z1647,Z2639⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3716,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z1019 84),Z1931,Z2800⟩,⟨⟨Z497,Z3943,Z497,Z497⟩,Z1197,(R u44 Z2228 44),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z683,Z1395,(R Z2408 u39 39),Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R Z1734 u33 33),Z2679⟩,⟨⟨(R u71 Z369 71),Z3776,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,Z2027,Z2834⟩,⟨⟨Z535,Z4017,Z535,Z535⟩,Z1223,(R u37 Z2294 37),(R u57 Z3111 57)⟩,⟨(R u7 Z713 7),(R (R Z1498 u89 89) u125 125),Z2439,Z3359⟩⟩,⟨⟨⟨Z180,Z3616,Z180,Z180⟩,Z897,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨⟨Z443,Z3821,Z443,Z443⟩,(R Z1101 u30 30),(R Z2059 u103 103),Z2866⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4147,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1288,Z2345,(R Z3208 u125 125)⟩,⟨Z759,Z1542,(R Z2486 u108 108),Z3425⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3670,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z945 84),(R u37 Z1875 37),Z2771⟩,⟨⟨Z469,Z3861,Z469,Z469⟩,(R u7 Z1141 7),(R (R Z2165 u105 105) u108 108),Z2907⟩,⟨Z641,Z1353,Z2371,Z3293⟩,⟨Z785,Z1566,(R Z2565 u58 58),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3545,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z810,(R (R Z1654 u92 92) u95 95),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z337 7),Z3739,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1023,(R u101 Z1936 101),Z2807⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,(R Z1204 u20 20),(R u44 Z2236 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z693,(R (R Z1418 u20 20) u60 60),Z2414,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3586,(R u65 Z69 65),(R u65 Z69 65)⟩,Z871,Z1752,(R u84 Z2686 84)⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1067,Z2031,Z2841⟩,⟨⟨(R Z545 u67 67),(R (R Z4031 u60 60) u124 124),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u84 Z1227 84),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨(R u7 Z720 7),Z1529,(R u44 Z2448 44),Z3380⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3620,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z904 84),(R u44 Z1823 44),Z2753⟩,⟨⟨Z450,Z3826,Z450,Z450⟩,Z1120,(R u57 Z2076 57),(R Z2881 u64 64)⟩,⟨⟨Z599,(R (R Z4155 u60 60) u124 124),Z599,Z599⟩,(R (R Z1311 u30 30) u58 58),Z2349,(R Z3233 u64 64)⟩,⟨Z768,Z1551,(R u57 Z2497 57),Z3434⟩⟩,⟨⟨⟨Z289,Z3691,Z289,Z289⟩,(R u84 Z952 84),(R u101 Z1892 101),Z2780⟩,⟨⟨Z477,Z3874,Z477,Z477⟩,(R u7 Z1149 7),Z2183,Z2911⟩,⟨Z653,Z1362,Z2377,Z3300⟩,⟨Z791,Z1572,(R Z2590 u113 113),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3551,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z819 1),(R Z1658 u92 92),Z2648⟩,⟨⟨(R u7 Z343 7),Z3755,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1041,(R u101 Z1940 101),Z2815⟩,⟨⟨(R Z519 u3 3),Z3979,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1212,(R (R u44 Z2247 44) u60 60),(R u57 Z3011 57)⟩,⟨Z700,(R Z1470 u30 30),Z2421,Z3333⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,Z883,Z1758,Z2700⟩,⟨⟨(R u1 Z402 1),Z3792,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1077,Z2050,Z2850⟩,⟨⟨(R u44 Z561 44),(R (R Z4062 u60 60) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,(R u57 Z1242 57),Z2332,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z733 71),Z1534,Z2470,Z3386⟩⟩,⟨⟨⟨Z247,Z3644,Z247,Z247⟩,Z909,Z1850,Z2760⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,Z1126,(R u44 Z2118 44),Z2887⟩,⟨⟨Z611,(R (R Z4162 u60 60) u124 124),Z611,Z611⟩,Z1331,Z2359,Z3237⟩,⟨Z772,Z1556,(R Z2511 u33 33),Z3445⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3703,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z999 84),(R u37 Z1906 37),Z2788⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,(R u71 Z1171 71),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2922 57)⟩,⟨(R Z673 u30 30),Z1366,Z2385,Z3310⟩,⟨Z797,Z1612,Z2613,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3568,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z830 1),Z1728,(R (R Z2672 u20 20) u60 60)⟩,⟨⟨(R u71 Z365 71),Z3762,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1050,Z2022,(R Z2830 u39 39)⟩,⟨⟨Z525,Z4011,Z525,Z525⟩,(R u84 Z1219 84),(R u37 Z2285 37),(R u57 Z3015 57)⟩,⟨Z704,Z1481,(R Z2434 u103 103),Z3341⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3612,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z891 84),Z1765,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1092,Z2054,Z2859⟩,⟨⟨Z574,(R (R Z4111 u60 60) u124 124),Z574,Z574⟩,(R u57 Z1250 57),Z2341,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z746 71),Z1538,(R Z2482 u108 108),Z3397⟩⟩,⟨⟨⟨Z264,Z3663,Z264,Z264⟩,Z935,Z1867,Z2766⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,(R u7 Z1132 7),(R u44 Z2128 44),Z2897⟩,⟨Z628,Z1342,Z2367,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z777,Z1560,Z2554,Z3451⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3710,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1006 84),(R u37 Z1912 37),Z2794⟩,⟨⟨Z488,Z3882,Z488,Z488⟩,Z1184,(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨(R Z678 u30 30),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2401,Z3317⟩,⟨Z801,(R (R Z1629 u30 30) u64 64),Z2618,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3530,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z807,Z1648,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z334,Z3727,Z334,Z334⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1932 101),Z2803⟩,⟨⟨Z499,Z3945,Z499,Z499⟩,Z1198,(R u44 Z2230 44),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z685,Z1397,Z2409,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),(R Z1735 u33 33),(R u84 Z2680 84)⟩,⟨⟨(R u71 Z370 71),Z3778,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1058,Z2028,Z2836⟩,⟨⟨Z538,Z4019,Z538,Z538⟩,Z1224,(R u37 Z2296 37),(R u57 Z3112 57)⟩,⟨(R u7 Z714 7),(R (R (R Z1499 u89 89) u95 95) u125 125),(R u44 Z2440 44),Z3372⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3617,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z901 84),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2736 101)⟩,⟨⟨Z444,Z3823,Z444,Z444⟩,(R Z1102 u30 30),(R u57 Z2067 57),Z2869⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4150 u60 60) u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1302,Z2346,Z3211⟩,⟨Z761,Z1543,(R Z2487 u108 108),Z3427⟩⟩,⟨⟨⟨Z284,Z3675,Z284,Z284⟩,(R u84 Z947 84),(R u37 Z1885 37),Z2772⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,(R u7 Z1143 7),Z2170,Z2908⟩,⟨(R Z647 u69 69),Z1358,Z2373,Z3294⟩,⟨Z787,Z1568,(R Z2566 u58 58),Z3469⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,Z811,(R (R Z1655 u92 92) u95 95),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z338 7),Z3746,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1025,(R u101 Z1937 101),Z2808⟩,⟨⟨Z509,Z3974,Z509,Z509⟩,(R Z1205 u20 20),(R u44 Z2238 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z696,Z1447,Z2415,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,Z873,Z1753,(R u84 Z2689 84)⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),(R Z2033 u39 39),Z2843⟩,⟨⟨Z546,Z4035,Z546,Z546⟩,Z1228,(R u101 Z2317 101),Z3158⟩,⟨(R u7 Z722 7),Z1530,(R u44 Z2453 44),Z3382⟩⟩,⟨⟨⟨Z185,Z3632,Z185,Z185⟩,(R u84 Z905 84),(R u44 Z1832 44),Z2754⟩,⟨⟨Z452,Z3827,Z452,Z452⟩,Z1123,(R u57 Z2080 57),(R Z2883 u64 64)⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,(R Z1312 u58 58),Z2351,(R Z3234 u64 64)⟩,⟨Z769,Z1552,(R u57 Z2499 57),Z3437⟩⟩,⟨⟨⟨Z290,Z3696,Z290,Z290⟩,Z958,(R u101 Z1901 101),Z2781⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,(R u71 Z1161 71),Z2188,(R u57 Z2919 57)⟩,⟨Z654,Z1363,Z2379,Z3304⟩,⟨Z794,Z1579,Z2594,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z821 1),Z1712,Z2650⟩,⟨⟨(R u7 Z344 7),Z3756,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1044 u5 5),(R u101 Z1941 101),Z2817⟩,⟨⟨Z520,Z4002,Z520,Z520⟩,(R u84 Z1213 84),Z2276,(R u57 Z3012 57)⟩,⟨Z701,(R Z1471 u30 30),Z2427,Z3336⟩⟩,⟨⟨⟨Z152,Z3609,Z152,Z152⟩,Z884,(R Z1760 u97 97),(R u37 Z2703 37)⟩,⟨⟨Z410,Z3794,Z410,Z410⟩,Z1079,Z2051,(R Z2855 u103 103)⟩,⟨⟨(R u44 Z564 44),Z4075,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u57 Z1244 57),Z2335,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z736 71),Z1535,Z2471,Z3388⟩⟩,⟨⟨⟨Z259,Z3645,Z259,Z259⟩,Z915,Z1851,Z2762⟩,⟨⟨Z456,Z3832,Z456,Z456⟩,Z1127,(R u44 Z2119 44),Z2888⟩,⟨⟨(R Z621 u5 5),(R (R Z4165 u60 60) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u122 Z1334 122),Z2362,Z3245⟩,⟨Z773,Z1557,Z2541,Z3446⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3706,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1000 84),(R u37 Z1907 37),Z2791⟩,⟨⟨Z482,Z3879,Z482,Z482⟩,(R u71 Z1174 71),(R (R Z2218 u105 105) u108 108),(R u57 Z2923 57)⟩,⟨(R Z675 u30 30),Z1367,Z2388,(R Z3311 u124 124)⟩,⟨Z798,Z1614,Z2615,Z3501⟩⟩⟩,⟨⟨⟨⟨Z61,Z3569,Z61,Z61⟩,Z833,Z1729,Z2674⟩,⟨⟨(R u71 Z366 71),Z3763,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1051,Z2023,(R Z2831 u39 39)⟩,⟨⟨Z526,Z4013,Z526,Z526⟩,(R u84 Z1220 84),(R u37 Z2287 37),(R Z3024 u60 60)⟩,⟨Z705,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2435,Z3351⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3613,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R u84 Z892 84),Z1773,(R u37 Z2716 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3809,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1097 u30 30),Z2055,Z2862⟩,⟨⟨Z577,(R (R Z4137 u60 60) u124 124),Z577,Z577⟩,(R u57 Z1251 57),Z2342,(R u122 Z3195 122)⟩,⟨(R u71 Z749 71),Z1539,(R Z2483 u108 108),Z3401⟩⟩,⟨⟨⟨Z266,Z3665,Z266,Z266⟩,(R (R Z938 u3 3) u20 20),(R Z1868 u108 108),Z2767⟩,⟨⟨Z460,Z3841,Z460,Z460⟩,(R u7 Z1135 7),(R u44 Z2130 44),Z2898⟩,⟨Z631,Z1346,Z2368,(R (R Z3262 u95 95) u123 123)⟩,⟨Z778,Z1562,Z2560,Z3452⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3712,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1008 84),(R u37 Z1913 37),Z2795⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,Z1186,(R u44 Z2224 44),(R u57 Z2927 57)⟩,⟨Z679,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2404 u39 39),Z3318⟩,⟨Z802,(R (R Z1630 u30 30) u64 64),Z2619,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
