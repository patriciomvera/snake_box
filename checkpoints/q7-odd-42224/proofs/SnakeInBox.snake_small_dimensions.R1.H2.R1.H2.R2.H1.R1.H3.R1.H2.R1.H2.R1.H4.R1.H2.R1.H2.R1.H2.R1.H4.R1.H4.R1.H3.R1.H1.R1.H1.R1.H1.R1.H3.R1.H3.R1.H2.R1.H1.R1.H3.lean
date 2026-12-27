import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 10469212167) (lf 548899) (lf 548899)) (lf 8412526040113757855876) (lf 8560262138234951729288) (lf 68726792233005)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 51132995625029) (lf 8389615675)) (node (node (lf 86871553228934) (lf 126457259802696) (lf 86871553228934) (lf 86871553228934)) (lf 12148170917) (lf 68725718556749) (lf 3522841)) (node (lf 53330676293661) (lf 516143) (lf 13134568224772871192612) (lf 3375445))) (node (node (node (lf 2483200005) (lf 14227767303) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 6241787981) (lf 139104127590573)) (node (node (lf 14026940557) (lf 116560312827956) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 990910679573102740) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 125358553464916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12886376616) (lf 139103053717709) (lf 3457321)) (node (lf 2617548835) (lf 12953460897) (lf 1071984270166999238) (lf 3490145))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (lf 58826892337187) (lf 778319) (lf 132507192058031)) (node (node (lf 10403111059) (lf 16107651130) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 15101272277) (lf 3195139)) (node (lf 121506572230805) (lf 139101174472891) (lf 53332690051153) (lf 3473719)) (node (lf 29139809902627) (lf 55531042086981) (lf 15638257833) (lf 3359083))) (node (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292621) (lf 123709085524113) (lf 811059)) (node (node (lf 99516339626131) (lf 14228676692) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 14832853203) (lf 3326217)) (node (lf 10805829787) (lf 139100905906333) (lf 7181475939) (lf 3227975)) (node (lf 99517145063587) (lf 12027736546106338197510) (lf 15906726115) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (lf 6912548903) (lf 876611) (lf 139104396091627)) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 12544200349672429731908) (lf 8255135803)) (node (node (lf 5972877321) (lf 14228774996) (lf 5972877321) (lf 5972877321)) (lf 12148056213) (lf 123709890978005) (lf 3326235)) (node (lf 53330676293649) (lf 105565935485086) (lf 1062977070778040516) (lf 3490133))) (node (node (node (lf 11074084997) (lf 15301640199) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 14027071633) (lf 16107601972) (lf 14027071633) (lf 14027071633)) (lf 35737416605737) (lf 14564253847) (lf 139105000063164)) (node (node (lf 120409073868947) (lf 125359358771296) (lf 120409073868947) (lf 120409073868947)) (lf 11585104751532957909018) (lf 9298167940976811344076) (lf 3309867)) (node (lf 6644097059) (lf 680003) (lf 1071983720075411622) (lf 3391845))) (node (node (node (lf 1630343) (lf 10469629980) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1827023) (lf 132507192107185)) (node (node (lf 3556941843) (lf 109964048269376) (lf 3556941843) (lf 3556941843)) (lf 132504104607913) (lf 123709622493385) (lf 3285391)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 12986944728738600517712) (lf 3391803)) (node (lf 29140078370853) (lf 117111747322053) (lf 15638241449) (lf 3211631))) (node (node (node (lf 86321394720901) (lf 13892911144) (lf 86321394720901) (lf 86321394720901)) (lf 130303739125901) (lf 8265082710607389065360) (lf 2056403)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 9224371956933029675162) (lf 3244303)) (node (lf 10671579287) (lf 35738356244511) (lf 15504023779) (lf 3424585)) (node (lf 99517413531813) (lf 40136939708425) (lf 16846282987) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 127005338427555) (lf 1925325) (lf 139104127639725)) (node (node (lf 2214731785) (lf 138550008840236) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 121510599237843) (lf 16846250171)) (node (node (lf 1261056276323024904) (lf 15302516836) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 170428463464486) (lf 121510733455517) (lf 3522847)) (node (lf 106113677893777) (lf 175926223028272) (lf 1062977070777794724) (lf 3211615))) (node (node (node (lf 13221601413) (lf 1966087) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331913224) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 118761350283414) (lf 8255299647)) (node (node (lf 51129237069845) (lf 126459138850916) (lf 51129237069845) (lf 51129237069845)) (lf 138001528610971) (lf 1826911) (lf 3391797)) (node (lf 11476967587) (lf 1728707) (lf 57731273269289) (lf 3539301))) (node (node (node (lf 2751602697) (lf 125354795368476) (lf 2751602697) (lf 2751602697)) (lf 1053937981860438178) (lf 53331750395921) (lf 1085498367919587504)) (node (node (lf 1946329093) (lf 123158187999296) (lf 1946329093) (lf 1946329093)) (lf 1466419) (lf 1794139) (lf 3416479)) (node (lf 1302559) (lf 106115557138589) (lf 123710025212113) (lf 3408193)) (node (lf 55528894308389) (lf 125908377247941) (lf 1925227) (lf 3309935))) (node (node (node (lf 918820095555379332) (lf 126455112319016) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 5704933395) (lf 1728691)) (node (node (lf 954848892909928580) (lf 1966275) (lf 954848892909928580) (lf 954848892909928580)) (lf 1482805) (lf 68725718605909) (lf 3457297)) (node (lf 1318945) (lf 532543) (lf 15504007331) (lf 3195211)) (node (lf 99517413499013) (lf 99135754527523827993837576) (lf 9224444023324234498218) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 1597575) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1925339) (lf 139104396091597)) (node (node (lf 5436088337) (lf 13087703092) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 990910679573217476) (lf 1711436586065690716)) (node (node (lf 32437539397651) (lf 1966287) (lf 32437539397651) (lf 32437539397651)) (lf 12953493673) (lf 123709890928797) (lf 3178789)) (node (lf 1008911880453079196) (lf 12953575601) (lf 13208337187768711561254) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 14832738445) (lf 7449927727)) (node (node (lf 82814444134824463330082835) (lf 116560715481146) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849709) (lf 53332287332425) (lf 210014908956734)) (node (node (lf 10478164982626875768844) (lf 138553901154406) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150619963546) (lf 15101321435) (lf 3522869)) (node (lf 15235113123) (lf 55530505183301) (lf 15638257893) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 94569274638376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 59926672416811) (lf 132505178579145) (lf 1007715)) (node (node (lf 5704425477) (lf 138551351017536) (lf 5704425477) (lf 5704425477)) (lf 3557187603) (lf 6107586587) (lf 3514795)) (node (lf 6375596059) (lf 139101174472861) (lf 1013431976446263456) (lf 3522881)) (node (lf 55528357404677) (lf 8412634141899923931268) (lf 7449960547) (lf 3391859))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 1794259) (lf 2056315)) (node (node (lf 1237015) (lf 13893173320) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 68725987057749) (lf 3408153)) (node (lf 53330676293663) (lf 4228341791) (lf 59930430971973) (lf 3342667)) (node (lf 6641602578041397330052) (lf 119311039013061) (lf 68726792478765) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10470088732) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 8560262142083443769480) (lf 13429720636300764741676)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 51132995624981) (lf 1007723)) (node (node (lf 2214780949) (lf 16107765832) (lf 2214780949) (lf 2214780949)) (lf 12148170901) (lf 51132995575837) (lf 3195163)) (node (lf 4362346513) (lf 516127) (lf 13134568226422339960868) (lf 3391829))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (lf 57727649128487) (lf 7315529805) (lf 130307497500845)) (node (node (lf 10805715081) (lf 123157382692916) (lf 10805715081) (lf 10805715081)) (lf 26941189365801) (lf 14564352199) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 121510330736797) (lf 3506473)) (node (lf 2885984291) (lf 869299194305052832) (lf 1071984270166999206) (lf 3514795))) (node (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 909391) (lf 1080995317913796814)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 1777877) (lf 3227907)) (node (lf 88521223348365) (lf 103916399665325) (lf 53332690051105) (lf 3506487)) (node (lf 55528088969251) (lf 46734412128261) (lf 16175145189) (lf 3244397))) (node (node (node (lf 24740957888517) (lf 13087604776) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577771) (lf 132505178546321) (lf 679987)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 16846135515) (lf 3195149)) (node (lf 10805829783) (lf 7084401006900703232156) (lf 6778806307) (lf 3342663)) (node (lf 99517413499043) (lf 15503794375) (lf 16846266603) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (lf 3154436131) (lf 12175328519692063703106) (lf 132507057873069)) (node (node (lf 1695919) (lf 125355869110316) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 12544200349672429731860) (lf 16980599019)) (node (node (lf 2214764553) (lf 15033172047) (lf 2214764553) (lf 2214764553)) (lf 846776247694688404) (lf 139103322218715) (lf 3391773)) (node (lf 87046201075363972919820304) (lf 105015844126878) (lf 1062977070778040484) (lf 3539285))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 14027202705) (lf 138550545711156) (lf 14027202705) (lf 14027202705)) (lf 26941055115281) (lf 14966907031) (lf 139104999932092)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 8265136760400524181660) (lf 3391789)) (node (lf 6644129827) (lf 811075) (lf 1908841) (lf 3424613))) (node (node (node (lf 1122313) (lf 13892812828) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 1958095) (lf 132507057856721)) (node (node (lf 5704425491) (lf 12885549120) (lf 5704425491) (lf 5704425491)) (lf 132504104607889) (lf 15101272277) (lf 3293443)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 12986944728738600517664) (lf 3522875)) (node (lf 24741763391493) (lf 125907840344261) (lf 16175145161) (lf 3244399))) (node (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 1810525) (lf 3260687)) (node (lf 12819095707) (lf 4362592315) (lf 15772459235) (lf 3457353)) (node (lf 125905692598437) (lf 57729796874309) (lf 16040943787) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 783718705347707014) (lf 1794255) (lf 139104396091621)) (node (node (lf 3288473609) (lf 102266661453876) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 117112149942421) (lf 16846119099)) (node (node (lf 1261056276323008520) (lf 15435874383) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 170428463464470) (lf 139103053766813) (lf 3178785)) (node (lf 123708011454621) (lf 175926223028256) (lf 1892455) (lf 3244383))) (node (node (node (lf 11074183301) (lf 1966215) (lf 11074183301) (lf 11074183301)) (lf 11879653543) (lf 15906480325) (lf 1957999)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681342992) (lf 122060287819926) (lf 7449862207)) (node (node (lf 51129505521685) (lf 16107995236) (lf 51129505521685) (lf 51129505521685)) (lf 7010609527555859234970) (lf 6510338139) (lf 3424565)) (node (lf 12013838499) (lf 1859779) (lf 57731139051561) (lf 3359079))) (node (node (node (lf 4899086345) (lf 126454307012636) (lf 4899086345) (lf 4899086345)) (lf 1053944579064422562) (lf 53331750363153) (lf 1085498367919390896)) (node (node (lf 3557007381) (lf 125357211287616) (lf 3557007381) (lf 3557007381)) (lf 434227) (lf 6376104027) (lf 3449251)) (node (lf 4228128799) (lf 139101174472885) (lf 1013431976714764496) (lf 3440961)) (node (lf 55528088969221) (lf 117111747289221) (lf 7449976939) (lf 3342703))) (node (node (node (lf 918828891648401540) (lf 16107503656) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486540) (lf 1745107) (lf 137454121795762)) (node (node (lf 954862087519248530) (lf 16912449603) (lf 954862087519248530) (lf 954862087519248530)) (lf 1387137825643986964) (lf 51133398294557) (lf 3490065)) (node (lf 2214846493) (lf 4362592303) (lf 15772442787) (lf 3244363)) (node (lf 125906229502117) (lf 99135754527527676485877768) (lf 1941613) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 13422362631) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 1053962173398220994) (lf 139104396091565)) (node (node (lf 5436219409) (lf 109963242962996) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 990910679573217428) (lf 208915598884972)) (node (node (lf 50031738724379) (lf 16912449615) (lf 50031738724379) (lf 50031738724379)) (lf 1581237) (lf 139103322218701) (lf 3375401)) (node (lf 1008911880453079184) (lf 12953575585) (lf 13208364209916567142438) (lf 3375457))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 6510288981) (lf 210014103650366)) (node (node (lf 88521223397525) (lf 16913399932) (lf 88521223397525) (lf 88521223397525)) (lf 9224218816401005428890) (lf 15101321375) (lf 3359031)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 16175145191) (lf 3539303))) (node (node (node (lf 756683911430455428) (lf 98967321215016) (lf 756683911430455428) (lf 756683911430455428)) (lf 59926403964965) (lf 132506252353741) (lf 1007699)) (node (node (lf 5704687637) (lf 13422362691) (lf 5704687637) (lf 5704687637)) (lf 483379) (lf 8255135771) (lf 3522821)) (node (lf 4228112407) (lf 103915996946589) (lf 1013430876934635680) (lf 3547567)) (node (lf 55528894275589) (lf 8412670172895966150788) (lf 7449960491) (lf 3424627))) (node (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 1728659) (lf 1024123)) (node (node (lf 188435) (lf 116561655005256) (lf 188435) (lf 188435)) (lf 1387137825643986964) (lf 53332555767837) (lf 3424537)) (node (lf 2214830097) (lf 516155) (lf 13134568226422340206660) (lf 3178833)) (node (lf 8412526040113757855906) (lf 8560262142083443769540) (lf 68726792429645) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 11274616839) (lf 1106053) (lf 1106053)) (lf 2751782947) (lf 8560262142083443753096) (lf 13429788191944845393964)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 46734814781461) (lf 1007675)) (node (node (lf 1543675913) (lf 138551887888456) (lf 1543675913) (lf 1543675913)) (lf 12685058213) (lf 68725718556701) (lf 3244315)) (node (lf 6509830161) (lf 106115691405487) (lf 130307497681093) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 15033171975) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727112241161) (lf 6241755205) (lf 139104127393965)) (node (node (lf 11879456905) (lf 125356405981236) (lf 11879456905) (lf 11879456905)) (lf 35737416622125) (lf 14967054535) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 16107864148) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 139103053717661) (lf 3522857)) (node (lf 6644080675) (lf 565315) (lf 1044962122311188646) (lf 3539297))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 1712335) (lf 1080995317913600174)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 1843417) (lf 3252619)) (node (lf 103914654638229) (lf 103916399665309) (lf 53332689952801) (lf 3522871)) (node (lf 29140078338083) (lf 55531042021381) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 109962437656616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 95119232770189) (lf 132506252353681) (lf 1666398938913718322)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 14832853147) (lf 3162383)) (node (lf 12819112095) (lf 1564735) (lf 7181492323) (lf 3375433)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 15906726059) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 12080021511) (lf 1204359) (lf 1204359)) (lf 6912532515) (lf 1695949) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 126455380754476) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 12544182333624451366932) (lf 16980599003)) (node (node (lf 1261056276323024916) (lf 15034081376) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 3422871575) (lf 123709890977949) (lf 3490077)) (node (lf 106113677910173) (lf 1581121) (lf 1044961022799544484) (lf 3359067))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 10920940888539839889416) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 7674638256168252833928) (lf 105565599039546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 122060287918278) (lf 1139548160517701820)) (node (node (lf 981886983952621714) (lf 16107962464) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 9298167940976811278492) (lf 3309873)) (node (lf 87650737709102135901454371) (lf 1614019) (lf 57731273498697) (lf 3457381))) (node (node (node (lf 2751537157) (lf 116558702215196) (lf 2751537157) (lf 2751537157)) (lf 129205167038635) (lf 1712209) (lf 132507057856689)) (node (node (lf 29139004465171) (lf 13893107776) (lf 29139004465171) (lf 29139004465171)) (lf 8855234388183685070992) (lf 14564368585) (lf 3326211)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 12986944728738332016672) (lf 3350935)) (node (lf 55528357437477) (lf 125908377215173) (lf 16175145129) (lf 3260783))) (node (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 1728595) (lf 1859795)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 53332555817045) (lf 3293455)) (node (lf 14966579355) (lf 4362592303) (lf 15369789603) (lf 3490121)) (node (lf 99517145063557) (lf 44535120437257) (lf 15772442795) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (lf 1035920284480454790) (lf 1925327) (lf 132507057823949)) (node (node (lf 5435957257) (lf 105565196386356) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 121510599237829) (lf 1135045110511911098)) (node (node (lf 1269787) (lf 15436734566) (lf 1269787) (lf 1269787)) (lf 170427658059798) (lf 123709890928845) (lf 3359011)) (node (lf 123708011454609) (lf 1441187619047604256) (lf 13208364209916567371846) (lf 3277151))) (node (node (node (lf 13221666949) (lf 16912449543) (lf 13221666949) (lf 13221666949)) (lf 11879653541) (lf 13758931085) (lf 7449960551)) (node (node (lf 1812127763) (lf 12482895930) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 122059885166742) (lf 210014909087838)) (node (node (lf 10477894764999764770828) (lf 138553766936676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224227824150620029098) (lf 6510338079) (lf 3473717)) (node (lf 15235063971) (lf 1613893) (lf 1621353597059760200) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 16107405340) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 12396576851988690042896) (lf 1085498367650955440)) (node (node (lf 5704491029) (lf 126456722931776) (lf 5704491029) (lf 5704491029)) (lf 3959857203) (lf 6376087635) (lf 3457285)) (node (lf 2080595991) (lf 106115557073053) (lf 1013431976714764448) (lf 3473729)) (node (lf 29140078338053) (lf 125908377182341) (lf 7315742819) (lf 3482023))) (node (node (node (lf 139271) (lf 138549740404776) (lf 139271) (lf 139271)) (lf 8707709974640019669132) (lf 14698586323) (lf 1908953)) (node (node (lf 954862087049461892) (lf 16913031292) (lf 954862087049461892) (lf 954862087049461892)) (lf 169328347856932) (lf 68725718605853) (lf 3358995)) (node (lf 4362346527) (lf 4362592287) (lf 8634112179769926238370) (lf 3260747)) (node (lf 125905692565637) (lf 99135754527527676485861384) (lf 68726792478821) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1679437) (lf 132507057627309)) (node (node (lf 82209907429036952849055752) (lf 12080242740) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 972894631594852500) (lf 208915598884956)) (node (node (lf 10404368998033204142098) (lf 16913129596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482921) (lf 123709890863261) (lf 3408169)) (node (lf 1008911880453062800) (lf 12953559217) (lf 13208364209366475784230) (lf 3408225))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (lf 58827026571307) (lf 663631) (lf 132507192090855)) (node (node (lf 10403094675) (lf 125356808634426) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 5973385289) (lf 1720442135247568958)) (node (lf 88521223397517) (lf 106115557187757) (lf 1008928926708908190) (lf 3408183)) (node (lf 1351717) (lf 46734143692805) (lf 132506789404841) (lf 3178857))) (node (node (node (lf 900812293645844612) (lf 102265856147496) (lf 900812293645844612) (lf 900812293645844612)) (lf 59926672416781) (lf 132505178579089) (lf 1007667)) (node (node (lf 29139004465157) (lf 13423370312) (lf 29139004465157) (lf 29139004465157)) (lf 417827) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 6375596055) (lf 139100905971885) (lf 1859683) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 109412288176133265261609002) (lf 3539315))) (node (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 14698569875) (lf 8389615723)) (node (node (lf 253975) (lf 123158724870216) (lf 253975) (lf 253975)) (lf 169328347742228) (lf 68725987057741) (lf 3473689)) (node (lf 4362346525) (lf 4228341807) (lf 13134568226422340206628) (lf 3211601)) (node (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 68726792429613) (lf 3473791))))) (node (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 3154452519) (lf 630851) (lf 132507057873125)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 51132995510293) (lf 8255266875)) (node (node (lf 5972959255) (lf 14227767375) (lf 5972959255) (lf 5972959255)) (lf 12685058197) (lf 105181121531399715726917660) (lf 3277083)) (node (lf 6510092321) (lf 106115691405471) (lf 130307766132901) (lf 3473749))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 5167947789) (lf 9298240007368016167116)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 14967054487) (lf 139105000063196)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751532957909034) (lf 139103053652125) (lf 3195179)) (node (lf 2886000675) (lf 581699) (lf 1071984270166769830) (lf 3375461))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (lf 10994736881380318609451) (lf 1695943) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 1777865) (lf 3260675)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 53332555735073) (lf 3359035)) (node (lf 55528894275619) (lf 97926681079912863791333380) (lf 15638241481) (lf 3342701))) (node (node (node (lf 9887797121271134814221) (lf 11274936360) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 130303739125925) (lf 8855446076609906966728) (lf 2056419)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 12148170915) (lf 14967070875) (lf 3211535)) (node (lf 14966595743) (lf 4362592315) (lf 6913024035) (lf 3408201)) (node (lf 125906229436579) (lf 1646665) (lf 16040943843) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 12080701492) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1794253) (lf 130307900350637)) (node (node (lf 1187857) (lf 16107536428) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 12544200349672429617172) (lf 16980598971)) (node (node (lf 1261056275651919880) (lf 15301640271) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 4228177943) (lf 139103053766869) (lf 3440927)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 1062975421309026468) (lf 3277149))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929608) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 122060287918230) (lf 139104060407996)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 138001528610987) (lf 9298154428528259072156) (lf 3375413)) (node (lf 11208532131) (lf 1630403) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 4899020805) (lf 123155772080156) (lf 4899020805) (lf 4899020805)) (lf 129205167055019) (lf 53331750395977) (lf 1085498367919587536)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497287824) (lf 15101272265) (lf 3350935)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 12986944727638820388896) (lf 3375425)) (node (lf 29139809902597) (lf 117111478853765) (lf 15638012073) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 125355600674856) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 6107603027) (lf 1859763)) (node (node (lf 810733704834072708) (lf 1966147) (lf 810733704834072708) (lf 810733704834072708)) (lf 837768498751226002) (lf 68725987057755) (lf 3326223)) (node (lf 14966579351) (lf 4362592287) (lf 15772475619) (lf 3539273)) (node (lf 125906229469349) (lf 99135164195684672269221896) (lf 16846250155) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583082487942) (lf 1794243) (lf 132507057823917)) (node (node (lf 3288604689) (lf 12080144436) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 121510330671253) (lf 2072701)) (node (node (lf 32437673631771) (lf 1966159) (lf 32437673631771) (lf 32437673631771)) (lf 170428463366166) (lf 139103322218709) (lf 3457315)) (node (lf 864779649745649808) (lf 175926222913568) (lf 13208364209916567371814) (lf 3318163))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 15637749925) (lf 15906611405) (lf 7449960495)) (node (node (lf 5570256915) (lf 13893058618) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 1777753) (lf 210014909087806)) (node (node (lf 10478164982626875818004) (lf 16108011622) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227824150620029082) (lf 12913153249393756454942) (lf 3506485)) (node (lf 11476983971) (lf 46734412161093) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 4899282953) (lf 138548935098396) (lf 4899282953) (lf 4899282953)) (lf 26941055131685) (lf 12396644407632502292496) (lf 1085497268139327664)) (node (node (lf 3556941829) (lf 16107700288) (lf 3556941829) (lf 3556941829)) (lf 3557187619) (lf 6376087579) (lf 3482023)) (node (lf 4228112411) (lf 139101174472877) (lf 1013431976714698912) (lf 3506497)) (node (lf 55528894341157) (lf 7822338331541218279556) (lf 7315742763) (lf 3359091))) (node (node (node (lf 253969) (lf 98967589650476) (lf 253969) (lf 253969)) (lf 8707709976289488437388) (lf 14295916691) (lf 1900760)) (node (node (lf 954862087519248516) (lf 13422420040) (lf 954862087519248516) (lf 954862087519248516)) (lf 169328347856916) (lf 53332555767885) (lf 3375385)) (node (lf 6509830175) (lf 4228341807) (lf 1876069) (lf 3293515)) (node (lf 125906229436549) (lf 128106595147973) (lf 59930565189677) (lf 3383707)))) (node (node (node (node (lf 4630618117) (lf 1695879) (lf 4630618117) (lf 4630618117)) (lf 57727112241189) (lf 5436448837) (lf 139104127590605)) (node (node (lf 10805715085) (lf 13893009460) (lf 10805715085) (lf 10805715085)) (lf 8781505959783715651750) (lf 990909030104334484) (lf 1711436586065690716)) (node (node (lf 10404369013426366930962) (lf 123159530176596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1581225) (lf 139103322218653) (lf 3424553)) (node (lf 1335331) (lf 12953559201) (lf 131407277777095) (lf 3440993))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 647239) (lf 132507192090799)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 6510288969) (lf 3162371)) (node (lf 86322065875085) (lf 106115557187741) (lf 1843297) (lf 3424567)) (node (lf 24741763391523) (lf 55530236715013) (lf 15638257865) (lf 3211625))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 11068532859376786292772) (lf 132506252353737) (lf 811091)) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (lf 417811) (lf 14967087323) (lf 3178761)) (node (lf 86441664369572614550798358) (lf 139100905971869) (lf 6913040483) (lf 3211591)) (node (lf 95119098552483) (lf 12027628456416746422278) (lf 16040960235) (lf 3252619))) (node (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 1744981) (lf 8389615707)) (node (node (lf 10671546515) (lf 125357748158536) (lf 10671546515) (lf 10671546515)) (lf 12685058227) (lf 68725987057693) (lf 3490073)) (node (lf 6509830173) (lf 4228341791) (lf 13134550210374361710628) (lf 3342673)) (node (lf 8412526037914533249156) (lf 8560226109437932765320) (lf 59930162339885) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164256bc3bb15ab2b0c244471380f21b943f18712871701fc03e838a92931fdc4a44ad3889211142ac46eb8cf61a7219cc7cf0dd50cce19c866b06652b460e8888a959f0b4c5254acd89c6139419b4aaf8cf60b4c5574abf86ca2a9255bcab7157d0f6e1d683da95970d941d141698fee05a2564c2f90e4208aa563c2a10ca52b161da85909587197c242857e958318cc32a47338cf61cca55fc6550cae10dc2ef841a957b18cc35b44e189c2137c2564abb83ae07244374ab985a6261255bc3ad075e0fea55ac44b088a1952559c5fd12652ac620c8528955f1ccc17b4a2d81f212ba399c733145a1a72556c0f90a6212ba555c5690ad6191a2f5c5eb04a12aa60ef824b04d92a9e12581ba954b19ec35c46bf8fc61afc0014aa3896212cc23c853c954313142574a9f898612ba54ec2f71537264c24547798ef2102a54cc4bb01b62a521a1c2e506860c2a54bc55f0b5e290c535857c952b044c4cb82f69527114c1f94a918ce20c2a547c79f0a9d15962b28567129d2a3627c848a9517196c2454a8985a60bd2543c0fd01f6257a542c1d1140529a61dd8a6895070be44efc66309151c864ef872095031a7c510ca210915296616182b701191fbe34c87ad8fde1eb2380c4bf14b11bee3f086fa8dbb1b7438046e78dce01e253fc997022529f6334855b0856126253dc7530e7e292a53cc5bf0ced29de03782748daf1b5c390496392c608c238fc7e10e3d29d60f9830a94e716dc2c54a7181aa2962537c2db06ce082452589c1045d258e4b1871e8ee71dcc205499582fa0e4a3c1c9950f0529b62c18a6b8f521c72534c55f0af5299e25d81870219299606f8a6389f6297a530c57f0cbe123252fc4b90776123a52cc17f14b129762e3867694b712f452cc0570225295e1ab86ae94ab036c2464a538c3e162a3bac1cb04611b2620586c90ee91bfe3d186fe92a7199c2b589530d4d29461c78a4f92c61bea526c2d5130906762df819c949708241884a498b5615ec2c1855f03ae074444685c110b1291e01e803f062929162be86590d35290e2d782090455282e10485b10459282650486a90862282a520c51709961282100c0db05f907ee0fd8009040128fe053808c947b14e423c84ac947706f417a4a3986e20e4251bc979145d28d6303856b0b1128ce16a82f49463157c2be4a2f8cf61a6a516c7e10fd928ae2ef8645053a0a5c19a4a098d5e1aac3048619141106761f189ef0cda16920ccc19900fa0672048c09301220e52514c0db097a0bdc331848c944f1a141934a258cba1ae2511c95d05e928863f687858fc21e1250fc37b0625287632e869c879b0f342c44a1b8bae160250cc56d0b151c363b8840a8db31b6438646d18da21e0c2464a1791a6184c46b4a1584960cea509c52508e6126a4f2c38513c9280619b833b02ca280215ac2b5011928461a686aa941f172c33b4a0d8cda126a505c68b14131a3420d4a078a4a0d643554a0593261232501c2d305f1280614a808c93ff1eb436b873505f927f62b4858893f70d744fcc1e3061527de0f986210b151c2e3f5870a832f17cc27586a682cf154c2ad8167032d27d621984310d4d27ce1cb87318ea20b4c39849f186ce0e3a4f7c3e3096127b633d85fd0d3527ae340869c8fdf1f543f74401875a0ebc20049e992ba15fa4f3c26d04de10ec03849e5870e02324f1c7ad0faa1e1a4f0c28f02ca02324efc6d70e692776222844708051ea63f587a893b7186c35449d98806100421583da93af19ec35b49d588be195a381c7e50e051cae3f5872a93a7188435449d1871e0bcc4e7c9470ea11c9e3f2872691c3238400b49cd9046242404647ab8fc21eaa458c8b11026005a4e5c2c90ca127262dc8676938f0d9c4b549c58d6a270e3fa879a9383259438d473b8e761fdc37b49bf80f2102c37389bd8fca1dc2296c4190a5926ee3ac839693730ed424e49b78e9e0e4a4dac519093526ce2e18676936310cc35749ab899626aa4d7c68f135b149435549ab8a2e126a3d0c7a30f4126a623984b0934f0dc41c947b78fc21eda4d2c3d5093d1d1636e87448feb1fdc3fa47b38d1e19ca0b4c7b30b2d03060b480c102011cc6368873105e5268e2b485a293431fec39fc7e10e7d255e1c78957091d267e23a8672933b08242cb499b830e0e5239cc6dd0e71266623984ac932f1cc44cac7eb0df11f5e332869d0fae1fdc3f349938f121cda4c8c7d70cc91b7e03c80590dca1f8c36f498f81d60c2a4c6c3450615262e2cb866106291bbe3b186cf80f21b3c377498980d602324c3c4ff0a9526160e482f49307075c17a49818be61a7a4bec5c312f925fe30b81f30b1525f630b858a92f7074417a49798da61fb23c4c6d90f1125de16a82f692eb09dc13981b104a525c60c3897092e725bc1c9497187261a744b7c7510fd31fac3f4496d8fee1eca4b5c2a912d308241c7896786221d3c4b2c7f70e75258e3f0875292c304e409b80630232045c4afc00300f21b043f286e68d8b000c361c6c50d85257639a895b8faa1eb24acc2d305ed1d6636e875892af1d444aac7eb0f05254e285851b08352546063830a929f000c20586c30fbe1dca4a6c5170d4d1b4e369873292971a0434d49498e760c4a4a3c7eb0e6125161aa81930745250e4398941863a22a249fc8b3117a22e41dd8488927b08242cb86610621) (q (ReplayFast.packedGroup 6 0x140e281887905b60d9c4ca84bd0e9e2204322c965149619dc2df888c8a070aa40be84bd072e1d4c38f820b116619dc52e85bf117a22fc0e68a4284170aa40be83970ea61c7c3a78965097a1f341058a1f021219dc12fc5ab0b7e171c11881cd1261082e48089c71205006e581801b107620fc41c82a905b60d9c1c8874f12ca292c57e885280370f9c12f885910ba219c402886105b60d9c4ca80d502fa1d3c3a8875312ca1d1c38589550f521bec086811301fa140c00d83250dbe082c188401b8036007433b8a5d0b562984437450380c204e427d886d0ab6117c439425f81aa05f411e887905b60d9c4ca874f0ea6259437d8a4b02260434446804b01f216fc4e389ef07c60674336847b076210040d782110b42162c2ef8644847b0dc406a817d05520e5c3a986fb021a044c028804d00761d444aa872b0e9e2594585823d05ba2b7a11ec8b5115e03ec15480d507ce29c436286bf040e1d7418886630916123428184f3078e1dcc0e6823d0bee097a585c17d01aa0aa41cb87530df6044c028804d021a1d3c4b282db0f9a23c456f86770b7e244c4758a709613035427d854f091e10f41d28a7096072c0c41d883f10720aa416d836707221d3c4b28a4b10a6271c42a4b078b7215a4582c58d0b1610cc1eb4b039602216442e8867100a218443282db06ce265406a817d0e9e1d443a9874712aa1bec0868113009e014c19284db847e289a192c0fb01aa0b6c3668a7104760c9419384db0cb61a1c24585030ef12c0606a817d15ff2bfc1b3887911660aa402b8397149e044a57fc3930e9e1d4c4b286fb021a044c026805700a2236c47b88b311e20b6c5388adf840a0c424e3c5bb0ced23d645c88a110d621344438adf138e1b9625b890711be0d9c4ca817d05521d3c3a9875712ca1bec38f88f1098e131447d891f00ae1c0408880d10dca23d453846e580c2114c3724adf910e213443589c712d70b6c1b3899502fa0aa43a7875312d6259438f892315be23ec57eca1f06222bee07c820303392b7e02b8677139216ac4908ab7839a08c24e3c31b119d23d610281bf045123c616d8207062123b6433886112bd23a61a4806b04d92396334849a91c3238c485882512bd23761258aeb0029231e1768adf0025226616987e305ee21fe4a3873c90c71a4c27448458ad619ca41bc2ed05d6105a411c2d705b21b1240fc4370866127a161c6930fba0cda15bc33d056e0b0c40cc9e5011a048c19947df89ca1a4c3ef87f785d60cea3f5c66909391f96338849e8fc70b4c18947e185a60c423efc693082e1f74176833a8fbb04a420b47db80261f023ecc3ad093d1c6630b860b002a1daa0eec6bf0d8a1c643b985fb03b91f56139826d0c16185c00a800b03fd1f3e00987968f9b0b6c4e340179066005a3dcc8270f711e8e41b87a28f2f205c3cb478d901e1e323e0c82311c11dde41787768edb200c3b6476b90561daa3b4c8070ed11d8640587608e9b20743a6441b903e106a1d7c049075d0f9622383e487c310fc1f043df887e0f7a1f0c3a707c10f7e1d383de8837206420d4015802a106a005c00b0835004e009841a802f23c400b47b991ca005a3d1c8f5002d1e5e46380168f1b226400b477791da005a3b6c845002d1dae47480168ed3218c00b476190fe005a3a6c8dd002d105e20b8016875f0ebc00b43b18762005a1d6c3ad002d0ece1d980168d9b1d3436647098e9a1c22370c74d0dc1102e3cb840a80f31e5c03c40038f2e000a363c7cf0d8d1d6e3e787cc8e931f7c3b0470d8fca1c32360c7e50d811b8e3f286e28db71f8c36d415f8eb6057a012c75b00491c963ad87248de71f8437947178fc21da2378c7eb0de11c563f587488dcb1e8c37247118f461db2376c7d50dd902763ea809c8d971f54365470f8faa1ee237ac7d50ed517763fb85dc89bb1fdc26e41ad8fee06b205cc7f7017119963ee86648de71f6c33246f18fb219922eec7c10bb913763c684dc88171ddc20541ad8e2a06b2376c7170359057e388815e8dd31c3c0af40b98dea02e204ec6f101391b96379809c80f31bb403c46db8dca01e236ac6e900f1009636d80248d971b5401240038d96000a363c6c700051b363668002950f2ad455b4a71807a2a1a3b8c4430ee115961d58564945712e45384a09875a28224ecc44b1455100620089d88dbf00ec36f4a7d8a2a29f24a9c3b312a50676263819c93f70b9c4fd4a1f85b6287a22ac43d08a90f1e1d283c68c77110c31d4537888214da02cc03b00b10f8602083e087bf01041ef4457887a115a555c44b15550f5e1d683d680b7010c02d4469888a11a2235c44508d5119e2228466820301140804217808e085a109c047042514f6224853c87b30eb41ec46438896190a322c44b0c8915d61d985748c8f112c3234215808e08521f2c3af07c90176021805c8bd70a5c2f540c1808a030257cc55f0b2d2bde545869c86730ce403c49bd8a6e102c4de87908d831b040014af587760fc2579c95b0b051d2e3ad874a95e31cbc3a3c7f70e8d278605389e095df1fb434f49918fee264215cc2c705720232576c24b06692bae348833495d30474361c0030d861c123b8c40b0c761dc43f287c895cf0cb41364ae593be0bda571c437087209ca570c97905f92886510869c95bf1a44126833495bb10b421b865295b707444994ad98c2e) (ReplayFast.packedGroup 6 0x1d0c37f873d0e2a04bc16d891b106a061c25d85350a660e5415782a700f20ce4394870701660cac2ed8245033e1b943d1401b8036140c0964951916e082c59b48f180da039c0a7450386c2140a372c0e108f6052406084ae8167047405980fb0219191608983bd0dfa1bd41f845578b662bd2281c6ab04bf1abc345868d0c4a186c48c820b1232004c00a8016825b006c09688b711262cb41ae820a847b176c001c0030e520912096c367003604b425b823d165a082c1ae88a1107a03540be89950ea61bec52d8b3e847b112422289091096155c59e412d80360e340968b2d04160d74190420b8d561abc345868d0c4a002a096c90910962b4c48684bb1679006e00d812d041608f4449420b841621dc11ec35f01ce053c017830b0cd61aaa105c36710061d3c3fa874712ca23c2096c12d107e21e445c817d16560354281823d15fd04b600d801906ce0b6c096883b110e05f44ca8b1301aa140c3a7864515fd04b61b388030e9e1fd43a3896505b61a1450f8a470d6e1ae407d80fd088614c44a8812d16561b92096c36705b6200c3a7896514961d4c38f82a90aaa19dc09685bf04be23ac58f412d825a082c25d8b0092a3210c593420b92d62132096c91f109e082c580401b8036254420680810112104c44f807306be053c0a580e1025925464a8889306be1aac357868b0d1a22c4598c619118125461c68b3106be0c82478c36711e20b6c5258685143e1adc35c80fb01fa2542598c3670d561abc33386790d161a3459d89650e9e200c5a0861916612d0600980150ec12cee1b382db1496287c18880fb01fa080c1038b3b111a2d145a08b30968b16ec30c85a51687004c00a83ae96831d3c3fa86b70c66223c2dd85a29677200c3a787470fea1adc4a886b8966b19b42564afb86222bec18949518d0a04bc4a88a2709ae090c08e87070eb618ea598c803111d2546154839106521c543a848f5837a2542401c2a90721006e47a801b1016204c4018b0b86ce2cac1058b0b16012cbe1bd82db1662287a596cb2d165e2cd442b88c301aa05f41b383930ea61bec52d84c712092cd659a8b3a967b0d9c16d817d132a1d3c3a887530eae25944aa86fb0f422cca59acb3d166a20f259ec36705b603540be89950e9e1d443a9875712ca255437d87a114b62cf41ae8b3f898e226a59ec0d514b612dc35586af0d161a343128b33002a004c267874c965f2284493835d151d2cb65968b2f11862cee449835d166d2ce61f183fc966f1aac357868b0d1a1894458c015002622c2597cb2f107a215c59ac35d0d561abc345868d0c4a1db600a80130ed92cbe1b382db01aa05f44ca874f0ea6259437d8a4b14b62cba599c0d5022604340268051166613ec2a7848f087a0e945984b3391c6242c598c9ef06212cbe1c6867706422cbc49c85bf12092cbe1ae86ab0d5e19a4345868d0c4a287c00a801301f20ebc2584b2d9172213416d8367132a1d3c4b28a4b1246271c4924a8f8d561abc345868d0c4a1f6e00a87da803723d400d8a8f10b6217441c8b2d163b035425b836702fa26543a887530eae255437d87a10226131c262886510da13ec2a783ed091d2a3e00d88f5151e21dc5948b13907612dc2638b00951f006c47a8b2b12c127be1038b1c92c32c4458984c7096e13144f78b2f151e05fc27d80d502261bdc37c86fd0df6259438589550dae1e7c09c848f0a96153c03083a508820c6c44d880d12c12cbe0bf84fb01aa205446288cb1192015c38086f70df21bf437d89650e16255436b879f0272123c2a7806112c30fac56f896106ef0ddc4784b2b898e0aa425b8b01107e2004421884706ce015c1c8874f0ea61d1c3fa86fb098a213c0c38aff0222032c06c80fd164f0b6c3428a2706521ae411f84d715d12c6e382811c803723d400d8b2b165e2c9c25e86df96361b7a597c85b165b0c6c42f4b2b90ee2ca618d887a964f2c6c58a4b2585b61bdc37c89650e160c444788139040a01844b04b2386362362590c37b00962c844b28b1f143d2c863c0879b091e153c1da844d08092c7e028804d05b6259418888f1163b08145384a31839a28c258dc6770b962c0a58cc1cd152d097e2d5822f0412097a58bc3bd091d2c565888325162720f418d8840962322b4587c31b11252c3646c831b11552a3e02b86de8ddf1bec547432581aa19dc36f80570dde05fc0b9817b13de156c1928afd821e1bdc4b28a1e864b11342d58afd06f60c92581c8d7063622a257ec0570e361d9456f83f307ea0e9c21f83bd14e2081c151822e864b00f402b82db01aa25943a388f114961afc1f9876f0ece1c944aa8adf064a018c1de81cb00490c9601e8afd0636225c44e832495fb00f446288cb06491bbe36f80570cee16ac06a81130dee1be437e86fb12ca1d1c4aa86d70f3e1bbc4f784fb0a9e123c22983bd15be287c06a84fb091e0e942a7843d007a2c241bb832495bf08140df822c8ddf035402b81130dfa1bd437b89650b56156c22683f5077a287c37a805707e610fc1d386d7007a03f43778377061e08bc11682ab037e29c2377c2db11e2292c37749ef91461cae18d88d08ddf1bd41f986bf0556018404e46df91920c6c44d46bf887e1bbc1f0401b91ea006c35f883b107e20e415482db06ce12f41c888470e9e259433b8a4b0b7e214a35fc503097a219433b85cb10e5))) (q (ReplayFast.packedGroup 6 0x3e40864b5f88de13b4245437f86fe1ae25aec35910992d6e1b588028fb7002c3ed4b5986d626525abc57f0f621ebc39c878905f2198c52a4ad3919a2b4a5aac4bd1641265e100899714b52d4e1b583928edb002c3b64ad183922b425a8c03d0076043a390c72104612d3e387873493e707244f9437586e60dd436a4b4d8abe16bc2be4b4981aa13ec5a48a2a96971ec42bf4b498df2255452f4b478c3e183436fc89f0dbd2d160e6857c96870eec1fa4b41830e05f44274b3d8ea2255459b4b3b92aa123a59bc4bb01aa13ec2454b338ad216e42c54b2d876a15fa586c3bb0afd150e27684f70ef10bce229844f151d006e00d82f3124e2364461854316192c9610485af16492cae1048b258abe1662588c27f14e119362638a5c8a87036c16d891b11e61a141bd8543125e12ec49d864d1496287c188893901f2080c2dd819d120a2c443c587b10ffe1adc31985a30ad224d40e88b218b660eec5304b1185b61b7439c896105f2073c597464d8d0a1cf439f89470ff6293417c86b71122074431982c5126a185c324c5c30ca1150e1bd868505b613142aa85310d721ffc3a2873914960be449c81d1139224d2179c01b05e622b445c8b21162221e416980db03920be439787370e6a259437f86d90f421b5c2a188b5102222dc1c183810c920d6441f864d1176230459286a70d161a34458845b098a156a458c00b11612c9626286770c96156a326c4bb12c205fc27d8339021a152c09b870701f614cc090464986ca1abc35583a30cce0a8459283150406082445f88c10c9a19242d14b27896e12f433b85bf11652c9618782290456015c2d58afb825a22ca2a1cb2110f2072416980db05f21cd439b87110dfe1cbc3fa8965149622fc5908879116a22bc189831115f603e41018207040a22cc02b84bd14b62c943558359107e05ec53880630a852c9633386690cf21ae435b85310c6612d455085a307ba22ec2d5854507e52c861ab8950963f1a343554b1586ae1ca630d86ae848b01e419c87290e0e0914585c11d06552a3e2998535137d2586028818502250c96089810d00a229c2179c01b064a0dec1794795847e159c0d640b988e203ec05c42f385e619122a1c3bd0d950bce16d86850a861d6c44381c905e61cf437c87f91496287c3f086b90d6e248c07c82030a6218cc0ce88fb0f2a1aac1ac884d01a61c0448f84c50aa91e5633385a30b762492179c90905e2251c38a82f3005a034c426475b92120d5c1058a8e8a871a1416d80db12c202cc397873712ca1d1c3fa86ff0f121e845258a1f0fc21ae435b80f9040618cc3ad888d111e06744e385bb110213142d18a5b111215a42a18a5f11151d6e3f08207143e03f407d82db14961a145138329048618ec3ad84d70f2a1c1c29b8b0b02392c4e442888f0c322c02585c4bb0a7e05fc5994b0180162d024b0c0db0d0a0b6c1ab8a570d561844312861b0c42199c346896103a20be439789650fea292c3f086b7040618cc49b89190b52082c5a149618d561a34488820b002a1f3e009876a887711c4245432586f61f3c21d831b10ee228458088a311522bd41ac883d12c2156c22f889b097a0c92580c31b10ee228444e8897101a12ec4548af506b220f44b08b1501aa05fc27d85cb164a2c840894af5913e1abc35586090c321a3436fc0150026002c3c6443b8f9e10ec46888cf05b61a1446b86df149601dc46a46df912a21ec39e873f0f521fec35c85310aaa2584267835f11921abc2f9861311a607341dd85b30b0510ee43d8895119e2bd446682db11ae10ec525831111aa080c4e3896106be1abc35586090c32199c346800b168910ee44a88cd119e1d0c37f86df1456296c42080c706be053c35786ab08761824309866b0d1a0c2c00a800b03f91b7e36f8aff898e232257ac8cd02fe21041af86af0d561a2c34688d70c322b4e00a801300161e5a3e7c7cf112a227c1ab8a570d56082c30886250d1a0054009878c8f9f0d7418d86ab0d1a1abc3128611119a082c00a87ce822b268435b402d86b21abc35586790d161a3419481150292052c016843b002603d200dc7550035269e262867691e31d444d34755871a191617883208167036c17b4077898a271a00dc01b124e230c45580b3112201dc585885680ef0d9c401874f12ca1d1c3a986fb0fea246c4798835124e04bc32284b7098e1314482892f00ae061c088811301f601da322c36705b6200c3a789650c8901de06c8b2700ee2cba059c36705b6249c059885702fa03544ca874f0ea6259437d8a4b14b624e448285038b7e04b6263867681670d6c478835b124e246c4798835025a12dc05984c7098a2414497818700ae0d9c16d8a1f0a060c441ca8207040a1d4c3aa86fb0226031c06c814f14e2017c04ec453013902ce059896b898a24ba3e8c6850d6e0cac14185db0dcb01e43e8863a816725943a7812f06ce249c0c38395055e0a9c39f87fb0e861bfc3a086d70e7a1c5425b82db123623cc41a86850d721adc29a853300f20ce426387d10e0e2414059805714b60cac08880d90bb629c431d81a3141504b61ad825506ce0b6c0968645949624e433b85bb127504b639f87fb06ce1a1409686b9125e14c42aa4503897a015c16d83670622081c50f80fd14960abc1118b2f0d7e0364322412d8e7e1fec1b386850d7214c435b89650e9e) (q (ReplayFast.packedGroup 6 0x22b443c83630552254c325c55b0c9623024a9c3d30be622b40b8814514820ed42c189bb0f610f4e45b8953186630e445c84cb0a2e1a9c334868d0d16239424c867711620c1c1e98435085629f40a2816701de0d8c03f80a70022094c138823703fd30e66198953117a22b44d38c4311260c741ae835f10ba21e441f81cd0552035462488bf1872290c460871d0b961ea45aa88b29887310c625c8bf189316ec4604b27964e055e06d81569887310c623c85d0b9a2302622c6b70cb62952621c55f0b56074446085cb11660eec2bf8c418f6230fe39c8a88987b074410482d3062221fc17a4c3b93221cba61cc78712b616ac2af857f077630de4598c358b962302619c8b70d521abc346868b0a3622c24a9c95310ba30c62e489a692a722dc4a988c10b86162c6188219064130c61828c1c985f171c2c44c2d8d1622c2615c6a90d5e1a2c60ac8b70a1e3052614c6130d522824613c6670b11308e3a9838e983b22dc611868d0d1630744588c258a361aba611c6ab0d52142c60e4c218a2e1aaa60fc31d10b9307645b860d0c3e22c260dc31b115930662b485a492c7258c1cb4c178ce2126a60ac5211161304e1b781790725259e0c38971072619744b34c11898626623afc4710b321b043af83de981f0eec2d98a5f13c6160a604c29318112bb61758aec981b0bb40928336981306dc1284ba78cee16ec2e583e496472c8c49d4b57897a03540be810d140a1be2514c2d306e20c4a502c94712aa28a20abc1d116ae198432f8a0505f1019609b813902ae019437186e69647302406a85ab0b7617342e585c3127221d44828935097a015c1dd855f04122d5c4558ba717c62c8a5d3c55f0dee1be437e896d0f521b5c37a85970af608bc5d386330be62b1a5abc1d116ad302e37f87a1021a2ab42a54c09981224d42e1893a981324bc6048875169224142e5893a9813173449d4c0788be1012602c4990936300e01a83d88fd71fac21888e481a30134068811298030b7416f86c097ff1bec3cf4bfd930a07245fdc7350dae282a5fcc2c506aa0e8a5fbc69b12f20bd2016c4b909f21a743f687ab0f0a1f9c1dd85b314be2fac5ea84890bf617d4331847115861de401681d30d992fd602b85b10412282c56f8315045e072c1558a7097e725e44f54bf18bfa2d125f7c5a50b420a6e14d821297db12343c1c783021d2fae1dd85b317d315ec32f848897cf117c267855a97cb0ca405a83270652175c08e87090ef12f8e06a817d14b52f5623784f117aa1a724e2c9c50a912f864448355109d2f7e41e835510ed2f4642980e717a12f761ad80e106152f5e25d84f917ae1a625edc6f50f0d2f662ec899082e7045c0b9813692e313e44b84bd78fda1e142474bd58fda1e142444bbb92162eea5e9c3e311f92f4642980e10eed2f3e2b4897e979b14c455242e385c611c43784bcb84fe1dc2565c2a115952c2e2ed8b0a86f30b6c07e837897931dcc2b186c4978f0a9c1b98390978b1ea44aa83c503a62982159c72d0565180e3018bc388161f125e0c46f09112efe31b86b6977b20c447789be9777209447189be97730abc0c18396976f213c1ad8888976b05dc07e811086a30d441a7883a976705541944bb1909e038407387b8835726440d5832a975f0ea41d2848896f3158c5bc4b5196a22d944df4bad8d5e1864304868d16111dd65d586c5009a1dd25d5c1bf040a08aa5d4c31113de0c4a5d3c44d08be241402b8b42974b01340e982309747196c3438689084a1de25d0c3c10c092e7e16d832886f30de41894b9d819612325cdc91d002a002c00987a2973314c435c4b978d1a1f6a5cac18707251f6e48487da9727184c3534b918d161a345694b8f8d161a343e7cb870f9d2e36569861911ad2e2e028817b02252e2630d862517092e1e309861f170b246400a800b0026005a3e7c9331222186400a800b0f9d2e0e454861311491d7630d875c9703223c309888a96ff1a2c34686de8dd32df453886e70a6a05dc3744b7d87060e043734b7b86ae08040e4887896f3070c2be4b7780a2060c0894b7583020e4a5b9c2db0aa92dc6276854a96df00f401d811096db0d4c1af8840842b085414f4b6b8842107c247478f86ba0d7c41d475d8c4224ca1d9c3b1076619ca364c43d08821532212c48b084a1232283c6c90f1e141a279ca4b0fa11376237811b09e61d7426e4b698eba14da5b2c3a9074a12321b4c17506d20e4a58ec2af03060e523aec46f09a6122a389c0db12ed0f1e36d86e70eba1b04238848b091a10941e3418b8e26062a578c44308821ad22aac3a9075626421bfc2e100590d9e342853506fd00b60e185631586264200dc01b10ba21ac43a8367005900e609c848f00be0ed401c436786ce1a145788b65163a26543a7875112ca1fd44aa8a1f0d7203e4298855496cb20e41af86af0d561a2c3468b090c3221ca584c86916c92bc61c68320805b217442f831b0d0a0dec43582db10b6036c016883905ee2264397873701f225943a387f50f120c4451386b90d6e0a1c0d3853115e22c242aac4af0aaa11b459b886c9613036c17b87370f421e2425b84c5098e2a544368865009e014c5844af182fe2da42aa886c805b21ac42d80db10d20bdc578802c96d305fc262886c96cf18cc2d14a67943e1cec5334b6580160054009876896c7036c0e88b5496c3) (ReplayFast.packedGroup 6 0x1d643a28725163a0c4418b822d045e0b7416f80fd03a60a9c4af436f8b5623042e588b30b8622f41b8855f00ae164c40983e5041203dc46188af116a1dbc3d887bb0ffe165c3198aa50c7214c460888b9097a0eec534857f07ea17cc0e981c3089a0dbc563822e86df1c6c38f89650ea60c5c58e8a7086db0dbc1b687450e4a08b411781d303860abc53886e718db300418a4c6b84120dc433d82d30fc2319439e87f30ffe251c34d869d0d6e2a944bd8985085218d4269860298cb0b4c3ac87390e8a31941c84c698cfe1a72633c69d0d3610a4277877298cb0c4410d82f498c70dc43f04c618412282c1f4859898bf0abc0c4839698bb031c06989b5107d316e069817d14ff29fc17e4c59818e13ac24d4c5785fa0bd406b882298ab13345074a9b8dce1b54360882301920bda377c6ef0225287606d8a1d0fe61fb439c878515c9287606d8a1d0d3a02cc32d8a9a98a712dc07b88c3091e13e426288ba98a30eec0ab4c4f8c661af2626c7ab0fda28ba621c7f5154930de1c98a4f022130d60bf8986986717d45174c2d8d3a302c3f84bdb97b60fd2615c05705a608245058c1d039e07045384c1589fe1baa5d5ca2f06e225ca5a6c4b1095a05bc05d810096871fd455e4b27964e2e5259ec4c707c92bee2b484110c1a2ccc4f1cc2b0b11116e4b6876487a703e425940f79182116c45683d3117603dc2e6831d11260b4c33b8371172a1d444a380b3098622e24cbc65f0b0122de06d89969163170c2c4842b0523195c32782910c8d12462e5812c864b034c38042ff8cae193c1488aaa845707445a640f790ba116c19088b7117a0bfc46085bb117e08242e588b30b56116c4568371045603dc2f9861b13c508ae22d88ad07a622ec1ae8b9510f21d4c15481cd0e3e08aa07bc8c107a622ec45880f711722d2441f42ff8cee12dc45b88bd08b622b41e988c105fe17cc30d887911760dc45ca874f0ea21d4c4b287a90df61c7c15488bb030e22bc45a83250b662bea192c1cd04562eac5d2857d0462081c1928661020a0c4a17fc677096e22dc45e88c108b622b41e988bb182a30b417f8679172a1d3c3a987f50e2e1adc31984c70986193c45988b9089a015c2d98b4285ff116c45683d31176061c35386a906ba0d7c17f8879107e19cc154846d09220e3c59e88b8985b116c1b888ac982b116c45686670d4e1aa41ae835f10f220fc15481cd06e2116c45683d31176061c45788b5071e1d3c3a8875312ca255437d871f01a2290c45f856f182a22e406a8b371716255e3318ba8916f116c45683d31176061c46088b70b86184c614835d06be0c1443c883f0b16164415486670ad60ed433b8b93096e13ac60a88b906e203544ab4c2b806e0f5a593c9cf05ed25ee169897a963f1a3428786aa961f133453c495192a221e2458c8b71856182430c8c15163e22c2325c6690d51116e325845a81ef22dc35786a90a26149c61640f381e6001c07b464b961e192c06380d301b620fc45c84c31425192e3258c3707a622ec3258c49117e16ac45788b515e62a1445e85c311812bce16984bf0412015c60e872f0e6e1cd44b286ff0dae292c4b08a0b045e07040e7827d14e1192e1e988bb116e0c6c44982d30c9622fc33b831f10ba131c26188b31172036c59388bd15e60be439b88c10dfe30a45158359107d192e096864b11722dee26186768c9722cc18f885d00ae08241e988bb097e0c6c44982d30c96036c5bd86ff1456044c41f817106b202cc397873512ca1b5c5258acb045d2dee06d88b70e6e2dec5428c351179307618a873b021d192e096864b117e22cc2d8845a8c97192c45e88b70636224c61980d3183930d661488c09867192c45e831f10ba0c6c4498af305a60f4c45d88b705f21cdc37f850311661c0460ec8c1107e0d646144af3837a0724599862110f1192e32588bf063e21742d98a0d8a0622ca325c5af08b70c7c42e43d38c9622e41e9831f0636217444982d315e61cdc39a878912b6116c1ab8879141a22cc02b8b6317fa22f445f8b318b72269a506cc35134d116e1e9864b11720c7c42e831b11262bcc39a895b08b622dc3548c1d0d5617cc45e851b0a1622c43088a0d134d2bce06d8b7b150a307445e445b916e1a3434588b10a36116c59886ae88b722dc346868b11620f4c28d839f098a156c22d88c08c970f4c45b84cb0a2e192c346868b15e622c4619839f14f9192e265867707a6145c35386ab073e192a61cc2fd10fe0c521e9c3d3134d2c9e2d983bb164d278e4f188789463036c44c49e385522c624a9c9e309110f4e1e989530c2623024a9c3d312a6186c460495392a622e445e83d30be622b443c8a0d0f621ce45188893063a21740e682a9152e312a518c1d71511283643c85ab141a0eec45985cf0b7e217451888be941b21e42d585831492073460f889292a722f433a85ab07a617cc45b851715e6254c18e85cf0b82224c45f82d30abe30e41da843307b215ec0038009006a1ec41778a0d0e72267c17a88b103ae184443c4c398a2e2906239849892a7145c1e9867515e61aac45b8953060e26ac5208475086622c430488c095e722dc334868d0d16126421988b092a7217445e889303a2145c33a85ab07a617cc45b89530c4a18441b088b1107e11d4069849905fa0ed44ddcaf30e69254e45e889303a2145c33a85ab07a6)))) (q (q (ReplayFast.packedGroup 6 0x249c1dd84bd06da1dbc3d887bb07ea15fc5348597084607340e981c30ba618143e186c505be032c60e436d8412015c1b68c86933311cc4cc8b4d02de31240038100991b19dc2e189350b7624e42e688750b9624142d58c8901f22f760e8855f05a6082418a873d0e821ea436b870f17ba15fa5a7c5af169d32265078c8899170ab45384b4f8abe08245428b4f0b3132264828c85135212c4493867108da19dc2e185bb0b9a24d449c88750776157c2d5891b11e62c8c42584bd10ae22ac18d88d906e2321c3d888f50afe0d6c0e68890990f082402b87450e4a292c18b8a0b045e0b740e982af054e29c247ac78b0f62123447a857e990b271c1f24c8384062d9a630c61d0c162e6a5fec12702992f7e126860b0c7a17c25b2c12710c51d7e1d4875e9163185445840b9819602e2094c00d025126ae23989aa8c63111c22585a68c5318a42088630878f2d941e3475f8cbe1d7a5eec5b118c1255e1698bfc88bf00ec22f43b9874a0ee2179c44105e5204e01f88128d130ea44ab44dd8d121372547c441151d2ef648b8bbc97ab086400d47198c3a1c6240cc33f103123b640288ec91bb0bac46e43eb8b960faa5d3c049174d19fe33f8bd48f2b0b843ca40b985be02e2094c693025129a62d68a68805700ac4ee4a738ad229ca5c4c2e917b91afe02086be96272e1c58945b78c2616da1a8c35117bd2e1e3088b88970318345c3475d8eba2e02580c88516012cf60248b3c87cb01241f2445f80a2013422f4c3985a6036c61c4c818e8a199251dc947147526e606389b898ff093419d4c7d80fe191a63dc6110d512f36527810c895707f418544a78b02160c2ae85ab0b450b0e25584a707f904a609482ed0022001c20c82c3179a0cea63cc3bb091931de03789748eb71d6c443425384a609c25edcbdb091131d61ac8c738a4e1aba531c0d514c531a622981890a9d319e1a48125029931766198c6698b3114c1fa43b987720efc4a74c538cf61ad2616c6510caa10bc05484688bbf195c2ef8654983f0d146164be98822307a34fc69f0fda1e143d58be898a3148c288800a985b30b434d4c49893a126c21883d886e70dcc31c86b6988f10bc2354c2d8d0203da60fc4190a55306e34782e5068e0cda5f5c43307b52f3e2fa85fb0ef117763f689ec848309042ee4bcd852a09425e4cb7d0dce14d435c45df8bbe191a015c40d088a111c01583fa8d0f0ce438389bf023a1a1c1944a098c26282435486670b1d2d8e0c38a8695e7035c0278112958713e434e402b80560f6a425c4bd0b6631420ffc007002207fa3b6c84b0ed92a8623984c10a2e301251fc161147d2a1e02b84bf02250a6614a829903752876009800b01dd2836545869893bf123432f857a938715845e444f589ea31a24b3c5f309d61aba4afc27f04f6165a478c0cd05ed16de2db89fc918716dc5e748bd8a4e186435648af832222ba459c63d0ade168a457c18d011922660a48147087201ca449c96512aa277c189483f88e6130c24d48118cfa17e434d422389f21baa07bc0f71176269c1118c4681ef204441f889301ee230c42ec4f909762872408c8b9102222e445d84cb0446217407b88c3063e0c74456889306e20b4c2398c5d11320bdc07c872f15421fd45e64811898611cc111885d063e22b418e8893030e23c416980f71186251c3f4867b102120fe1118c1e9027081c102895e86df05bc080422386de22fc506836f117e312411189a71175088e5bd822290230bdc62c869c844712fc11188ad0636224c07b88c31172156627c8a1c83eb0b1430b85890b16195c0fa842b07ad0dbe460849106dd137e4b2896d062a166407c83dd09610dbe1048593044622b440988b307ca015c46084df0cee0c6c2e18893117a0b4c0e88a0b0e361c744b289550f520c545b180f906dd137e2ac889305a6137a2acc2231835137e45985b1098a22ec26188b9115e22d406d8af301650dbe4d488b88447088c459836f0259117e60086e687d7133c22f83fb080600ac02d80a3014a2f9c2ac84df150d088e1b883eb06de0e3410c80f7118620442618473134e22ec19084bf030e19ec43c83dd0446031c075883f09fe30b2111c4bf08e6015c24e849b076a13ac49f8531095e03e408886f70dfa259437a831704460fc249fc6b91386152a43cc473098630444d48b4d02de126c26f853c90230fac154887911820abc153836f01ee230c45c8811117e08244d389671175204645c84bd00ae20442c98c53117a16cc1dd89a71176061c49f86f90ece04441f880fd0d7d24fe07b88c3117213e445e85b3097a0f9c40888af116a25543d48a5f127e2fac06c80cb08de2b0c2fd8c718bea070c4a74c538c2e15a44d38b3312fe22ec0de8893030e22da1f5c05706de03dc46188af116a314c4d388bb097e061c63888b909f20dc44cd874f0ea21d4c3ab896512aa1bec3d081110226153c06c83eb08a612244f786630621314e1b8805706de03dc46188af116a31c445c84bd134e22ec0c384f913361d443a9875712aa1bec38f87170f42314c088822f0a9e114c4f74c7186de2dea4dac0eb136931be11789c1062d314e06c83bd021e0fc42468c5301f20f74625c46d09612c760878ac781960364360436f86de312a548c35b01d62a444da436f8b56204445788b5041223042e585c3116622f402b837106de) (q (ReplayFast.packedGroup 6 0x1c845f585f3124a2ce466287191205085e25381df8ae610443908349001e0024125826b0022077c15b827304da2b8c30e81e30c86085c4f2819119a9085e125834904d6003c15b826d03c606bc2b98ae30e420024008829f115e33520efc5730692003c125826b042e0a3415f89e10fd6077c15a82750246335a3f5c00f051a0d24135824b0ae6085c15f89e105420d9442f8873057218740918275028e078c063885b0722273c4ac42bf84962aa415f428d842e15cc1a4800f049609ac1998123056a0a3415fc273051f1874439428d857221ca10bc2bf04960d24175800f04320a3c10b828d15da0ccc333812303760ae40f18ccc851f08642b982bf0692003c0048a15049609ac14c827304da17cc30e81bd03c6332449987eb11510a3600789e105420d942b987210692002450a824b04d60a64008828d04ea06f40f180f50fee051c09182b8851b086430e828e842f0a3410b47f7926e24cc66788a88ae715cc1258349001e002450a80150fee048c4c44573801e002450a80150c160d24135824b0fee048c15a8873057e0a6449985f30ae622a41988937189a08aa2b9c34904d6092c0078009142a00543fb812311ba15cc0f18a76859f09b40dd828d059d1c6602b84bd077608bc38e89550f52277a253c3310692003c0048a15049609ac14c8011114a078c13a871912650cc62538349001e002450a824b04d60a6449982bf06621f542f98a3712f51fae4bd87350da6256c3f68a448fab09ac1258349154e09d2253c20f05e209ac125800f001228541a48cc10faa1a4400a861d0fd609d2198c211041e0d240078009142a092c13582f110be0b4c1988cc10faa1a441508015147218743a88a3b04e90cc610788728423336c66c8b430692003c0048a1504960adc107826b04da078c3ea8721053206f41088273126622a44398a850e5e1cd44b2895b128a2794047836511520b4c49288ef122e17cc1758009002203d40a38ba906620f144ec84a699b7092c1358349001e002450a8721041e0adc13681e30faa249406d88a899b32d0c007872100120044125834904d60adc13681e3142a0afc34b8c4719ab03d40a74c4795c614a25a1c349001e002450a824b056e083c135826d03c61f5414c872104e62fac0c98191188e016c5a14a8381b613e425d86990fe61fb439c878515052d0e4998925115221cc4258b3912052a9e125826b06921fac1394989849609ac1a48273001e002450a898911b91fae125800f056e077c0f18320857f09ac125800f001228541a487eb154e0afc13a8273037a06bc0da81e303be0a8415b82b91982048c33c868f066622ac43a88d906ca278466a81471272031c2dd8a850b462d0c39747eb8012003c50a87eb199624ea66bc437029533561b88cce99a725943fa8a2919a32ab435c47eb8fd624ea147c28f059e01f44c447eb8692092c007826b04e60adc34782eb066a0a3c3f5833a9673131c59c4ccf948627045674aa79996318215fc349001e002450a824b04d60a6449a89330d1e2e1c66081e304e909ae0078009142a0d24037826b11b9083e1078aa6856b003c55482bf05692b6e4398adb1151333648b88a911de333446b429983ca0a6413a4ccd98d624da61fcc3f0fe53306175824b06920cd419d816b04d6003c0048a15057233343ea472188e6130c39042998c1e3302135c24b001e002450a834905d601bc035801513ca15cc3fb869102d60e2414c829d04d617c2666c24b001e002450a834905d6077c55488e900de00542b987f7053205ac0464ccb8c4a184400a47d584e618743ea4cc18c460052390c00f001228541758721198200542b986910ce526261478988999321cc4998cc78b5e24da53bc24b06920bac007829904da262615b8388828312640a0849c8e43092c0078009142a0d24175872114ee07942b68299198e0f4400a860f0fee09d40b58988998f15b40f284990b1e148c307801494ef1c84125800f001228541a48c4914ee126429181410fee005253bc24b0692003c00483d9086610c421a827313c20a3c15b814b0fd705ac1c447218496003c0048a1506922bb446e83330fd6148c0378123018e03ac24c843307a229dc13981bd03be0a8415c88730e42331649985b312051c86454890300ae1c8417e4cc3978e3242660c3c90a461262108c1af036e08444748818997f0e444e7897a997b1aa421b86aa80ab01545494073813e01ca65dc37b06212ac62088ab08a5b10442964cb981ba208a50ac349024e1a4c41b8a14996f036c2454bc581b22f1265ac0cb087532ce1c283329963195421786508bbb1b4c2ee4caf89f2123a656c5c305fe1622655c6090d5d32a635c82890d69329e0c28051022132961c2824f06691a7e2fe83bb0d3d328e4aa87e9141932864aa8a828fef1a443fb4c9f8c0e162a64ec693024e0cda575c5e515d5326e0c88069029d326628986aa992f18243544c95972a310c3a74c93941e2492648c67b186628bc34e85fb09de26fa647c1cf03821b125cdc6150c0e2e6a611c71f18452c8e5918856991b157c10485af0b321eec3db87450ff632265128a4a954f0bac2b881df154d314624d8c5118912ade2d98ab6990f044439d83168f87246c41a88f3191203e433b85ab0b96170c2dd85cd120a0f9449a893910ea157c64688ab0636236402b82091332) (ReplayFast.packedGroup 6 0x110c22086ba99d326cc4964ce7828e052403782650fbe14a2672c9650fea33443f14ce38fce1a72666c335199a0cea670c4330c55337e5ba883c99bb25945c68aad0115334e1b88cd28f6715c43d943cd8b8e0f323d9c2eb0f65336e31d87710fa611443674cd992ca1fd41898aad1549335e0c084ff12e529663278a590ca12f0e2118bc299ab1aa4289895c8877033c21d4ccf86c21ca2666c16b0255332e103863a99831a1404089a10d7132ee3558cbd0d52144c30487da95eb32a443b88a913b60a6e14d8af4997324cc4ed888a99530d7c1b08876917b22f435586a90a26182436f4c7f85da049463f8012991f081c3f04c8988e22a7257cc20915f11cb61048080856301e439682b097bf074c5ef4c6185a219c45168312856b0c5c18982030cba289435b85310c660ad2628c0950a9d2f0e5e1860493bb143c4ee413182621222626c92d1893170c434497392e61baa620c3d1093d0f6601883d898770aa40dd4c298b722faa601c2ed14ed05960b283888537149c5bf41af8b4a16840d7829a97ef0b943d94bf18d5632f435485130c122c225f5c56917de169400481af160d2f963108a3e8a9b025c2a64bdf878a15fa5d9c5db151d2e660928c0d0cd203125c6c9650fea3222554caa9061529de23d8a7696e3312401b849c95cb002c1eb490d85aa2b92478c50f12190b6631986ba8427084c16c88f09687157c2d78bf08a9b026c2a64b398a662dc24e7c9cf16a5116e22d83f08da31ed41dd86d08fb30ec43ec4b3588da196c5cc84b495db1adc1b98635151d254e2af83bb12a615fa572cc3b14652b561b089db0c361a2c34686af0a4e2762568c51313b10ae615c8276947f1a3c51f4ab5928e25545724aa983ce07dc3cb4213991e084a553c6171251084e10982f486eb1b541ba82a707292a8e2188a7295370eec3d4895515aa297a0bcc1790a9529ce2db861307ae00dc53947ad8f5a160a35acca90ee21ad24e7c9cf146527ce15489f29327264c17e4a9797662f92509c0eb14250ece07280ed076529de09280c494d700d42c649d386ae274a52cc0ab08d129160058013002a1daa51fc34b0d5128ee32780ab0ca128e62e085cf07c928762e98bca942b128c3394a0987a227f2500c1751535279600680050eed27865a6849c93bb14844ec44e9824e276204fc149029a058c04f819a88f311e427449d98026002c00a87b8935f002c0fc43d187aa0f444ccc41b002600541d6498980260054005877692df00543a6495d91ae18245c64945808a0124258491d923a131c3e1491d90ea241448cc9351096249a48ac91f082624a2488c90513b622020adc15b0221104e25e8412921b148456949098a2e1c6247cc8f910ca16b443848f98b6616bc48048dd88e62664258436f95762b4442c428d86de12b2015c02b0519083e015820e814b00ac05241df8056077a466c02b18a1231e0158cca915f00ac51f489f8056282244cc02b1439221601588ae90d300ac614400b8056002a009c02b0025082e015820a903300ac46347f78056296215bc02b056d1fbe0158818802b00ac00a42b980560ae23f5c02b15451f560158a008f6300ac4f2408d805602321fdc3fb07c11cce1a689ae8e43126401a849a8e33126424d89f51805190e3458b088c6312ec25e88fc8b8b1ccc17a45bd8ade1a445ef45a987ba26a22bec47916c9112e499844b120515ce2e189a68aa729ac2bf444b90962492224c75d1122185c49d4447907e248a222c887170e1aa2210c22102211056292850f0a421db2209c3bb14a910361a086a887f71b343b1433181ce01b40a642cf884226fa109ccb905f906de133830a811306dc109402b80562464222844b0c9e19d42238089089212b4259847b02010b260e482fc858307cc1a142b5966a16a2119c265028d022e104831681030b6c65d402b846617cc48c8413082a00ac48887cf0c2e2e6c442867b0102227c0e482d317ed020616782b4805708cc2f989190056022c04042b586362332045c5bb0b9623e448a8885056a022c18d82a911990ad6442889f0ae608aa045cb191109020644281cd043217cc222844b0caa0a840408a9712290206223808b08960202015c2330432246422384130116112c5c38c61005624542dd80818b4218c42b88212805717cc015405b83a208b2015c57704320ad447c85cb00b6131c015405b888e020422284cd07f627741e7805a856b19ec2238449056a304448442b5888a112453482b50f5624343f6869909d613142a942b589f21fbc5344233923221a411982c10b9a2ad2119c869056a24642e68445089608cc32a42b5910a2464198891d082a103431782b50be623342e282c88663246419889150be6104c20a87cf0afa0c7444f457d8abe075c2de8c410af916f62d585ad025a23e22b9c1cd0f621c94253c05714150cc62de8630859f0aa415f42c9956a0a8415fca3912de28ba15ac5c505922ad214cc1d104562574519428f83a2288c115428d8a4e144c00a426b8a3e1aaa10bc2d3164d084623380ac841f02940078009011a048c44c41bb872225bc4f640a58692092c135857303be083c19880a510b6078c1478274814b077c19885730faa187445481e30686031c1758349049609ac13681df0ae2083c1088573042e1f5430e82cf014a06ec10182a1085e00240078a150532))) (q (q (ReplayFast.packedGroup 6 0x254214dc3ed05350e5e2d98a9a853711543be877b0e1a1b6c3418bbe80cb000c451806505360dc400fc397107a13ec06a818709760e4c3a887530eae1c2c4aa86fb0f4204e400f848e872f04bc1a68ca9115203dc34281870976227444b880d07261d3c3ab89650e8e1fd43d082db06f2287c04080fb0d6e2ce41948a27050e124408e824311361c1c384854318d20ce214dc003114601664548c4903b6229441e83710922226c531878b0eb2337a00fc01f00b10a1614b86468503144c2be40658006228c14088a9030e12ec44e880d053620f427d806517c60a12032c0d50df21bec38589550ea604e4247839707262f1c5dc801f084e0aa4032429b869a32a407b82a90d0a0dac401874f0ea61fd438f86b70c66124444d805704622adc11485ab0b62229410189a3114d0a0600188a3050220f414d800311510a6e62488a516920a16248889a8503000c11ac8a903b70a6c45e40c98c321aba001c00311a2233c25d80c90ab223620eac5cf0259032600188d1119e03240ed81d509d613ec4208a110345085e142859683b7032400188d1119e12ec06d88d703b6217c100873706f61e2445684910d1e085c27584fb1422210210bc8c911ae1734468848f14be0ed44698a17172616dc2c48591195a10b42b5823508d231f432841db8006032446888cf042e21040ed81a2842f235c25d80db09f6328437c870103bb124446441db8d1e000c1a68cd51421068e1bd88ac8193000c46888cf0976205446288cb0192235c0ea84eb09f613dc2768841142222b434282d50e261cbc39b89650e8e1bfc5138329034628c418880fb06f20a0408e84910d0e1c14464818515e61b120eac8d7037a12ec06d8ab50df2075442f85cd12b21cdc24887891192123c1dd83b511a6285c2c841d591ae06f40e881c911a6285c43d8c490b860d842c8858b0cee210417f870107f2232202cc4bb091e153c089809516d60fb422a80590dc21dfa0e3c0fb0d990716293851315a5032600188d1119e12ec06d88c51196080439787370e8e1fd43c48b5f11ae032442f85cd05a628c407c80fd01f6071427584fb1082284445686850652289c35b811d0bb632220e2c12d119219dc245848f14be2cd41da88d3142e27f459e40c98dfe12ec06d8815118a258406484eb09f613dc4208a11115a1a1416a8a270d721adc1418bb28193036c25d86ff12c21e245af88151196122c65a846d0cc6196c35c86b70a6a071442080c9115a0ca4513811d05061c0c37340c98d1e0d3406441c58dfe05fc3808aff1815032662486a911a617cc147884b11aa140c46440038006085c48f892706e219ec48388df10422e5464a874f0ea214cc3fa89470fd21adc51786eb0ba610a43bc877318ae071c0e281d501921b320e3c9670ee6180c0e381db03ba032641180c9164d259e0e881c90c05085e0018217125e0dc406d89590cf61cbc36987f50ea61fb435b8393072228bc375827f030605d421485d309e22eea327c84f168218de282897284bb19ec39786d30fea1d4c3f686b707262f1c5dc8a2f0dd605d437384290ba613c438641358c6e1dca055c04d0225000e09a891f030e249412e80f70d0a0dac16a8b530e9e1d443ab87470fea251c3d08a270d6e0a0c2ed86330006170c309864d0cee193c32884b7089a02ac2a7846909d610ac6138b928007237c410892112ee28cc0e381db0192075c001425d923e097448ac68f069a32ea12ec371109a2dd43a889470353034c4ac4135842e238c4128967125a04d456a834b0c36213c5a088bb0e261a141b582d50e5e1cdc36989650e8e1fd437f8753144e0ca41c781170236046415081a910da1734328863306221af40d38537025a1e4c33b88fd0d8a12dc57941a98e261cdc37f80db14b633ea09ac92d05e222244f8884f16820d8c191868f06e2036c398886d0b9a0b4c51889590e5e1b4c09689650ea619dc188838f054a12dc47e80db12b21cd44ad87370f121b6437f80fd01f60b4c41288e312162a54579805314e20ce40e2820d03521c1c4958aa3125224541dd846f0b02048412e813495472e4c55185b68e630aa40e48731071d27c6496882511c6242c097834d19fa22ec2e187130d0a0dac16a872f0e6e1b4c4b287470dfe1e243a98a27065208fc11d8a3106f204b467488fd096e27c40c18a7106720ef43838cff14a927c64f88af3191533fe23784710239259e10b892d12ce222456a89db0c362d04347868d0d161abc45d89d90e260dac16a872f0da61d1c3a98a27071e08e41508ae292cf31344968cfd16820dc406d892903ae0bf436987530e6a256c39b8789071e0aa443685cd025a19dc47e84b7122a0eec32f848f12ce160267ec92d025e2b4445d836b0d0a036c49481d705fa1cd44ad87370f121cbc3a38cff19fa21b267fc2d51252075c471890b0b9a28c409688fd122a0eec32f846f0b0217fc54b4cfd909633ee24888fc95a31a3c5684cf981b6256210bc371042d33de27586aa842f036c10b4cf58782123a679c0c712b133c62b5858a99df149c31286ac9943251c6504a118d1e2842676c3a9074a295446f4c418cd21a4c3488c4099d717f45d54ad1869a1aac64b8cbd15a1325e64b892c8bbb17744c14c898e12150a4cbc7ed0f561e144cb848882f314d40bc40cf85a6033c644418983120e5404d854e8d77) (ReplayFast.packedGroup 6 0x1b3c26b83c30ef111e6568884e88ab0e543a986fb0e3e11e4028804d08a911e60888231045203e410182091256067447e85b3189a24a222ac74f12ca238c4858b2f15a203da20fcbcd072910264278889080f2b54496410b81b2032c085810310260c5c4e0822880030194000834701ee025411cc4fb01aa0dac11c409586be200442188490f1e0d1c07b836b0d0a061c25d83930e9e1d5c4b287470fea1e841b386b716720b6c50f808101f6289c1948287034e090c08e87050e0e1c2436283390a86036404a42b189f6035411cc18709760ac2015c02b01920052000c06500020dc40c384bb0472035427d82b196ea02540bc4239856203dc0c384bb07261d5c3d08b390ea61bec5b786850e9e1fd435b83670d761d1c4b282db143e02045138329050e090c11c80fb023a1c1c3848339012a088420385428473061c1c9874f0e8e0b6c513824312ca02040d386850fea0ca425d87570f422ce43a986fb16de0d9c35d80d9019604740d5870504721b14203c31d10c105e63ab87a1030e12ec0bc848485631a3c0c384bb063a0ac412f82a904420e543a987570df61e8408680fd19ee1212158c31d0d1e097c67b823884ff1aec5d4857d0cba2f2211cc18709760aa41ca87570f422ce43a9871f0df61d443d4874f0fea1d6401e823900a2329c114854f18d203e4101820908a20c3446d819d11d5097e4398bf1107108e625d8281030e00f406c82a9072a1d3c3a8875312ca1fd44aa871f0d7604143738baf0af900061b88000812703840494221830e25841578a5083571d1c27684f709f60364065848316e6150c3b986c50e120b8408e81aa803b00743428187072a0a8401e82390ffe1b743a281130442020211cc6b90a6208e412f86ad08f22e1a11cc6b70c661ae443e888f15da223424885bb1859059624085808127039c00b40919072216405280e101ce1da2000c065000201d627586ab0d1a1a2c58986ae8003061c25d809301ee1a1449f8533000201d404a80910e16062204ac7530eae1bec3d08c51022501d625d818700ea035418e801d00a20abc1ca874f0ea21d4c3ab87590fea25543d486fb0e3e1e84088854f18d211445d7830c803b20e442c887313b6186c357868d0d16149c5844001830e12ec01e809301ee061c0b2839509761a1449f85350882000404a879b0f4a1e744b287f50dba255435b8113091e09fc00e83a5165e0ac204ac31d0976061c2a78093000203dc0b283950d0a24fc29a8441012a0ac413f827b0d6e26840404095830e05945ac839509761a1449f85350a6611042988697054e1b3c19c877f0f8e1c1c20f86670cd21a343458b1305b6299c07c80fb023a101c04a8238880f1a0c2c58675095d08e625d81870d0a24fc11c84070812239c22a8605181d107e29a8441030e0e5415383390e0e2d6429984bb05b6299c07d811d0466025602681130dee25943a387f509e5000607b818702ca2d6425d8685127e14d4299844101b2032c18e80010f361e744b287470fea255404a86b6800312ec0c3854f018e032c06c80f702ca0e541508b590d0a24fc29a8441046619ac346868b06162c4c3418001056220e442c8b0904f231da000c2db0196036425d81870d0a24fc29a853308820a9c19c8707023a08e40008409175e09143a5878a84730b6c29a84410d0a2cbc39e873f0e2a1ea43fd87d115da107420f8423148a16bc2c142338466159c0c3839505422d6429a853308820a9c1ba83390dce1c1c08e82388acf21f44ed88ee84731d2416d853508821a1430188130d8a1cf43a0873f0e2a1c3c3fd87d106562bb42b38239089e0f7c2cc85af19721d74624868304de223a0b2c4bb0d0a24fc29a853308821d3c3a887530eae25943a387f512aa1bec3d086b716de121406a80d901960c7404ac0950d1a1a2c5d78b13165e20e46398b08812b1a1416d8081050e1b9c301800108120912049c187097602540b281790dc21a1c04d80930ddd1c2e5ff81128dc31a3c40489db106105e629a8179127e1e744aa8a8a8d0f02540b2868f063a061c25d86e10f361e943ce89650fea1b744aa8113091e2a2c1d286868dc3061c2428b948d0f007435b827f0d0d1a0e62481f3111d121625d854f16721d3c3a887530fea255437d829a82cb1a3c0c384bb063a0a0401e8165055e08ca01ec03d007600fc6434281830e14d40bc80fd127e1e6c32e894882cb0c74347818709760a043cd87f50d760594119428185ca031c18e830b01aa1a3c0c384bb0d92152c298816510b220e44fd81f119de0a0463f876882cb0c7406c82a70dce0e4c3a7875112ca25545d78602812b1a3c0c384bb072a1d3c3a887530eae1d644b287f512aa1ea437d871f0f422dbc59c81790a9e05946348451012a044c0888baf063a08cc186c0cb01b21aec1188229041208141868ac70d8a1efc3b985b50d06158435b86650ba612142c041658976153c59c8b6f0d760b94347829b018e035406c816506162ebc60d8335063a03040d886e10afa041437346e185ca216441c81f114ee1da2343c6bb0d0d0a6e25d8b6f0d76044c2478b6b074a0a6a0b2c4bb0d760b9434780c701aa0364185831d175e0594343c6e70c0715f4119c85913b621ca0b2c0c70d1e09e41c4816502d60cec0828859046620e2082c2070452041418b457d98022ea2213c6ab0d1e)) (q (ReplayFast.packedGroup 6 0x1ee40928ce702e2007c015c4bd14ee03fc47e809f033601fc05180a9071224b4566802b0862206200fc38d003a03641b8847f000224bc3278889014a000c45182e5025e2ec418581f10f7202bc16089290cf6238c412803d003e0e543a787510ea625943fa87e90e3e2a9435b8699020a290c2fa85fb0c761dc43e587c909aa1b1460085630de5007e44480a50f7204940578323125e0e344718825104e242c15082a7055e01643f486990bea007c0a8838900fe0a540cd84f30291007e412890b0dce007c393824680b31cf4011857d01fa1b9a01ec38d003a03641b8847f000224bc32780a50006228c172812f17620c2c0f887b9024a0b04494867b11c62094413890b1732303419980f9013e1a4c13282490a52051c218842d02c6023404780a3007a0e543a787510ea625943fa87e90e3e15f404586b70d3204143e485f50c7500f6496802312aa1ea401588fd0b662b5a015c4c70b961012011c73d0df2108418b401f91c6209448586e7102623842be8c010ac61bb43a0401d871a11fc001801d00ca22ac1b88023003e0162011c38d08fe000c085801d00ca22ac1b884bb030e225c4068023107a00ac654834d039607340df8b9501ee22943a787530eae1a143a387f50df61e841b38b39007a2a1c326889a807b032c5748b9e805700741c6847f000601944558371004608d441e4023897604bc06a84fb19be08840bc401d86e2019418e801d10ea00ac011835f01ee08e441c402b803a0c740328875021606f401e80f7047200ac185866b04bd00ae00e831d007a03dc11c883900ca21d407080e70ed220e412f88730d161a34015403d86e20c7400e806510ea1a3c158825e803b12ec0c3837100ca042c00e8b950ea61d5c37d87a116de02ac59c802301ee08e404a4023868e0d141588856803b12ec0c38371021606f40a180f70d0a08e400e830b05a200f419580230e9e1d4c3ab89650e8e1fd437d87a1143e0ddc0408a4b15e21adc0558b3901f6081410e811316e601d42a7848317b206aa03ac6c719b61c1c58540238976061c1b8831d026a050c07b810b037a0074185866b007a266c401822704360abc2b380811982321c171874301f61bfc05580750466153a00ec14301ee08e409a84bb030e0c741b8806502160e3423f80c7004613ac27b8bd5033204ec00e874f0ea6259437d8081043a044a00ec221100600720a1c13506e2042c0de82e50d1e0c2c0638cf7004712ec0c3803d0286008c08983a503132cec37c41358976061c1b88065021606f441a88f312360b8c13f80f70d0a0b6c1958135018e032c06c830b0312120c0d2899b0e9e1fd40d589910bb21ada0d2c2db0d0a0a9c15786e7061a2b1c0d286f0831319bc07b832b05b61a140c3854b0a6206243a789650fea02046308a4b0d6e080c33a8b671271062648d88f3106a061c0de880303120dd444886c51276070c4be8934826b061c25d82e31672088401184f7026a266c113821b02261cec040427f80ca0dc40c384bb11e620d41718b391236042c0de82e50616031c110802309ee1142011c4bb0442061c0a181790226266c37b86f912ca1fd44aa827f0046123a04ac095172a1d3c3fa83670ea61c7c3a389650d0a23cc42b827f06b60b6c50f808111220ca407d821f0eea2c6a140c03107ad050e25d8221044e05e44cd410b871a11fc00180010812019418e8371021501961b880648217000c0008409050224ec27d885709d612ec0c388f3106a21d41718b3909221f0c33a848105520abc448810b01ee050c00d410b86b6042a240c875120a015c27b84bb030e23cc41a82e31672246c1ca8753026a1c7c38b822108a6282c118848707de24e42d983dd17d624d2140c8751276061c479883505c612ec2a78b39123612441408905055e113c228c13517290b8e0c384bb0f361e944b287f50eb21b744cd80ab04fd050e195823910ae22441ad84f705b61a1448d883511e6061c25d830d026a266c15082a705c624d422481f30536050c13b432b86f226841b342e38f521c5419c89bf0e0e158417186f1023a120450d832a826b12ec3a78753026a1bec055430d8e7a1be40558b2e853729d4337897e84ff0abc153827e8217029408580a505ca0d0c0f887a3024a027c53b40ab81b202aa09ac7f512ca2ea413f865d05be0b7435b86c502690a0625d8281030e153c59c83950e9e1d443a9875912ca1fd43d486fb0e3e0a6c06c810504fe01446348ca708a20c3214dc7530df61d444aa874f0fea061c25d8221053513ce3ef8c4688130dc403288aa8217038407387a282130eec4cb869880cb19ec4b8400180ca00040858371063a21b40be840911120aa41c7817d01aa1d4c37d8a5b0ea225543a787f512ca2094471890b02122ddc068841f0afa2ea407e879116d22892204c86d01aa05f4097835d08121216150892d13b6186c347868d0d161abc295843995c610e456e8479852e25d2204c3950ea61bec52d88fd056b1244496410b80ca0dc418e800100ca102443682a9021612f4401810991fa12dc3a787530e3e0ad407c81090452080c1048455833a24aa15ac7f512ca022c4958bd30569042e43682a9109e0d7c41288e312161a5c22a8171030605d408584791176006c342880305b613ac28985270e9e1d444ec89650e8e1fd44aa85d106ee2cbc19486b9091e) (ReplayFast.packedGroup 6 0x18242858a44818b157c15481cd0aa6290a055c97b0e5e2594631820706e232fc35c86b7055e0574372402390ee0c8c3478a3f084e32f43088022813f147c50840238a161b7a00ec00100460074048c53f12d61f0a00ec7550039013e20888b080573394397401d80460004015885b012600044d380010cf621941b8804f107212f443388610b5616ec2e1887107ca21bc1dd855f013e19fc42c835b0cea28f400e80f705b60244338846d11ea26443eb87450e961e9c2808a1f152e29a2048c4ad096214c407c8aa51342287a00ec83910b20d6c098809101560072015c023005616ec05ac9a7000102ce2fd85f5179502be3668bce812b0a1c3b8402b8002008c0158093899e2e9c1f5402b804600ac2b9800080570e34190800106e2269c2d5802b121e20a44738105126101ce3a280f9011500ae039804f000212f41dd80950cfe02bc416891311d6214c446814306b617ec2fa809301ee04d401540af8776015c25e80af00820e9c21f8104815f116c59540ab815e319c03780aa81270b9442980c5111901ce48088f711b6206c082402b80ae1d3c3b287e717720da45e383f50dd630cc1674023927602d44398831122e23bc01188a906e20974059820105ae06f456d81cf166617cc51787f30eb2041a011c8ef0cf6164c0008371009e21540bc85b9005617cc59989fd004607cc18481f7060a223c00b88030c0217e43a78751026a1fa407b869d024a13ac0a68149086a01ca015c85506e2245c418867b0d360afc154888f0056024c07b417986e2013c42a88ef122e20c433d80011266050c55985fb0bea223c04980f7005604d434e874f09e22f1c5dc83691779024e1728345014a024a0a1c3710cf61a6c5d582bf0fce1fb40ba8183054e25943fa87ab0d9e1b9c2be86b70fa60f140e9863b0bb2160209ac2db0cf625943a387f506ee0ca435b8aa509ae1dc2098c85901220d0a05ac0b51275042e02b822e816b02d4439410787262f1c5dc8a00816b24dc477891710620412049c093068607c400b800d0169041610483710cf6000429f8105178e0e4c5dc81750d9e1d8c3cc810702161f9c517869d0a0226fc2e985d50d6e1ffc3fe87450e1e24f42ce85b107bd042e29b8b8c820f13c4237869d0fce2594045810702062882082c67b0e9e1d444b287f5171a1fa404586b70d3a03f431a850109e226f207fc65f0b2d03160ef89e517a20d0c0f88777016b04940578c67029201bc03587d50d2602aa057c50d0a3a02ae63f86910025013e0be8636804b018c0ec804f004a2d2a051c3bb0abe1c543d480a3064d02a62bd89df0cc2197c0988328814729a412d857e813f27b42fe87ed0f5629a204ac9ed0bfa07343d6403d83ce07dc00b401f8abe16bc5a2401d803a07a40f081ed0ec1007642c81f103c61da2000c38d08fe000c00e88a300020c744364001803a0e3423f800311460dc4000801f11120aa401e892f068e0d7c07b884f16820e3c3a7875312ca1bec5f188fd143e02043e680f90406115201ec38d08fe000c00e88a306e2000400f88890552193c1c881bb068a1d3c3a8892901ee25943f48c1f0be60c14599872d1255007e1ae835b0c9e24ba000c01d0002007c0e68929037e072c0de803d189a24ba047c80300eb1d3c032c9650fea020402ccc830d6d00f61548371003a238c412890b07220afc3a787510be617e430089650fea1fa45998aa50dd624ac269808b038e1de200fc03d003a007c497888906e203dc20382db08fe213c5a08485132a25a43a787531256259437d8a1f01022f8c07c8203033a23f201ec01d003e24bc444868f13b624b200fc01d11120e3423f8003114600040de8371104a209c485867b0c9e04bc5c4801f17621ee41a1806d01ee00ac375869b09d617cc198814f04ea09dc14588ae803f00741b8864f025e19ec4448001037a238c412890b014a03dc16d802b007900061c6847f003a0dc4471890b000224bc33d864f025e007c07b806510061d3c3a889650e8e1fa4375869b0a0213c416d805880cb00741c6847f000224bc00f80f706e2193c097867b0006228c47188251216222403a8bb105b600ac375869b0a0213c403288e3104a242c1b48bc7177224b44df85f51252170c14d402b8fce00ac4b28205010101d600e8889071a11fc000892f003e03dc1b8864f025e19ec00188a311c62094485819f03c60b6c015803d8dd61a6c28084f1007a01963a789650e8e016654b8a1e807b17cc471882512160e441b48bc717720a8449689bf04de17d40dc897d125100ae16d867b0fce1fcc4b287470fea1d6450f837706f2289c1948aa50d6e2ee405a85db09ae091200fc38d003a0dc423f8001125e193c097867b0006228c471890b05ca007c154880303761d3c3a8892912ca1fd43f486b70dd6204434d850109e21c342f987c9125a170c0118bb1061607dc3dc803d0116332c18b402383ce286200fc38d08fe000c00e88a305ca0dc4000892f0c9e04bc4138889014a2ec418581f10f7204946738171007a00ac02c84eb003e008a02cc125013e319c062806f0cd211f463f402b803a0e341b8864f08fe000c45182e5025e02945d8830b03e21ee4092802a8047008c20f403d81f229da011c10d0046224c37b401f88fe0074413838d00020dc4497864f1112000c451812f014a2ec4172830b03e2))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec43580a906e2131402b89c71246282c38d8965171a022c29883d2844f000449242218ad6327a10ec0370759086e342890c841b19a4348869304030f4424c40ab8cf60dc44bd8c650e5e1fcc3ff8965186602ac3f141fd88e626ac4d38a391699009633d8473004a334c2758ce2804b19ec239883f018e00920f6c55f1902292a0f4c7ff0ff21d643f48c5f1826330a0dac1b50765078e16d8a7b16b507862fd857a83bf049419680f5006623a20dcc5ed037215d20ecc30b14d62c120e3c3c3091d05663fa896502b205545128312837f16b44a941bb8b660db20dbc44319b506ae2228926834b0dec660419d8756270a0cdc733122906662d78af8832f16c45ee41838b722bea0bac35b0661041e18f83ea820b145c4ee40f18aee1122062c68f081902d63098b9a815313145d34089886a0f62015c2930111007660083128003007400085c90169000600e80010056008c499402b80020074011802a8147186c51f402b8056007400080a90146269c2e785c11201028e000801d098a269c51c80a28153000400e80a9134e173c48140a98b26000401583e707ca1314051c3bb140a1cf406d895914521cdc07c8789096211b4209402b800200740118941003900961b8802b12b1008e2e689a6803b000400e8573018900760118001003a21bc012885b01b6028c39b87350f12256c439809310ca12f41dd8413091e11b427584c5134e2e9c2d584b113be298407c85f306de2d5c35783611071028e389820101ee02a41b74025804621bc000801d08fe0314049818910ca03dc0788839020a271c5d3887111f228f4051802510b1028e1ae89db02ba190a012c55f05b603540be836b0d0a0eec01280a30ea21cf41c783790102287c15682a5041a03ec4764105898a0002078c51f06be2eb413540c5804621ca054c68f069628fc0ae86110d56142c58440238152193400080a9003a024c2678a790d2e332401180c501ee1a141b582d50e2624cc397873503a21d1c2aa895b144e20c448b8937051e157c2eb890d17be15fc237847107821de420586cd0f8a08fc30240c58002007401180db05e202a42678a790126027c499893715b62154100817d0e6a256c11585f3147e27cc4474023803a000405484cf14f2024c664847f004603dc1b586850002133c53c83e7115224cc062888f06ba20c449b855f05b60824525873d0e821ea437886d70e1e2f7c236875f1656070c5bc83dd096215fc11685f3095a0ed402586af0aa20b0a062c2a9000224dc06288550a3e0d7c35785f3163103160be87cc80471a3c04f80c50d561aa465e850b020e008c17281050c22004c0058ccd01e206da082c62b0bca0412083c2550c561794454810585ca0cec6668007002202f425540c5868e22a2054c001020a02a42b9890281530414000801d0152240c0cc80f7020e211c062888106c2065a062c00111fe0744100872f0e8e1a141b582d5064e0ca4481881b11ee036c398823b02ea060c19c870719fe24342af80c4820f000400e80a9020a23fc0e882010e5e1d1c0cc80f70d0a0dac16a83270652240c39a895b103623dc06d869702fa045c08389d1054e0abc36787c700ee074448088f90abe0a642bf85d7174106660828001003a240c34b868f013e211c0be810712220d2c44041078152036c4f941058002007405480db00ae12f4425810708fe15cc08280f705aa2a540b8869702fa066c42841058d1e027c082885106960dbc62d410780ae12f406d869708fe041c0cc80f705aa2a540b8817d10aa066e28f801a8333027c5f2885500ae12f462d81438392223a083c47f089502a6000801d0152041c2b988a8820f15cc08389028263187c58041078262050c07b810710aa147c13586af029b1a345c041438d1e1aa4355850b170104c61af834701ee041c42a40a98002007423f81310152226c0c480f706d611fc0c480f702860534423851f04d61abc655868d0c3205e20a6c1970312053407b41978d2e2444440868b0d1a05740bcc013001625ba0a6c17d0f9a03120a1c35f06ba211c440817d05520e3c3a7896505b6292c062c077120102a6000801d018a2294000814301ee0dac342889d101a225c34b814d15ea21dc41e80a913b605745bf414d86d61a141dd85b300ae12f4000853f0552073455b871b0e3a1c8c38f89550f521c443a98b550b060fd41c7837f158e17fc0c1877d08ad02a61dd85b300ae12f41c6812f01aa2f8c1b186f70df21bf412a874712aa1ea437a848d09ba02a41fa86631786175c1934143877616cc25e868f013e20f406a8be30df225543d4848f032e277a062c47f031203dc1b580c503320414345868d0f9e309452240c580ae16cc1dd81430336031428f826b0d5e32ac0a640c5818a20ec4ed815d02f103162d980c4833716cc1af878f018b031403b885283330d7c1ae8851111605f45f182a914a10626347834705ca027c4ed86ab0d5232f428586090026002c00a81fd01e20c2a098c903198a22a44998131003905e6345868d0ed9057628d86250d5d04c61dd8057000204c407b814310aa147c1af826b0d5e1a2c0a6c68d0be62c4c15481cd14da2ada0a1c37102fa03545f186f70df21bec4b289550f521d4c0408b5504360e3a098c4bd0d1e0d1c04f86ab10aa13ac06a818917c5041e5f18a4f16b1041635486ab197a) (q (ReplayFast.packedGroup 6 0x2ae1c68321013e0dc401282270c2631241a3835d060a03dc5998001110e078c491409f813e000443584c310e6271c1f288dc813f0e3404f8320814f24a448f884b1145027e04f80ef014e130c4e381f2814f027c0778371004a091c05380f7048e015c0008921120e237c48f85b3030e12fc0558235110e096c4ed84eb09c61a2c3ed8527109a2dd43a787530eae259437d87a101a231a459740ab86ba02ac44340a78d1e0d1c4ed800100ae248448f8887030e08d204fc02501de0dc41c684c5134e02a44e385ab147a0514000809f03ee029a04fc371004a091c02b809f01ee1a1449088a11042241c49181d104be0b542af829904361cbc39a87470dae256c5138329045a15fc2eb80b709b2069c1dc409f80ae1a5c347809f00022484426817d046a221c1a581aa828b00944d385ab01de13144e3826b0002057447d81891246221c02b80f7055229ba077c371004a03bc0a280f704ba331411384c308e6284c0b388fd108e2dd411c874e82cf130c5098b4108e6015c4968855097e2dd461b875301f216a41224145871a0c8434782e5044e130c2398bf7128a05140da8b70828b130c239894505ca0d1c347830b10f20ecc3d983e481df00941c6827f0641029e23989ab1542145c38c87210932104453e8433011210ac357814501de059c1b1801103fe01fc053825284ff1314113826b88e626ac550851709320c1c4d842018cd21a2c346820084cb000c450425f83a228ca12ec8a9125a2b6c0c389ce84b70d743944247800223ea0aec35d02ba276c3458b96846b0aa46118ab6841b034c53f41f78d1e132c28b809f129a3084484834b08ee11d40fb86190c12106c44c800b002a1f620fbc09f10e622a442a888f02fa034c39841f387ca21e20f4ca2f0dd610a42698a1c837718042fc877882a31a4442240ab839a07a2015c6db0ef6115a012c025005602ac2e4800116f6249a055c02b015600941c6887502a203dc1b58001124e130c239887904720f943a7880312760c84461889082a30e34000892708e621e41f285b90ad224ec19082e50ce61a4434980b5141102ae01580250ae624ea047c23903ed00ae055802b004a054443c89c907c901d604780751729023e1b5886d011e22220a8c4c3005502ae0128c310eaa02ac18e821902a102ae0158025071a083407b8321015615cc43940ab86d6132c33d80ab0b7215a40dd80650e9e200c5ac888f10aa07cc54840ab8ae624dc1f2820901560692106c02b004a0e341908573046a21cc26585b90ad2083433d888f06e20aa41c8874f12ca1fd455286b70a6218cc2d1820308e628b418b420d85ca07cc160858d0926125c1068672846b21cc265822b926e0dc4239823519ba07de0be89b6815714c4608402b871a00ac001822b005619ec01280ab01ee0dac000891f10d6061c1c9874f12ca1fd416d80810d6e292c49282030c66248c2e189a281570dc400088fb1142247c4358057097e061c1728b95186e1d4c07c86fb16c6031c66b884d068a300c18581e703ee1f02015c0250ae6089a012c0ab004a00ac43a84c3015e28e433b402b848e00aa04ac0950935091e10c8754804b00ac05584c3004908ce30e86568123038c07487b8805700ac4558233015600ac05783dd06e2130c2398905126a16cc048892f030e09143a98392848b12fc02b86fb0e2e2d8c4dc83f08123024449d42398fea25943428cd1143d08ce18e887483d30aa44b1402b805622940f480ab08e6130c47f805706e202bc1198239125108ce054893283d30c74437409589321c8407183ac805719ec055802b098611cc05783e50b2607a4119831d112e228c1b88187192a2e545d585310a661d3c2fd85f5095e25943fa80f90d6e025418b423388e6216c436818706e20e4c6758cd7192a1d3c42c88390a622594075835b18c22dc44c741e9815e02a44a141519152008c42d413581da039400b402b8156054401589011136236c1b88c3b120622040dd88fd030e335c5ca8bab108e1d3c2fd85f501d604d4261847316e20d0c07b402b82a20864055838d00ae16cc2618473015e0f94119832103d20dc461d802b047312fc0c38c95155a30da015c92d0b76213c5db888901d6233424e8b710c1622cc044802b04e907a62d9867b02fa0dc45d58cd7072617ec2fa882511c6242c0f44233898611cc0548233046b22a44da8854846719ec0be88ef122e20c41b88bab072617ec2fa81e98e9e1d443a987f519b21fa438f86b705ba0b7c27a8bcb0ef22e9436641bb8996271a0a8c0ab0b260f94057c4c311b902ae0578001124e02ac000886b071a000c059c023124902ae000892111be241c4108c6b015502be0578001114102be18e81510002208448388df11f6249c490886b123e015c25f81bb0166074c0e18371030e30dc64a8bab01f614cc05740b3923e015c49385b311be241c4108371030e19ec0f48c951756258c35b8533016506ee1b88187000223ec25f85b30cf6015c46f89071042164c0dd820907ca1dbc3dd87ff190e0664552837301f203ec31a8533166a0bcc0f683f505ba0ee20a8c1510457000418e88a082a308ac11380011042241c46f88fb124e248443580a900ae19ec0e985b306e213144e38923037608243ff8aa506e614c425984ad01f211b423d8c6f03da04041578c0102a21b9a115c2270002) (ReplayFast.packedGroup 6 0x232402b85b10412006446588c50e7a1c7452580bf045a09f40de8bf510f60d0c0d141458cee027c44a812d1192131446884c3119e02ec25b88d712aa05140b384fb01aa2d2424788d3076a312418282a882cf21045b681c504b905163f488d1119e088c46c410b81b22c5a070c459052102ee104867711ae02ec34885e30bd222b4328808105421d0436b8aff017f16c408540bb813e225433b88d70176182435486a706be130c2628be88177027c44a867711b202fc05d8677096e235c26284910986234446488cf060a13e42d8822111a60ae4420835b068a21ec45686810d3d02fe46c8677096e006446b82e505d20b9c45687970602131424884c30d0208844688ab11192233c46984f90b620ae434f884110f6182c0a240bb896e006446b830b037a131424884c311a2232446784f900ae02ec50586730e3a15ac1cb88d2817711b423d8aa9037e234a04fc677000713142618002812f1ac44c840238922235a00cc8d703ba235c04b88d30b862dec011801910be0c74161401991ae008c04b88d30006225446888cf0972170c1f3801906120c0c18381d9160e312407080bf01760f9446c8841145612d437d85310f3e30d204bc097112a15dc1f388d701ce233c183809e81cf02bc2618c84813f235c04b8895063a217c01188d10032031c5a4884101c21e5c04f8a5f09d613e412e88d8813f067c1dd80570b6612fc46588c50f021e2c3c3809f0fea1b7437a88d5150e25845da83f507e216ec2b8854507ba1afc2d0838105b1027e104855f0f021e2c3c3896d0dba1c944ad819912c2043c1178bdf1621025e1f3809707ca008c43c8002812f008c46b8003006b130c4e3402b950a1cd44ad86d70b6607442af8b4f14160fa42bf402380460c1c46b80230152027c46784bd006a234c1dd853f018e205446584c5134e0c744e38b4d0b560c0c42f88d508da082402b855f091a2fb447a87810f0e03f436e872512da1bd44ad8a5b045e0fd42bd809712be108c0154023813e233c01a88d3112a212c42f802311ad027e01a88d701520f9c05740358ae6235a013ca3712b1006646b809f11a200642b988d280330a9c44a80ed119e235c0138035013e234412d88c9097a0eec063816711b2039c4208505091e1e2c36e878112da02a400c88cb118a0c7442f84c5169a015c5c589c708da043c46a81bf0332070c31c8a70854f0bc446b809f11a2269c2e6832084b7133c1704167813e234401a80270066031c46b82a9054e2254169825b119e13144e388d50abe059c17088c9077616b416b42e18b96301a0b3c89503ae21ec0b380f285af27a417d425b8996096c28b895d08ea1c82153c09f11a2235c05484c5147a0c1c5a6895d0c95027e01a8033054e2364154809f01da039c46782b91081027e44a853f013e03a4001409f91ae14fc04f80f28553235c4698a170b86164204fc491098621e404f8320854f031c15388cf01da03a444a884112b21b4c15442a7854e0b1a167c6d30cb62bba163c47f0a7e0b0e00188948583170c56c42b991ae124418e82b911910a9e07382a6857f0b9c4fc42a7854e210215ccb4910bd07665548797061215b40ec41a7902a2314153837b05b619ec27c84bb0dd61f9c3f689650e8e1fd43c2837906ee292c1948327030e1adc5528cb509ae090c57481a70ee10ac645682af837a0d0c11842ad8cfa17d434c42a7854e1e14154c7ed18290a9e06a84bb0a0a123c1538b3702fe12ec3ce89870a62141437c80d516c211b425d854f095e131c46483ed02250a9e4aa87e915ed04262fe8108854b0b544c1429b8f622baa0bac349110a0924659414586b60514036817502c2053a145c6670cd21a2c5c888f10c3e127c2c7828785160a1a14cc4cd14b90a4e1be832705061ada145c8d70b9a2dea143c30906410a0635786ab0d1a231a13fc68f0d5509ae2618a4084cb1a44666425f8982290212ec6af0d561a344ae425b8996145c4a686690931039607283428463234c43d81cd10bd056e0e8823082a7054c0ad42578a222ff20b1c60f19e10306060810102c6051a129c9eb12f225da123c4370c590916261891e846b14445c2423384ae0c9a0c4c4f709da121c0c4422b970e2c4c304888e844f24a447e884b10d9086e27b8cf483fb2e043e78609126507de16a8a9c83c7072445b41d593ea187c4fe41c788de122a0dac45d058e08ca0d5c61d0289069e06c81c6833b2bc433d891a831306742bf418785c2136a0bec68d0025059e28f8cce82bb01d40ce857f18e215ea0a2c00500da07c415c40ef886a0a02068c9e30b1502de3458a4480eb13c45e04073804a0754012849110e600943268075016e0094266849110f20f8c1ee847306e224cc0398936811f1c8424c83c9133101ce6468b250a621eec03984ae80eb0e34190802500ea16fc4d34075804a01d404782f1098e08ac43940b7804a124411340b3982a034c57040ab93da075c61f408f804a089c03ac31d012500960128075011e130c0558879013f027c1f240ab898607f204fc5c10ced023e03a838d011e00040598264811f0c7403ac38d0642027c0128075000221ac261847306e2284c0688839011e03da03ac38d0642027c01280ab06e202dc06880f70d0a21e41f285b90ad227dc03a40d1816e11cc5fb88790ad20f9205bc4c31356145c18382010d55))) (q (q (ReplayFast.packedGroup 6 0x100a0d5c4f1038d068e0c2854e82cf003c0068005027f01cc3cb40f5853a191a058c5051569015602a81d910e1024e0a780f5015101560b381b70162068c0d588a7027e24e402a892b12b21b4c3f68093124624dc2e58be703260e8433d885313aa14144c04093812624da0b3c1b700aa24ac0d68167134d06b648081ad126d06de27581ab114e04fc49c81a3155d06b602a892b0356229c42585731261024e10c80551256024c2b980e6834706ac45380db1246031c02a892b01a6214c28c8446827f02c409f80551256248c28b84cb0cee059e02a892b1246132c223825f08e6068a09fc055125604fc18f8093126d04fe02a892b120206ac453831f10e2015c25e83e501b60b4c2628959152a1cbc39b89650dfe043c07c84b108da1e240d588a7109624c425e891311d632dc52a84eb077a03240b388bf10a605ec597413b86ae31ea07ac0f3027602f4091813f01ea1fdc0198ae7074504ee09d817483472d341fb83e482cf0d640d186aa80ab015449b414b818e009a064c68f06821aaa02ac0550922240202ac1ab114e06dc0ec887103a206b445f82d500aa214c17a87370dfe0c9202ac07311aa015449c8359041a052c0b386aa80ab015449181ab114e06b445f82d5036e076443881d109f22fcc17a405580e623540648055127103261ac8525019226b202ac05518aa240202ac1ad117e06ac4538681036e076443881d105aa0bd439b87350da61fb42d986d70e221cbc3fa891311d620b425f805702b608b413d836718ba32443a483e100a906b60ec8871035a24041f281ab114e06dc2bb884b015e248a0d6c07311aa07a419f81d9105e07b43d881f3057606b43488ca50c7e093c1758214835b01cc46a882f03d207b43d8833f03e60aec1d181ab114e172c0d682d3041e195c3288459052e26240938332841f24e40f481b70aee01cc46a882f041e18bc4c4812702e9083e0db81ab114e18742ee888c841b186463a41f380e6235441781e903da1ec419f81ab110a1fbc5fc81f304a20044004820f18aa03d20f9c07311aa07a441781d903da1ec44428bf9111a1fbc0d588a7036e21c40e885e5018a315449c89230cf617f454141ed80fe0b2c23185cb0bbd07a642984910356229c0db81d910e2074448081dd82fe06ba0d6c68f035a28420b3c6a90a26059a0ecc073063e23520e2c88502ea092409e8272836f24c403988d50356229c0db8853038a248c0ec885d127107663098c7506b2052c35441c592620a6429f81f2836f24c40db864d120106de03988d5036e0c7c43841bf86ae227a0dbc1ab114e0b4c02b817f01a606ac45384bf152906be25f8057041906b6289852702ce1aa20d5c31b0161069e31d87d30a6614d40db877109fa153c0c286ce83471abc30f814a834325941bb86d50d8a02e608c80b8819303240a541678c1226220a5c68d0d1626220a2c205047e06b205dc67b154a07a435b40b180e62352054c34902ea052a04fc17f041901de10486be80c30d5c4ed4021852600841bd8a1f0102289c35b80b1034208f202cc3b507dd008e1bd823880331e24247400391ae008c0b3800301ce233a001c16711a6051444a800310be008c464805711ae0064468806100b208c42dd818911a900660b388d3028a2254001885f0046232425e80570032235c054807711aa027c1048675031206f41578231017622b442082db06f6035460e868503da03e462541898abe0eec2d98553141501de03b88d682cf051444a800310be008c46488d70b8619dc04f88d50986233c598805911a1051617880030641030602981850221000e46b85cd0cee0c74001889480c301840608059058d030603083e70032235c40a88cb0b8616ec46988d507ca212c5a48895108203040de86750175030602b84bb1416027438e40bb86b60afc5c4830b0f2e19c403680c1096101860ee88d680b3016404f88d5043219dc25b8019102a232c02b806111a62d24420809d037a0abc11888ad06b60afc185866f17de0f742ab868506f601943b2409d8b662f143d489550289018629f867707ce01643f4809f11aa235c04e816700c21dbc36e8a2b0175027646b88c310f611fc1f38019013a2a8c45681a711b1027623f83e70f52255410c84b7102a232c172809d11a60abc2d98bc5028b0e5c59080cb0311027661485691429018629f867707ce015c02c87e912aa027c46a8219096e006446b86670cd60c840b380610d1e051446c8c151081018602b88d71196231445680bb09f628ac0bf8b4902161bdc37e88d312ca230c597887b0556018404e4167882218f42f18a58817719e40d14059813e235410c867700321cf437c871d0ece1fe43228895098e232402b8a2b108202ec333866b0cf20514456808106f601620a2c219096e0d1418581af07ba12a42ab8c031552234a05dc841013e235433b801911ae02ec319863d02ce236433d86b706ca0dec45682e5068a32741858337181a0cd45698123036217ac0d587968177131c464847f043202ec61485a711a6080c2d98081056208b205dc4b707ba128c2ab88d30ad219cc2d182e504060204456409f8cee006404f8895041202ec09688c90b62015c26188cf098a23440a282d10cba198c16d88ad037e1be438e8a2b045a21040de898c837f25543f48b370347059c56188d8828b027c44a812d028a) (ReplayFast.packedGroup 6 0x914127408780e62344345813b140e222442780e111fa024c353860d1252039443680bd01a6015c04340bd90da02f449440e580e60c7c46840e180e6234413d80e1125202f403d40e18c1a15ac1e640bd8d1601cc4688c3d06f6325c1a080f6812723f403988d10d1604ec4448a07109e034c03e831f10da015c04389290c1a08e40f98495052d021e0eb82fd0e6a1b5c2d9822d040624b4023829280fb01cc02e407b863e21b202ec0d311a20c7c43681c90592015c5fd405391a20c6c18f88a3150a21b201ec31f007901260298a92807b01cc46b40378b62082402b82d312b22a543978735030a25b436b8c2b12be02fa018c2f10aee2b6c439891710620a9c42580278412157c16980db1872280c5a78ac901fa1cbc39a83df12da1b5c3b1895f00b601443674009918200f446b80091606009c49d80310092130c01b40498be6052a01bc03708ea2e1421b8433094100de40f849b170a18b412580e0804f24ec0188027002e11dc01b813f170a189c316869306760cdc131826704d20d94042839b01ca22a418f829900920174284821080d3004412580a51999012643180a90a622154069895918861cba01ec8c111ae00240188246806f005c16080bd009100c603d802785d60bb400b40098be6235c11a80270832178c004833b066619c41728387115200f449d814b000e235c0808069125a132c24e839907aa00dc018826d0c5101a629f853d153d00f601385e3046a002419d82e51152235c199838706ca1064076853f0a7a1ccc42a80d312b21cbc4b284c318c1002646b8235004e106400380090c2200f4034812b010e01f40b0816b012503b6496851704fd024e46b83a3063e0b32034c52501d201a201ec419001208ac0fe860d000e17cc1da83cf0e66106413282d105ca22a40eb8a230b06331404940098be6002445482d3007a0ed41ea803700620f3c499862904da0af44398adb198a26ec17a403d8be624ec00488a90296001c01e807b0ce2130c0a0407b8bc2178c239867280d31f9464d829a807b106413286710fca1274265852c804f08d446b8247004e00f449d85f301d900f61998251007a19c43f2881f09ca2e1201ec3350cd201ea013c00911520214013885501d201a464d8257086e2e12004c009000e0b9409a830b007a07c43144027927617cc0698026846b235c2f28235048f0324290850f170908d62f28247052a10dc11a429581d217941288473093d09461ea84330c4d091e49d85e50012001c2f988d705b20f5417082470c5a09442078087052a04ac17180ed829603b445442e398821f9419b42e187aa17942f9862306362e144548475145e1fcc39c8cf30986127216cc93b0be624cc18d88a9146e25ec049c31f10e500160028092838b00140e240a9800a02a214dc005053505d60028174843b001410e4095800a025216bc0050fb10b1e0028884858300143ee42bb800a20da15bc0050fed0a3600283ac82cf001420b4107800a0ec2070c0050fbd023600282b6810b00143d84083800a023203dc81f170a189c56689a48093207c5c24045836e07cc2c6404386b214945038b8f0d5d00d6266849c801f0a34258400d8a0a037c00682fb0e6e1b4c3c487ed1419003632e86631501001607080050092011426189a8800b003c006800500f6021404189cd00e61e5c3b48107006a0124021831b0f1a0aec3b583db10961d34263816708010aee0068005001e020c039879706361e343b481070092011432682af057619d43f542bb801e0014006864d0e9a015c03d80850106273406d80730f2e041c3dc84bb05821e8c15d835712ae1d82160c00f000a0034326874d00f6021404189cd020e1ee427c82c3037a072416087608587282c650871c8583003c002800d006a19341eb82c1002d0aee0078005001a21a400b416787fa172c235410781c20214041807b0092003c002800d0ed2059c00b81070e9a15cc3b580af139a0c6c425878c81eb164c07a42858b260a120dcc59303710156598805483ab075402a406580ca015215cca7900a90ac65518054855f30a402a42a994e60152153c593198d0a762de80548523164c148429793fa0152149c8b300a9060e0c1805484f72c3c02a425f8b6e0152027c593009d09765f7805484b72ccc02a424f938e015211fc50300a908e64e4805484630f8c02a42238c82015210ac63d00a9083e2b88054841b167c02a41f38b7201520f6c5bf00a907a62d1805483b3164c2ba41c78ade01520dbc56900a906b62c9864682af164c1f240478b76015201ac035085e10cc0248043008e20741ff85cb1065011e03d80850106011c4e68035027f10dc219826a808f00d403988171066038430a88071056212c0e34035906600d40708807008e207422c84c7035903860078005001a0c7c09f40478b56012402385b10b6620bc60c882a806b0214041807b02ae273401a80e1036e20720e3c31b101d06de02481b70b8619dc2608878806b01ec042808302ae00d44e6415780e6205c18f88070092011c02181c7105e16ec2d28569138e20ac25b831b101e212c0ab881d076a11641ff41c780e6205c20880850b26191c070881d03b2203c06d831f100e082401581c70c9220aa0ecc0730636205a070c4110b9603820e3c2d305420b1440581c9159106de1f38049015d06b602480430b96)) (q (ReplayFast.packedGroup 6 0x19a433385890b1a06943508309093d050e0ef868b0d1a0f4433381430b1216340d2861f0d42082c0f38013040213343a6420b8d1a1a2c33480330016148424f41ed80e62b4a0efc68b0d1a0f44334866703be16242c686a103de127c5a3807300860a1a0efc68b0d1a0f4433382370b1e187c0098015001601cc3cb8319168e010e345868d0aee1f3c1e886670b12050c2e185c9008621ca0a1c5c30b8e240a021c1ed0aee015c0ef8143008621520a1c4bf00ae050c04f41ed81da02a410041df8d161a341e886670c42295c2c7841501da06f425f809e83af170c49241bf837a07240df8886834b1a3434586670b12163430f8621033b00544d74195800a2fe40c9c06b0109063e039887a831711cc60241858d561abc140868b04023382049c1010d5d01560498055063622720c0c2230ca9009e2d78026814f07b40534049897e0122060c4bf018105f629f852a82d714fc23441618a7e119a0a9c53f0a7900062ad8000829706540004141831e000209fc539000104d6285800082671424000412d88ca0002095c4610001048e29d8000820b145400041018a36000207fc519000103d628f800081db145c00040e5898a0002054c4cb000102460c9800080cb1324000405581ca241c02a876f0e7233e202ac065012202a443388f701ca241c425890f00aa000425e8057087e10f41f78917076a097c2ac891a81cb0194261824f122d02a6032823e80fb133c000406580a602a400080650882110c21f843d063e219c03e88f7097e16c402b83f30eca1fd462940a980ca1a5c221843f0126269c18f85ab10ce08242cd87b70ff60672032c91b00ca12dc03e815711ee12fc25e8001120e11cc5a689aa812701cc465407d825a172c48b406580ca241c03e8867012301cc18f88ca80fb01f421f864d121e036c5a7407d888610fc21e88f70b62015c1f9876512da08242cd4065923601940008517088201cc46580c9116a0694104831f10cd019648d80910f361fd403e80910f3625b4275853f0882110c21e89c50cb201942d5812d02ae21e2048c91b088210f42a486c909d6024c04882d501ee284406488490302232a049c441087a1524275872f0fea246c03ec05315e2032403e4091888210f42a486c90122024c424804300a5024627580911092024e09982f68123284445a82a51106333c48b407d8d0a22d2032c43f08861652031c2d105aa19cc34980f680a701cc001400d8d1a1a2c1e8828a80030034496800108fe024a00cc37b00c90036006892d000211fc12289b2801b03944368929056a23f40ab807d1146065c07c800108fe09144d44001925a0004031807311a20394436807d008e228c08280a88003018c12a800d123e01cc4688be1058a213c072886d00021a5c03e88a301b6006407f88bb01da0e8c1b28091159e2ac439e80f5128e19440298aa681ff01f445180e510da01ee10489770e5e2594040400d80f6247c00c800d025a18c2053c23104ba0044007401981ca172c2e18226801b0064006891f01be000405887b500c601cc46882c501ca21b405386170ca20b4c104863301fe0382053c91f05e20394436890b104a24a405381d1004d006648f807311a203940318047020a08fc113400d923e037c000850500e62344072886d00c616ac08081051252074417e800d0e6e15e400c4105858a185c0db8239052e195c1fc81f48203039443685af0b6224a432688fc81db018c1aa81c502ea187430584e880430b5434089eb04a617143f389650e8e1fd4010406380c601ee03e88a280c72224031807b1259038606f8505153901ee03d80e510da072455c87350dae038448f864d01b601cc0008ab90e6a1b5c39b87890dfe072448588e3104a23f431888b700ae054c0d5810f061e08a415582a30d9e062c0dd800c81c321b423f829911fa015c5058245047101ee16980011252260c39a895b01ca21b45a1807b04f6039a03dc92905a600044c1873512b603944368b43123e089c263824e80c701cc46880011112018c03d80ab125102a6178823f11fa039c053407b85a601ec39787f5015221b41698a4b03e61f8410181b703d218cc4eb800081530b4c03d86d30fda1cbc3fa85c9000219ec35b8a2f0c6617cc4e5892c80f72614072886c80c7018c16988890e7a251c4c2807a814b06dc3394091909e021403580a503220cfc0a780a9176202440ef408d811a0adc1308123015102f6107899f00d101f6039872a80030004031c07311a10006000831b11450176089810f02f629c2000c07d123e000403e892f123e0174468806311fa24a4412890b063e21b40e88491047e0a9c013406391a20f9c18f822680bb234402e80f70682313202ec91f017a234432688fd189a0d5c1ac86a51112213c02e81b700c502f607688d1019203dc333868d0d162764070861f18ea22244278063010f0f2c617406391fa0b54468831f10da072406f82fb0e6e1bfc39789650e6a238c485863100ae01745c581f30b122cbc1da80630d9501f6497807311a2021c08280e1111202f414c88fd01da199c34689d907a2187c63a8589109e01f40f940ed972624b205ec92900e6234403d807311a2021c08280c901ee038444482d5017a0a3c2f986af125a0d6462a884f00fa23f205ec47f017903861ab82810416295c35587b90c4a05f205ec92d0127) (ReplayFast.packedGroup 6 0x20ec326885903ca034c006804710fa220419286f70dfa259436b86f503ce08e40ea888f001a2e4c154849504bd079e25f805705a615dc2d88209159e282c60e80bf04fa06f40e081cf03f231643ae8ac483cb170c4474131801a0d6435486ab0a26183409841d788560002023c88f01ca19dc0c780e5063e21644d980470b96055c440818f07ce222c18d80af10ee212c44341cb863e21620dac31b10ed06be0548676835b01f415c41a7955603420d2c1c70be1066e1db8234832f157c2d68b0c820f11dc083417b8abe24ca0bac855111e0234460416397061aa206bc1cf01ae280a00ecc01003a0c4407d82050d8105360f981b703d1046608c811b04d1050623c8272817305040a58082812f01cc467406b8412015c25380bf15be072c15182ab03f101660d2831f10d60b4c02c820900d61cbc39a89650dae1cb456788b90702025c44382c5067a124447d80570b62129c02d81bd1242170c30b82210ca20a14137409791be095c47d84c7192501ae18f886b00b2069416980970cea01ac17a81bd03920744443892102c62b6430b83f9052101ae04b867500d6016418f886b034a02e40de81c903a2221c49082c502c607d456c861705fe194421581ad00fe05aa05cca890349025e02c81a505a60c7c43589b31242157c0e88a0f11f6055c2538143032e1c6c07c896d09620664236809680d7039418f886b034a26cc05c4059837e01643428047034a0b4c18f886b00d6249c0a6888703920bd42ee872f124206dc00c414d86f61a14169882111be095401084ff09de13f40a6872f0da625943a387ed143e09744a5414d85a60bd44bd81bd1242185c12d406b808e01ac44382c500c2186c58a868b0d1a195c21687da80d7093c25b805900d6069418f886b03920dec16988df00ae05ec49082a50b661cbc39a89650e8e1b5c4ad8a27156e0aac12c820b077e160a02cc31f10d6069445c81bf00b2249c1a0868f00c2066c624836f109a05fc0d7806b847e23ea02cc06b124219340358921036e06fc33d81a5049e12dc02382d3063e21ac46f88fb00ae0abc0fa83dd110e072417a85c50e5e1cdc36984ef09fa1fd438887ed0d3620442f986b5052e150402c406b837e22e40d282d3063e21ac0e885dd0166221c42682c506aa01ac5fc81c502ea049c0a6406b9172069416981bf0bba221c14e831f10d60744059884d06aa19ec12784b7008e0bc441088df06ca02141cd806b036a06543ed84eb09ca051c0638a850e5e1cdc36989650fea1e843f687e1154a1adc1568207034d06fe02381b181ca19da0a1c143159d069618d88a0833b082416d84a713820c420bdc31b11420c7c43581bf1892027c5ae414d8c3a182c3ed40b992f62482043c1b7042a088451a86070d2217c414e81df0362087203dc4e702a501760a582cb0745006e2c4858b076a06f44c9848e801b1a5c33386790d1e1a2c346800d00f606f40a6807301ee006c0f581ef063e17240d281ed119e231443d858905aa10741da84310cee1abc17a84b706c61cbc39b837b1462036c09787470f1203f4193832914aa123c121846f19fe09b43848264803701cc001831b001a006c0eb800d029a01cc467868b0d1a1f6c3338589086210ac357839d0cae249200dc32100f6006c0f2805d06ae3124043887280bb053403d868d0d16199c2e3805d0b12004c10e40878036053452b800d0cce021c2c4843101a1021e043807b037a07cc34780f705aa036c0f382f8810f006c1ab8c491151006e3478073029a01ec006868d0d16199c34b819d010e2254021801a810f1a2c346807b033a077c0a68667010e08742c4805d0cd207cc0ab8675001d021e039868f01ee0b54345868d00f6067402e841d029a06f433c819f010e217c42c880510c2219463a883901be0bec397873712ca1d1c37f8789097a0dec1bc80b909ba0c9c11d824304d208c40bd8af2810f01ec039868f01ee0b54345868d033a01740a681bd010e21ec63a883b01be0bec397873712ca1bfc41d80df11021c04396828181ca08e2043c07b0d161a340ce8053029a003434780f70cce1a5c04381f300371624218801b0d5d021e0f38a4c80bb0534333808680ab015402e403780aa00da013c055004d069e02a81a6834301540d0409d80aa0272136c0550a0d057602a815c837701540dd426980aa253a133c05508bd099602a854284c70154409426180aa1a2212ec055152d095e02a8bf4805b0154016425380aa2e8a128c0550dd1091e02a8ba8848b01541e3423780aa2df211ac055137d08c602a8b50844f0154367422380aa1b9a03cc05500f1084602a86da841f01544f7420b80aa2cba100c0550ac907e602a8a7080370e7c00d41df800e00440fc41439382129a03dc68d0d1615dc3e7800d00f61a3434586670b1e162c35785c708622b9203dc00d0cce1a8c2c581d70cce1a8c2c585c303be21cc0a186670d46162c2e1825b0d1e03dc039807b11ae0d6442a407b81be01ea0f3c87f0e59077e18f80730d1a1a2c3338ad30b92294a0d2c31f1129050e3468667004a2d1c2c580438b8622a2012c31b00a50036346868b0cce0f44006858f0c3e01cc569804306362d1a006c1df0a4206942c3814307ce00942e1800d0d5e010c1a988a883bf1a2c34683d10416004c00a80730f2e010c18d86de834b077c345868d07a2)))) (q (q (ReplayFast.packedGroup 6 0x12c40cc846d0da1013e02788a90066173442d818f003222942d686f70df225943968100803b22a40398895006e0b1400c88a5009e063c01985cd10b6015c2d68897101a20f41a8809103b60e8c455867506ca08240f5815d12ca25b40f681e5013224f400e871d01fa18e4117809b0445013e0c788a90066173442d8057003222942af85ad07ce01cc44a8897101a19d407388a1009e2d240c4883d06a2070c0e981db115613e40f381ed12ca25b42298099133a18e40fc404f915200cc2e6885b003222940c78073112a04240e68135115500ce0d888a900e6225400c88a50abe063c2d683e7112e2034073831f1142216c5a48057107a06240e6803706a20b140ed88ab09f2079c0f6896d089a2b044ce401980e6225418f885b022203d403988951152170c0c783e7112e130c450801902ae013c03a80f700661574333866d0cde021c02180f9096a14c403d806b0e361c8c3fa86ff145620f419f8869066e2afc455406b8b62015c505806b037a2b6401b40879152170c51a8209031e16c402b8111096e03d444b880d0e821d0c36b86f50e1e1bfc50580bf133a2ed40de82a112be18cc31a8ad90caa32c401b844d0dbe0aac1fa84d1033501d6104868505b60dec396819d0e7a1d040de87150dae2b6405f8233006d013e42d88a9003208240c785b10222015c25b85c3076a013c342837b0e5a1d0439f86d70dea1fec05f83f50542113455e8654809f0ed400c8111098622840c7885b00ae12dc07a8073112a22a42e183e701ee00cc2b585850522031421588ab02d613e40524033831e216c00c85b10222130c4508073112a22a407a85c30aee0f9c44b81f5009e00dc06885f3170622ac33d84f90d321f9c3f989650e4a01ac02140198222130c450818f10b6015c0398895115212dc07a85c307ce225c40681b7055e07d41ee84a3006e047c45584f9003219ec07b808719c6259402180fd02a61fcc3f687f10dba1c5c3c287a11456042c41e8033076a0fbc24480750206114c0dd82610702089a019c073112a0cfc0db88a901ea170c0c783e7008a061430a86df024e1a4c33982bb006600bc0a383a103220b1c0b58180820713e408589650cf6015c5eb83ef0912040c229844f0cbe152c13083810d662a3c12081f882a722a408884c3031e0f9c08f88ab0cf6228456180f480331a1456180190fcd047e00682b081eb22a4060c0e51365022e342837b0e5a268435e404380e622540da80f5031e12f407b8897101a030437c8043013a073401b88a90146012645584f903c9010e4068897031e03d406086fb0f3e1bf437a86d70df21fa437b896d00ae086425e847f07ce2294021811f08a601242d888a9055e0f741f783b5052e097c2f988ab0cf613e434c404984320f9c02483dd055e022c104898b017e1acc2a6411f914a203444b818f01ea030437c89550dee1fd407b84bd00e622540bb811f077a042c65784eb019222aa08fc80d112e03dc07a818f01821bdc3fa88a502ee1be44aa86fb097a01cc44a811f02a611c454688ab06821a3c0b1411f86260c5c130801d05be0b741038251166e2d7c3628705023d05de06c80cb02a60c4c18b808b0cba080c131814d0a6a313a0a9c383046e098c63640c180ae12f4060810f176a03640658263062e061c18a40f581ee063c25e8073112a039433b831f0b56216c02b80f5107a035408786f90202044445241018f5225540398895031e12f444b880d07762f145aa8c79039a054c08088aa81eb063c0398895063e216c07280f511560444452815d013104464d988a88133063c02b84bd112e20340f281ed0df222a4088824f013205da07ac0f50191063e59f818e83cb16cc25e83bb12aa1ea45e281e483db015c2d984bd07762f6c1fa876712aa1ea45e2815282bb015c2d984bd0776225c40684eb0a02141441e8091000211341fa876712aa1ea45e28153173a05720f5c0570b6612f41dd8897101a1d940f383f509d61414226883d012200020f3c5b3097a0eec3c087a7021607960a98488814b16c41658a3b0cae18cc2268bdb07ea197c052876483c30b1401b4135832e1ebc3c48a63107a0d640ed4101806e0d5c07b84270d1e04d4080813b0dbd072e19e8036836b0c7c42d418f9136283c4544187980208da0bbc209062a022c16e8381070608dc1338b1c821319ec25c84f9039a04220b7c357006d008e239802282db0a2410b40238152008a08cc6850652061c08c415f80b224920acc177070603f40ac853502bd01ee0b6807a82d308ac35741538cbe11c40f0815c81af08dc12340a5841205a204ac00d0149011e0b78152806f063c0e581e5036a21dc06d8047012a224427c84bb111e124444080571096222c2e180d7195e2a2c1da8037037a0b0c50182970da617cc5774037911e06d443b81e5008e025444884911102212c44584bb01b6035c65783b509f2122c32f887d006e011206bc88f008e07940da88770922220402b82d301b612ec43e87810f16259439c86dd01ae0be44b0810f0382091c1c081f883cb221c4478491098626cc07341b580e62ca20c2c1f3052d04c6261847313c102560c781b5063e079c41d83590262216444581e51102212c44384c308e6039c2928095030a29020f3c1311116011c069831f10b22a1439b86ff064a22040f2c491111d04c618f81b50262) (q (ReplayFast.packedGroup 6 0x195c328842d02d601fc555805501a10166003831b0032016442e815e80b3004402ac4c313650046248801101ce0162008c31b00320c7c43780070922219425f82d301b6004443a80550e6e1cd439c878912b6297c5328c7909d620e432d865f021e0d6455d86af0be6058a02ac31b19f20062008c31b00322174003c0070b9601f433b400781820574012801902ca014c0b882d310ca21bc07280e702be093c0ab855f00c212c4256800f01f2030c091813f000e00440ff80710ce6028402a81cb14620dec07b405583c201540a5812d00ba0e2c00080a3065e042c297405583c2020c07e80670bde2c2402a86948143014c0af815d004a0064048811306ca28c2038c1e1037207642f085e701aa1044058865301420264038406180a6057c0ae8025003205942368669082601843c0891d0cf626420b8c0e502ba009400c805301ce057c06d816502e220a447f82d300ae12f412781570412307407c80fb096211b43348061123a19ec07088510122044c1b28143159e073c39e89550de206ac212820082e30394012801900a6039c0af884b004e093a0aec053092206fc18d80190182055c0ae817111fe009c057805882e305740df816501820c6c00c8abb094e1c744a3831b00320b4c0ab80af00b2036c17c415d837e0594060831b00322aec437886501ce057c06d815c82cb0c7c029416382ca199205bc359010207f43548c75016d01060e481dc807f028c030813b0d1a00fc0bc402781b62d3c02081d1004d05764ff819682a70ae414c817a825315543c08bae820f1f9424f809b8252026c1854105820a2e1204dc09b020d04ee345813a80eb10cc21b8498806f01d401b404f809e00da01fc03f006d008601080368283050401b40a3814600da0a6c195006d02f605e803680d301a401b414784aa077a09dc13b006d04d60e2803682530afc01b406180c200da08fc2550251046612a8c0882272fe401b4111856e00da087cb15006d042e5718036821309542f5410384aa2922080ca57006d03f64f3803681eb093401b406d80da00da078c24b006d037e1b0803681b309d401b40d584e200da065c273006d01be0378036817f189401b40b584aa07ea058c26f006d029613b8036813b186c01b409b83e200da04cc355006d024e1a48036811b0d6c01b4087869e00da040c68d193101de01e807310e6235c04080771275020606f85050c9a240c25e8057091602c423686f91456043c07280f90472055c258407b8f161ce403988d701a601dc4998a8500f300f4439407780ea00dc03b817f0c9a0c7c48181e310e501de03b864d120501de03a803701ca0c7c11c887300ae255a03ac00d13a5005602985f30bfa24ec035801510a901ae1ac8c750d521a2c3468b84802b17cc02985fd1276031407b82d50bfe17dc4778831007a21cc152872f0e6a0dec4b287470dae020400e8119002a09645d24067849200da02ac6190125013e30786231709012603c82b2807f18941ab82c508722c52016c617006d0086162833d0745005602980150636006200ac01500a601241048021047212dc101814d0c6615dc016801500a6089410f8207007e280c39787370fea1bfc3c4810f176a2584676830f01f6098c0af82110f7a31141de85b4804300b400a8225043e08241038a030e6e1bfc3888789009e239c49084bb0226043c5da8961047e03ec35f8263004223fa027c21f14061cd44ad87370f121bfc00a8053044a081c01f815f09762d7c089810f043633b45da896102fe03ec118822304c6158437183c50b021b2c2fb80668093036c0af402d81ca16ac33b402182160ef42a383ee802b16ac5bd4013816628cc01084ef0da61fb4397874712ca0b4c33d837b13d6252c50f84fd04b9002e00a800b00260eba002c4c3124e01cc46c831b0032036c0028171150e1be44a38cf8800b130c493807311b219d418d801901b6246402b8219098e12dc002802d039213ac27d8a0310ae24ec39b87350dfe1c4436b8a5b094e151c15783dd094a128c1f78b65076a02d414b400580322464493807311b200dc19e803310ae0124275808d000a064c1d1404990ae00dc16980db00e623644798cf90e5e1cdc4b286ff0f122584085824706ca2fe449d404381b610ec07d87828067036c19284fb0df22554650848f037a0ed40788590805b01cc46c88f300ae0c6c00c82d301b6072417c8ca10e6e1cf437c871d0f120c9408789610216215c1078247067e2b2c114401d85b60dec5134019912e20340398895031e22a400c88a5003a093c18f84b710b6015c01980e5169220f402180fd005a013c04e81cd06a20122027c3bb0b661cf43b3808106ee155c62c8076805b01cc44a88a9003a0c7c42d8033031e0064452824f01ca2d2441e8897101a03dc19f81db115619ec016404380e62254454801d063e216c019818f0032229412780e5169220f425b8897101a013c07b8043067e1cf4024c1db0091013e02b8a1f15fa1cf43a080d90196027437a81c307f6155a019c8a9003a093c26188a0803b0064454818f07ce007407388a0803b22a401985cd10b60064452804f039a0072027c18f0032229445480330b9a216c02b8188803b22a401985cd10b6006445281c303a6007406a8019114a063c25e88a90066173442d805707ce055c44b8675009e043c02a80f90c72) (ReplayFast.packedGroup 6 0xc013838d00aa074400282d300d6004c07b8009007e001c053809d002e171403e80f109d61a4c348803d00de2e12003c011000d00fe01380b101460444042808300ce024c0654007800a000c003808d007d004610c8003038e03d42618473010212745b88086800f000c0238007009a1334048806d01120b5c008849e802b0124001806902760052024c47f00730154002802501a20062018c13b016a1a3411580971709008e11b8c8e8003000403d8001004a0064002805500f200c411f40018002014a00dc69100b100463348475009d000601d8003004601940248021003600e400c800104f604ac025801101ed012e0138323010a00f41d140498082000c01d806b0046019402a838d03a206a43978735035a01fc4b2896d0dae16bc5678209148605b41c1805b00a20122011c0230083009400c4023807601c402b806100aa07440258073004603dc519837b033a1cbc39a86d30fea1b5c3f680bb02b5008e03880230036000c01380210076015402080050152031c053809d00ea00ac00b866900f9010600d8027004202a4023402380760154025807100ae034c0e882fd0e6a1b5c0ad822d04060a84397802b0082008c07b4041871a000c19181cb000a02a40d7800908e602bc106804100ba01d4099810480e7000c002893b02de01ca020c0b907360102043c08901b101d624c81d7180901ce0768b1f02d100e60018087003600e2023c8e500be011a02cc6690d26023a023c04d0942001c036809105190106033829e803f138402384ac802b02640674003804a000c02a80ab0031000e0018055003203140398005007601ec00a80590e6a256c00f8041035e03b408183b504d50046008805480e7000c02a801908fe001401d801500b201e439a895b003e01040d640038032035401d801901ae0b4c0398003018a027c02a80050142005414780c10d5e09ec33484c300e9035e00c8055000a0346068823f00f1035616985dd00a9024e0498332807f00fc5c24035899a157c23984df006a1e9c59640d1924a00c445440cf80861f6a062c00512750106020823f00e1030605086aa816b02d435486ab008608aa04dc01b004e0e8a037c06f0195017e175805e80ab0014499403980720154010810700ca0302046c09b00de013202ac039011a008402a40c18112013205ec119021207a204bc09f01321aba02fc05f01e2013c04b833a816f055c46e407580ea062a023c0470961001e0a48006811b023400340b581be001a058c18d000d01b60368006814f03a400340a38322001a050c525000d027e1ac8006813b038c003406f80de001a04dc523000d02662938006812f049c0034093827a001a048c125000d020626380a680ff00140a9407d85d602f201ec1e102e900c601e803080f3112c03c40698eb6025a02ec69100b9013e1758068805b00b4027407b82be025a03bc283047901c6002890280d700144184061800a23ba02fc093000d017607a81a480b3034c16440558936305c04d404d829e001a019c0050aee00cc003807b00ed012e0028cc48087144c003403f8a22001a01dc00500f100e60758006806700140358359010207f2013c099000d008607f800680370244003c855000b014c0028055000d00461bd8c3c800f001424880e6800b004418d801902be006c002800710a2212c013823f108d001e00d80050066001c18d801902be008442e885680430d0462440058066001c18d801902be0084062803910ba001401d4039863600640af800710ba0c6c00c80330042031418f891c804317cc01c80050042184c01dc64d120900862f980390636006418f891d0be600e40028033067e0c6c00c801102be186430480b70102009c11f8178800b057c18d801901b600cc19f80070022212c01081c914061cd436b84a7049e001462480b68043004418d80190066028c01089188073057c00384bb0636006406d801105a613e401d8021007219ec02b884b150604a46518043105207040e7873d0df21b044b080d680772ae41678a9c8073001c0af84f909760c6c00c80db00220b4c010867b150604a434c8ca303a207040e787e70fe61fb439e86f9105205643c28961048e0e04122402183c200cc19f831b0b8600b409a86570ca200840a68085070a10b423181a6806703dc003831b003200440af801b05a6036c25d8cf90e5e1cdc4b287470dfe1e24523837706f225845af8ced0446089c381825306f6287c19480fb0239006e003831b0032057c42e815f000e0c6c00c801b025e2c8c25d8011063e24743268905008200ca00dc31b0032034c0af801b007e006c003817f02be12ec18d812f01e6006406984fb00220c7c19180a3068209fc06280b515760b2421b8ca1013e033c39b817d0df200ec025804d0db21e24268811f021a00e409b8ced02ce0554090819f0d8500fe003817f097613ec008831b00320c7c07b82d30e2607dc54c872f0e6e197c01d8057009a014436c813902e6017c02c805d03c200fc0b7813b013a172c0a0865080bb2aec0a240598752068200dc00702fe057c25d831b0032034c27d80110aee170c01b861310d201040e482c9018a0e74650809f00361cbc39b80f70ca21be401d804d00a206dc55586d90f12043413c817319da0914107879480230c7c00384910022170c02c88750c26003443486a7073a))) (q (q (ReplayFast.packedGroup 4 0x3ec36081f9046e18e408a8022801725845ff800a802b0024003815708e6130c00f8b4d09350036004867b05a61cb41bd873d128e1c544ac82131466007419480dd019a1e4c0e08077022e046c29b808a8017114c0d1400980a600cc020800d002e0014015831f063619dc01c80370036006425b823f001200c40b084a3001600fc01a80630086034c27d82f70e6e1e2424783b5002a051c0d983af05de02f4017802901920d042728333010a0e6c1cc80ac8087010400b800d003600cc11f8009063e00c4005809f00861aaa020c053063600fc06280170362217400c403f800a00cc492403d81de0292007c4b10186003a019c01716f500060198000806f00dc000402d805a000201cc281000100d604a8000801b00340004031855e0002015c1b70001006e0ea8000802f07cc0004015808a0002009c151000100461e880008013060c00040078c9a0002001c58f0003012403d80250032014c0018005007600040b78009163e04ec5c24001800e000402a81d101660312004c053000602fc2908100800f014c030800700060054050810f0061001e01d80c50072001c020805503a2000400182d300d6004c07b80050012031c053809d0056005c03885c500be1334275801a801301540e8820905a616bc2618035016d001e02080010072) (ReplayFast.packedGroup 2 0x6f401e8002800b002400c8001006e0314002803b000e23bc4188157015230442398131027e003c5a6849b00220084009800d01ed002e00380708003005400c8005000e01ec01d89030976036c00080c509f2002c00480190002031433d803b000a001c481805701b623bc41882d304120b0c60e81cf0382)) (q (ReplayFast.packedGroup 1 0x2c00080050012006403d80db097a00dc062803b00ae001c0ab80e505a6082460e80f9096612c409f81230cda11b4016811101c2026c01383650286) (ReplayFast.packedGroup 0 0x14c01280090016006401d805712ae))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h27 h30 h43 h56 h58 h60 h63 h64 h92 h107 h122 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3897,(R u1 Z17 1),(R u1 Z17 1)⟩,Z916,Z1868,Z2773⟩,⟨⟨(R u71 Z322 71),Z4005,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1141 7),Z2122,(R u57 Z3112 57)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4109,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u92 Z1316 92),Z2346,Z3439⟩,⟨Z774,(R u63 (R u27 Z1571 27) 63),(R Z2566 u58 58),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z976,(R u37 Z1907 37),Z2797⟩,⟨⟨(R u71 Z364 71),Z4025,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,(R Z2169 u122 122),Z3192⟩,⟨⟨(R Z625 u5 5),Z4134,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2372,Z3512⟩,⟨(R u1 Z814 1),(R u92 Z1649 92),(R Z2641 u123 123),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1030,(R u37 (R u7 Z1973 7) 37),Z2839⟩,⟨⟨(R u65 Z424 65),(R Z4061 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1221,(R u107 Z2250 107),Z3319⟩,⟨Z685,Z1530,Z2437,Z3577⟩,⟨Z866,Z1729,(R u124 Z2682 124),Z3801⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z1105,Z2055,(R u57 Z2927 57)⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z3359⟩,⟨(R u71 Z733 71),Z1546,(R u57 Z2493 57),Z3645⟩,⟨Z892,(R Z1791 u43 43),(R u101 Z2732 101),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z926 27),(R u37 Z1883 37),Z2781⟩,⟨⟨(R u71 Z331 71),Z4010,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),(R Z2138 u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z555 12),Z4115,(R u12 Z555 12),(R u12 Z555 12)⟩,(R u92 Z1328 92),Z2356,Z3449⟩,⟨Z778,(R (R Z1604 u91 91) u127 127),(R Z2588 u122 122),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z991 u28 28),(R u37 Z1913 37),Z2801⟩,⟨⟨(R u71 Z369 71),(R Z4030 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1193,(R u107 Z2205 107),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z644,Z4147,Z644,Z644⟩,(R Z1470 u30 30),Z2376,Z3524⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),Z2889⟩,⟨⟨(R u12 Z443 12),Z4067,(R u12 Z443 12),(R u12 Z443 12)⟩,Z1226,Z2260,Z3324⟩,⟨Z701,Z1534,(R Z2456 u64 64),Z3591⟩,⟨Z875,Z1749,(R u124 Z2688 124),Z3820⟩⟩,⟨⟨⟨Z284,Z3989,Z284,Z284⟩,Z1112,Z2059,(R u121 Z2940 121)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,(R u121 Z1271 121),Z2325,Z3385⟩,⟨(R u71 Z742 71),Z1556,(R u121 Z2516 121),Z3654⟩,⟨Z901,Z1822,(R u101 Z2740 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u101 Z1892 101),Z2788⟩,⟨⟨(R u7 Z339 7),Z4015,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),Z2144,(R u121 Z3149 121)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4121,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2362,Z3467⟩,⟨Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2593 u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3931 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z996 u28 28),(R u101 Z1936 101),Z2805⟩,⟨⟨(R u1 Z389 1),Z4052,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1205 u56 56),(R (R u107 Z2220 107) u123 123),(R u63 Z3226 63)⟩,⟨⟨Z659,Z4153,Z659,Z659⟩,Z1489,Z2382,Z3564⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2657,Z3783⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3974,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1072 u69 69),Z2026,(R Z2907 u128 128)⟩,⟨⟨(R u12 Z451 12),Z4072,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1235,Z2276,Z3331⟩,⟨Z705,Z1538,Z2463,Z3615⟩,⟨Z879,Z1755,Z2700,Z3824⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3994,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨(R Z488 u76 76),(R Z4096 u56 56),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1288,Z2335,Z3395⟩,⟨Z758,(R u63 (R u27 Z1560 27) 63),(R u121 Z2529 121),Z3663⟩,⟨Z907,Z1842,Z2748,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,Z970,(R u101 Z1901 101),Z2793⟩,⟨⟨(R u7 Z343 7),Z4021,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R Z2164 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z605,(R Z4125 u56 56),Z605,Z605⟩,(R u92 Z1431 92),Z2368,Z3488⟩,⟨(R Z807 u76 76),(R u92 Z1637 92),(R Z2618 u59 59),Z3757⟩⟩,⟨⟨⟨Z87,Z3960,Z87,Z87⟩,Z1023,(R u101 Z1940 101),(R u63 Z2824 63)⟩,⟨⟨Z410,Z4056,Z410,Z410⟩,Z1212,Z2234,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4160,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1497,(R u107 Z2409 107),Z3570⟩,⟨(R u65 Z856 65),Z1724,(R u124 Z2675 124),Z3789⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,Z1080,Z2049,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z455 12),Z4077,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u57 Z1245 57),(R u37 Z2294 37),Z3337⟩,⟨(R u7 Z720 7),Z1542,(R Z2486 u128 128),Z3619⟩,⟨Z883,Z1761,(R u37 Z2712 37),Z3835⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R u121 (R u107 Z2102 107) 121),Z3105⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3433⟩,⟨Z768,(R u27 Z1565 27),Z2553,Z3670⟩,⟨Z911,Z1855,Z2762,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1869,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1145 7),Z2124,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u12 Z547 12),(R Z4110 u56 56),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u92 Z1317 92),Z2347,Z3443⟩,⟨(R u12 Z775 12),(R u63 (R u27 Z1572 27) 63),(R Z2567 u58 58),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,Z977,(R u37 Z1908 37),Z2798⟩,⟨⟨(R u71 Z365 71),Z4027,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1183,(R u107 Z2198 107),Z3193⟩,⟨⟨Z628,Z4135,Z628,Z628⟩,Z1447,Z2373,Z3514⟩,⟨(R u1 Z817 1),(R Z1656 u128 128),(R Z2642 u123 123),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u37 (R u7 Z1974 7) 37),(R Z2853 u127 127)⟩,⟨⟨(R u65 Z427 65),Z4063,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1222,(R u124 (R u107 Z2252 107) 124),Z3321⟩,⟨Z689,Z1531,Z2439,Z3578⟩,⟨Z868,Z1730,(R u124 Z2684 124),Z3813⟩⟩,⟨⟨⟨Z264,Z3986,Z264,Z264⟩,Z1106,Z2056,(R u57 Z2928 57)⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,(R u57 Z1254 57),(R u101 Z2310 101),Z3373⟩,⟨(R u71 Z736 71),Z1547,(R u57 Z2497 57),Z3651⟩,⟨Z895,(R u107 Z1799 107),(R u101 Z2734 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z928 27),(R u37 (R Z1888 u5 5) 37),Z2783⟩,⟨⟨(R u71 Z332 71),Z4011,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),(R Z2140 u58 58),(R u121 Z3136 121)⟩,⟨⟨(R u12 Z557 12),Z4118,(R u12 Z557 12),(R u12 Z557 12)⟩,(R Z1339 u122 122),Z2358,Z3452⟩,⟨Z782,(R (R Z1605 u91 91) u127 127),(R Z2589 u122 122),Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3928,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z992 u28 28),(R u101 Z1932 101),Z2802⟩,⟨⟨(R u71 Z370 71),Z4032,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1194,(R u107 Z2214 107),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4148,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2377,Z3528⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1678 1) 37),Z2647,Z3778⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,Z1054,(R u101 (R u71 Z2000 71) 101),Z2897⟩,⟨⟨(R u12 Z444 12),Z4068,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1228,(R u124 Z2261 124),Z3325⟩,⟨Z702,Z1535,(R Z2458 u64 64),Z3596⟩,⟨Z876,Z1750,(R u124 Z2690 124),Z3821⟩⟩,⟨⟨⟨Z287,Z3990,Z287,Z287⟩,Z1121,Z2061,(R u121 Z2941 121)⟩,⟨⟨Z485,Z4093,Z485,Z485⟩,(R u121 Z1279 121),Z2329,Z3386⟩,⟨(R u71 Z745 71),(R u63 Z1557 63),(R u121 Z2519 121),Z3656⟩,⟨Z903,Z1830,(R u101 Z2742 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z964 u91 91),(R u101 Z1895 101),Z2790⟩,⟨⟨(R u7 Z340 7),Z4018,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2152,(R u121 Z3150 121)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4122,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2365,Z3469⟩,⟨Z800,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2594,Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3932 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1001 92),(R u101 Z1937 101),Z2806⟩,⟨⟨(R u1 Z392 1),Z4053,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1206 u56 56),(R (R u107 Z2221 107) u123 123),(R u63 Z3231 63)⟩,⟨⟨Z665,(R Z4154 u56 56),Z665,Z665⟩,Z1494,(R u63 Z2385 63),Z3566⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),Z2663,Z3784⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3975,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1075 u69 69),Z2029,(R Z2909 u128 128)⟩,⟨⟨(R u12 Z452 12),Z4073,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2278 37),Z3333⟩,⟨(R u7 Z713 7),Z1539,(R Z2482 u128 128),Z3616⟩,⟨Z880,Z1756,(R u37 Z2703 37),Z3825⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3995 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1126,(R u121 (R u107 Z2093 107) 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z489 u76 76),Z4099,(R Z489 u76 76),(R Z489 u76 76)⟩,(R (R Z1309 u28 28) u30 30),Z2336,Z3397⟩,⟨(R u12 Z759 12),(R u63 Z1562 63),(R u121 Z2532 121),Z3665⟩,⟨Z908,Z1843,Z2753,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u101 (R Z1904 u69 69) 101),Z2794⟩,⟨⟨(R u7 Z344 7),Z4022,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R Z2166 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z609,Z4128,Z609,Z609⟩,(R u124 (R u92 Z1433 92) 124),Z2369,Z3508⟩,⟨(R Z809 u76 76),(R u92 Z1638 92),(R Z2619 u59 59),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z415 65),Z4058,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1217,(R u12 Z2236 12),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z679,(R Z4163 u56 56),Z679,Z679⟩,Z1498,(R u107 Z2415 107),Z3572⟩,⟨Z859,Z1726,(R u124 Z2678 124),Z3792⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3981,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1083,Z2051,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z456 12),Z4079,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2296 37),Z3338⟩,⟨(R u7 Z722 7),Z1543,(R Z2487 u128 128),Z3620⟩,⟨Z884,Z1763,(R u37 Z2716 37),Z3837⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R u121 (R u107 Z2106 107) 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4105,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R (R Z1313 u30 30) u58 58),Z2342,Z3434⟩,⟨(R u12 Z769 12),(R u63 (R u27 Z1566 27) 63),(R Z2562 u58 58),Z3689⟩,⟨Z912,Z1865,Z2770,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z919 27),Z1870,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1146 7),Z2126,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u12 Z548 12),Z4112,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u92 Z1325 92),Z2348,Z3445⟩,⟨(R u12 Z776 12),Z1581,Z2573,Z3710⟩⟩,⟨⟨⟨Z61,Z3925,Z61,Z61⟩,Z980,(R u37 Z1910 37),Z2799⟩,⟨⟨(R u71 Z366 71),Z4028,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1184,(R u107 Z2201 107),Z3204⟩,⟨⟨Z631,(R Z4136 u56 56),Z631,Z631⟩,(R Z1468 u30 30),Z2374,Z3515⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R Z2856 u127 127)⟩,⟨⟨Z436,Z4065,Z436,Z436⟩,Z1223,(R u124 (R u107 Z2255 107) 124),Z3322⟩,⟨Z690,Z1532,Z2444,Z3579⟩,⟨Z869,Z1732,Z2686,Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3987,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1108,Z2057,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3382⟩,⟨(R u71 Z739 71),Z1553,(R u57 Z2499 57),Z3652⟩,⟨Z897,Z1814,(R u101 Z2736 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z932 27),(R u101 Z1889 101),Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4012,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R Z2141 u58 58),(R u121 Z3137 121)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4119,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u27 Z1355 27),Z2359,Z3456⟩,⟨Z787,Z1606,(R Z2591 u122 122),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z994 u28 28),(R u101 Z1933 101),Z2803⟩,⟨⟨Z386,Z4050,Z386,Z386⟩,Z1196,(R (R u107 Z2217 107) u123 123),(R Z3209 u122 122)⟩,⟨⟨(R Z651 u69 69),(R Z4149 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2379,Z3550⟩,⟨Z833,(R u101 (R u65 Z1692 65) 101),Z2650,Z3780⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3971,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1058,Z2011,Z2898⟩,⟨⟨Z446,Z4069,Z446,Z446⟩,Z1231,(R u124 Z2263 124),Z3327⟩,⟨Z703,Z1536,(R Z2460 u64 64),Z3613⟩,⟨Z877,Z1752,(R u124 Z2691 124),Z3822⟩⟩,⟨⟨⟨Z290,Z3992,Z290,Z290⟩,Z1123,Z2064,(R u121 Z2942 121)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,(R u121 Z1280 121),Z2330,Z3388⟩,⟨(R u71 Z746 71),(R u27 Z1558 27),(R u121 Z2523 121),Z3658⟩,⟨Z904,Z1831,(R u101 Z2745 101),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3909,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z967 u91 91),(R u101 Z1896 101),Z2791⟩,⟨⟨(R u7 Z341 7),Z4019,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),Z2154,(R Z3155 u127 127)⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2366,Z3477⟩,⟨Z804,(R (R Z1631 u28 28) u64 64),(R Z2615 u59 59),Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1007 92),(R u101 Z1938 101),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z398 1),Z4054,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1209,(R (R u107 Z2222 107) u123 123),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4156,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1495,(R u63 Z2392 63),Z3568⟩,⟨(R u65 Z847 65),Z1712,(R (R Z2668 u56 56) u60 60),Z3786⟩⟩,⟨⟨⟨Z160,(R Z3976 u56 56),Z160,Z160⟩,Z1076,(R Z2034 u56 56),(R Z2910 u128 128)⟩,⟨⟨(R u12 Z453 12),Z4074,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3334⟩,⟨(R u7 Z716 7),Z1540,(R Z2484 u128 128),Z3617⟩,⟨Z881,Z1758,(R u37 Z2706 37),Z3830⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3997,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1127,(R u121 Z2096 121),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z490 u76 76),Z4100,(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3401⟩,⟨(R u12 Z764 12),(R u63 Z1563 63),Z2537,Z3666⟩,⟨Z909,Z1844,Z2758,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,Z1905,Z2795⟩,⟨⟨Z360,Z4023,Z360,Z360⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4129,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u92 Z1435 92) 124),Z2370,Z3509⟩,⟨(R Z810 u76 76),(R u92 Z1643 92),(R Z2620 u59 59),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1027,(R u37 (R u7 Z1962 7) 37),Z2833⟩,⟨⟨(R u65 Z418 65),Z4059,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1219,(R u12 Z2238 12),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z680,Z1528,(R Z2432 u127 127),Z3574⟩,⟨Z864,Z1727,Z2680,Z3793⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3983,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1092,Z2053,(R u57 Z2925 57)⟩,⟨⟨Z457,Z4080,Z457,Z457⟩,(R u57 (R u27 Z1250 27) 57),Z2299,Z3339⟩,⟨(R u7 Z723 7),Z1544,Z2488,Z3632⟩,⟨Z887,Z1765,Z2722,Z3841⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R u121 Z2109 121),(R u57 Z3110 57)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4107,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2343,Z3436⟩,⟨(R u12 Z770 12),(R u63 Z1568 63),(R Z2563 u58 58),Z3690⟩,⟨Z913,Z1866,Z2771,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z922 27),(R u37 Z1874 37),Z2780⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2135,(R u57 Z3123 57)⟩,⟨⟨(R u12 Z553 12),Z4114,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u92 Z1326 92),Z2353,Z3446⟩,⟨(R u12 Z777 12),Z1582,Z2580,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u37 Z1912 37),Z2800⟩,⟨⟨(R u71 Z368 71),Z4029,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,(R u107 Z2203 107),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z635,Z4138,Z635,Z635⟩,(R Z1469 u30 30),Z2375,Z3519⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1997 71) 101),(R Z2858 u127 127)⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,Z1224,(R u124 (R u107 Z2257 107) 124),Z3323⟩,⟨Z699,Z1533,Z2450,Z3589⟩,⟨Z873,Z1735,(R u124 Z2687 124),Z3817⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3988,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1109,Z2058,(R u121 Z2939 121)⟩,⟨⟨Z483,Z4091,Z483,Z483⟩,(R u121 Z1270 121),(R u101 Z2317 101),Z3384⟩,⟨(R u71 Z740 71),(R u27 Z1554 27),(R u57 Z2503 57),Z3653⟩,⟨Z899,Z1818,(R u101 Z2738 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u101 Z1891 101),Z2786⟩,⟨⟨Z334,(R Z4013 u56 56),Z334,Z334⟩,(R u71 Z1163 71),(R Z2143 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4120,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R u27 Z1358 27),Z2361,Z3463⟩,⟨Z794,(R (R Z1627 u28 28) u30 30),(R Z2592 u122 122),Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z995 u28 28),(R u101 Z1934 101),Z2804⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,Z1199,(R (R u107 Z2219 107) u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z652,Z4151,Z652,Z652⟩,Z1488,Z2380,Z3563⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2651,Z3782⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3973,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1064,Z2022,(R Z2906 u128 128)⟩,⟨⟨Z450,Z4070,Z450,Z450⟩,Z1233,(R u124 Z2266 124),Z3328⟩,⟨Z704,Z1537,(R Z2461 u64 64),Z3614⟩,⟨Z878,Z1753,(R u124 Z2693 124),Z3823⟩⟩,⟨⟨⟨Z293,Z3993,Z293,Z293⟩,Z1124,(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨(R Z487 u76 76),(R Z4095 u56 56),(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1282 u91 91),Z2332,Z3390⟩,⟨(R u71 Z749 71),(R u27 Z1559 27),(R u121 Z2525 121),Z3660⟩,⟨Z905,Z1840,(R u101 Z2746 101),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z968 u91 91),(R u101 Z1898 101),Z2792⟩,⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),Z2161,Z3158⟩,⟨⟨Z602,(R Z4124 u56 56),Z602,Z602⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2367,Z3483⟩,⟨(R Z805 u76 76),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2616 u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1011 92),(R u101 Z1939 101),(R u63 Z2821 63)⟩,⟨⟨(R u1 Z405 1),Z4055,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1210,Z2223,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z675 u30 30),(R Z4158 u56 56),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1496,(R Z2404 u43 43),Z3569⟩,⟨(R u65 Z849 65),Z1723,Z2674,Z3787⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3978,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1077,(R Z2035 u56 56),(R Z2911 u128 128)⟩,⟨⟨(R u12 Z454 12),(R Z4075 u56 56),(R u12 Z454 12),(R u12 Z454 12)⟩,(R u57 Z1244 57),(R u37 Z2291 37),Z3335⟩,⟨(R u7 Z719 7),Z1541,(R Z2485 u128 128),Z3618⟩,⟨Z882,Z1760,(R u37 Z2710 37),Z3833⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3999,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1128,(R u121 Z2100 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z492 u76 76),Z4103,(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2340,Z3432⟩,⟨(R u12 Z765 12),(R u27 Z1564 27),Z2541,Z3668⟩,⟨Z910,Z1847,Z2760,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3920,(R u1 Z42 1),(R u1 Z42 1)⟩,Z974,(R u37 Z1906 37),Z2796⟩,⟨⟨(R u71 Z362 71),Z4024,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1177,(R Z2168 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z624 u5 5),Z4133,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u124 (R u92 Z1438 92) 124),Z2371,Z3510⟩,⟨Z811,(R u92 Z1644 92),Z2626,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,(R u37 (R u7 Z1971 7) 37),Z2836⟩,⟨⟨(R u65 Z422 65),Z4060,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1220,(R u12 Z2241 12),Z3317⟩,⟨Z683,Z1529,Z2435,Z3575⟩,⟨Z865,Z1728,(R u124 Z2681 124),Z3794⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,(R Z1098 u30 30),Z2054,(R u57 Z2926 57)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3351⟩,⟨Z728,Z1545,(R u57 Z2490 57),Z3644⟩,⟨Z891,(R Z1787 u43 43),(R u101 Z2729 101),Z3854⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u107 Z532 107),Z4108,(R u107 Z532 107),(R u107 Z532 107)⟩,(R u92 Z1315 92),Z2345,Z3437⟩,⟨(R u12 Z771 12),(R u63 Z1569 63),(R Z2565 u58 58),Z3696⟩,⟨Z914,Z1867,Z2772,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
