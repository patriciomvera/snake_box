import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 647245) (lf 7315693645)) (node (node (lf 1433735) (lf 117661166649416) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 14430150867) (lf 17114783927)) (node (lf 118207768879251) (lf 135802505322663) (lf 6510321749) (lf 3162383)) (node (lf 12819095703) (lf 141300197744817) (lf 7181492323) (lf 3211631))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 11879637129) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 14026940557) (lf 17047347326) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 52232641470487) (lf 16846119099)) (node (lf 10268893321) (lf 1126004372998078618) (lf 1008927827197264028) (lf 3178789)) (node (lf 35736342700049) (lf 55531042054213) (lf 1062977070778040516) (lf 13422878792))) (node (node (node (lf 9731907717) (lf 13087752250) (lf 9731907717) (lf 9731907717)) (lf 129205167055019) (lf 8707854109071898083468) (lf 16040730801)) (node (lf 10403111059) (lf 3691421747) (lf 123709622509769) (lf 141304358887647)) (node (lf 120409073885339) (lf 69823216705591) (lf 123710025162911) (lf 3211583)) (node (lf 123705863938193) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 109961363914776))) (node (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 130304007577741) (lf 14027432137) (lf 811059)) (node (lf 14295670941) (lf 434226) (lf 6376087635) (lf 17248821441)) (node (lf 2214846487) (lf 140200686117023) (lf 123710025212113) (lf 3178833)) (node (lf 55528357404707) (lf 44535120437257) (lf 1908965) (lf 10469629980)))) (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 876635) (lf 15906726117)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 14430134419) (lf 2056315)) (node (lf 100615985488019) (lf 1107986125593821334) (lf 6241820749) (lf 3293455)) (node (lf 1318945) (lf 140750441922736) (lf 15772475619) (lf 3342703))) (node (node (node (lf 1613957) (lf 105565330604086) (lf 1613957) (lf 1613957)) (lf 127555161342116) (lf 6241755205) (lf 16040943791)) (node (node (lf 11879587985) (lf 126458065109076) (lf 11879587985) (lf 11879587985)) (lf 12953460911) (lf 51682885550102) (lf 999532)) (node (lf 119307280507017) (lf 1564735) (lf 69825498701911) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 11953868503918762827780) (lf 1062975421309026468) (lf 14362402902))) (node (node (node (lf 13490004101) (lf 116560715481146) (lf 13490004101) (lf 13490004101)) (lf 59926672416811) (lf 778319) (lf 17248886961)) (node (lf 14295441555) (lf 3959873587) (lf 123709622493337) (lf 140204578824383)) (node (lf 981871590655615122) (lf 69823216672799) (lf 140202699579551) (lf 3350935)) (node (lf 123708011454617) (lf 1630279) (lf 1908841) (lf 117657945423896))) (node (node (node (lf 918828892453707908) (lf 13423370312) (lf 918828892453707908) (lf 918828892453707908)) (lf 1062946280693907596) (lf 15101206729) (lf 2023651)) (node (lf 954862087250788484) (lf 12148162724) (lf 14967070931) (lf 3195139)) (node (lf 6375596059) (lf 140200551866543) (lf 141302345490641) (lf 3178845)) (node (lf 55528357404677) (lf 468418346611163144) (lf 7449976939) (lf 123155772080156)))) (node (node (node (node (lf 106662426886276) (lf 105565196386356) (lf 106662426886276) (lf 106662426886276)) (lf 12282355879) (lf 1794253) (lf 15906676909)) (node (node (lf 3288473609) (lf 14362992726) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 6174711890) (lf 1007675)) (node (lf 6715326495144419672198) (lf 549473243359494186) (lf 123709890978005) (lf 3277079)) (node (lf 53328528793625) (lf 140750441808032) (lf 59930430971941) (lf 10201653272))) (node (node (node (lf 1368199) (lf 13893025846) (lf 1368199) (lf 1368199)) (lf 127555161325704) (lf 14832771277) (lf 140203773485287)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 8191327264458147414166) (lf 2089087)) (node (lf 32437673631771) (lf 69823350956091) (lf 69825364418591) (lf 3195179)) (node (lf 123705863954589) (lf 125907840344261) (lf 495453140528414790) (lf 17046757502))) (node (node (node (lf 13490135177) (lf 126456320278586) (lf 13490135177) (lf 13490135177)) (lf 486415151055323172) (lf 1827023) (lf 1071986469257216176)) (node (lf 10537345157) (lf 12282405043) (lf 1008925627905638552) (lf 9445881521099734106302)) (node (lf 10805813403) (lf 106115691405495) (lf 1843297) (lf 3211591)) (node (lf 2617548835) (lf 1468229559387799623) (lf 7047258185) (lf 139648178307096))) (node (node (node (lf 647199) (lf 14362894422) (lf 647199) (lf 647199)) (lf 3288719399) (lf 8265082710607389065360) (lf 2056403)) (node (lf 30238650343447) (lf 34638307581975) (lf 9224371956933029675162) (lf 3285391)) (node (lf 3468267126628559306774) (lf 7084410014100092207262) (lf 9445746397716005191840) (lf 3162463)) (node (lf 12148121765) (lf 119311039013061) (lf 16040960235) (lf 98967589650476)))) (node (node (node (node (lf 2483134469) (lf 13893009460) (lf 2483134469) (lf 2483134469)) (lf 1035927981531652230) (lf 1794243) (lf 1957999)) (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 14564368581) (lf 17114816747)) (node (lf 1677901832) (lf 102816351084699) (lf 123709890928797) (lf 3326235)) (node (lf 53328528777241) (lf 1859779) (lf 468429893160960036) (lf 12214919222))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609451) (lf 13758931085) (lf 16040960177)) (node (node (lf 1237139) (lf 139653010145376) (lf 1237139) (lf 1237139)) (lf 1581233) (lf 9076798001593970114710) (lf 69827176546398)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 123710025195735) (lf 3178801)) (node (lf 88521223381137) (lf 125907571875973) (lf 495452590436827174) (lf 100065759117336))) (node (node (node (lf 95117487743109) (lf 12885549120) (lf 95117487743109) (lf 95117487743109)) (lf 97318390292621) (lf 53331750395921) (lf 1007715)) (node (lf 14295441541) (lf 12282388627) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 14832345229) (lf 106115691372719) (lf 53332622934048) (lf 3244363)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 15638257865) (lf 102265050841116))) (node (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 5704933395) (lf 1728691)) (node (lf 10256632915856673923090) (lf 34088551759894) (lf 53332555816989) (lf 3178761)) (node (lf 14966595743) (lf 4362584112) (lf 1859683) (lf 3318163)) (node (lf 15369412773) (lf 8560226109437932765320) (lf 9224444023324234498218) (lf 13087637548))))) (node (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (lf 125906229436549) (lf 745549) (lf 7315693613)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 14698586323) (lf 16577781975)) (node (lf 100615985504407) (lf 855784546461073558) (lf 53332555767837) (lf 3211535)) (node (lf 14966579351) (lf 141300197744801) (lf 6913024035) (lf 3244399))) (node (node (node (lf 1155205) (lf 126455917625396) (lf 1155205) (lf 1155205)) (lf 11879620745) (lf 5436448837) (lf 13503584176538449985582)) (node (node (lf 10805715081) (lf 117661971955796) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 51682885648454) (lf 1144052309766652090)) (node (lf 14563877015) (lf 1126004372998013082) (lf 1826911) (lf 3227941)) (node (lf 53328528744465) (lf 46734143692805) (lf 1062977070778040484) (lf 1105999))) (node (node (node (lf 110510650499205) (lf 109963645616186) (lf 110510650499205) (lf 110510650499205)) (lf 128654538801323) (lf 1695823) (lf 17248919761)) (node (lf 12013756563) (lf 3959857203) (lf 123709622509721) (lf 141304358887615)) (node (lf 120407194820755) (lf 69823216705583) (lf 140202833862815) (lf 3244351)) (node (lf 123708011454621) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 10201194520))) (node (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (lf 792728653582860428) (lf 15101206733) (lf 679987)) (node (lf 14295670917) (lf 3557179428) (lf 8255168603) (lf 141304291655872)) (node (lf 4228128799) (lf 105015911309487) (lf 141302345490653) (lf 3342673)) (node (lf 55528894275619) (lf 468418346611163204) (lf 15638241481) (lf 13892812828)))) (node (node (node (node (lf 1597573) (lf 139649520484396) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 1486246157188972620) (lf 15906726061)) (node (node (lf 2214731789) (lf 14227767375) (lf 2214731789) (lf 2214731789)) (lf 16040452267) (lf 14698569875) (lf 1040507)) (node (lf 118208171532435) (lf 1107989974220062870) (lf 6241820701) (lf 3326223)) (node (lf 18144022470681) (lf 140750441922720) (lf 1053968771944571074) (lf 3252619))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 1044931881714614408) (lf 7315497029) (lf 17114718439)) (node (node (lf 14027071633) (lf 139652204838996) (lf 14027071633) (lf 14027071633)) (lf 12953460909) (lf 122610110881991) (lf 999516)) (node (lf 10805780617) (lf 35738356244535) (lf 53332690001951) (lf 3227943)) (node (lf 87046201075363972919820304) (lf 11953940561512800755716) (lf 1062977070777794724) (lf 15033491552))) (node (node (node (lf 10268844169) (lf 117660227125306) (lf 10268844169) (lf 10268844169)) (lf 59926403964965) (lf 909391) (lf 15638077617)) (node (lf 12147990675) (lf 3691405347) (lf 119311307448473) (lf 140204578693311)) (node (lf 981886983952621714) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 3178821)) (node (lf 123708011454609) (lf 56630687899719) (lf 7047274597) (lf 123155503644696))) (node (node (node (lf 253969) (lf 1597519) (lf 253969) (lf 253969)) (lf 1062946280693858444) (lf 123709085524113) (lf 2023635)) (node (lf 1237015) (lf 1499191) (lf 16846151899) (lf 3227907)) (node (lf 4228112407) (lf 140200551866527) (lf 123710025113761) (lf 3244381)) (node (lf 55528894275589) (lf 468418346611146760) (lf 7315742819) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 15503581351) (lf 1925325) (lf 15906480301)) (node (node (lf 5435957257) (lf 15033172047) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 5704925252) (lf 8523833451)) (node (lf 7895918115861830975622) (lf 549473243359494170) (lf 123709890977949) (lf 3326231)) (node (lf 53330676293663) (lf 1614019) (lf 59930162274341) (lf 10470088732))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 15906513101) (lf 140203773452463)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 9076798002144061571222) (lf 69827243663423)) (node (lf 50031738724379) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3260715)) (node (lf 106113677910169) (lf 112713432342661) (lf 495453140528414758) (lf 85772107743256))) (node (node (node (lf 7379382255801213173892) (lf 139650460008506) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 486415151055323148) (lf 1958095) (lf 1153052362329948336)) (node (lf 12147990681) (lf 12550840499) (lf 977398781112287384) (lf 9445881521099733975230)) (node (lf 88521223397517) (lf 106115691405487) (lf 53332690051153) (lf 3227975)) (node (lf 3422855203) (lf 127008023060679) (lf 15638257893) (lf 94568469331996))) (node (node (node (lf 647215) (lf 15033983072) (lf 647215) (lf 647215)) (lf 4228259887) (lf 1728595) (lf 2056371)) (node (lf 47830836387863) (lf 34088551858214) (lf 1810525) (lf 3293443)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 9445746397716005126304) (lf 3211615)) (node (lf 11611185285) (lf 128107668906121) (lf 15906726059) (lf 100067101294636)))) (node (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 11879637157) (lf 1925315) (lf 69826438324327)) (node (node (lf 2951695242168969035784) (lf 15435874383) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1369129474381430828) (lf 14832804037) (lf 17114816731)) (node (lf 17593863946248) (lf 138001260044443) (lf 123709890863261) (lf 3178785)) (node (lf 35736342732817) (lf 1613893) (lf 486445941139210276) (lf 12483354682))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318601250) (lf 15906611405) (lf 16040927441)) (node (node (lf 1269907) (lf 126459138850916) (lf 1269907) (lf 1269907)) (lf 1450129) (lf 123709622509781) (lf 69827176546366)) (node (lf 87421711769747) (lf 69823350956063) (lf 140202833862875) (lf 3244337)) (node (lf 106113677893785) (lf 125908377247941) (lf 131407143297191) (lf 102264782405656))) (node (node (node (lf 112709673787525) (lf 13893107776) (lf 112709673787525) (lf 112709673787525)) (lf 95119232770189) (lf 53331750363153) (lf 1007699)) (node (lf 14295670937) (lf 12550824083) (lf 6241869907) (lf 17249067233)) (node (lf 990879889489084556) (lf 106115691372703) (lf 436900847076114464) (lf 3260747)) (node (lf 3615787041520735256611) (lf 1646665) (lf 1908967) (lf 105563585773596))) (node (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 6107619411) (lf 1126035161941164210)) (node (lf 10256777031044749778962) (lf 105015642841255) (lf 6241869909) (lf 3326217)) (node (lf 10671579287) (lf 4362584096) (lf 6913040483) (lf 3342687)) (node (lf 15369281669) (lf 8560262138234951729288) (lf 1941613) (lf 109962706092076))))) (node (node (node (node (node (lf 141839281831940) (lf 123156845821996) (lf 141839281831940) (lf 141839281831940)) (lf 1026919682631049348) (lf 745551) (lf 7315497005)) (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 14295916691) (lf 16577781943)) (node (lf 118208171548823) (lf 1107989974220161190) (lf 6510321741) (lf 3244303)) (node (lf 14966841503) (lf 141300197630113) (lf 15504023779) (lf 3285391))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (lf 15637815461) (lf 6241787981) (lf 16040943847)) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 51682885648406) (lf 8255283293)) (node (lf 88520954929289) (lf 1126002723126591642) (lf 53332690034775) (lf 3309861)) (node (lf 53330676293657) (lf 55530236715013) (lf 8707908163813707907236) (lf 1695879))) (node (node (node (lf 10268778629) (lf 12482895930) (lf 10268778629) (lf 10268778629)) (lf 128655344124075) (lf 663631) (lf 17248919729)) (node (lf 10537345171) (lf 3557187619) (lf 119311441666201) (lf 141304358756543)) (node (lf 120409073901723) (lf 69823216705567) (lf 140202699612375) (lf 3277119)) (node (lf 106113677861009) (lf 8412670170696942895236) (lf 9076870068535266164902) (lf 13892780056))) (node (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907620) (lf 123709085556881) (lf 67076786634802)) (node (lf 810733705035399300) (lf 3557179428) (lf 14967087323) (lf 3162371)) (node (lf 6375612447) (lf 105015911309471) (lf 123710025212065) (lf 3227987)) (node (lf 29140078338053) (lf 360328107062231048) (lf 1908937) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (lf 1324087980348203042) (lf 1695949) (lf 130307900350637)) (node (node (lf 3288473613) (lf 14228774996) (lf 3288473613) (lf 3288473613)) (lf 12819226791) (lf 1744981) (lf 1007723)) (node (lf 118209782145171) (lf 9076653868811560468630) (lf 6241755165) (lf 3211543)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 1876069) (lf 3187075))) (node (node (node (lf 1122439) (lf 109963377180726) (lf 1122439) (lf 1122439)) (lf 127554490237064) (lf 7315628109) (lf 16040911023)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 11879686289) (lf 122609976533143) (lf 8188166236)) (node (lf 972865490711134344) (lf 35738356244527) (lf 69825498701855) (lf 3309863)) (node (lf 88521357631641) (lf 11953940565911115702276) (lf 1892455) (lf 15301927012))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416805) (lf 1712335) (lf 1153052362330144976)) (node (lf 14295474323) (lf 3691405331) (lf 123709622395033) (lf 140203773386943)) (node (lf 1286173) (lf 96114251527134608856825886) (lf 9371954918371161129118) (lf 3227973)) (node (lf 7084274890716363292816) (lf 1468220762757857351) (lf 57731273498697) (lf 125354526933016))) (node (node (node (lf 647185) (lf 1695939) (lf 647185) (lf 647185)) (lf 1433647) (lf 14027399313) (lf 2023603)) (node (lf 30238247673875) (lf 34638307680279) (lf 14967070875) (lf 3252619)) (node (lf 6375596055) (lf 140200551833775) (lf 9445746397716005191888) (lf 3277149)) (node (lf 10773132750418740527108) (lf 114912455614661) (lf 7315742763) (lf 126454307012636)))) (node (node (node (node (lf 2483101701) (lf 109963242962996) (lf 2483101701) (lf 2483101701)) (lf 15503646887) (lf 1794255) (lf 130307497500845)) (node (node (lf 3288604689) (lf 15034081376) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 6174711876) (lf 8523833435)) (node (lf 1253401) (lf 549471593488007194) (lf 121510733455517) (lf 3244315)) (node (lf 18143888220177) (lf 1630403) (lf 486445941139456068) (lf 11543830572))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 3422740499) (lf 125359358771296) (lf 3422740499) (lf 3422740499)) (lf 11879686289) (lf 9076770979996205891734) (lf 69827243532351)) (node (lf 50031738707987) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 123705863954585) (lf 125908377215173) (lf 468430992672604198) (lf 94568200896536))) (node (node (node (lf 9887797112474236461060) (lf 13087801408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 486415151055273996) (lf 1712209) (lf 1153052362061512880)) (node (lf 14295474329) (lf 12148170899) (lf 1008925627771322520) (lf 9445881521099197104318)) (node (lf 121506840682651) (lf 106115691405471) (lf 53332690051105) (lf 3162443)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 128108608659657) (lf 98966515908636))) (node (node (node (lf 1216014783430770704) (lf 15302418532) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7449485359) (lf 5839167571) (lf 1859795)) (node (lf 47832447000599) (lf 34088551858198) (lf 53332555817045) (lf 3326211)) (node (lf 10805829783) (lf 1581121) (lf 9445746397715736690848) (lf 3244383)) (node (lf 15369347237) (lf 8560262142083443769540) (lf 16040943787) (lf 102266124582956)))) (node (node (node (node (lf 1122437) (lf 117659824472116) (lf 1122437) (lf 1122437)) (lf 11208532105) (lf 1925339) (lf 69826438324271)) (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 1369121227842879504) (lf 990910679573217476) (lf 17114816699)) (node (lf 2147688456) (lf 855786745484361882) (lf 121510330736797) (lf 3277089)) (node (lf 53328528777233) (lf 46734412161093) (lf 125909316706469) (lf 12886007872))) (node (node (node (lf 1188963496839159812) (lf 139650191573046) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 102816082665643) (lf 14832738445) (lf 16040927409)) (node (node (lf 1466515) (lf 139653278580836) (lf 1466515) (lf 1466515)) (lf 12953460881) (lf 119311441764553) (lf 69827176415294)) (node (lf 102815008792731) (lf 34638576148527) (lf 123710025195679) (lf 3260721)) (node (lf 123705863938201) (lf 125907840311429) (lf 9076870068535266394310) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 116561118134336) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 12396576851988690042896) (lf 1007667)) (node (lf 12147990661) (lf 1482805) (lf 8255152219) (lf 17249067201)) (node (lf 1302559) (lf 140200686117047) (lf 53332622835744) (lf 3293515)) (node (lf 1351717) (lf 44535120453701) (lf 15638257865) (lf 13087506460))) (node (node (node (lf 1695889) (lf 13893173320) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 5839151123) (lf 17114783975)) (node (lf 10256777044239291965458) (lf 100617327796375) (lf 51133398294557) (lf 3244301)) (node (lf 12819095707) (lf 35738289045536) (lf 7181475939) (lf 3178861)) (node (lf 99517413499013) (lf 8560262142083443769480) (lf 7315742821) (lf 11543371820))))) (node (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 876623) (lf 13429720636300764741676)) (node (node (lf 927837191354318982) (lf 126457259802696) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14698602707) (lf 16577650871)) (node (lf 118209782161559) (lf 1107989974220161174) (lf 6510321693) (lf 3260687)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 15772459235) (lf 3309935))) (node (node (node (lf 1351813) (lf 102266795671606) (lf 1351813) (lf 1351813)) (lf 96768164659336) (lf 7315529805) (lf 17114718443)) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (lf 1450159) (lf 47834259308566) (lf 8188166236)) (node (lf 119307817394327) (lf 9224227823600260169882) (lf 69825498701915) (lf 3326245)) (node (lf 53330676293649) (lf 55531042086981) (lf 1044961022799544484) (lf 14228185172))) (node (node (node (lf 110511187370117) (lf 13893058618) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 647239) (lf 17248886993)) (node (lf 12147957907) (lf 3557187603) (lf 123709622493385) (lf 140204578824415)) (node (lf 120409073868947) (lf 69823216672815) (lf 140202699612319) (lf 3326271)) (node (lf 123705863905425) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 116558433779736))) (node (node (node (lf 918820095555379332) (lf 139650862661696) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 14027432081) (lf 2056439)) (node (lf 954848893111255172) (lf 434212) (lf 14832853147) (lf 3187075)) (node (lf 2080595991) (lf 140200551866551) (lf 123710025179297) (lf 3277139)) (node (lf 55528894341157) (lf 468414498119122952) (lf 1925227) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 1324114368627269666) (lf 1679555) (lf 15906676941)) (node (node (lf 2214731785) (lf 14362001487) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 50583239802948) (lf 1007707)) (node (lf 118209782210711) (lf 1531963) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 59930162520101) (lf 3219847))) (node (node (node (lf 1237127) (lf 12214460470) (lf 1237127) (lf 1237127)) (lf 127555161342088) (lf 14027432133) (lf 17114718383)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450157) (lf 9076798002144061571270) (lf 884828)) (node (lf 1269787) (lf 35738356244511) (lf 69825364451415) (lf 3326247)) (node (lf 106113677910173) (lf 117111747322053) (lf 61029808136231) (lf 15436144742))) (node (node (node (lf 13490069641) (lf 125356808634426) (lf 13490069641) (lf 13490069641)) (lf 216197523944275980) (lf 1695943) (lf 1153052362330144944)) (node (lf 14295670931) (lf 3959840803) (lf 1008925627905638600) (lf 9445881521099734106334)) (node (lf 17594132414476) (lf 96114251522628260181950494) (lf 9371950412022486253726) (lf 3342661)) (node (lf 8264866511433774596240) (lf 1468229558850879559) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 385055) (lf 14228676692) (lf 385055) (lf 385055)) (lf 3288719403) (lf 15101206673) (lf 2056419)) (node (lf 47830433718291) (lf 30239992635415) (lf 16846119067) (lf 3260675)) (node (lf 6375858207) (lf 140200551833759) (lf 8302034753247350751392) (lf 3342685)) (node (lf 10773348923200854310916) (lf 128106595147913) (lf 7449960547) (lf 139648446742556)))) (node (node (node (node (lf 4630585349) (lf 12080242740) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 1925327) (lf 1067481769849749676)) (node (node (lf 5436088337) (lf 15301640271) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 14295916741) (lf 8523833403)) (node (lf 2147688470) (lf 105015911211163) (lf 123709890928845) (lf 3277083)) (node (lf 35736342732825) (lf 1728707) (lf 486445941139456036) (lf 12080701492))) (node (node (node (lf 13745036271621) (lf 123157516910646) (lf 13745036271621) (lf 13745036271621)) (lf 10994736874783114616866) (lf 15906480325) (lf 16040960209)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 12953460881) (lf 9076798002144061472918) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 105785658223678075989245982) (lf 3326251)) (node (lf 123708011454623) (lf 117111478853765) (lf 495453140528185382) (lf 98966247473176))) (node (node (node (lf 9887797121271134789636) (lf 109964048269376) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318390292645) (lf 53331750395977) (lf 1153051262549885104)) (node (lf 12147957893) (lf 12550856883) (lf 1794139) (lf 9445881518900173848766)) (node (lf 14832345243) (lf 140200686117051) (lf 53332622934096) (lf 3195211)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 15638257893) (lf 100066027552796))) (node (node (node (lf 1187975) (lf 15436636262) (lf 1187975) (lf 1187975)) (lf 4228243499) (lf 6107603027) (lf 1859763)) (node (lf 47832447049751) (lf 30239925518358) (lf 6510321755) (lf 3350935)) (node (lf 12819112095) (lf 35738356162593) (lf 9445746396616225063072) (lf 3277151)) (node (lf 12148056197) (lf 7969930299079227113608) (lf 16846250155) (lf 105564659515436)))) (node (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 15637733541) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 10805715085) (lf 17046683727) (lf 10805715085) (lf 10805715085)) (lf 11215908654132681342992) (lf 1761367) (lf 16846250171)) (node (lf 10805780631) (lf 1126004372998078634) (lf 1008927827197329612) (lf 3326241)) (node (lf 53330676293661) (lf 55530505183301) (lf 130307497435301) (lf 1597575))) (node (node (node (lf 1188989885118226436) (lf 105565599039546) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 129205167038635) (lf 15906480269) (lf 17248936113)) (node (node (lf 1728659) (lf 139653412798566) (lf 1728659) (lf 1728659)) (lf 1466419) (lf 119311441764505) (lf 69826371108926)) (node (lf 102814874558611) (lf 34638576148511) (lf 140202833862871) (lf 3309873)) (node (lf 106113677893777) (lf 125908377182341) (lf 9076870068535266394278) (lf 13087473688))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125901) (lf 123709085556937) (lf 811091)) (node (lf 14295474309) (lf 3557179428) (lf 6241869851) (lf 141304358772929)) (node (lf 2214846491) (lf 140200686117039) (lf 53332488618016) (lf 3342667)) (node (lf 29140078338083) (lf 40136939708425) (lf 15638241481) (lf 109961632350236))) (node (node (node (lf 1302663) (lf 116561655005256) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 12470404365078758055954) (lf 17114783959)) (node (lf 100615582834835) (lf 105015642742935) (lf 6241869853) (lf 3326221)) (node (lf 14966579355) (lf 4362469408) (lf 6778806307) (lf 3244397)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 7315742765) (lf 13892943916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd2460c3b50939 0x42461c4a50cc6 0x854117441b8836 0x85444348c58bb6) (w 0x6c404348c78b96 0xc5c13448c98382 0x23360f882e89197 0x1ce2467c1f104d5)) (q (w 0x1d414e87010f1a 0x193a469c09511a3 0x1a4435448d5855e 0x1437b86f491af) (w 0x11bc15d86548deb 0x236e14a837891b3 0xe4246ec5fb0d51 0x1e2c3ac48df838a))) (q (q (w 0x2386002840b0dd6 0x238e03c807b06e1 0xb82472c2c105c5 0x121c25c48e78582) (w 0x23ae16182de91d3 0x1bae00286ed0dd5 0xb0442183671059 0x1e3c38146ed8586)) (q (w 0x23b600280750dd2 0x195a477c19f06f5 0x178415d8231014e 0x19ea479c1f911e3) (w 0x17413548f58916 0x15ca47cc2bb11ef 0x6941bd48fb88de 0x23fe122826891fb)))) (q (q (q (w 0x8ba480c2c305c1 0x168a481c2bb0096 0xde2482c61103fe 0x241e18886a90492) (w 0x1ab2484c2b90451 0x72c043490b8bf6 0xabc114490d836e 0x2446159838c921f)) (q (w 0xb7a489c1e705bd 0x141c2ac491583ba 0x24662f08884922f 0x1bde03a86f70e15) (w 0x1aba385c4f30d4d 0x24762fd891b89e6 0x124248fc0350235 0x248e23a89218a16))) (q (q (w 0x8c2492c1c7010d 0xba2493c2df03ba 0x142c355492985a6 0x24b624084ae9257) (w 0x24be28d8513083d 0xad413580a10cad 0x120425949318c22 0x24d629186b89267)) (q (w 0x44249bc19706fd 0x16fa49cc17b0182 0x168a49dc5850bae 0x4bc189493d8bc2) (w 0x24fe0cf8558825f 0x120425a49418a06 0x251619b83789287 0x102c381878f0ead))))) (q (q (q (q (w 0xd0435e494780ea 0x252e0bf81489293 0x8b24a6c2b90ca9 0x20824a7c5e303f2) (w 0xae432749518bbe 0x25560e4812c92a7 0x1c5e38b87850e65 0x1cce420879b0021)) (q (w 0x21a4abc0c90021 0x12724acc7a7111a 0x256e1da85a10cea 0x25762bd85cb0b31) (w 0x424afc46907f9 0x7c4403486f90de 0x1cc63c7873092c3 0x8aa4b1c5030929))) (q (q (w 0x1fda4b2c1f50bc6 0x89a4b3c2af0572 0x12ca4b4c2ab03e2 0x1b8432b496b8cfe) (w 0x11d4249496d88d2 0xfec21783c692df 0xd5c190497187fa 0x25d6102823092e7)) (q (w 0x8ba4bbc2a5010d 0xc0a4bcc2a50422 0x5dc043497b86b2 0xc2a4bfc28312fb) (w 0x25ec1ac89818cda 0xd54043497b8422 0x261616882e89307 0x22b24c3c2c105e5)))) (q (q (q (w 0xe541fd498992de 0x2636008898b8726 0x263e1ae86810da1 0x169a4c8c9670461) (w 0x199c1904993876a 0x1aaa4cbc307132b 0x1a4435549998cb6 0x267630186a89337)) (q (w 0x1a0c25a499f8d16 0x1a7419349a187a6 0x13144c488a49347 0x541734989899a) (w 0x269e10a822c934b 0x26a6340836f060d 0x26ae0f882af0461 0x16824d6c3370d75))) (q (q (w 0xa2404349af8b0a 0x26ce16d80109363 0x26d626681bd0259 0x26de15781f50461) (w 0xc1a4dcc211010d 0xd8404349bb86a2 0x17b411d49bd86be 0xc0a127c24f04aa)) (q (w 0xc1a12ac21106c6 0xa8404349bf86ce 0xc940bb89b08543 0x1af24d8c1730642) (w 0xd4c4c149c18a52 0x262626589889307 0x12524e1c09106fd 0x19c425949c58a02)))))) (q (q (q (q (q (w 0x272609e8086938f 0x272e29f867f0da5 0x27361b4836b010d 0xc1a4e7c1f11251) (w 0xd8c18f49d18d02 0x27563ab840a93a7 0x16824ebc3d30971 0xa3411749d9876a)) (q (w 0x272611e89c893b7 0xc824e9c23d13a5 0x21c4eec13d06ca 0x197435549df93a6) (w 0x278e1a082f493c3 0x279631782a70ca9 0xc424f3c65d0d79 0x198c24949e98d2e))) (q (q (w 0x24c1f149eb85c2 0x11d425249ed87ce 0x5fc276854c93df 0x17a42f7859493e3) (w 0x27ce34586a88bdf 0x27d619084ed0db1 0x27de1ec85dd07a9 0x165a4fcc78f0dd1)) (q (w 0x1d5420549fb8af6 0xa1404346e78dce 0x11b404349fd8152 0x25de15e897693ff) (w 0x1b42500c5e50cad 0x8542df4a038cde 0xedc1fd4a058c56 0x161c2d04047808e)))) (q (q (q (w 0xa9c0434a078c12 0x282e0c4837a9413 0x12ba506c103010d 0x16f2507c539090e) (w 0x169a508c6250b12 0x169a509c1fb077e 0x28562c283b50baa 0x127250bc1f90fd5)) (q (w 0x2a40434a198776 0x8b250ec1791437 0x1e143a24a1f83f6 0x1d41a78a218e0e) (w 0x289615b838e9447 0x139c0a44a27838a 0xd441904a298176 0x5ec0a44a2b85ae))) (q (q (w 0x28b618f831d0d42 0x28be2cb86590d51 0x1a0c1e985d50b85 0x41c1844a318b0a) (w 0x24960da89249467 0x169c21b80210781 0x284c0fd822d0b46 0x1ab432c85968043)) (q (w 0x28de0758116946b 0x91251cc3b90b4d 0x1941354a3b850e 0x102c378875a947b) (w 0x89a3adc76d0de3 0xae432b4a3f824a 0x290e08383069483 0xc12522c5d70b45))))) (q (q (q (q (w 0xe8424a4a478652 0x292e1d0896e9493 0x29362cc865f0925 0x45a527c5031491) (w 0x41c25a4a518aaa 0x29562bd859494a7 0xdea52bc475091d 0x1d642054a59832e)) (q (w 0x296e08683088eb3 0xba252ec329060d 0x29863398a5f83f2 0xdfa531c4750921) (w 0x79c4754a65833e 0x29a6194838e94cf 0x1d2535c57b0b61 0x3d408b47038e06))) (q (q (w 0x29be0cc855e94db 0x29c615882a3010d 0xbd2539c3cb0b69 0x198c2484a7581ea) (w 0x295253cc2e314ef 0x3b44764a558742 0x196c2484a7b81e2 0x29fe280849094fb)) (q (w 0x160e2c0858311c1 0xba2540c05107f5 0xe842494a838cda 0x2a1e32e86ac950b) (w 0x2a2606880c50021 0x25ea545c6670609 0x1a7c5154a8d946e 0x2a46195837a951f)))) (q (q (q (w 0x25f2549c6911339 0x25f61848307051a 0x127254ac45b07d1 0xb0417b4a978cd6) (w 0x2a6e2fd86ae9533 0x102a54ec5f10ca9 0x141c355475f8ebe 0xb82550c691153f)) (q (w 0x4ac0294a7794ee 0xe22095c0a3003a 0x121c2a64aa38556 0x16f2552c4b5096e) (w 0x8ba553c67d0c56 0x9c41794aa980a2 0x2ab619482f29557 0x123a6c78b0e99))) (q (q (w 0x1af2557c78d0dca 0x14942514ab18d16 0x13c1174ab388f6 0x239255bc2bb156b) (w 0x7ec2d14ab983ba 0x2af62fa82429577 0x2afe2c285870c69 0x1a7434083670da5)) (q (w 0x2b0641f88671052 0x29da561c9e105c1 0x1e6c0434ac589e6 0x2b2615c838e958f) (w 0x1aaa565c585154d 0x12450f4acd8d16 0x2b3e2ef85a0943f 0x123a568c475094d))))))) (q (q (q (q (q (q (w 0x2b4e355848f8cb6 0x195256ac357071d 0x168a56bc453089a 0x2b6e3048ad98b0e) (w 0x239c4144add8bc2 0x1b5c33386d495bf 0x1b5e02580ae8dab 0x11d4570c3cb094d)) (q (w 0x2b9615b839095c7 0x21a573c1070259 0xfd2574c36d06de 0x21a575c393072a) (w 0x24d2576c35b06b2 0x186435d4aef8c32 0x17c420f4af18652 0x2bce32a86570876))) (q (q (w 0x16aa57ac2110609 0x2be60ee8af78bc2 0xc1c18281031371 0x2bee1a883869373) (w 0x169257ec4f31599 0x2ab22d2c1f50b0a 0x164c16f4aad840e 0x1a9a57fc6af15a6)) (q (w 0xb0457f4b018cb6 0x2c0e1cd849495ff 0x1b4a582c69f083d 0x19fc29f84c1138e) (w 0x26f431786d4938f 0x15962b281cb121a 0x2c1e313860b0ca5 0xe32584c04f015d)))) (q (q (q (w 0x18ac32a4b0b8312 0x24bc3ec4b0d8bb2 0x13cc56148419082 0xf1e1c983c6925f) (w 0x2bca587c1f30461 0x260c4294aeb95d6 0x2bce1948ab10f62 0x212a588c6130ca5)) (q (w 0x2c4e42688530a52 0xc72485c90b04d5 0x2a9a191c3230ce6 0x129a501c62b1406) (w 0x1e143834aa785e2 0x288651080748e0f 0x19ac25b4b15869a 0x11342ba44b18962))) (q (q (w 0x150425844b788a2 0x18c43684b17820a 0x3c00580e89633 0x18440fa85aa9637) (w 0x2c7e341893a963b 0x1c6e380878d0e35 0x2c863d485230961 0x193a38dc71b00e9)) (q (w 0x8ba591c6dd0c56 0x1784179804b040e 0x2c961c383291306 0xc843368abd0da1) (w 0x1b744bb813d0646 0x2c9e34e83570552 0x251a594c6e10721 0x209a595c5310a5e))))) (q (q (q (q (w 0x178444c4b2d9336 0x2cc62f08656965f 0x2b52599c1490641 0x239c3f94b35964e) (w 0x2ce630885aa966f 0x2cee01780310605 0xc7a59ec6270da1 0x2cfe16b869f047e)) (q (w 0x26d602881071369 0x2cea563c847158d 0x2cee563808705ae 0xc325a0c1070961) (w 0xbc01887b10d02 0x2d1633986d29687 0x2d1e343810f060d 0x1c7639e87850e39))) (q (q (w 0x1cf60ad831704c5 0x2d2626684690add 0x18843ab878f0f01 0x14044cd4b4b8816) (w 0x56c4e48262969b 0xc7c0a08b049393 0x18c12f89b30646 0x2d3e480883e960b)) (q (w 0x83a150c2b50541 0x1cac3ab840b0c36 0x1dd43b9878b0f1e 0x74427d85090a66) (w 0x1a84190475784f6 0x4420f89b3027e 0x28f4135823f00c6 0x10cc05749b384ca)))) (q (q (q (w 0x17cc074841f003a 0x56c1318141027e 0x19458249c99392 0x14045808a7e960b) (w 0x11a4260856c9603 0x142c53b4b518a7e 0x215454487db16a7 0x1df43034a898f3a)) (q (w 0x1d5620587550f1a 0x7bc372878d0e41 0x4fc07446e5800a 0x1cf45aac15b004e) (w 0xd94043873d80ba 0x123416e8b4f06c6 0x2b7c3ce885b158a 0x2c144e44b579512))) (q (q (w 0x50418e49c99366 0x2d54032825b083e 0x96e16b8b3f1392 0x2d3a582c10d060d) (w 0x2d4c3ed8b5704b6 0x2154562848d05ba 0x2a2456f879d10b6 0x29e40ee890a84b7)) (q (w 0x1a2c04f88610a02 0xd8c43380871192 0x2b7c3ce885b06ce 0x96c0bb8b530fb6) (w 0x1a2c353490b969e 0x1a740a883209513 0x26cc2fd8a8910ce 0x216c42a8a7903ba)))))) (q (q (q (q (q (w 0x242c16b825b0f3a 0x26ce56f8b530fb6 0x9a25aac6610b2d 0xc7420f81530c26) (w 0x23244ef823d0d42 0x26cc28088610382 0x216c42a82d7167e 0x1f6c12d8adf0f3a)) (q (w 0x16fa12dc90b16a6 0x96c5a7431d8cde 0x242e054897e84b7 0x96e123896704b5) (w 0x190e36b86430721 0x232a4bfc50114f1 0x260c02e815b0c86 0x107432188fe9367))) (q (q (w 0x56c321c0c50296 0x26cc03d807900ba 0x8a42f0884e969f 0x25fc24a81dd0b26) (w 0x2a2417982070a02 0x266c41388530582 0x21325abc3290a02 0x2d5c3708b599202)) (q (w 0x2d3c4de89b30722 0x2d3e1d083e29367 0x26ce12d8ac51365 0x1a9a5abc1dd12fd) (w 0x5b45584b5b8a02 0xe1a5aec34905ea 0x190a4d9c25b1366 0xd44562815b06b6)))) (q (q (q (w 0xe1c576805d06b2 0x211a321c25b1366 0xe1c1a889b39202 0x96c32188e71062) (w 0x1cf639e89828c87 0x2d7e16e8ab91391 0x2d7a5b0c5fb16b5 0x2c6e24682dd1636)) (q (w 0x20ac41b8b571391 0x1cf458d848d05ba 0x89a39ec48d05ba 0x91413149c98082) (w 0x164c57b884e9637 0x196c1cd8b5b0bf6 0x25fc53f849503ba 0x2d5e480884d0a02))) (q (q (w 0x190c12d8ac50e7a 0x10740f98b1a8e7b 0x56c05d814b01d2 0x1ba40024b1b80ba) (w 0x2d7e10982928dd3 0x1cf639e8b2904b5 0x20c2594c6690b51 0x1aea39ec73d11ce)) (q (w 0x29d41798ab10eae 0x2bec12d47578652 0x2c6c5764b638e7a 0xd2a58dc35906b6) (w 0x2c6c1c34a219442 0x2b1424682dd16c6 0x190e39e864304b6 0x1cf6340869d0db1))))) (q (q (q (q (w 0x190e3218b631365 0x1faa4d9c6dd15a9 0x1fa4592850115fe 0x2bfe16083910dc2) (w 0x27e600289f90e19 0x2bfa383c70700e9 0x2bfe5a987d716a6 0x96a540c3d31501)) (q (w 0x96c57d864315fe 0x1b843ab838c95ff 0xb043f085010fd2 0x2bdc3f547578d16) (w 0x12542fd839b0b26 0x1fbc5ae87571512 0x7741608b531366 0x12923abc7b311ca))) (q (q (w 0x2c9623a8b1b81ea 0x2d7634183d30b79 0x190c12d8aff0ead 0x190c5a987d716a6) (w 0x1f8a12dc25b15f6 0x96e321825b16a6 0x2d4c3abc9010fb1 0x2bfe29f857095f7)) (q (w 0x16ca5b1ca7d0d55 0x1b741c74b658af6 0x11ac0434b6786ba 0x190c12d8afa96d3) (w 0x190e017893884b7 0x28a249cc45113e1 0xb4095415782ae 0x27c61458abc8257)))) (q (q (q (w 0x18d21ebc39507ad 0xe541ea463588a6 0xf661ca83d887ab 0x153a2a5c4510a95) (w 0xe642c5454f88a2 0xf161c983c48b17 0x15321e1c3930785 0xc410c454d88a2)) (q (w 0x86614382189453 0x44a088c02f0221 0x11342384113805e 0x14e016805288e3) (w 0x28721e0c3930781 0x114c4fe4a1d88a2 0x1cf61b3873c93fb 0x14d255ec453157d))) (q (q (w 0x112429945358892 0x14de22485368a67 0x1172310c44b0c41 0x112c311445d888a) (w 0x231e2e888c68c47 0x26da4a7c051129d 0xb244f149b78bc2 0x95616b825493c7)) (q (w 0x27da4e9c2d713a5 0x172c4fd49f7872a 0x11e265804693f7 0x1692420c8471081) (w 0x179455b45a58bae 0x26ce15989b2956f 0x25c24cbc2d7132d 0xe644ab49719316)))))))) (q (q (q (q (q (q (q (w 0x262e04289b092af 0x2d2a4d8c6a113e9 0x1b842b249f58896 0x2afe1598b268acb) (w 0x824efc2d713bd 0x2b5c57540218016 0x26ce4d98b3495d7 0x12377c6ef0009)) (q (w 0x1c1403a40058de6 0x1c0638080748de7 0x102a03ac70900e9 0x1d9c23f440b8eba) (w 0x11fe3b2847e8e0b 0x1c02384c78d0ee1 0x1e3c37447018f1a 0x1d763c789d48dd3))) (q (q (w 0x1c3a3a9c78b0ea5 0x1e2c391470f8f16 0x1cae3c5872a8e47 0x1bba23fc78b08fd) (w 0x1de400246ef8f0a 0x1d63bc8074800b 0x1bea205c7790815 0x1d2437f46fb8e92)) (q (w 0x1c4e3a487128dff 0x1c7a38cc7490e31 0x1d24393471f8e92 0x1cbe3a4872e8e4f) (w 0x1d1a39bc7490e6d 0xe6400847478e92 0xe4e1c980108733 0x42207c40f0021)))) (q (q (q (w 0xe540084397872e 0x106620c8010872b 0x423a4c86b0021 0x21a4008476590da) (w 0x1dc63fc80108ecf 0x423bcc8790021 0x1f74008478590ea 0x1e3643b80108f17)) (q (w 0x423c7c8710021 0x215400847dd9026 0x204e41580108ff3 0x423dfc7bf0021) (w 0x3c20f401190e6 0x2e005841e801f 0xf3220fc79f083d 0x111c1e743cd888e))) (q (q (w 0xf4622383d0879f 0xf5a3b2c7a50ec9 0x113c1ea43d7889e 0xf6622783d887ab) (w 0xe5210cc0310431 0x1e8c3a443958066 0x107e3d2841e8e93 0x1d9a3cfc44f13ed)) (q (w 0x1e543b847678f42 0x1de63d887788ee3 0x1e2a3c2c7ad0f09 0x1ebc3c6478b8f26) (w 0x1e3e3d4878e8f1b 0x1f723c9c7a710dd 0x1e743fc47a78f2e 0x1fe63cc88128fbb))))) (q (q (q (q (w 0x423dfc7910f7d 0x1fc4c540118f56 0x20ae36e89b29027 0x1c843ac860103dd) (w 0x19a42acaaf0dd6 0x1d940434869804a 0x3c3c9486b847a 0x223411f886d8016)) (q (w 0x21c60a3841890df 0x17062e086690b89 0xc8a2e2c2c105e9 0x21ce4c18087027a) (w 0x1c1437a857f0cc9 0x149c294875f0de2 0x21de336899490eb 0x21e615182b110e5))) (q (q (w 0x2ba4b9c69d12e5 0x1a7418f498b8082 0x1a844388320932b 0xb1416386ea9367) (w 0x27de16d841893ab 0x268e16b83671345 0xf5a57dc5870cf5 0x2c9e25884b30d06)) (q (w 0x12ca59ac6a109e1 0x1a1c0a4810f02fe 0x2dae15583869697 0x1dea5b6c74911d9) (w 0x14cc04a8b6f8dee 0xde4355816509b2 0x2dc63458ab106f6 0x2dce23786db0cad)))) (q (q (q (w 0x2dd623786db0aed 0x16f2476c89311d9 0xf02318c67d0c62 0x2dde2d385a3086e) (w 0x14ca5bcc5230da5 0x3c3c54b7b8eee 0x2dfe007873296fb 0x52a5c0c00f0ee1)) (q (w 0x8da0a5c15b0196 0x1f7238bc1370e2e 0x1e9a5c1c00f0016 0x12425c2c00f0016) (w 0x2c5c0447988f2 0x149c29689469703 0x2dfe0058b7e970f 0xf3a5c4c57b0b69))) (q (q (w 0x27025c5c6f30ea6 0x140c2484b8d8d2e 0x2c00787f8971f 0x65c3f44b919062) (w 0x2e40894b93834a 0xc141848181172b 0x2e660758118972f 0x27025c2c8191709)) (q (w 0x1d825cdc6970662 0x1bca3b0c45d0dce 0x2df25cec3390676 0x11d45c74b7d8016) (w 0x2e0e42d8b82973f 0xe441c5835b14e1 0xec42ea85a09743 0x2b3e1d88ace9747)))))) (q (q (q (q (q (w 0x12421a2c3450d79 0x157227ac47709ea 0x2ec0744ba588aa 0x2ea60bd815a974f) (w 0x1af25d5c35b12ed 0x18642df4bad8662 0x1a5c2968344975f 0x112c22486b8868b)) (q (w 0x2ece38d81aa9763 0x2ed60b181650d79 0x12424fcc9f901f9 0x14ca5dbc47709b2) (w 0xcbc1bd4bb98ee6 0x2edc2994bbb831e 0x6c3748728977b 0x12442148492977f))) (q (q (w 0x2f0e21584949783 0x2f1622284490ab9 0x2f1e1cb83990cf5 0x2f2621284230929) (w 0x2f2e06580dd0f7d 0x1cca5e6c16b022d 0x27543ac4bcf81ba 0xd241a3870297a3)) (q (w 0x2f560d2837e97a7 0x15ca5ebc0eb060d 0x118c2b94bd988d2 0x21b6446886c97b7) (w 0xc125eec5230d79 0x2f7e34082d106ba 0x110219fc33f05e9 0x63c1bd4be180ca)))) (q (q (q (w 0x2f960d086f297c7 0xe2a5f3c2c905e9 0x275a5d5c3911756 0xec08e49d78d06) (w 0x2fae243867a97d3 0x251a5f6c4c10ae1 0x1ff44a34bef912e 0x2fce16a87f897e3)) (q (w 0x2fd622284490aad 0x1fa406580dd0021 0x2fe60b3831297ef 0x143a4e8c35d13a1) (w 0x187435d475b8eb6 0x2fee1a086ba8c3b 0x2f3a5fec1ff05d1 0x45a5e7c2e905aa))) (q (q (w 0x96a5ffcbb501e2 0x14fc5f64c018566 0x1d642bf86ea97db 0x189c34c86ce9807) (w 0x301e32f85b4980b 0xcfe16480f1067d 0xc4a604c27513e9 0x1a44495415f82be)) (q (w 0x37406587929817 0xcbc0af837a981b 0xe4415889bc82bf 0xac447b4c0f8716) (w 0x1fb4065878c9823 0x305628086aa9827 0x2b321f6c3ed0c99 0x3743fc4c178a16))))) (q (q (q (q (w 0x3746094c198fae 0x32c3b84c138fda 0x13ec3554c1b8fa6 0x4dc38c875e983b) (w 0x1c6618883130bda 0x2ce260fc3130166 0xacc1c84c2183fe 0x13d41ce89469847)) (q (w 0x14a435c4c25892a 0x30a619b86bc984f 0x1a0459e4c2b8d16 0x30b634f86db06ce) (w 0x2c42617c53f1259 0x1ba215ac2b508ce 0xe4a588c2cb059a 0x11543284c3185b2))) (q (q (w 0x30d616883089867 0xc1418382171419 0x197435d421795da 0x15dc2a18b68941b) (w 0xa41e14b698ae2 0x30e623483fe986f 0x1d6261dc1750221 0x26ea61ec3cd0ea6)) (q (w 0xe6c1fb49bb85ae 0xb0419b82f487ef 0x282615d8a08987f 0x310616d813f0641) (w 0x90a621c1eb05c5 0x11842204c45850e 0xa3414786d0988f 0x312e0c9837a9893)))) (q (q (q (w 0x1a444134c4d866a 0x3ac2918b26989f 0x314e2c285c298a3 0x2b9262ac199022d) (w 0x1bd43a74c57837e 0xf2c2d84c598756 0x156e0cf855a98b7 0x195c32682850c69)) (q (w 0x29d433184a4850b 0x1a5435c4c5d81ea 0x318632f85b098bf 0x1a544a34c638946) (w 0x319e240849c98cb 0x128a634c3a513a9 0x1a4c6324c6b88ea 0x19e40c28b4698cb))) (q (q (w 0x2a9625884b5154a 0x44221ac435078d 0x12bc0c18c6d8172 0x2d141834c6f896a) (w 0x14a42958a22968b 0x31ce32c86a698e3 0x16da63ac5231259 0x66448b4c77840e)) (q (w 0x98c2f9824498f3 0x9c116424584d6 0x11d453f4c7b803a 0x31fe19d894698fb) (w 0x81c2dc4c818672 0x32162fe87589907 0x2d12639cc730b29 0xb7a5a2c17502f2))))))) (q (q (q (q (q (q (w 0x27541704b5596aa 0x1652644c6f3190f 0x14944a34c8b8cb2 0x69c4a345258a56) (w 0xde41bf8c4d0666 0xca40c483868a57 0x10b427b8758991b 0x1aaa647c6ab0d52)) (q (w 0x324e27b8c918d1e 0x251a64acc910a55 0x3d408d4c978846 0x2b8e07a8ae29933) (w 0x156264dc663094d 0xb543994c9d8a02 0x129c33182f6993f 0x1d72650c0f50796))) (q (q (w 0x14d2651c4f70a0a 0xf2c2544ca58ee6 0x32a60f182de994f 0x29fa655c505128d) (w 0xa724ccc5011332 0x1a3434789470c0a 0x1c0439c86ab0d5e 0x1a342ff86a8995b)) (q (w 0x1d7c658c29d195f 0x1ce465684f70a0a 0xccc19a86f70e02 0x32b602783f88e73) (w 0x21a659c5e50ca9 0x194c36a846f0a86 0x24c047855c996b 0x1b3c0c286d0996f)))) (q (q (q (w 0x14aa65cc62b0cfa 0x325265dc4f70a0a 0x1aac357868d0c0a 0x1b3a64accaf1976) (w 0x1aa265dc53f0db6 0x174c5654cbd9916 0x32fe0c481169597 0x27fe5868cb913fd)) (q (w 0x168a5e7c1f9179d 0x33062c2861103ea 0x26b2661c4bd1259 0x6bc04349ad8d16) (w 0x331e1578a3c998b 0x332631285890b7d 0x332e312858916b9 0xa72662c1bf1989))) (q (q (w 0x78c3754ccd83ce 0xb7c3308598999f 0x334e0f58c8699a3 0x27aa66ac0510461) (w 0x1a141824cd78742 0x9c42d94cd9842a 0x19fc2574cdb84ea 0x1cac3794cdd8a7e)) (q (w 0x3386081812c99bf 0x1b42671c50314ed 0xea2672c63306be 0x263a673caaf0e96) (w 0x1a1410b4ce98c4e 0xb7c32e86a8842f 0x3212675c1e70c06 0x275435484ff0a1a))))) (q (q (q (q (w 0x3242642c65d13c2 0x32141704c9189fe 0x321642282e703d6 0x2b4a672c67d19c9) (w 0x33be1d08ced8a16 0x250a678c5071585 0x33ce0838687097e 0x2bb404381030615)) (q (w 0x300a185c2b7054a 0x149c2ac457d8afa 0xb0448944f989f2 0x124c32f85949807) (w 0x180c0f38b5499eb 0x1a342fe86a899ef 0x1b741ae838899f3 0x33f653e86a699f7))) (q (q (w 0x33fe007800b01c9 0x122e24580bb09e1 0x12e425784c30221 0xe543c7853f0cfe) (w 0x340620f800f072e 0xe54017867f11d1 0x2faa681c4190f1e 0x13c25f5c69b0cfe)) (q (w 0x3416239865b17ba 0x1ae250dc1731435 0xf2c29485b10cb2 0xc0e4c083029a0f) (w 0xc823f1c7e316f9 0xe542e1498185a6 0x296a5bec58503f6 0x1a2c54f4a5b85b2)))) (q (q (q (w 0x8a4052822c9a13 0x342e00e812c814b 0x14ec686c69b0da5 0x344601c811c9a1f) (w 0x8c2689c17b0225 0x4241834d15809e 0x42616c8aed010e 0xd7c68bc62f0da1)) (q (w 0x346e1a883889a33 0x90a68ec4550aad 0x33c1c94d1f8512 0xf4c1fd4d21893a) (w 0x349666283869a47 0x1faa693c437078d 0x195a694c7850196 0x7ec1184d2b886e))) (q (q (w 0x1aea697c0491a5b 0x832698c3390c3e 0x2a3c1214d3383aa 0xadc043887302f6) (w 0xc141088d250556 0x21ce16b8351060e 0xfe2547c0c11a25 0x129a689c0490772)) (q (w 0x1045874c07980e 0x7c1174d35855a 0xdb41824d378452 0x2a3c4d14d398422) (w 0x664283855e9a77 0xbc01883089a7b 0x350628984f09a7f 0xe441c4835f1989)))))) (q (q (q (q (q (w 0x1a741b386d09a87 0x1fac06e8d289a8b 0x352634586b89a8f 0xc126a5c0290781) (w 0x128a6a6c3090302 0x353e29489c10cb6 0x35461cf83a511c1 0x29ca6a9ccf9191d)) (q (w 0x35562e68a738af6 0x157a6abc45b0ab9 0x12e222dc45b034e 0x8a26acc489021a) (w 0x18fe10a85c10c7e 0x28a25c4c5cd1711 0x8c42d382810b0a 0x356e00e8c7b0052))) (q (q (w 0xe2c6aec2a51989 0x1041184d5f8712 0x12ba6b1c2b71ac3 0x2e41cc4d658cf2) (w 0xc126b3c49d0052 0x35a616b821106c6 0x35ae05280530459 0x35b65768b47010d)) (q (w 0x35be03d805312f1 0x8a21eac03307a9 0x8441528d6f003e 0xbf425c42a592f2) (w 0x175c62942fd8cf2 0x37c06687a698a7 0x35c616c87a69adf 0x30f250fc5e3143d)))) (q (q (q (w 0x2a3a61ec5290a4e 0x7cc4e44d738d0e 0xd4416b83049393 0x35de15b8d149aeb) (w 0x35e610a868518a5 0x129a6bdc6690b45 0x347c1924c6198c2 0xb6c004841d1366)) (q (w 0x90c1924147828e 0x5540a449b386a6 0x97419080af0882 0x24015801f04ae) (w 0x17342cb415580b2 0x140453b425d8af6 0x228400787789a3f 0x1bdc3bd85349afb))) (q (q (w 0xe940f585989aff 0x360e32d86a89b03 0x31526c2c2af0ca1 0x8fc1924d8781ea) (w 0x362e3348b769b13 0x15ec2e683a10b31 0x22840058d7c9b1b 0xf5e01983d69afb)) (q (w 0x1e7a1ecc03307b1 0x10e4434479f8066 0x327e1698c9e90d3 0x2e025bfc84716fd) (w 0x16243184b818ffe 0x363e0698bca8c63 0x332a606c0e11819 0x1a1c6ac4ccb8bb2))))) (q (q (q (q (w 0x296e3438a5a9ab3 0x2b3a409c0791025 0x16145d14d918c1e 0x29162c28a449747) (w 0x32ea529c68714a5 0x1a0469c4cbb8cfe 0x346636e8d189a73 0x344a697c5e31a5d)) (q (w 0x173452a4d138bc6 0xbf633682fc94ab 0x51a4e4c2ad1391 0x1a3c60e41478d42) (w 0x280e33e8a029b27 0x2d12663c613198d 0x175c5be4b4586de 0x8650f802096fb))) (q (q (w 0x251a4becd3f12f9 0x174c6604a1f8fc2 0x42600681089983 0x30f26b3c6751acd) (w 0x11245c34c3d8892 0x12de25b8b68970f 0x1492595c4491655 0x112463845258892)) (q (w 0x31c636d8cb496d3 0x2b3243ac44910e9 0x114c2e04cb58a02 0xcc2e04d95889e) (w 0x1a6c5bf4d978062 0x51a6ccc69d0d32 0x1a045a24147801a 0x366e33a85a0968b)))) (q (q (q (w 0x17e26cec1411669 0x367e11f860b0c4a 0xc325d7c207175d 0x12046374c499892) (w 0x1c6e38d81a89b43 0x2f1c20d84190d45 0x180427b89468d47 0x1a2c67c89f30d56)) (q (w 0x180428286ae9b47 0x1c1c38880fc9b4b 0x1c460a0832081fb 0x3343fc4da78d42) (w 0x2034562883301be 0x37406587f89b53 0x1aaa6d4cda91b57 0x1a6459e4dad89e6))) (q (q (w 0x36be30186ac967b 0xe441c582bd1379 0xd4c120831e9b63 0x1d43c342418d3e) (w 0x1af413e86b89b67 0x36de031826a9b6b 0x1b746a18d5d1b61 0x36e615c83869abb)) (q (w 0x20cc07089011019 0x20f441b8697182a 0xae41c886e11b77 0x36f641887991aba) (w 0x36f441389831b71 0x33d26dfc7991062 0x194a67ac5d10742 0x27526e0c6090c4e))))))))) (q (q (q (q (q (q (q (q (w 0xb9c6578c8f03ca 0xca45584dc385c2 0x20326e3c5231b8b 0x1a2c4178dab1b86) (w 0x20f43708dc9906e 0x1e644188d5d0722 0x36fe6df82bd0fe6 0xc5416f824b0d51)) (q (w 0x32d44194dcb8586 0x36f66de88269b9b 0x373e309860b1721 0x1740ad88cb0282) (w 0x36a43cc88311306 0xe1c6de8dbf0566 0x9a26d4cdbf0566 0xc8c0a081531b9e))) (q (q (w 0x5446d44dbd847a 0x373e1eb84b89b7f 0x374632a84330c9d 0x20f26e9c69d1a31) (w 0x36fc43b8dd31b92 0x25dc6628dbd0fe6 0x70c4188799035e 0x70c6dd4dbd9b52)) (q (w 0x20c43cc8d5d1b52 0x36ee6de8d5d904e 0x235a6dec6731a31 0x260c6ae4dbf8bf6) (w 0x20c46d481bf1b76 0x11cc2484d5d8f32 0x36ee1a983229b53 0xbca4cac3571329)))) (q (q (q (w 0xb0453a4dc98682 0x375e34589c09bab 0x98c2fd81dd0b2d 0x2b1442e459784d2) (w 0x35346b480869bb3 0x315c4c18d5e9bb7 0x357e19b8dd498af 0x37226eec9f31141)) (q (w 0x8546ca4dc98592 0x3b417b4d958bb6 0x38c3b24ddf859a 0x17ec36e8ddc9bc3) (w 0x178415c8ad69bbb 0x325444a4ad79bba 0x114422986d50db6 0xca41bc4c958886))) (q (q (w 0x25144508c951bbb 0x22546268caa992b 0x32bc450868f0db6 0x19544f986af0d52) (w 0x325414a82970532 0x1784221844d08a6 0x32ae0f389fa992b 0x1d7414b82990e05)) (q (w 0x17840fc89089bc7 0x1cf464a88309213 0x1aa4450869116fe 0x1144206845313e6) (w 0x216c2fd8415082e 0x105c206861715ae 0xcac1bc4ad78ffe 0x37962fd89f2992b))))) (q (q (q (q (w 0xb826f3c299128d 0x37ae3548de98cba 0x235c4234ded8bf6 0x37b440c85fb139e) (w 0x1a1c496484795ae 0x37be1d0859a95af 0x14a44e08c8d0ab1 0x37860678de0991b)) (q (w 0x37c60f9802304d5 0x37ce2218c871aa5 0x37ca6dbc1f31b6d 0x378440c8df39b02) (w 0x1a2c2bd8c15111a 0x1b7437088a1112a 0x226444e887d0ca6 0x17842ed85e50572))) (q (q (w 0x211c226845310b6 0x14045244df58b92 0x37e60d386f69bef 0x194c36a82951bb9) (w 0x113422884530db6 0x6242b94ddd908e 0x114414a864906fe 0x316c44e4dfb889a)) (q (w 0x22642ef85d310fa 0x17242f585e90bfa 0x32c06e87649bfb 0x33bc6f0888c9bff) (w 0x226443e8dff0fc6 0x105c20685e10bca 0x2544a34de1882a 0x9d421684d9176a)))) (q (q (q (w 0x27cc566837b0bd2 0xcdc4a286bd0d76 0x110c6ee88a10d16 0x21f42bd8df29bff) (w 0x176c2f28899113a 0x378440c88950bc2 0x378440c8de90b92 0x1ae419d85329133)) (q (w 0x1d642f48dfd0d76 0x14ce3ba868b0886 0xf2c4358d591121 0x17942da806310fa) (w 0x1884106826504d6 0x13643f18db50d72 0x1cb429984091922 0x27540ee80050f06))) (q (q (w 0x2dfc33082c5058e 0x103448082e105ce 0x21403e841708a2 0x211c3d2844f082a) (w 0x13cc6fd85510b92 0x10b43458dff1062 0x1f66ee88a113e6 0x113c22884bb15ad)) (q (w 0x113e4d2811c810b 0x1f417381eb165d 0x378440c8ac31132 0x33ac597407d9bea) (w 0x378440c807d0ffe 0x14ce04c894680fb 0x1d923d2c6871485 0x22323b2c0c701ae)))))) (q (q (q (q (q (w 0x141c28087e301aa 0x105420b840d1586 0x1d9440c440d912a 0x3fc184440d881a) (w 0x11342298d84882b 0x216a20bc07d108e 0x6242b747658572 0x1144566837f09e6)) (q (w 0x216c14a8451889a 0x173c1f448199142 0x25c6ca889d0796 0xce44188947011e) (w 0x2ed41bc8945195e 0x2b341bf850909f6 0xabc3ff868b0886 0x11344238651052a))) (q (q (w 0x224443e888d08a6 0x206426484c3099a 0x1b8436d885b1142 0x1f43268651081a) (w 0x1036229844d108e 0x1ae425183cb0c41 0x136c26c889110fa 0x143c04284c70812)) (q (w 0x1dbc3c48551111a 0x18144a386f709f6 0x27cc65783391062 0x6840c78379128a) (w 0x1144566837f032e 0x228434584170ffe 0x110c37086db10b6 0x1f43268651052a)))) (q (q (q (w 0x1f14229844d108e 0xa545ea4085881a 0x194404288950eca 0x114c226884700fa) (w 0x12a203ec40d0f8a 0x1364355408581d6 0x76e2bf81da881b 0xe1a20bc52913dd)) (q (w 0x35cc18144438376 0x26cc190444d860a 0x114e28686ae88a3 0x89a3b2c3cb0945) (w 0xb5c521476f80a6 0xb4452f47c58d0e 0x206616b83088fff 0xcc41bd483181d6))) (q (q (w 0x1564212855c908f 0x144c2438d9c90b7 0x223625e88c090fb 0x22462c4869f1b3d) (w 0x8ba275c4eb0cf5 0x35aa44ac0a7015a 0x22662c28b7d0042 0x226244ec0290939)) (q (w 0x7411548998bae 0x78c42a48a183e6 0x1940138262934b 0x1241d98d229367) (w 0x2cbe27b875c9487 0x21a464c07d1191 0x1f44c1408780fa 0x277e03e89de9307))))) (q (q (q (q (w 0x2492486c07d1219 0x1f44bb492580fa 0x25f603e897c92ef 0x2cea150c07d0541) (w 0x1f44dc4b3b80fa 0x2bce03e8af29373 0x1592415c07d1055 0x1f455f456580fa)) (q (w 0x26f603e89bc957f 0x2ba24e6c07d1399 0x1f44854ae980fa 0x2bb603e8aec9217) (w 0x29c243cc07d10f1 0x1f40074a7180fa 0x2e03e800a801f 0x2eaa5d0c07d1741))) (q (q (w 0x1f45044bab80fa 0x85e03e82169413 0x3312607c07d181d 0x1f46384cc580fa) (w 0x2a9603e8aa498e3 0x35b24ffc07d13fd 0x1f40844d2380fa 0x21ce03e88728213)) (q (w 0x33fa680c07d1a01 0x1f41854cff80fa 0x286e03e8a1a8617 0x36c2692c07d1a49) (w 0x1f46a14d6b80fa 0x35b603e8dda9a87 0x223203ec07d18ad 0x315e28c888d8902)))) (q (q (q (w 0x35ce2af84d90a6d 0x16fa6c2c3930939 0x2a3c1904d958c56 0x81c19483029b3f) (w 0x376e1398c889b63 0x37762c281f50b4d 0xc0a6f0c16b0235 0x12da6f9c02f0062)) (q (w 0x23242b844b79192 0x37ee31780869beb 0x2ba436986d10a92 0xbc01984b49bfb) (w 0x1a7416b867a9bff 0x380e075811a9c03 0x381631585d90c99 0x32ea4dfc2d7137d))) (q (q (w 0x18542d54e078c56 0x2c3c64e098776 0x18ac4c74e0b801e 0x3c1c94e0d8dba) (w 0xefc1dd841f1c1f 0x3c00580109c23 0x2c007878e9c27 0x385e26085749c2b)) (q (w 0x24b270cc48709e1 0x12ec005800f072a 0xb641ca4e1b8a2e 0x387e70885a69c3b) (w 0x314a710c211010d 0xc32711c2151c3a 0xf8a712c36705ae 0x5047094e278852))))))) (q (q (q (q (q (q (w 0x170c69b8e1c9c27 0x35d269bc677042a 0x1f5a439c8730062 0xc7465d4d5d9aba) (w 0x176c31585c0863b 0x386e2888e1a9c53 0x171e2e3879f0b7d 0xc7631585db0639)) (q (w 0x1f723cfc5450da5 0x17a46044e2b818a 0x242c01382269813 0x82716c0451a16) (w 0x85463d4e2f8bae 0x136026808698f7 0xca430c85230da9 0x38ce57d8e109c63))) (q (q (w 0x38d669f8ae91371 0x38de0438ae9168d 0x2b632680ad0c9d 0x231271cc6330b8d) (w 0x1b2c2594e3b9412 0x38f63398671060e 0x1e12680c00b1a01 0x21a71fc00b001e)) (q (w 0x3c3df4e418372 0x3916194837a9c87 0x1b3a723c213010d 0x2352724c69b0a8a) (w 0x41c4dd48d58bb6 0x7140d980869c97 0xefc10085a89c9b 0x394634e8c409c9f)))) (q (q (q (w 0x394e34d85450db1 0x8ba72ac4ad0db1 0x2c6272bc2150616 0x1a6c3cf4b198d32) (w 0x396610a830a8f3f 0xc0a72dc46d1619 0x38741844e5d842a 0x314e10a8c7b18a6)) (q (w 0x194472fc45507c5 0x29c3284e618736 0x390e0058e429cc7 0x388a732c0290b4d) (w 0x388e33b82151c5e 0x1f74717c5db18f5 0xf9c4f6803c9ccf 0x33c0718bc69cd3))) (q (q (w 0x7c01583f89cd7 0x2fe65fc8c1e803f 0x307e06280d10f25 0x39b606280d10f1d) (w 0x39be6da89f50d71 0x39c66a681291c75 0x176c2e186770612 0x1cca739c2150d0a)) (q (w 0x39de3d38e759202 0x307a73cc54d0971 0x111c5c54e7b81aa 0x3e405a82e09717) (w 0x312e19d8c4a9cfb 0x13dc28285e913e9 0x3a0616382e09cff 0x3a0e0c6819b0de5))))) (q (q (q (q (w 0x34da0cec19d1aad 0xca41bc82950bb6 0x1a140838e5d0612 0xafc5234e85842a) (w 0x77414a82df06f2 0x1442ee89a7045e 0x39c2743c2150d0a 0x85416b88191a7e)) (q (w 0x24044254e898d0a 0xc1433b85c69d17 0x270435c83290c32 0x3a3629482150d0a) (w 0x3a247458e8f9bd2 0x38bc3d34e8b9d0a 0x1e9a717c21514b6 0x32144274e9181a2))) (q (q (w 0x3a2c3d88e729d27 0x3a167428e8707aa 0x203c7178b9b1039 0x2e6e74288251d12) (w 0x2d62717c3d51ce5 0x3a1c71781071032 0x1a145cd881f0f56 0x296c7334b9b842a)) (q (w 0x1a5c7464e2f842a 0x38bc42f8e89107e 0x2e6e5cd886110ce 0x1a5c2528831107d) (w 0x8543428e8d0cb6 0x171a418c85f0a52 0x30d22e3c3990522 0xb4469f82151ce2)))) (q (q (q (w 0x1325cdc6851736 0xa641bf404d805a 0x399e1e587de9c5f 0x105c4014e718fda) (w 0x1d743868e7c9ce7 0x3a1e33389de9d0b 0x1f92744c27d0b6d 0xa841354e8b9a12)) (q (w 0x15541bd4e958c22 0x2eb634b8bac9d2f 0xd942a64e9990a2 0xe5c20c8e770972) (w 0x3a6e3438d3f060e 0x34474d82d71ced 0x2f7425c4e77818a 0xc0a74dc4730cb6))) (q (q (w 0x3902710cdf31c42 0x17941174e41835a 0x3a7e25f8c1e9d3b 0x1f12750c3cb07cd) (w 0xdec751c8490652 0x12fc3f2819f108e 0x67442d8c7e9d4b 0x186c30f8d4f1566)) (q (w 0xf2c2e7819f1a0e 0x205c40a87d5103a 0x1ae430d875e9567 0x1f9c63286f709f2) (w 0xb8227cc85b178a 0x19841704c7f93ce 0xc0c10385b31a0f 0x67c1bd83290d6e)))))) (q (q (q (q (q (w 0x207444087e70b9e 0x353e2948ea51162 0x196c34b84a51095 0x210c653884a9d4f) (w 0x3a6475386bd0662 0x14a4480881c9d33 0x13e2589ce991626 0x674625837b0672)) (q (w 0x13e644087e7033e 0xdfc2ae885b0a65 0x34c40cf833b0c36 0x111c73886bd0d72) (w 0x1294254865b08f6 0x198c170485b89f2 0x208c4588e99894a 0x3a7c752485b90b6))) (q (q (w 0x2ec430d8c8e9d3f 0x1c3c170865d184e 0x2acc62584f91cfa 0x1fb227cc2eb022a) (w 0x35442d84f91a12 0x13e406a8d4e89f3 0x32d45cd8e9f099e 0x69c5d2864c90b7)) (q (w 0x186c2fd89470bca 0x34c462589f30c32 0x2b3428284f71a92 0x22a444585290d16) (w 0x2ace26284cb1146 0x186c4a381a71aad 0x34c4625850509ee 0x22043458acd1a92)))) (q (q (q (w 0x39fa5d2ce99111e 0x2b346a489f31b6a 0x20725d2cba50d16 0x2e944118815194e) (w 0x2e1c39f8cb0974b 0x1cfe296844900ea 0xa644dc8e871005 0x34c4194873f0112)) (q (w 0x15543f3837f06f6 0x1aa45668d09085a 0x2e9429488b10d16 0xbc0838b1305ae) (w 0x1b8c559885b01d6 0x1baa39fccb51736 0x344715485b83ca 0x2c4e5c787da9567))) (q (q (w 0xf5c3438e9b1566 0x30925d2cb9b098a 0x3443ed8503033a 0xd0c3ee86b90c36) (w 0x20fc16c8697068a 0x2e9419487c5060e 0x216434384c510ae 0x2aca0cecb9b10ca)) (q (w 0x67442e43438e7e 0x2e7c42f419d897e 0x1af46d885b49567 0x2e96251865b0cbe) (w 0x132c42b85cf0796 0x67442f8ab310ba 0x2e6c43283430fb6 0x27bc42f419d8e7e))))) (q (q (q (q (w 0x132c65388568687 0x41c42f834310ba 0x2e6c432819d01d6 0x344589419d8e7e) (w 0x12e46ac8473072e 0x12fc262885d07ae 0x14a442f8687020e 0x1cfc3ce819d0a46)) (q (w 0x35c1cb419d9736 0x371429184b91ab2 0x131469f830707ae 0xd0e1688b9b0d0e) (w 0xd0c39fc0db099d 0x25043c94ab3833a 0x34c06380d70f16 0x35c3c74c258996))) (q (q (w 0xd0c6128529018e 0x1e3a1a1c19d1566 0x7dc3c94ab383ee 0xd0e0918342984b) (w 0x1f6c2818e9b0921 0x21741eb832901a6 0x1a1c25f84c5060e 0x2c4a658cb9b05a2)) (q (w 0x132c42e847501a6 0x674658885f0e7e 0x7dc3ee419d8686 0x48e091819c8687) (w 0x67606880c50021 0x63466d82c511d9 0xdec1bc82e10b06 0x6743f48e8109fa)))) (q (q (q (w 0x12442498bc10746 0x21c19480891d36 0x213412a87c506ca 0xf5c44185cf1202) (w 0x1a1c25f84c5114a 0x160e3d58893116e 0x2c4e37487290419 0x32c606c80c90021)) (q (w 0x172c2d94d4f899e 0x1ca430d83ab041a 0x1bd437487590e9e 0xb1400d8d310dd6) (w 0xb84173865d0cc2 0x6743f48e8109fa 0x229423a84911782 0x353c1ed84cb1312))) (q (q (w 0x22dc1758583115a 0x245411344fd9126 0x16d41038a090b07 0xf2c25386630cbe) (w 0x207c3d588830b9e 0x15ec66d474f915a 0x254697871b116a 0x224c1bd8379052a)) (q (w 0x353e5048d2e9783 0x16cc16282c71625 0x353c45a857b0cca 0x2f0419c86b70d6a) (w 0x1ad60a687ab0026 0xde404a82970e35 0x28241134bc186f6 0x45435a80109aaf)))))))) (q (q (q (q (q (q (q (w 0x4235ac86105d6 0x1eac2e588b51a9e 0x2340a746b58d6a 0x1c54741813906fe) (w 0x6c69886eb11da 0xb9c4c4865d058a 0x1fa4740890105c2 0x27bc29785310d6a)) (q (w 0x1d3c26588a508ea 0x3fc0818129115a 0x207c27e80eb020e 0x21844498b9b116e) (w 0x33bc45a408d8246 0x4e606b80108253 0x7dc008414f818e 0x234091814e89fb))) (q (q (w 0x338c73b87ee811b 0x48e45c8107104a 0x356435ac0d70ef1 0x34c3f789410a46) (w 0x131445583d70246 0x1de2091c8b9097e 0x23b6068874f818a 0x22e467189898fde)) (q (w 0x3243bc4d4f811a 0x353c4558db181b2 0x1e043114d4f811a 0x34c5c787ee9c57) (w 0x1cfc26588ab08ea 0x22cc45c8d4f104a 0x2345cd88670246 0x19e470e8a52811b)))) (q (q (q (w 0x1cfe04c855c8247 0xfd25cdc42b19cd 0x2172673c3b50bbe 0x34c06d87db173e) (w 0x39de06b83949a9f 0x41c5528e7f818e 0x41c5524e878d0a 0x3a6e23683fc954b)) (q (w 0xf2c042c0851749 0x3a7e2948ba58b9e 0x22bc45d8ea5910a 0x37cc40c83729d4f) (w 0xbc018807f0102 0x2a9406883949d53 0x4b4055897c9d57 0xee44c68c3101fe))) (q (q (w 0x1442f183fd07f6 0xf2c29480849d5b 0xe6c2cd4eaf8b96 0x15ec2e585b48b37) (w 0x3a6e2f28e9a9d63 0x27bc25483cb10fd 0x2aec1e085a09d67 0x39c42e780849577)) (q (w 0x178c1fd40858fbe 0x263275ac051076a 0x3ade02885e5008e 0x1faa755c0c51d55) (w 0x3ae6453882119c6 0x296c72e8e2d0729 0x8543428107154a 0x1a147548e8f1d77))))) (q (q (q (q (w 0xb5c5234e8f811a 0x67c480884b06f6 0x85434287e7103a 0x3af66a68e3a948f) (w 0x1a142eb8b7d134d 0x196c74649a7842a 0x218a746c529094a 0x37147104eb19d62)) (q (w 0x14409681b9035a 0x6b62948ba510ae 0x20c20dcc0d90fb9 0x32d47454dc59d76) (w 0x3b0668487d49d7f 0x3b0e06480d90729 0x1a1c5528eab1d7e 0x32d44514ec5811a))) (q (q (w 0x35465a8c1e9d8f 0x3b2668487e6983f 0xc1c279866b1b09 0xafc19485591be6) (w 0x3240c482e11562 0x3a626c2c12d01b2 0x3b0475f8d8501d6 0x13e26c2cec90a52)) (q (w 0x3b242948d8500a2 0x2347628c1f1d7e 0xb6465a879289f3 0x1a1472e83091c5a) (w 0x3ac7464c1f842a 0x307e06a8ec7183e 0x307c5238e8f1d81 0x13e43428ea91d76)))) (q (q (q (w 0x1a1c75544f9811a 0x32d475b885c948f 0x6b45d280ff10ae 0x291c1ec885f0a52) (w 0x6b6432879d011a 0x37140d68d090fb5 0x6b604684f90f3a 0x1fa227cca0b0259)) (q (w 0x307e566850b033a 0x6b460f8cb11149 0x307e75288ae835b 0x22040698a4f0fcd) (w 0x36346124a4f9146 0x32c6103822703ba 0x29ce61a820714e5 0x40c6aa8a091961))) (q (q (w 0x21fa539c0c714e6 0x34c53987df1282 0x172460f8a4f0a52 0x292c4434a738bc2) (w 0x22ec4588c1f9152 0x3382539c5e114e6 0x282415d810312fa 0x1e1475787669963)) (q (w 0x7dc0fc8ab30f1a 0xb445398cb10462 0x2a9475481ad018e 0x31c09c808d07ae) (w 0x17846c54139835a 0x2acc52788af01ae 0x2dda539c687018e 0x36160fc85e101ae)))))) (q (q (q (q (q (w 0x21fc4a080d30109 0x22ea042ce9f0a52 0x29cc6c28085183e 0x25043ef40858cd2) (w 0x13f41744a7381a6 0x31c1688139010a 0x39dc5524085835a 0x25c40fb82308273)) (q (w 0x3ab416885e51962 0x3aa409c83d909fb 0x21404681ad018e 0xee40188392983f) (w 0x31c1fd8971129e 0x1a1c1ec80d70bca 0x2340d68085183e 0x8547548ebc810b))) (q (q (w 0xb4406d80850d0a 0x1143c74085835a 0x14a45d28a7292e3 0x2e9443f4a738f1a) (w 0x29ce2948a731152 0x307e028804512e2 0x172c1e583a107cd 0x229444188ad116a)) (q (w 0x1ffc60f8cb1916e 0xf5c5528035035a 0x31c046808500a2 0x1446c24c1f835a) (w 0x29cc5274d858cd2 0xd46c28cb11d4e 0x31c3438051008a 0x293e04281ad183e)))) (q (q (q (w 0x353407f85c7010d 0x3a1c10a89b9186a 0x12c06d8a4f0d0a 0x234042802d008a) (w 0x215a042c1ad05a2 0x217c2948ba509fa 0x21843ce813907b2 0x6b4063808510ca)) (q (w 0x353c42f44fd811a 0x21840d684fd0d0e 0x1a1c55244fd810a 0x215c1eb8e9f10be) (w 0x23443284fd00a2 0x20c227ec08510c2 0x6b404684fd1d0e 0x6b406d808510c2))) (q (q (w 0x6b60ee88ea810b 0x1fbc5238c7d1165 0x21404688b919c6 0x171e069882489fb) (w 0x22ca09cc6870271 0x1fbc281813914c6 0x23406388b90b8e 0x23604284fd104a)) (q (w 0x22aa09cc3ef07ad 0x1c0a046c085011a 0xfbe65786ab1946 0x23227ecec319e5) (w 0x209a042c0851b62 0x1fe2046c3370662 0xe843fd45c78406 0x2c441794831900e))))) (q (q (q (q (w 0x186410385c0948f 0x1cfe04a873e949f 0xf0a539c1fd0f25 0x64c6fc43c3804a) (w 0x307e3368d64954b 0xbca61ac27b05e5 0x31f61388275141a 0xb6c09f8d89001d)) (q (w 0x23d616d88f49947 0x30a2658c3b90b55 0x1a2c19b8acd1d2e 0x1e2422c86f69a9f) (w 0x1af222cc62113ea 0xb6c3ee4c5198a2 0x6e606481b89acb 0xb7a07dc70f01f5))) (q (q (w 0x1fe2387c9d503be 0x35ea6c2c0d7018e 0x7cc3fc4db183ea 0x112c22486be9b8b) (w 0x31c06b87dc9bf3 0x31c06b87929cef 0x3a3604c855e9d0f 0x29aa1bec1a706fa)) (q (w 0x353c42e4a6b8b96 0x3a3e0428cb51066 0x1f5a61bcc3718cd 0x2144738d0901aa) (w 0x353c4064e8f9d1e 0x1f5a747c0851d1e 0x1a2c54f8e9781a6 0x3a3e0428e8f1a9e)))) (q (q (q (w 0x204274cc5d10bdd 0x3a3c752c82911ce 0x39de7478e77010a 0x39dc747c8e7106d) (w 0x53c40f4ea7810a 0x39de73b8ea7029f 0x1fa2753cbb50e35 0x36c40f4eab8a16)) (q (w 0x255e06c89569d5f 0x1ad641280c70d69 0x31346578de70a55 0x214473883c9d6f) (w 0x21673b86b51cee 0x1ad66268de30a55 0x378e34a85270d79 0x7ba73bc9d505bd))) (q (q (w 0x2abc3ac8721195e 0x27cc00d859313aa 0x13ec28482e70926 0x29dc33182c5058e) (w 0x1c8665a889305c2 0x21bc4ac86a113b9 0x99451e88f7047a 0x17ec12681dd1002)) (q (w 0x212416b89f305ce 0x3a2c4808dcd052a 0x22940d28d4f06fe 0x1c8604287210f8e) (w 0x2b0c17084fb17a1 0x81c01a822a90df 0x23e647c89de93bb 0x21ba5e8cc170fd1))))))) (q (q (q (q (q (q (w 0x11fc332486f995e 0x32dc08d4d4f93aa 0x379e6578de69b9b 0x117401f86fb0ec5) (w 0x4740498bc907c2 0x16ca01fc4950abe 0x347c42e445d84f2 0x18d2390c72110c2)) (q (w 0x5c01f47638516 0x3a2e16888cc9793 0xf941f585cf07a1 0x4745e4849487cb) (w 0x355e6a68d569793 0x1a9a75dc6010d4d 0x4342594ebd8bfa 0x184432b4ebf8912))) (q (q (w 0x8061008e949d83 0x1aea74ac0250781 0x1c0a5d7cdc9175e 0xcfc38c4ec38342) (w 0x207c60b8bf68e33 0x1ac41ba848d0e42 0x63c6f34721996a 0x3b161bc837b052e)) (q (w 0x1dc2763cb9306f5 0x1e2a764c1f103ee 0x1a7c59941f783ee 0x1adc2db4b33883a) (w 0x16de5d285cf0796 0x173c1e586b718c1 0x11d43b24ecb974a 0x3b3e06987ea9d9b)))) (q (q (q (w 0xe5a4afc5e512bd 0x294c75480d7018e 0x39fe73f84c30d0e 0x3a42754c5fb13f5) (w 0x4140964e91818a 0x3b4e1ec895e9da3 0x21a76ac0c71d91 0x34562f28a091a2a)) (q (w 0x282468a82110451 0x1a7c0074ed78bca 0x144c28d8ca39946 0x3b6e00d89d49db3) (w 0xc8c11e88c902b5 0x3b7e0ea820e9dbb 0x1c6a5f2c18f17c9 0x3743c7471b82ca))) (q (q (w 0x3c00587669dc3 0x3b0e0c78ec29dc7 0x3b966ce80651709 0x3aea519c6871465) (w 0x363c3d94ebb8a12 0x3b544c24ee78f6e 0x3ba674887d49dab 0x213a775cee71daa)) (q (w 0x6846404bcf979e 0x2efc2494eed86fe 0xb1416385b3041a 0x11d417082e70cc2) (w 0x1ed43e28802977f 0x9d46f388d29ddf 0x1aec1bc837b0a62 0x13ec284868b1562))))) (q (q (q (q (w 0x9d45b848d3959a 0x1c842a888d306f2 0x27ba469c68b0d76 0x2dc635b85e91d0a) (w 0x3a16017810f010d 0x3bc662080d10ff1 0xf0a5f9c2d117e5 0x19f458c43c38872)) (q (w 0x26fe34089be9633 0x3922712c6811c49 0x19fc7294e498cfe 0x3afe3438ebe9ca7) (w 0x2c5a748c0d31d21 0xbc6b34b178986 0x37762eb8ddc9acf 0x388a700c6811c01))) (q (q (w 0x13c74d4e238cda 0x35ae36e8d6a9d37 0x2a02521c5dd1485 0x19fc18e4a81898a) (w 0x38f63408e3c863b 0x396269bc66d1a6d 0x1c1004e598d0a 0x356e0fd8d5a8403)) (q (w 0x35b231fc5db0c7d 0x175c6294d6d9a7e 0x37f63408dfc98a7 0x355a716c0071c59) (w 0x112c22c4d579a7e 0x55603c815488b3 0x2ff2725c6871c95 0x17745404ef385a6)))) (q (q (q (w 0x2a063408e348bbb 0x314a6b6c2d71ad9 0x1a446e54c538d0a 0x37be2e88dee9b97) (w 0x55271ac6851cad 0xa5c6f341558822 0xde404a871a9bcf 0x3614406471b86f6)) (q (w 0x59c4f382f49b0b 0x39945bb416782d2 0x395e0058bc682d3 0xc32506ca0d14e9) (w 0x3baa77ac685042a 0x1a2c35486031256 0x1e2a775c7ff0f9a 0x3be606b8ef7818e))) (q (q (w 0x1a2c4958efb81a6 0x33c3df4eeb9dd6 0x37c3df4efd81c6 0x369c7214eff819a) (w 0x34ca780c2d7167e 0x34ce1888d551a62 0x1a7c3508e110939 0x1adc2d84f038ce2)) (q (w 0x1adc64183029e0b 0xf2c5688ecd01d6 0x33647694c838652 0x3b4e26680510f8a) (w 0x264a783c02b0725 0xbe24abc5e312ae 0x293e07a8a0d149e 0x2f86231861317c1)))))) (q (q (q (q (q (w 0x1364784c47b0945 0x227406683929e17 0x38c3c54f0d893a 0x348644e8d209e1f) (w 0x278a64dcc9b14e9 0x42628c69718a2 0x2152788c0cd01be 0x27cc67c8c91058e)) (q (w 0x78c0f581e705c2 0x326e07a8c9a9e27 0x3c562f485810b61 0x4278bc6a11c21) (w 0x168278cc0e3019e 0x81c17c4f1b8c1e 0x2bee34f8afa9e3b 0x3c7e30285ff0ebd))) (q (q (w 0x32bc790c42d0eb5 0x21ba791c9f3159a 0x297a792c9eb0746 0x13dc78f4f2785ae) (w 0x3cae26b8e109e53 0x13646044f2d8b56 0x30264f98acd085a 0x13c2797c60f0b55)) (q (w 0xb9a798c4b90c86 0xb2453a4f3383ba 0x3cde2f983249e6b 0x234279cc03b07d1) (w 0x317279dc33b0672 0x278417a4c5d8a52 0x29dc2848ec49e7b 0x14243aa4c1d983a)))) (q (q (q (w 0x82c1048a7a9e7f 0x1e927a0c2f305ea 0x305c7734f4385a2 0x2612773c2dd1daa) (w 0x29ce40080c714e6 0x3b9e4cf8ee70f8e 0x20cc7a2cc171d2d 0x3b9e19b8ee70f72)) (q (w 0x172c2e88cd9110d 0xa41e24f4785ae 0x305c3d98f0117c2 0xcc419487bb0f6a) (w 0x36044d24f49933e 0x22024d2c57b1b1a 0x26967a389a50f8a 0x2ec43ae8bb91cdd))) (q (q (w 0x2ec42a889a51773 0x2dc45df49a58d16 0x3e42534bbf9762 0x1d743a8870d079e) (w 0x269423a8bbf1496 0x3aec27d8ee91d02 0x27cc566892b1762 0xcec19b868b19f2)) (q (w 0x26961948f470672 0xf240838b171c41 0x292c04489ed1096 0x1aa428485fd128e) (w 0xe843458acd1b26 0x269442288430ba2 0xcec19883291e92 0x2696773899f0672))))) (q (q (q (q (w 0x15ec1e58f051749 0x1f1466c88a31152 0x212443f8f4705ae 0xcc419489a50f8e) (w 0x3146e28cc6934b 0x3bc434f86a11722 0x2343f98c170fae 0x267c4d287b91066)) (q (w 0x1f324d2c3370652 0x3b2c45d4b179df6 0x3e43e28cd9115e 0x1f341948f1f0e26) (w 0x27cc41c82d7112e 0x2efe7408acd09f6 0x38fc5f080d10789 0x371616b8b3f1b4e))) (q (q (w 0x20846e28bbf100d 0x213c60b87eb162e 0x1f3444288a71072 0xcdc1988329134a) (w 0x4fc76e49a58676 0xecc3df800d162f 0x1ecc780806517c2 0xca44cf87b5182e)) (q (w 0xcdc3dc83310f76 0xb747754bbf8f8e 0x38fe02889aa9b8b 0xcdc6e2892b1d2d) (w 0x180c5394e978d16 0xcdc74b88330d52 0x29ce34589a5177e 0xca474bc2d71da5)))) (q (q (q (w 0x2dc44da884a9d97 0x180435c8acd09f6 0x1f64422868b0d52 0x6f45a48523190a) (w 0x3b2c4078c850fb2 0x26d619d83370662 0x2f841d980c50ff1 0x3bc434f86a11722)) (q (w 0x267c3f98c170fae 0xcdc19489b5011a 0x212474b8832811b 0xcdc1988329011a) (w 0x23653989a5177e 0x1f3441c8e97109d 0xcc419489a5011a 0x1c843e3408d866e))) (q (q (w 0xece3588375010a 0x2361d98afd0119 0x269600680070f7d 0x6a24dac08d11a5) (w 0x2545da829d0e3a 0x1aec1bc837b04ea 0x1544345899f0353 0x1c7660b808d0766)) (q (w 0x1c7638e88971369 0x26d652a824d1b19 0x2342539c4f31b39 0xdec0cd818d18fa) (w 0x229a5a4cdf906f2 0xb3c1064b71933e 0xb3e6988d331aaa 0x212231fc63f11a9)))))))))) (q (q (q (q (q (q (w 0x18fc45482cf139e 0x7c4419887f07aa 0x1cbc35d86191146 0x18042fe84ff0ebe) (w 0x222c3548acd0bf6 0x179471f42cf8d16 0x20cc73f82ce8c7f 0x1ac41ba863f1692)) (q (w 0x3c4c17342cf9002 0x222c5b882cf1036 0x1f1c04683b3114e 0x1c745b842cf8e3a) (w 0x2341d985510352 0x3cba046c68b059e 0x2c5c20742cf8762 0x146c5f08065077a))) (q (q (w 0x1baa1dec7911e02 0x794127470f8e1e 0x1cdc045870f0002 0xdfc78f89470eb2) (w 0x379c74089f3195e 0x93e56684fb0a12 0x1c3c38ec1e505cd 0x3c9c12787b68e6f)) (q (w 0x1eec3dc83bd0f6a 0xcc419b833b0672 0x1f0c04683b30652 0x1f0c4698c170f66) (w 0xcec198824e877b 0x764106424f8672 0x3c7c64185b70e5e 0x3bec40e88151046)))) (q (q (q (w 0x305c56684fb13e6 0x3a5c66c8339066e 0x1a2c5d882d70f8a 0x3d1440641d98652) (w 0xecc5d8824f03b2 0x7663458337077a 0x3714422824f101d 0xcdc19881d9104e)) (q (w 0x1d542f58c8283b3 0x26e2127c7fb1012 0x7d44db8d7b0096 0x3bba2dbcdf30bc2) (w 0x27cc2fd85b7049e 0x163456684fb0a12 0x3a5c16b832919b2 0x16ec514424f8652))) (q (q (w 0x19444af8965051e 0x1784266846900a2 0xf02469c2af0c22 0x1f5c663826b00c6) (w 0xabc59c88d3182e 0x93c3f9861103ea 0x1a2c04685e11762 0xecc1de833703b2)) (q (w 0x2ce40228c30849f 0x7d46f989b70b6e 0x93c41387f50c22 0xca4198833703b2) (w 0x76604685e1077a 0xdec14c82971d4d 0x15443458c1706f2 0x7643458bb10766))))) (q (q (q (q (w 0x1a2c60b81a8849f 0x93c0ec83b30aa2 0x76621c8e948353 0x3b640ad80bf1dc9) (w 0x1e9c11e813f1192 0x331c032802b04d2 0x369c5c2851b17c2 0x148c40682d7167e)) (q (w 0x1aec35c8329066e 0x2342127c797055e 0x1a7c6c443b38122 0x234e34f8f368b6f) (w 0x257e5ce8be51c5d 0xdfc08e80911e75 0x2c5e3458bb092cb 0x15f42cc4b4992ca))) (q (q (w 0x3c9c67c88069763 0x14244e787f317e2 0x2d240d08acd09f6 0x2efe19c833b066e) (w 0x251a63ecde706fd 0x331e63e8c838342 0x2b3465784fb0a12 0x2efc58b83390676)) (q (w 0x34ce76d82e6977f 0x34cc3f8824f0fa9 0x2ef423a896f0cca 0x17ac2f487770d72) (w 0x6844a38be50e0e 0x2c5c39085511692 0x1a2c5df83390676 0x17ec566850909f6)))) (q (q (q (w 0x2c5c63e424f93e6 0x320c566850909f6 0x13ec284824f195e 0xce419d8b17159a) (w 0x17a44a3424f982e 0x1aec27d850904ea 0x2c5c3458acd13e6 0xdec0c78379012a)) (q (w 0x2f3a127c24f0e43 0x25940d0894719f2 0x1f6419c833b162e 0x2b3428484fb182e) (w 0x3bb25a4c24f0662 0x2efe19d8caf1bce 0x27ac4b28d3317c9 0x2efc5a4880f05c2))) (q (q (w 0xce456684fb0a12 0x1c841278b170662 0x1c8636d89ca849f 0xe9c56949658d3a) (w 0x10ac37843a78a12 0x1aac3578ad30d1a 0xecc08e4b499b26 0x76a5dfc37f0767)) (q (w 0x2f345df41db8472 0x2f3e2918b248473 0x251a63ec6010d5d 0x320e6c98cf9074e) (w 0x8e4699c27306fd 0xd3c5a487448473 0x24ac32d89208e8b 0x36262848de69243)))))) (q (q (q (q (w 0x2b4c357842b1bcd 0xcd46c4cd931b12 0x37e679388b49b8b 0x38fe3018f271179) (w 0x1a2434e86a9107a 0xc3c5e68a229cff 0x8e412782991b8a 0x1aba11ccd3306fe)) (q (w 0x1d743b94d338c0a 0x93c19a8b250a6a 0x17d62fa8c449b8b 0x15274ac9f10da1) (w 0x6612982510032 0x1a7436889f1063d 0x94606e877880ab 0x94274bc7ef1882))) (q (q (w 0x146c032815b0176 0x22e440587ef1afa 0x94634e869f0d42 0x251c753c5091a65) (w 0x63c1998d93195e 0x37e2765c2390342 0x1d7c37f80190c06 0x20dc6c98caf1d4e)) (q (w 0xca418f82330e42 0xca46208ee105a6 0x2e4c39087e69bf3 0x6840cb8df91da7) (w 0x3b2c11c8377034a 0x38fc00c4df98652 0x3a9c71fc75f0dfe 0x37e441e8d93195e)))) (q (q (q (w 0xca4127831f0466 0xddc0d0819705a6 0x1526fccecb0472 0x1b6c2e3839b1652) (w 0x17ec30188390926 0xb4c3af86ff0032 0x32bc6c98475048e 0x37420d40199d4e)) (q (w 0x91c00c8b430486 0x2fdc1698c41063e 0x1f5c61682428033 0x65c12780191726) (w 0xc7c12381a50342 0x38fc41e401985a6 0x6840cb824f0032 0x9dc7538caf1b26))) (w 0x3a9c6e28a2304da 0x93c6fc8d93195e 0x6840c7830f0652 0x6611c8377034a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(5,128657491853445),(7,128657491853459),(8,123155101286496),(12,5071065445194639973580635164221465),(15,8560226109437932511365),(16,1044961022799298693),(31,3579082728196762968068),(35,8560248627436069265541),(38,905319193217540233),(41,900803498022609028),(58,1824000733125787664),(62,1153027620029571206),(66,139653010686105),(67,95668115996806),(70,1026937271796375576),(82,127554490237073),(86,1153052362330144913),(125,14647102120587623063570),(126,212949262803023434589264822288),(132,9076667379610173989008),(136,819742003801809042),(137,963857191877664914),(145,7969961814379738636420),(148,8412724156710349512733),(149,13423091849),(151,698125016612954162),(156,128108541304969),(163,120409074008211),(165,544759510605740353169678114956),(167,123155570753588),(170,340316931007193313763440874919893052563589),(171,14832353435),(175,549474892626935839),(179,571991241227755547),(180,8560320698774942449828),(206,123155839656032),(212,954832945695694872),(214,11073445941),(220,117110874513472),(236,116561655931021),(237,49515893028487522547644576202355933219),(251,815242252733530140),(256,1031419433027993733),(267,69822587350213885338714246),(268,126456052408487),(284,56520418364792953832210457),(288,1058452027854962863),(290,6862981524623493202060),(295,69824693149721),(296,621502423681769881812190199836),(298,102816619552918),(301,53199119357142800555049013),(302,486445391383437348),(322,77380624464303882124443856),(336,97318390186118),(338,8560190076241860485272),(346,1153052360249286801),(359,1044961021390299300),(382,8191322751510859112615),(385,104465886920854),(389,74356059173768195860537478),(398,1148544913673740454),(401,104466155389082),(415,32439284260889),(417,864790645331607616),(418,69825498406943),(446,436899745752399889),(457,108311694327940),(458,13355860100),(459,116008275722372),(460,124804368744580),(467,6778691661),(473,23575861470594266705412121),(478,7822104104220903350296),(480,954875284611965060),(481,125357748953229),(482,1026937276696404100),(483,1026937276964839556),(486,179226167279687),(487,179227241021511),(488,179227241136199),(490,14362935495),(491,15436677319),(492,15436792007),(498,12027664489611946131464),(502,77380034168492421826535621),(503,36875816517902552204034064),(507,7969930299079226622021),(517,1824016129241759820),(518,8188059739),(519,112709740839044),(522,9076622340864584392851),(523,572010484829167638),(524,120406322233476),(525,129202415255684),(527,128657491853447),(538,1026942225304035460),(545,869299193499590809),(550,7010587004609114628248),(551,29139205824517),(552,75566497671438363855782042),(553,7248388125),(556,274854729019146898384798203934),(557,436899746289295377),(558,4058752127208773902383),(568,1008921229187940496),(572,6174711827),(575,14647120165776485146642),(581,1126021967399051411),(583,67626139820100),(600,999917878962077846),(603,5192928275965058066074050271355014),(629,9076816020391130185906),(634,6510305365),(636,7969682573058013405246),(638,118211795673241),(658,32040113316027771239383056),(661,262472608100391528860559532080),(665,262470492148165809931658051614),(666,12913288357932669026334),(667,12913288357382577635358),(677,1008928926708973726),(678,1144037465621479582),(679,1144036915530088606),(685,3579091739247529959453),(690,9408852909017017884806),(702,30529029805962833669799940),(705,792724803009552434),(709,128658297356515),(715,53199119402182096639008866),(717,887268507200036900),(722,1062976521021980845),(731,1058448728716058778),(736,1071984270166769830),(738,34088551882774),(750,1040449724913057945),(759,499958389490360388),(762,131403183644839),(782,572024230066503727),(784,1648378493627318318),(785,1648386740300103726),(792,1148547113166889158),(794,1144045712696983726),(799,110513066713241),(801,100065961246871),(849,76775866181380614718013572),(858,262472608100391528860559532077),(874,1153061708313116862),(875,7674638256168789745804),(882,3689546993468761587716),(883,1751958535203831884),(884,216056316706820),(885,218255339962372),(886,9408740302525538148403),(887,220454363217924),(888,1806001730732277836),(889,1783468336479453200),(890,224852409729028),(891,1842015131635269648),(893,3350793),(896,1751943139087859728),(897,1765453937969971216),(898,14757800630218742456338),(899,1805986334616305680),(900,3187039),(901,14832058476),(903,1787958192144269316),(904,9224358429639325401245),(905,3350807),(907,17614096474918247351157474233877225490),(908,1360493835177742709518763744966642320336429074),(909,237713202408993703785947955224),(910,3557138437),(911,3350817),(912,1148555359034204350),(913,3252517),(915,3350821),(917,3252519),(919,3350823),(920,3219755),(921,102264380358714),(923,218256615251986),(924,29319329110498870263422992),(926,1148548761762881719),(927,53332622581777),(930,2555811416719890626032969739255838),(931,3350847),(932,9798975567),(934,3252549),(935,1144000627283624062),(937,3252551),(938,32947139744651717431099436),(939,102265050800156),(940,1783483732595425356),(941,262472305979671137239970709532),(942,1769972933713313868),(943,1837526928123871308),(944,32039854998555396720361488),(945,1144045712696983723),(946,463922444504809545),(947,109960961753160),(951,60452784982333112796184708),(952,94567798964268),(956,139647775703166),(962,125354124542052),(965,85771705942044),(966,126453636169830),(967,117657543147606),(969,116558031519828),(975,9445881518898898723006),(978,968378385771675801),(979,98965845475380),(991,83572682686488),(994,968378386040152217),(1006,105562915242048),(1009,1053962173263609884),(1020,100065357103158),(1023,15369429173),(1033,1126002723126517919),(1036,1107988324952621206),(1045,9408708775135029731462),(1048,8412616112100734443564),(1056,8634089657920746111004),(1059,69823350923296),(1066,2211045117290069408411910976716804),(1069,14646953510047129550866),(1076,108312365498509),(1077,463041867043928677747883294852),(1078,1053962173800874068),(1079,3136297815086557667332),(1080,986391133134307460),(1081,1107991623756079261),(1082,172883715272957970601425180759861584084996),(1083,135802438246554),(1084,58337570675921678262050950),(1086,8302034752697527656605),(1094,1031445275377049801),(1096,129208119943341),(1098,127557375934609),(1100,74357461333496025029214354),(1102,990910679573217413),(1104,1044931882184392837),(1120,8449599696438547857609),(1121,423386197889835030),(1122,127005875372168),(1123,900820541996081253),(1124,1013405584475791494),(1125,71333670855769177309012108),(1126,12148162733),(1127,1062949029674328204),(1128,2877912777172151681040),(1129,1067482316853887130),(1130,1153052362330136749),(1131,884795),(1132,1153052362061652113),(1133,11878801470),(1134,1941626),(1135,1153027619291340945),(1136,32039854985043495507607556),(1137,864796144299327633),(1138,3691421732),(1139,450613),(1140,9076798003793328914582),(1141,3959857188),(1142,139648514072702),(1143,53330676531229),(1144,1153051262348198033),(1145,1153051262348337297),(1146,9224480046622621261971),(1147,8707655931444088512657),(1148,619041353165953937988813824134),(1149,9445746397716004733073),(1150,53330676531225),(1151,71335257271255916770336908),(1152,483381),(1153,127554490146961),(1154,1044961022799421613),(1155,4501298322049729970221),(1156,125907034874022),(1157,105015240040582),(1158,1013416030708703366),(1159,127554960015524),(1160,1153027620231028896),(1161,55528894382125),(1162,11073396786),(1163,53332622442525),(1164,128106527227976),(1165,1810540),(1166,1941725),(1167,75318694191126),(1168,696349),(1169,5839167517),(1170,1013405584475758726),(1171,1044931879700439090),(1172,12550840484),(1173,8187977757),(1174,9076798002144061595846),(1175,1810485),(1176,9445777926758532939921),(1177,9076798002144061595798),(1178,122604070322286),(1179,35737349365785),(1180,139653010940059),(1181,1108016365720871078),(1182,129757741858980),(1183,436900847075991581),(1184,436900846606229533),(1185,9076770979996407218326),(1186,69823350890544),(1187,32039854985043496313012240),(1188,572024229194063927),(1189,1004422574141300882),(1190,1153052362061512897),(1191,1031434827734499481),(1192,1049449226176331828),(1193,1153052362330144961),(1194,8302007716801951219848),(1195,8449568162991530254470),(1196,954858789118541908),(1197,71335183677958597983772873),(1198,56631627382820),(1199,980486897386778786308576092185),(1200,1026920231916568620),(1201,53332018757661),(1202,1148541614467563707),(1203,11878793260),(1204,869294245496012936),(1205,9408839395470833500310),(1206,8707908161613006905520),(1207,5839167556),(1208,963854442695827542),(1209,1148524020402372762),(1210,70126110063690805182267524),(1211,106114751643782),(1212,1044941228704391304),(1213,106115154436246),(1214,9076622340864248823952),(1215,53332018634788),(1216,1126004372998103194),(1217,869299743993495686),(1218,12282405028),(1219,34088551882790),(1220,139648245415964),(1221,7674638256168252833925),(1222,70125667436392133237457028),(1223,9445881521099196866743),(1224,1044925282630762540),(1225,8560320698775009566884),(1226,1148524020402372778),(1227,855786745819775126),(1228,794709),(1229,753723),(1230,8188108845),(1231,8523653165),(1232,8523368657784919367830),(1233,1148520721598988442),(1234,10201653272),(1235,1040457420286083208),(1236,1148518522240098454),(1237,127555496943752),(1238,69826370871351),(1239,1062977070912282820),(1240,77078097870493995576549554),(1241,7563957798874498965637),(1242,3800484189480675581997),(1243,15369347208),(1244,74355948493304302486552710),(1245,1107991623756079254),(1246,1148524020670529670),(1247,140200283398294),(1248,572024229395619902),(1249,35736275525641),(1250,6510256196),(1251,77380661308241986201305238),(1252,95118897062021),(1253,9445881521098324631742),(1254,1148522920890466438),(1255,12550840493),(1256,1148524020133937302),(1257,1126002723462176941),(1258,218256615301124),(1259,8523395679382683590806),(1260,8707908163813708046537),(1261,1044940128723001480),(1262,1044931881579372553),(1263,75564763632451740893315206),(1264,753715),(1265,69822948237334),(1266,1153061707910348975),(1267,69825297104947),(1268,571991241496346666),(1269,5704810549),(1270,468414498119122961),(1271,51682885672982),(1272,16040427691),(1273,1040492),(1274,4095654622005155168302),(1275,986391134744920196),(1276,25993897523213369436422148),(1277,59380540940324),(1278,1076457628526428294),(1279,633902378359527612239668691078),(1280,1153051260939215024),(1281,9445881511203122495678),(1282,9408947490659057287351),(1283,129208187396292),(1284,11879563398),(1285,10805059646),(1286,4685968438514153873433),(1287,9076811514592278274246),(1288,1108014716520554694),(1289,1044961022799683717),(1290,1040457422299799716),(1291,815242252733153308),(1292,8449599696438547857613),(1293,797232802361991302),(1294,1004400035360940166),(1295,386269332112014665571836854288),(1296,193137991266184148706750873616),(1297,311984466277949306299178270736),(1298,1153027620230922385),(1299,1153027620230865041),(1300,126456052433063),(1301,1126006022265561242),(1302,57430876315712655801376914),(1303,59380608049188),(1304,1040457422434017446),(1305,968374537145335961),(1306,486445941139406884),(1307,10133700633),(1308,8560320698774203957381),(1309,128655344099495),(1310,8707786537483153735837),(1311,6494001601654664929431),(1312,1153051262549885121),(1313,8523368657784583823493),(1314,129757876101284),(1315,1769948742108364804),(1316,55531511914569),(1317,55531176370249),(1318,468429892288544804),(1319,574474000999981850562608422937),(1320,436901396898586646),(1321,7969961829224420925593),(1322,486445391383535689),(1323,50583374045252),(1324,35738288889881),(1325,118209782268051),(1326,1107986125593690175),(1327,15369412786),(1328,16846201013),(1329,6174728277),(1330,53330676416541),(1331,55529297059885),(1332,1153027619291398207),(1333,60480052568134),(1334,47832447057945),(1335,436899746758762521),(1336,869292046472691846),(1337,8191340772506706616413),(1338,391847256133091353),(1339,6174711861),(1340,50583239565348),(1341,193135270555792614949463916548),(1342,8255144021),(1343,6510256210),(1344,1148518522240049296),(1345,16577372324),(1346,55531042127945),(1347,7248511027),(1348,8523710556),(1349,1130507972357013670),(1350,869295345140760601),(1351,117658147291287),(1352,35738087776288),(1353,6778478637),(1354,3837359656632313847816),(1355,1112510068736827588),(1356,30240126844950),(1357,1941596),(1358,9445800448059164459184),(1359,8188076061),(1360,6510043165),(1361,140750441922733),(1362,15089873544343584096289),(1363,3210102802482041643047),(1364,1044945626281066649),(1365,279253416822579247),(1366,105014568083506),(1367,213857293451268),(1368,8523595838),(1369,963869837133758550),(1370,1044945626281066641),(1371,13490241681),(1372,11073413173),(1373,71335183677961896250147016),(1374,1144045712361414830),(1375,9408708775136170582150),(1376,77379443674465396205240374),(1377,753717),(1378,14831755317),(1379,837765198806908986),(1380,140750441922720),(1381,140203236565190),(1382,1040476),(1383,1062975421309100233),(1384,47834460635158),(1385,6174711876),(1386,9445881489759692783776),(1387,8191327264458348740791),(1388,1062978720246833316),(1389,129208187396260),(1390,15772459172),(1391,105565330604085),(1392,463918595878494230),(1393,3800421139085892444185),(1394,140750441676945),(1395,7969961814378463568008),(1396,1148522920622030982),(1397,633895425966095133300089233584),(1398,869299743725060230),(1399,131406605836410),(1400,131404458352762),(1401,9371815289185559625786),(1402,1107989974220161199),(1403,129757741613220),(1404,129757741613093),(1405,9076856556085707235506),(1406,1810559),(1407,77380661308244735987212448),(1408,7248552021),(1409,13221199957),(1410,9076766462650871070867),(1411,9445881512850846253229),(1412,7674750854956036792460),(1413,1153027620231053345),(1414,9445881510651823202480),(1415,1044931882184147077),(1416,216057726263300),(1417,1992455546986249207812),(1418,311984466314865314643757482000),(1419,1040463),(1420,1153061708111863998),(1421,423386199232012313),(1422,127558718357677),(1423,1071983720276877478),(1424,7969885235041178214486),(1425,9408902454662783312048),(1426,423386199433338905),(1427,67103352950441143751065734),(1428,1112518865702125732),(1429,38387305910397901178519568),(1430,102266795950134),(1431,14499618276828764553292),(1432,1153051262348558512),(1433,71031402507378471101235346),(1434,8191345281055680061594),(1435,100067101286444),(1436,1044961020786090148),(1437,7010587002409554411578),(1438,1153061708850094270),(1439,1058450378587562157),(1440,8191327264457341984921),(1441,855784546460819582),(1442,1153061704621629599),(1443,968378385771675807),(1444,220458256080974),(1445,539807147055730798064091488402),(1446,6510256187),(1447,3837377677628564643910),(1448,9445881507354093740233),(1449,5704687645),(1450,486445941139087396),(1451,123157785255989),(1452,123157785346101),(1453,67077457846357),(1454,8781695141208057897161),(1455,8781690615065086386346),(1456,130300315967573),(1457,753749),(1458,495453140528439334),(1459,1148524020133920928),(1460,240189082819596848264777154576),(1461,106115624181920),(1462,361518387720631916695801430020),(1463,1580806353247780880),(1464,1026937271796531245),(1465,9408902454662380519569),(1466,9408852908468805566609),(1467,70126147164364328548991108),(1468,9445881521099733712991),(1469,14757827656764711682078),(1470,9076838541684244783250),(1471,1053962173263855674),(1472,1053962173263740972),(1473,1053962173263904832),(1474,1053962173263806516),(1475,38387305919409498479771664),(1476,463926291855884326),(1477,3763460089245669244944),(1478,572010484828979259),(1479,53332018872349),(1480,1053962173263822902),(1481,1008892082800304153),(1482,117658348617879),(1483,9076761955202617360536),(1484,10133643272),(1485,32946327961800136819097604),(1486,14610393306415957008400),(1487,53332153114653),(1488,9445602261084298018950),(1489,1062976521022054601),(1490,6752080344761529720905),(1491,954862087452164228),(1492,8117288055794293727372),(1493,1153027619761160326),(1494,69825297129531),(1495,4990047236500343923828955613192247),(1496,2109620689871418346621656369348612),(1497,237708063957665923211175624720),(1498,69827175915551),(1499,6376087637),(1500,2576168109073645564602134200680478),(1501,35738087579673),(1502,12913153249393488076830),(1503,23576451766404625411063833),(1504,237708063994631475549702422552),(1505,59929558425677),(1506,6510207008),(1507,9224480020229442814084),(1508,436899747094331417),(1509,99516339650584),(1510,34636764012569),(1511,1004350551364132889),(1512,1008892086961569877),(1513,14462819353826146312208),(1514,53330676416537),(1515,1107989974220161047),(1516,9445746397716005068960),(1517,9445746397716005101728),(1518,122604070322238),(1519,1148524020133961894),(1520,8302025737800416338077),(1521,35738288906265),(1522,14610172622886114959385),(1523,34088820334614),(1524,40134322102289),(1525,1148542164492017842),(1526,77380661308244735919988896),(1527,564532698138107373520033136656),(1528,425883413369146834369548369936),(1529,99517815881782),(1530,6510313551),(1531,123157449801756),(1532,20272937941219549022894557490112069655),(1533,572024230267805751),(1534,125906229543085),(1535,572024226576588825),(1536,58337054090504974547550261),(1537,55529028624429),(1538,1153061708850094302),(1539,3837386685926659637270),(1540,572018182417276977),(1541,5704736797),(1542,12147990612),(1543,9445881489758753128582),(1544,8707732492637753811089),(1545,126455984734236),(1546,8188076117),(1547,8523522077),(1548,819754647782080540),(1549,815246099412779036),(1550,302083062137284441508235550745),(1551,999917878962077875),(1552,1044961020786155693),(1553,140750441783456),(1554,954862637879017556),(1555,572024230268117079),(1556,572024229194113079),(1557,69825297129527),(1558,1148547112696766647),(1559,77078097811945552831226054),(1560,887309743919513732),(1561,1071986469256953937),(1562,499933647189983279),(1563,68916889258322026468835528),(1564,8560302678878136598664),(1565,819743653069250706),(1566,38387305919409498479984711),(1567,571992890495377430),(1568,1126004372997906579),(1569,55528894382085),(1570,128654404575399),(1571,8707854107422362206348),(1572,5192928283521803552253829862252694),(1573,69825498456095),(1574,53330676473887),(1575,102266796204086),(1576,4381532852081638356040501611159607),(1577,127008962437270),(1578,53328260309014),(1579,8449622213886928822429),(1580,30225949719762041823182852),(1581,4058752127208774099017),(1582,4685909891718998056985),(1583,69826371108955),(1584,4058752127208035762198),(1585,4058752127208505663558),(1586,38387933023129164310626320),(1587,990910679707459780),(1588,14647169698224553762867),(1589,51682885673030),(1590,100066162573463),(1591,74356907868128918665347224),(1592,631421359829687627806932320390),(1593,486445941139406916),(1594,9076770979996407218271),(1595,752161617890566214),(1596,53332622417945),(1597,127558852468869),(1598,6778749005),(1599,69825297104949),(1600,314468809833471633321965903888),(1601,3726625151741696655376),(1602,837725059920863261),(1603,26642653188),(1604,2877930791569721524228),(1605,554002134774620228),(1606,58337164622344032837402711),(1607,1783492529762345038),(1608,745501),(1609,794715),(1610,35738087776304),(1611,262470492148165806083165896720),(1612,391843406298685448),(1613,391851654649405465),(1614,53332622876704),(1615,99517815881786),(1616,3800421132487614578713),(1617,8043699253277296402579),(1618,14462814860124271362078),(1619,463922444504735766),(1620,55528894382115),(1621,486445391383273517),(1622,8560226109437932765329),(1623,876589),(1624,8707908163812029923461),(1625,1153052360450842800),(1626,8523620437),(1627,53332622319625),(1628,1153061709118496927),(1629,1148555359906701527),(1630,59380608049220),(1631,10804731926),(1632,15504023725),(1633,9076798001594171465926),(1634,869290396399935622),(1635,2150158270771006113731630803959833),(1636,1108014716520554662),(1637,129208120172745),(1638,91882088771732427979923472),(1639,14647169687227289714692),(1640,468429891147571236),(1641,218259836543013),(1642,1044945626281050265),(1643,55531042054197),(1644,127006345191602),(1645,468430992672432175),(1646,9408852906269715611846),(1647,1328604774115033104),(1648,7969817686545936883848),(1649,53332018634781),(1650,9445881521098727104687),(1651,8449581680390435315910),(1652,9445881521098995540151),(1653,6778429485),(1654,5704810525),(1655,55531042054173),(1656,6509994013),(1657,968391031162069145),(1658,59380406591561),(1659,57181383073837),(1660,876645),(1661,140200686051504),(1662,7248511061),(1663,8634058123377103831192),(1664,631420150498008126055739801686),(1665,9408839397115469791318),(1666,75565981279679744934830142),(1667,811061),(1668,8523620381),(1669,972865490711134341),(1670,9445881518899100082366),(1671,9445881518899301408958),(1672,40134322102277),(1673,1031438677367636101),(1674,905319193620234374),(1675,9445881521099733713071),(1676,1148555360443310255),(1677,1153027620029784240),(1678,114905475432540),(1679,6510256181),(1680,8117540287063797440646),(1681,64986884071755370049175686),(1682,7121298993149788790918),(1683,1067478470241067140),(1684,1026920229701976092),(1685,9445777915215808602288),(1686,1044961019443609733),(1687,125907571703941),(1688,572024229798092847),(1689,6174646317),(1690,127554959843461),(1691,1044962119425351856),(1692,140200014921903),(1693,77076917049169904617586839),(1694,53331682893849),(1695,135252212596871),(1696,75566165760667020611002522),(1697,9445881489758954430598),(1698,9445881518900173562039),(1699,125356473090076),(1700,8523726942),(1701,116561924391109),(1702,1107986125593821343),(1703,8052418699641302172941567645597700),(1704,262473817026211141840735059986),(1705,1783492529426800718),(1706,463926292795432998),(1707,9076622340864584482952),(1708,999917328065290387),(1709,127558718242949),(1710,106115086336028),(1711,4685864843627626668057),(1712,1044931881580241029),(1713,1044941227429077125),(1714,864793944805900352),(1715,1022438076189417623),(1716,135252481073327),(1717,140200685863046),(1718,1107988324952621200),(1719,117110069239860),(1720,824257699868868660),(1721,866596112242180292797012377630),(1722,1107991623756079270),(1723,1044945627421900945),(1724,127008962560183),(1725,1112518865903722660),(1726,1144042962843959422),(1727,311989907624873321230091141136),(1728,3837377684774920298501),(1729,884819),(1730,100065826226228),(1731,436896996301971481),(1732,3136297809038975279134),(1733,74659729681894429093560452),(1734,463926292661215268),(1735,12147990552),(1736,125909249663177),(1737,745557),(1738,9408947490659057287334),(1739,130857454854279),(1740,140204578537530),(1741,1062977070777917636),(1742,8191345281055680061597),(1743,75565759788164616591442071),(1744,74356907868130567932788888),(1745,38387121451959413522022416),(1746,6778789965),(1747,986392784549593245),(1748,14160724053),(1749,100067706118198),(1750,1810554),(1751,67076988043309),(1752,1112518865903722669),(1753,1652863947285708816),(1754,69827176415279),(1755,1062946280693801093),(1756,12953567392),(1757,869297544165146778),(1758,1148553157863170223),(1759,1941563),(1760,9445881512852255801520),(1761,549492486088073261),(1763,14966841471),(1764,69822948237350),(1765,32439150157850),(1766,3579091706258489786385),(1767,74357424408490929508909206),(1768,1153052362061488304),(1769,1148553157863235759),(1770,391847256133115929),(1771,69825498636350),(1772,995412078766850101),(1773,23576378010956276609187844),(1774,127008962543789),(1775,30239120105491),(1776,283744370790965256),(1777,69825498669118),(1778,1941631),(1779,27203708975713964217704478),(1780,1007669),(1781,884789),(1782,1941557),(1783,486444290798067748),(1784,129754184654981),(1785,12752183431),(1786,633893310382813303043425280134),(1787,55531847458889),(1789,1148549307223376006),(1790,77380661420831975677231238),(1791,1108004270019068039),(1792,1148542163887808695),(1793,83015275585544),(1794,9445881513402145833161),(1795,1148555359436939479),(1796,8560320691627646886052),(1797,1053968771273293926),(1798,1148555359436677303),(1799,8634058123378244501636),(1800,1053968221517553861),(1801,70730425507637967457575008),(1802,1053962173935091798),(1803,77379554490086765215948960),(1804,9224371956933029716122),(1805,74357571995958167096451285),(1806,109413689352324),(1807,70730720768154582065520804),(1808,855784545118765200),(1809,127008962437299),(1810,1148520721598955670),(1811,3837341646082565283910),(1812,140203236311206),(1813,1765480330611736622),(1814,7969853718641088053381),(1815,35737148063761),(1816,1153061699789250623),(1817,619044377030187124733630783666),(1818,70126220802705889611022470),(1819,77076953924640905016508550),(1820,77078097838972648086167718),(1821,1040432129840840838),(1822,9408969999860027023510),(1824,783714856385847430),(1825,1053962173263577112),(1826,12818325536),(1827,1040423333747884166),(1828,1153061708313092311),(1829,968380035307593881),(1830,869290396399902854),(1831,8707894651364685750405),(1832,1148522371134759059),(1833,1148548761561784510),(1834,631424986976139913709242269847),(1835,619044377214654560520776073350),(1836,8523265057399088816262),(1837,9445881510651353235601),(1838,127006345191574),(1839,941309501624598596),(1840,589330793883374830065117896774),(1841,8781713156152967176329),(1842,1044961022799282309),(1843,7379400247656378327068),(1844,79792941346134117385961476),(1845,9224480039473245470854),(1846,117658281517142),(1847,38387896255756103330775116),(1848,8486403079599613861916),(1849,64683877601354501627150358),(1850,102264380358709),(1851,218256615178244),(1852,5152341173534742342002605238239382),(1853,10537345108),(1854,10256632928501460303895),(1855,9261107797646771666989),(1856,434195),(1857,14610172622886114959389),(1858,968374536876777616),(1859,116560380502100),(1860,3837386676580341112870),(1861,12282405037),(1862,436899744678412305),(1863,123157516910645),(1864,10537345076),(1865,1026922973514604573),(1866,77380661420849018577453227),(1867,76776013773352553054978076),(1868,499958389288804420),(1869,118760746303633),(1870,110512731111560),(1871,6752080344761731047497),(1872,3837386685926861209608),(1873,64987585048016421076328506),(1874,105565331554368),(1875,5704884269),(1876,130299040931876),(1877,1008892084881170517),(1878,609135718301478805002182140038),(1879,1008923424787791924),(1880,8412580045369557647398),(1881,7822320263809481760790),(1882,8449581680389965529241),(1883,240187571330339487295050465325),(1884,8412670159699074383969),(1885,67076987985997),(1886,67077390770268),(1887,999917878961954963),(1888,9445777926760881848493),(1889,14462598670296438546457),(1890,27203708975713965090119705),(1891,1008892082800541721),(1892,99516876472364),(1894,463922444504834121),(1895,1026920231111262236),(1896,7969961801734012739720),(1897,5172633476380550851435186115280921),(1898,100617461899308),(1899,905324141422559366),(1900,8302030231502895423635),(1903,1324114368627302439),(1904,963869836596887638),(1905,1053962173263970376),(1908,98966314582044),(1913,125906632220845),(1914,1040435979809603734),(1915,815237304729763868),(1916,99516272549916),(1917,12147957788),(1918,117110136307736),(1919,117108525695000),(1921,9261296970277639069883),(1923,108312969494662),(1924,51683154124870),(1925,51133398310982),(1926,8117540287063797244038),(1927,959366236902408220),(1928,123159597785184),(1930,490951190235635782),(1931,9261319493223376789691),(1932,123159597981792),(1933,1044961022799618244),(1934,91813382119446),(1935,1837528577391312941),(1936,269902968640626434002379194396),(1937,38386936952996779717402652),(1938,3136297815087899910189),(1940,15053034109838933213229),(1941,1053968221181878363),(1942,71335257478450639304687707),(1943,1044961021390258340),(1944,41543364890752995782598201984075350168),(1945,1351733),(1946,391847256401567769),(1948,3837283095438648614929),(1950,50581696077846),(1951,269902968788200386592122716204),(1952,255039224433914812507084685316),(1953,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c6c98caf0eb9 0x35f42108e7f0666 0x6434e869f0d42 0x8e40d0818f049e) (w 0x374390878e8033 0x3b4c1288c4117ee 0x6240cb81a504a2 0x35fc5924055849e)) (q (w 0x93c1998d9300aa 0x6940d0818f0652 0x306213bc0190472 0xdde1288c41137e) (w 0x2a3c1bb89bf0fad 0x45413b8055093e 0x69400c82510642 0x93c11c8189032e))) (q (q (w 0x94474b82d30652 0x6240cb81a50032 0x66194824f0472 0x15606e80cb0ef1) (w 0x223a11cc4ed1295 0x111c2248c6b12ca 0x2f12128c24f113e 0xdde4498277834a)) (q (w 0x6600c832904a2 0x23fa128ca091611 0x21c5c8805d0c26 0x1e6431786270542) (w 0x1bfe19487208b8f 0x2f640d881c1158d 0x21444208ae31086 0x1b5433e862f0c4e)))) (q (q (q (w 0x2c9429186db0da6 0x209c42589210fb2 0x1bfe37f80190652 0x171a47fccaf198d) (w 0x1b4c3688d0f0a86 0x19b446645c78db6 0x142447f87f30b8e 0x364c355882f0fae)) (q (w 0xcb4197832b1816 0x6419486ff0d22 0x2643468c968b8f 0x2f546c986ab15a6) (w 0x1bfe0d285010abe 0x209c4268333066a 0x23362e38019108a 0x252e1958b4d106d))) (q (q (w 0x37ea2e3c5c7119a 0x1b6c36986d10a86 0x21c0758c48919b 0x1b4c291854313de) (w 0x22446649658d02 0x93c5a182eb1446 0x171c34082d10652 0x212a584c019108a)) (q (w 0x5ac0b789ef0e42 0x210a60cc0190652 0xf2c02f818904a2 0x21445bf837f0fb2) (w 0x18ac313893718d6 0x1e4237884b0a46 0x272c36986d11a1e 0x93c5a186db119a))))) (q (q (q (q (w 0x2c24139868105a2 0x171c19480191832 0x140412787449613 0x1d140b78c9c8e8b) (w 0x1d160d28bd504e6 0x21145848c19909a 0x2c262e382eb0032 0x31265ba85e509a5)) (q (w 0x11043f583b10fbd 0x1fb43f18c831d9a 0x31240e0809f0fce 0xa5432b8089091a) (w 0x223a624c46f0db6 0x32762238c9798d6 0x3854663c05f04a1 0x2f5c4f74d7f80f2))) (q (q (w 0x93c5a18d7f17af 0x35fe0c4846f05a2 0x134c6bf8bd70fcd 0x31241bf818916ea) (w 0x1aa427985fb193a 0x18ac3138c0b0d56 0x1b4c3688d0f0a46 0x45436d88cd1396)) (q (w 0xb441278b43091a 0x2fda624c6910d02 0x1a4435585011816 0xcb41978c491aff) (w 0x171e19485c71612 0x2efa584c0910239 0x22f25dfc24f113e 0x2efc0d08c8317fa)))) (q (q (q (w 0x1aac28488ff1016 0x214c348889f1b26 0xcac41e82d1049e 0x2efe429832d065e) (w 0x171e00c824f0b8e 0x199c33889c71b9d 0x146c47d49c78a7e 0x18bc4644bfd9192)) (q (w 0x146c624c6d50ae6 0xbc4e34dc588c6 0x14fc36a8dc50c56 0x1e6c6e24dcf8db6) (w 0x373c4258b250a46 0x209c6cc892b0fb2 0x1f5a3cdc6db0d12 0x1a6c5c88dcf1242))) (q (q (w 0xa843294df98d32 0x17ec2a186c70fe6 0x364c3548dc511fe 0x10842318c0b0fae) (w 0xcac5c8882f0f32 0x1b6c3cd832d065e 0x1a6c34480190652 0x1f623cdc5c70d32)) (q (w 0x37ee6cc8dcf1242 0x103c02d8cbf1315 0x1b5431589c701d6 0x16e23786db0a7e) (w 0x16c3f18dad1891 0x1a6434d86891412 0x3a14237810d021e 0x1b54317862b138e)))))) (q (q (q (q (q (w 0x248402dc6db0a7e 0x271e339824f1686 0x150c3638a0918e1 0x134c2f28b728d8f) (w 0x15b45a281cd13fa 0x1b6c36a8c490ae6 0x1f8c2698df4968b 0x1b1c5a2846308d2)) (q (w 0x1aac35484f30bf6 0xdd408a8d391242 0x1a6434d8689091a 0x1b6c339824f1686) (w 0x171c19489c70d8f 0x3054426479b8f36 0x171c00c894b0d12 0x644228c188b8f))) (q (q (w 0x35fc3cd85c705d6 0x93c00c8bbf0f36 0x205c64188208033 0x1e6e44789468b8f) (w 0x252e4068d1f106d 0x189c5a48a731709 0x1b543bb8dc50cd6 0x148c29a87d50da6)) (q (w 0x207407a89ef1242 0x203c34e86db1396 0x239c6c98797102e 0xca4127832b066a) (w 0x2e424e3c5510032 0x2ca436d8be11a1e 0x238441c87f30bce 0xe6c2c985fb10de)))) (q (q (q (w 0x27ac35481dd0036 0x142428587d705ce 0xb1416384f309f6 0x20bc1708ac30cba) (w 0x6419489c7101a 0x205c37f881e938f 0x252c199833511ce 0x2dca37fc019138e)) (q (w 0x171c3f886110bbe 0x205c14a82731bce 0x1f524e3cd930112 0xdfc49b8189198e) (w 0xf2c2108815138e 0x27bc4118b8502d6 0x148c315862718d6 0x1b4403c846f103a))) (q (q (w 0x233468789cb0da6 0x1bfc34083290db6 0x1f52210c0190f2e 0x148c5eb49c79816) (w 0x1b6c6e78dc5103a 0x2e1433987970d02 0x203c4e3869b0d32 0x1bfc19484210d3a)) (q (w 0x58c5e644218032 0x29ce2248c9c938f 0xeac0398f2503dd 0x1d04392874b069e) (w 0x164c3748005155e 0x271c4f586a90036 0xb14163850905ce 0xb84561865d0586))))) (q (q (q (q (w 0x108437f82eb049e 0x1bfc1758744800b 0x64002881f102e 0xd3e31586d883df) (w 0x1440f8b4d03dd 0x23e440241ef8032 0x77400d85fb10de 0x1fa417389eb0d52)) (q (w 0xb0c284850b109a 0x224c1708ac30cba 0x7bc210cd1f0f56 0x152a37fc0050dfe) (w 0x7ba392c17f09da 0x1437f869d16ae 0x2f846d38d7c800b 0x21bc470880b0bce))) (q (q (w 0xb9c4f5801b0736 0xafc16282c70fde 0x13cc27d85090a16 0x22e444f8ac305c2) (w 0x20940f7c24f1a3e 0x1442983290032 0x144128901049e 0x395a002c24f0032)) (q (w 0x3745e34019801e 0x6620f80188dff 0x423a0cd8906f1 0x1e3c1bd81a50e42) (w 0x1d16620800501ba 0x2e4a437c6db106d 0x143f3837b0e42 0x189c68047218e8a)))) (q (q (q (w 0x23ec2898bfd0e8b 0x146c5ed4aaf9192 0x1b3c31380191653 0x19fc29f887d168b) (w 0x141bd818905a6 0x232c76c815a9693 0x200c06e805d0f1e 0x223c3d489cd1b12)) (q (w 0xdec0c781891692 0x2fdc0028379052a 0x2d26002837b034a 0x2d5e29f8aaf0d9d) (w 0x118c2b9843d119d 0x19c04e822a887b 0x7fc13585e11be2 0x10f46808beb0b16))) (q (q (w 0xb4c70386271452 0x1f4c33f853f0d9e 0x1f9c3f08b931b12 0x6240c782951692) (w 0xdac002837b06f2 0x1e645ab443d86d2 0x233e41a867f0fae 0x23f25a4c8fd106d)) (q (w 0x2efe5fb8b57800a 0x2efa5a4c0051691 0x10f6390843d0db6 0x2ca44208e1916fd) (w 0x14fc36787d90c4e 0x238c56348418cfe 0x21044e5829102fa 0xdec0c486db1976))))))) (q (q (q (q (q (q (w 0xdd44258b57109a 0x119400c4841800a 0x15cc43e89cd0be2 0x19fc29f87a30d9e) (w 0x9c450f879b128e 0x142432e868d05e6 0x6240c781a109e6 0xde46c986af0d52)) (q (w 0x17ec169800506f6 0x1e6446789cc88cb 0x11961b4836b08ca 0x19743468aab128d) (w 0x1aa4044818f0a12 0xdec1bc8d930d5e 0xddc5ab87ab139a 0x11945a4800506ef))) (q (q (w 0xddc5a444658bf6 0x17ec23280050db6 0xdde4208721087a 0xdec0c486db1651) (w 0x212c3ec884d0a7e 0xddc34e8d9911fa 0x10b45fc4377800a 0xbd46c986a90d56)) (q (w 0x223c41a843d8592 0x119634880051396 0x7542f682490e2d 0x364c35480ed04e2) (w 0xbcc189831106f2 0x1a44002833f05ea 0x121c6a041d58592 0xf5c4748b908be3)))) (q (q (q (w 0x2fb470386271652 0x23240c086ab09e6 0x14fc367829106e2 0x20d43cc87d70cfe) (w 0xc3c1ba846503aa 0xdda0c0c3770d22 0x14fc6e2446583aa 0x20d43cc87d71722)) (q (w 0x60434c869b08ca 0x118c485865288cb 0x2e4435485fb1652 0x7543cc87d70e2f) (w 0x1a6423286c90d96 0xddc34881810d36 0x20dc449843c8303 0x1434888fd0302))) (q (q (w 0x754437418186ee 0x6041bb800511fa 0x14d41388b6e8303 0x326c59282f9088e) (w 0x36ac3eb437781ea 0x2f642698570887b 0x6941bb843c88cb 0xde46c9818f0342)) (q (w 0x604002824f06f6 0x10f62f288d88303 0x17e28d805f0295 0x1a0434e8c410dfd) (w 0x2e54183414b85a2 0x17c70a46ff85a2 0x1b4446686270382 0x14fc2a1814b0d8e))))) (q (q (q (q (w 0x343c168824f1686 0x16c70a414b8d02 0x1b546e286d30c4e 0x93c5a18d0f0296) (w 0x3b8202dc2d10d02 0x1aaa0a5c53f0196 0x13cc2898b450d12 0x1a0457488c911f6)) (q (w 0xb443408d3f06da 0x16e02d814b0e43 0x34fa02fc41100bd 0x1b6c02d414b85a2) (w 0x362474587d280b7 0xdec1bc818f119f 0x2fdc002805b0fc2 0x1e437f405b96ae))) (q (q (w 0x1a040a582d112ca 0x127c08a86c7093e 0x25bc21e88308d8f 0x32745838dc11b12) (w 0x1b2c366846f0032 0x2ba402f85230a76 0x1b1c1b783670e42 0x63c0c4849f05a2)) (q (w 0x141bc829506f6 0x233a02fc6810296 0x1b6c02f443d8fc2 0xdec0c78379087a) (w 0x2d5c02d8bf7000a 0x7546fd405b8302 0x2e4202fc9cb1bf2 0x23240be8b290be2)))) (q (q (q (w 0x189c317879906e2 0xdd44208cbb03aa 0x2ca20bec05f0a7e 0x140ea8d991416) (w 0x6043cc87168303 0x1a2434d86990d92 0x1b6c29f805f02fa 0x6846c488d080bf)) (q (w 0x141bd8379031e 0x6061b3830482fb 0x1d1221ec00506f5 0x21f44e58cbb06d6) (w 0x14fc24f86db0d3a 0x624594805f0be3 0x1b6c24f853f087a 0x2074473883480bf))) (q (q (w 0x208c6ea883a8d8f 0x15c427984908d93 0x11d41e58c6b0a46 0x20546ea882c8d97) (w 0x10f40c486c90d96 0x123408a84d30d8e 0x239c3eb46c9800a 0x17c37fc7d50d97)) (q (w 0x20b466b883880bf 0x63c0d08377101a 0x2b2c1bd83791b26 0x17c1ea86c70d92) (w 0x1544002824f0db6 0x207c473894a80bf 0x17c428d8bec8d8f 0x239c1bb880f103a)))))) (q (q (q (q (q (w 0x1b6c2a8824f03aa 0x63c0c48d9306f2 0x756002837b0342 0x2f84583853b1721) (w 0x13cc1cd87f317b2 0x20bc53b89eb1b12 0x63c14a81d5101a 0x1b6c1bd83790312)) (q (w 0x75637f800508d2 0x17a1bbcb570d8d 0x14d202fc37703aa 0x16c02f41d58eee) (w 0x1aac79f86a880bf 0x364c32c857b0b02 0xddc66d817c86ef 0xdec1bc818f1b12))) (q (q (w 0x205c40a88230b9e 0x189c00c417d800a 0x19e433884871976 0x23441368e850972) (w 0x23ec2b98ec508c6 0x29dc27984fb0a12 0x14fc36d83d70d02 0xdec0d0818906f2)) (q (w 0xb0c6fd4581800a 0x2ba46fe82e10d3a 0x13cc47d85810f46 0x141bd8a770312) (w 0xdec0c7853f0db6 0xe8c6444581800a 0x27ac0c781a119b6 0xde42e7866106f6)))) (q (q (q (w 0x22c4447888105c2 0x20221d1c0050b02 0x160642887af13be 0x641e58c2d1085) (w 0x39c460e8d990b02 0xafc32e82c3088e 0x14ec23182e118d6 0x15c42bb8b750a46)) (q (w 0x29dc1bd84f30312 0x134c36d8681000a 0x123408a83a3093e 0x14fc70b417d82fa) (w 0x2ba1d1c6db08d2 0x31043d3805d0086 0x1a44407836713be 0x1fc43cb87d50d12))) (q (q (w 0x177c66d85c68087 0x1aa42fd86570b92 0xa546c483770086 0xde40c4818f0342) (w 0x1440b882306f6 0x6c2c98c588087 0xb1c17389eb0d52 0x1424170865d058a)) (q (w 0x2d421bbc3db14ee 0xddc02145818db6 0x10e0be84690db6 0x392459486991709) (w 0x18ac36d853f1c0e 0x2b2c525882082fb 0x6240be83d5103a 0x5f6002837b102a))))) (q (q (q (q (w 0x5f423488db1619 0x5f636d80050faa 0x201c427869d11f1 0x93452287eb0f5a) (w 0x1aa40ee85930bf6 0x197416182e713d6 0x5f400282e106f2 0x10e02f805b0086)) (q (w 0x1084161869d1099 0x5f65ab881f05c2 0x5f21bbc5470da5 0x10e02d805f0086) (w 0x3cc202dc17706e1 0x209a02fc4870a8a 0x10f20bec2c10586 0x10e0218421832e))) (q (q (w 0x164e3408ae91199 0x345a2e3c46d1401 0xde22f8c087139a 0x273c40546c784e2) (w 0x108402a87ee8d93 0x1d0237fc043049e 0x227c002843d031e 0x21a38bc24f0086)) (q (w 0xd940ee85fb11ee 0x7bc17386a904da 0x202c41e885311a2 0xb0c14a818f0342) (w 0x10f438b865d0582 0x1bfc41282e106f2 0x1fbc3d8889f000a 0x16021824f0842)))) (q (q (q (w 0x107a021c5011791 0x306a0f7c51b0a26 0x7ac667424f81ba 0x10f64f284b68843) (w 0x12de47281e51911 0x2dca37fc4bb185d 0x256443682bb0c1e 0x97238bc62f0c4e)) (q (w 0xb9a12ec60303ce 0x1a3c6474721849a 0x180c45347418eb2 0x2b2c70383d48e8b) (w 0x37ac3908bd49083 0x21f673884a88e43 0x38a2464c43115d5 0x384478d48cd842a))) (q (q (w 0x16ac1df8052919f 0x18442f089b711e2 0xed459c48d983ea 0x10f246dc5e503ea) (w 0x179423484c70a32 0x238e25d8afe887b 0x2b62474c2d91609 0x21f43f348fb8c1a)) (q (w 0x252e0678ec890fb 0x1dc5578a590fc9 0xca41b4836b12b2 0x1429f89cb1976) (w 0x23f24b2c49f0d3a 0x6941bf82990e72 0x1453688a29397 0x280660687e493bf)))))))) (q (q (q (q (q (q (q (w 0x25944ef8a0b832e 0x259600288a51066 0xf5c34d851300bd 0x62459483a310da) (w 0x301452c837b0fca 0x81c33f853f063a 0xcac53a82f31146 0x4544b288490592)) (q (w 0x272c00288a51066 0x14400888b1066 0x30b412189a280bf 0xca451b830692cb) (w 0x277e34082d106f6 0x25964df8a8f12c9 0x277e0028a0b13bd 0x1b4418285f5063d))) (q (q (w 0x20ca505c69d06ce 0x239c40d4a4b91ce 0x14419805f14ef 0x2aae480884880bf) (w 0x268a557c60f0cad 0x2b66340869d1d2a 0x17a1f7cbbb07dd 0x150c38b49df93be)) (q (w 0xd9c36986d11a1e 0x21242f086810d3a 0x200467588a71202 0x1c844524717800a) (w 0x17c4ef881b0e2e 0x229202fc0051002 0x200444589cb0db6 0xf7c2ca4717800a)))) (q (q (q (w 0x1d1408d857b1712 0x8c42e785e1114e 0x81c76b804110fe 0x3ac4548c250f26) (w 0x26fc66c88e9060a 0xaec03c868106ce 0x1061688d391c6e 0x1044248aa11401)) (q (w 0x69434080050296 0x271c4808a228083 0xdfc14c829711fa 0x3a6c59d414b834a) (w 0x288c5b4815d1d66 0x181459747218652 0x2eec35486ab0e06 0xf6407587210d22))) (q (q (w 0xca466c83071152 0xdfc14c829711fa 0x34e465788a309a2 0x52c40d82d10082) (w 0x1a0436d88a5034a 0x200402f87171066 0x1ac400281151116 0x11bc723831c8083)) (q (w 0x16042b6817507ae 0x1bfc6028e1b11c6 0x12044b5867f1bfe 0x129202fc4bb0a7e) (w 0x1f8407a870703aa 0x29b43cd41d58fce 0x196c34781d50a1a 0x129218ec6a90d5e))))) (q (q (q (q (w 0x3d4347847b081a 0x3842206c7e7143e 0x2b6c6bd85ab1a1e 0x32445f781f90bc2) (w 0x17ec3018605081a 0x32bc2a886b1063a 0x38bc1bd8333066a 0x271c511431d81c2)) (q (w 0xdfc14c829706f6 0x1ac4722831d105e 0x18146c181d4863b 0x756657840d0806) (w 0x1036199829706f1 0x14d425241d583aa 0x129238bc65b0d1e 0x1aa478f847b09b2))) (q (q (w 0x1bdc3bb87170d56 0x3840ea47178e0e 0x1f5a0eac5510d62 0x6840ea872181c2) (w 0x75618e8197031e 0x178456d8e110b55 0x3c7c41c84d703f2 0x1aa437b85fb0c06)) (q (w 0xdfc14c82971776 0xc763488a91105e 0x1a44164832b120d 0x3c2c1e5883a8e8b) (w 0x181441c875b1596 0x32bc35586a90c06 0x1f5c21e83d5105a 0x1d143cc882f106a)))) (q (q (q (w 0x754348831d032e 0x23420eac551000a 0xdec0488333066a 0x29d218ec11b06fe) (w 0x238e16487458656 0xc740cb80e10fa5 0x1ff43f9880301ea 0x756020805f03aa)) (q (w 0xa5c1bd8335096d 0x2074483c37f0532 0x112425449df911e 0xcd438bc717088e) (w 0xdfc14c829706f6 0x154435889df01ea 0x207420684b693bf 0x103438b4a1f911e))) (q (q (w 0x63c0d08a1f01ea 0x277e2a886b113be 0x129401a8663124d 0x288c0b5816f0236) (w 0xdec14a8299052e 0x1c74643492786fe 0xde413c8e88943f 0xf2c50f8be5052e)) (q (w 0x20b4420883b0b9e 0x249c0cb87d7087a 0x33ac34e88390bc2 0x203441a8901104e) (w 0x1ac44ef8799105e 0x1fcc47387f0887b 0x10402f81d5087a 0x213442289ca83ab)))))) (q (q (q (q (q (w 0x7e47198f2e887b 0x120433d85c90b16 0x1b4c2a280190c56 0xb4c33f86d10c4e) (w 0x226c4e548418d3a 0x21042d94927916e 0xca4368861905e2 0x1204169867b0af2)) (q (w 0x249c08b867f0d3a 0x10f434e86d10c56 0x19fc1bd83290656 0x249e0708b929083) (w 0x1a745bc48419082 0xcac39c87f50e7e 0x1ff447e8bd50652 0x19fc42089df900a))) (q (q (w 0x241a420c1d50082 0x1ce2483c81f1126 0xdfc14c8907178a 0x207c44984b6920f) (w 0xcd448381a1034a 0x287c5f244b7881a 0x23f41bd881f1126 0x277c25bc4b7081a)) (q (w 0x21060ea88410cfe 0x1c5a483c1a11c5d 0x272a38bc8ad01ea 0x277e0d289cb978a) (w 0x1c5a548c33517c5 0x2a44206890713be 0x3d40d2831c8e2f 0x1c5c3fe8803100a)))) (q (q (q (w 0x75435888410e2f 0x5bc48b87209083 0x20bc358830f1446 0x209c62783ee8e43) (w 0xa640d2882f0e42 0xfbe47e8bd5052e 0x1fcc41b814b101a 0x1043588841105e)) (q (w 0x36cc31141d583aa 0x1eac73547218896 0xcac21e869d05a6 0xf5a21ec9cb0cfe) (w 0xd3e33f84ab069e 0x1b6c49386db0879 0x10f40708ec6887b 0x75436d84b70db6))) (q (q (w 0x10a42ca443d8082 0x12e425e834e896f 0x1cfc34e852312d6 0xcac39c80eb0fea) (w 0xdfc47e831d0652 0x1ff436d8805034a 0x120433f81d5087a 0x1b6c38b431d8082)) (q (w 0xc760ea831d0d62 0x1fcc36d83ef106d 0x20340a5886e869f 0x1fcc41786b1069e) (w 0x52e0ea8041063a 0xc120eac1631bc1 0x173c2da431d85a2 0x3934042434f8796))))) (q (q (q (q (w 0x5b42e243ef838e 0x164c3398d38887b 0xae45b381cb121a 0x1c5e2f082308b27) (w 0x924468473983f2 0xc440af837904de 0x19ea124c6910d52 0x5d4089426f8b3a)) (q (w 0x1cfe30186ae8b3b 0x1eae67c8caf100d 0x28ba3fec2131c71 0x252c4c248418c06) (w 0xe842e88a4c90df 0x1a340b78532920f 0x31e42af8bc5084e 0x9cc64886af0d56))) (q (q (w 0x14ce0d2850717aa 0x249e34085db1409 0x2e2a4a5c5e11d81 0x25ae25284a301ee) (w 0x185a4e5c0cf0685 0x319a4efc411083a 0x3ccc4084a058976 0x19f46ca49cb9396)) (q (w 0x2ba257fc5db149b 0x2c163408305156e 0x2c1e662823d1b75 0x32bc35785050eb1) (w 0x10b478a87549653 0x602597c6a90d56 0xef43e341818d02 0x2cee2e88b54877b)))) (q (q (q (w 0xde25a1c4811a41 0x1a2c55886bb1812 0x2d4634f867a9693 0x19525abc3311691) (w 0x1a3475e4b6988da 0x2dce34f8f1696df 0xc825bac0cb0fb9 0x38c42544b798176)) (q (w 0x2e2e07a8c9b18c2 0x26425bac0dd16e9 0xf524c8c1dd03ce 0x68c08d44ab8956) (w 0x148c6534b918076 0x2efe34b8bfa972b 0x12725e4c34118a1 0x2c0078393072e))) (q (q (w 0x3ccc2d44bcd883e 0xebc7074bd7876a 0x2e461d43af876e 0x7144c14bd9823e) (w 0x12d25edc3910712 0x3362080c4890202 0x358a5f0c5db1a6e 0x10e41e34be383f6)) (q (w 0x178c6584025804a 0x283c2a280848873 0x1d62507c487095e 0x2fae6578ea71b26) (w 0x163c5f6c4db0cc9 0x33e4354842d0eb6 0x2fee34882c31336 0x2e2e2e783cb1715))))))) (q (q (q (q (q (q (w 0xb9a4e1c9c30239 0x30166a98bfd8842 0x30667408c098d16 0x178458e8b7311f1) (w 0x22a43d78a1f1012 0x93430348f9800a 0x2f94287837f0812 0x77447c876b0efe)) (q (w 0x5342c680051136 0x27cc173842d0bf6 0x214419c8551159a 0x2d2419b883b0662) (w 0x23e62888cfe8eff 0x143427f88ff0765 0xcec19c8acd06fe 0x1fb45b9c19714b2))) (q (q (w 0x1aa23bfc89b0efe 0xe5a60dc6ab1e52 0x183c0054c1d890a 0x1a7c7054c258c12) (w 0x140d44c2d8d42 0x237261dc48d185f 0x24542d14c498d12 0xb0c2f0866f1892)) (q (w 0x178433788ce9893 0x2144350869f185a 0x2c1c0ad4c2d9892 0x25466f8ede9893) (w 0xbcc188815f04e2 0xcac1648c9506f6 0x33c3c6415f8d22 0x14ce29988ee989f)))) (q (q (q (w 0x32f2627c0e3189d 0x9fc1214c518c06 0x140c537425784ae 0x316637088b694df) (w 0x297a638c67f0da1 0xd1c30e4c9d85a6 0x1c2438086e70a6e 0x5c21183ab0e96)) (q (w 0x29bc1f0809301e2 0x258c27a8a7d0ab2 0x24e281811d022e 0x1a2c4288357117d) (w 0x19dc0b443ab8d22 0x24346b5416985d2 0xe8c2b2858087c3 0x13d62858dae8847))) (q (q (w 0x45c4e381651185 0x17ec544453781e2 0x11a42638ce68acb 0x187616989948b03) (w 0x11543258b0b0ab9 0x193c32986d50a46 0x192e1c68cc50c5e 0x14142af81a30ded)) (q (w 0x149c296845913ea 0x2522373c6210f12 0x13dc35347098d2e 0x177c4ec474b8d1e) (w 0x252649088a88f13 0x208a4b1cc13189e 0x376a4cac96311ce 0xdfc0b58091002a))))) (q (q (q (q (w 0x69408b811d06f6 0xd9c3e249d985ce 0x35453f88a894df 0x364064878c9617) (w 0x1fb467188a91827 0x198c4ec87cf1616 0x258c411889b05c2 0x258c67888229617)) (q (w 0x1b7455f864a989f 0x22fc1d588510bf6 0x2b34355899b0d5e 0x2afe58588650f5e) (w 0x21943d782b90c95 0x1c64354464b9616 0xeac41d817d10a2 0x192c194835d06ae))) (q (q (w 0x1fb458588651136 0xeae4b188231d02 0x1d644438d11190d 0x22c42aa85e9111a) (w 0x226c6eb8ab10d76 0x13cc45d89631046 0x192e34584f70a0a 0x15c01d829b0135)) (q (w 0x353c37e873b0de6 0x22c444688871a22 0x309c136852d0aa6 0x17ac0c48cc51a92) (w 0x20243aa89110bd2 0x27cc32583291b86 0x1ebc1d588bf0d16 0x208c740848d1136)))) (q (q (q (w 0x13dc28284f312c6 0x313c3f687cf157e 0x15e58588651176 0x1e3204dc2c30629) (w 0x26c4288c4101be 0x34446a78715026e 0x1554458888d110e 0x17b46a48c270a5a)) (q (w 0x1d5419485e90bd6 0x1a2c4f98dc30c96 0x226c02b86dd117e 0x13cc6168e81091a) (w 0x208c55f84f70a0a 0x1fb445d87cf12c6 0x15e5858865189e 0x18444048a1f1651))) (q (q (w 0x2afc27b80570bf6 0x1fb44b188231136 0x1fb406a88bb189e 0x347c4544057989e) (w 0x15e4b1882300ae 0x2c1c11e815304d1 0x114696409b998a 0x9b61a88442826f)) (q (w 0x2a0214dc2b90885 0x1a045138e4d1b7a 0xeae15c86dd16ce 0x21422a9c2b919f5) (w 0x258c41189011a36 0x17b658588650572 0x22fa325ce811809 0x226c2f686dd1832)))))) (q (q (q (q (q (w 0x21944b1882300ae 0x3343c640579616 0x265441d45ed81be 0xaf44c1405780ae) (w 0x1e3237ec38b0722 0x260a38ac0c501a2 0x1c661c8838b0562 0x2b9a0a8c151160d)) (q (w 0x10843ac478d898a 0x221e3878bea9013 0x27ac458c01b05cd 0x289e2658eb4932b) (w 0x49e726812712f5 0xeb61d6801b05c9 0x2afe1a882d7063d 0x3932573c08f07d1))) (q (q (w 0x144083878d12f6 0x1fb403e88509617 0x301602b8c5880fb 0x1ebc2c988e71075) (w 0x258c4118057116e 0x164e3e7800510ca 0xb8460b82c300f9 0x208c3d78593117e)) (q (w 0x1f3c002886512c6 0x1443286e11152 0x1f3c02b88b71152 0x624546890c80fb) (w 0x1f3c02b88b70f5e 0x258c41182c11076 0x20ec42883511592 0x258c41182c10586)))) (q (q (q (w 0x258c41182e1180a 0x258c48088228b27 0x238427f8ac29077 0xb8417382c503d6) (w 0x1fb42fe86011d02 0x1f444d86a90bda 0x208c6f489631046 0x34e44b245ed92c6)) (q (w 0x160446c814b05ae 0x22fc36d805f07b2 0x1f3c2f688bb0efe 0x15c45b859310ca) (w 0x21444b1882300fa 0x2fec16f40579076 0x216c173405f8586 0x15a03ece811d06))) (q (q (w 0x164e3f689491826 0xc7c19182db0471 0x1a7436886d313e2 0x15c38a85928bdb) (w 0x164e740888680af 0x1e4a38acdf30f31 0x1dfe003800d185e 0xb401784c909f1)) (q (w 0x14bc30d8f2089f3 0x2b3435e86bb13e6 0x1a2c3d487a31876 0x26923e7c14d0aa2) (w 0x6a43c947ed94b2 0x1e2c3f6811509f2 0x15c003800d0f9e 0x6a46eb80108353))))) (q (q (q (q (w 0x1c5419483510fba 0x3434286870f52 0x2b1c71287b1000e 0xc403f80770102) (w 0x20620d4c799005e 0x2b1c0d4802f0062 0x1e64040807f00ee 0x1c5f98d3e8353)) (q (w 0x24043cb44f98f32 0x160a27cc1a909f2 0xc4161802d0572 0x267c3d645838352) (w 0x1e5c4b487951212 0x1a043d8802d0b06 0x160e3cc803109f2 0x1fc2c183731be5))) (q (q (w 0x6a418784f90d02 0x365a0d4c7990102 0x1e5a1b9c7af0bae 0x160e0d484f991ce) (w 0x12c43d445d781b6 0x2504281852314c6 0xbc3ee8e910f16 0x175c3c980110066)) (q (w 0x1c5616e800d000e 0xbc5318b210ab1 0x6ec3c585030066 0xbc38a812d0312) (w 0x175c3c98011005a 0x6a427c800d000e 0x2c9407a8a508baf 0x540e88b6c8e2b)))) (q (q (q (w 0x9e4606879711ca 0x230c331847d05ee 0x1e2c0478555094a 0x14dc38a8119022e) (w 0x1c00680f51b0e 0xca443b45378352 0x2b1c3338d050f2b 0x1dc04081a90e12)) (q (w 0x1e54558479980fe 0x1ec449c8709158e 0x1fc03b89430cfe 0x12c429181a90102) (w 0x1e4a3cac033005e 0x3400887950a02 0x14dc3d44795800e 0x1c00680110f2a))) (q (q (w 0x1eb229bc5d7134a 0x30343c547958ba6 0x1c0068d8714c6 0x36a43c947cf8352) (w 0xbc006894318de 0x6a41758033000e 0x124427287988fdb 0x30343d889390a9a)) (q (w 0x6643f6878b0cfe 0x1ea425885230ab2 0xcc01785830f9e 0x1c006801100fe) (w 0x14de29b85d7134a 0x160e4fd801b0b29 0x1dc22ebc1a31b99 0x303427c479992d2))))))))) (q (q (q (q (q (q (q (q (w 0x13442468d870f16 0x1c0068011093e 0x13460d489a50a6e 0x1e2c3e7c48d1819) (w 0x6a240cc1990fdb 0xae474e482391ce 0x20ee3ce8031005a 0x1c0068011034a)) (q (w 0x1f3c26a4851934a 0x440cc878b0a6e 0x21444d28007001a 0x27ea3e7c8230f2e) (w 0x3b243d688238c06 0x34341805703f2 0x31e43f6485183ba 0x214442dc4b90a46))) (q (q (w 0x1ea42408033005e 0x3400889a509a2 0xbc42d4851800e 0x1c00680110066) (w 0x26944288a830902 0x1e5a428c4d10f52 0x1bba432c851122a 0x173c38285b30412)) (q (w 0x17ac2f480570cca 0x192c3d68755148a 0x1e8c28284f70d4a 0x192e0d48e81091a) (w 0x148c3bc867f0971 0xbc0068559159a 0x192a377c033000e 0x37ac37786a51b86)))) (q (q (q (w 0x3400887a31bda 0x1e5c6888481000e 0x14dc25e87a110a2 0x1f3c4d284d10f52) (w 0x2c0c1fc464b90ca 0x1404019802d0bca 0x1f3c280855f08aa 0x192c3c9853709aa)) (q (w 0x192e003800d0022 0x123426a80051075 0x2db2377c9a50a6e 0xe401d86bb0c3e) (w 0x3408b811d05da 0xb34165865d000e 0x1a0c02b88190352 0x120425e84b90f42))) (q (q (w 0x148c29686ef12b2 0x340088033005e 0x1ea44d28537000e 0x192c160879709a2) (w 0x1fc03b80810352 0x124c25e89588ddf 0x46401c80170f42 0x2db4040807f00ee)) (q (w 0x1af41a482ed0bae 0x3400886ef1b6a 0x1ea44d28537000e 0xb2c331865d09a2) (w 0xbb60d4864b059a 0x19fc017848110b5 0xcc26887a90ef2 0x198c1768a7f12b2))))) (q (q (q (q (w 0x1c0068011134a 0x6a432582c10f2e 0x36c03f80770102 0x1e4a176c1a909f2) (w 0x3400882ed1332 0x18942e042ed800e 0xb423483f889a3 0x13443d745378066)) (q (w 0xc429b87a115c6 0x1eba268c1a90066 0x6a457183a10f2a 0x14dc2f287a08a6f) (w 0x7bc52b839b09a2 0x1e2c74889a509e6 0xb744918007001a 0x119417641ef85da))) (q (q (w 0x2c94291849f091a 0x70c37081a9134a 0x1e2c16e8e9103de 0xbb4003800d1246) (w 0x2b4c23483f683df 0x13346c7878b0a16 0xcc0168007001a 0x1eb21fbc0050f22)) (q (w 0x327c56983a114be 0x1e840038c0b0a16 0x1e2a1fbc2ed07ee 0x1f7400283f71b1e) (w 0x7be006800703de 0xb401784c312a9 0x340a680e687ef 0x1ea41fb8007091a)))) (q (q (q (w 0xe2a232c2ed03de 0x343c581c30dc2 0x134623282ed000e 0x1d743d6861b06e5) (w 0x25c1f2839d0742 0x2edc3d1803b023a 0x12c426087a10c32 0x1ea4019802f0a46)) (q (w 0x1dd43a9877305da 0x9ec01c8a4686e7 0xdcc0d58707023a 0x1dcc3bb877b0e3e) (w 0x1a2c0d486bb177a 0x13043d085510f46 0xcc01785230962 0x2ac45ff82ed0f52))) (q (q (w 0x269434584d10652 0xbb40f787a907ee 0x6ae3ce84650352 0x12e433c86711689) (w 0x14fc33f86df1a06 0xcc01781ab0ef2 0xbb40e181ef0f52 0x1c00684650f16)) (q (w 0x1dfc3d841ab8f3a 0x1e4426184b10a7e 0x7bc3d481ab000a 0xbb4019802f091a) (w 0x148c61581a88357 0x1ec4019802f0962 0x12ec2408dff0cfe 0x20403f81ab12b2)))))) (q (q (q (q (q (w 0x21da0f7c2ed00ee 0x1e743848ac715e6 0x148c11c87b103de 0x12ec6ff84b10cfe) (w 0xbc00680e10902 0x256417681a90066 0x1dc040807f0356 0x184c1598652805f)) (q (w 0x107c12186e108c6 0xc8c19085f70d42 0x30340a440338102 0x1fc00684ef0293) (w 0x2ccc4b4824283df 0x7bc18f80e10473 0x2bcc35c86190066 0x1c243458ac7193e))) (q (q (w 0xb4003800d0f62 0x256417681a90062 0x1dc040807f0356 0xd5c11c861c8067) (w 0xc40168ac7193e 0x34040807f00ee 0x29b44d241ef800e 0x1ea40d481890392)) (q (w 0x29d211cc2ed005e 0x36c1c589a50652 0x6ac4ac81a90472 0x1ea403b808100fe) (w 0x8e617686df005e 0x6a401981ef0592 0x1fc0d5895901c2 0x1eb2019c0770102)))) (q (q (q (w 0x1de20f7c6031212 0x3416489e30472 0xbc3d480f5000e 0x6ac4ac80db134a) (w 0x6a403b808100fe 0x1e6401881ee8473 0xc4003800d0d52 0x1d1c3bd402d805a)) (q (w 0x5bc13c8535069a 0x1a2c2718a7505ee 0x154411c802d0cba 0x256406d89a501ea) (w 0x1dc040807f0356 0xbc3d481a905da 0x45a016c79d0066 0x34606878b032e))) (q (q (w 0xbc3d480f5000e 0x1e0d5802d0352 0x256400380db0f21 0x1dc040807f0356) (w 0x2cc2003c1a909f2 0xb4c4b9400d8572 0xd5c34e8c70805b 0xc62e98056805f)) (q (w 0xf5a019c8c500ad 0x16b431a40778b5a 0x2062d683d880ff 0x15a0d4c58500ad) (w 0x16b42c541ab8b12 0x8e6315805683df 0x15a176c5bd00ad 0x16fc02b434d8b86))))) (q (q (q (q (w 0xe762e0805686e7 0x8621ebc5ad1451 0x176402b42198b5a 0xf962ea805687b3) (w 0x15a1fbc68500ad 0x1a0c02b441f8bb6 0x134633e805688cb 0x15a10ac21500ad)) (q (w 0x18cc02b44ef8c4a 0x14d6316805689f3 0x15a1e9c3d300ad 0x84c02b45378b76) (w 0x16164d080568427 0x15a2c4ca3100ad 0x2c3402b458b942a 0x16962d280568b77))) (q (q (w 0x15a2decb5f00ad 0x2c8c02b45bf8c62 0x170e5d180568b83 0x15a10bc21700ad) (w 0x32e402b45d39596 0x175e52280568bab 0x15a2ecccc900ad 0x26bc02b45db9996)) (q (w 0x189650180568c3b 0x15a315cb5d00ad 0x330402b462d93fe 0xa162d682848c63) (w 0x15a319cce500ad 0x275c02b463596fa 0x19f644880568c97 0x15a341c89900ad)))) (q (q (q (w 0x314c02b46859486 0x1c1671a80568ddf 0x15a383cc7b00ad 0x377402b45dd8bba) (w 0x1dd670680568e3f 0x15a3bbce0500ad 0x397402b477b9632 0x1e4671d80568eff)) (q (w 0x15a3cac8d500ad 0x34dc02b47979cb6 0x1e7671180568f33 0x15a3d0c93b00ad) (w 0x269c02b47a39cb2 0x4e62d681388f53 0x15a3d6cd7900ad 0x3bd402b47af99b2))) (q (q (w 0x1f3e52780568f63 0x15a40cca1100ad 0x2c7c02b483b975e 0x216e2d6887c90a3) (w 0x15a432c8cd00ad 0x2bfc02b487d949a 0x22464938056910f 0x15a44ccbe100ad)) (q (w 0x16b43b140578ffa 0x142c54382e48b5b 0x18bc1af86d48ec7 0x226e3458dc28ffb) (w 0x33743bc8afd1a41 0x1c1ca83970976 0x11f46548b129153 0x22de35b84a30cc6))))))) (q (q (q (q (q (q (w 0x1aac3008f0b0eb5 0x22dc52c868b13e6 0x36042d8861f0c36 0x1d241e58d550af6) (w 0x22de2e88551000a 0x107c1fb82150699 0x17942368cac869b 0x41c2618e789177)) (q (w 0x1fe245fc68714a6 0x1e3a462ce0111ce 0x1a0433f87f911c6 0x235617087a6919b) (w 0x34641f048d981c2 0x1c339866d0ef2 0x3943a28bf287c3 0x1e4c37f878f057e))) (q (q (w 0xe5433687bf000a 0x143c982bf11b2 0x235237fc7bf0fba 0xafc1f086ff193e) (w 0xe6446243e18ef2 0x103c20c8b7f072e 0x1c07087a70836 0x1bfe3df80050f26)) (q (w 0x19fc3fc8a6d0f1d 0x3940cb8e6b1c02 0x2dfc6cc86ff0f16 0xe6420784190836) (w 0x1e4c1f08779072e 0x1bfe00387bf000a 0xd323a2c8cd0f7d 0x16a43b38785116e)))) (q (q (q (w 0xb9c00881dd098e 0x1fe42798bcd13b2 0x27cc6af85fb159a 0xe4c20c841b072a) (w 0x1e4c1cc840f0e92 0x234245bc007000a 0x9cc079809111fe 0x324408b811d06f6)) (q (w 0x30343c58197126e 0x1d2456689f3085a 0x22de45b87a7000a 0x22a400885330fd9) (w 0x22dc3c780050f26 0x28144ec80108fdb 0x1fb43d38acd09e6 0x1d241c988b70f1e))) (q (q (w 0x1fb600380050f26 0x24044ec86ff0021 0x22a63f681150e92 0x1d1419583070ff1) (w 0xca407583e10dfe 0x14cc1bd81170022 0x454606878b032e 0x1de445487a7000a)) (q (w 0x12f425743e18fda 0x14b45da85588dff 0x1fb66ae88288e8b 0xc6c18c8155010d) (w 0x26cc13588cb047a 0x10ec031813d14e2 0x3c7a0aac0070862 0x1aa44cd8dcb09be))))) (q (q (q (q (w 0x141c35743198d22 0x10c628586ae8637 0x21a21dc00712ed 0x1c4c14087800e) (w 0x22de00389249153 0x27f2462c0071439 0x1c15048cb800e 0x233600389b88543)) (q (w 0x26f2415c0071055 0x1c4e648d5800e 0x238e0038ae891b3 0x2bb247fc0071215) (w 0x1c12d490b800e 0x24360038b2684b7 0x21e2207c007081d 0x1c1cb4879800e))) (q (q (w 0x106e003841a872f 0x1062491c0071319 0x1c1cc4419800e 0xe4e00383928733) (w 0x29c2435c00710d5 0x1c4fb4925800e 0x21c60038870924f 0x2eaa49cc0071741)) (q (w 0x1c5e3493b800e 0x25560038a089293 0x303a10bc007042d 0x1c6184959800e) (w 0x25960038cc492c7 0x348a316c0070c59 0x1c1854973800e 0x25de0038a1a8617)))) (q (q (q (w 0x35aa4c1c0071a49 0x1c351498d800e 0x26860038d428d47 0x1e42382c0070e09) (w 0x1c7264791800e 0x269e0038e36934b 0x3ab23d1c0070f45 0x1c76b49af800e)) (q (w 0x26f60038d209373 0x255a4e6c0071a29 0x1c1284957800e 0x275e0038f0c84a3) (w 0x30022f8c0070be1 0x1c5ed49f7800e 0x27fe0038f0693fb 0x2c12501c0071791))) (q (q (w 0x1c7204a05800e 0xebe00383ae9413 0x2c1a508c0071685 0x1c1f74a15800e) (w 0x286e0038c4887df 0x108a50ec0071839 0x1c04d4423800e 0xeae00383aa8137)) (q (w 0x1c6237ec0070df9 0x1c0a84719800e 0x49e003812682a3 0x19ea003c0071615) (w 0xc32514c48108ca 0x2a40434a3187ee 0x290e1c5828102ea 0x278a522c03b1529)))))) (q (q (q (q (q (w 0x40c0434a4781ea 0xc8409e843a949b 0x40c1814a4f870e 0xe061c0843b14a3) (w 0x29c61c882bd1215 0x242a1d5c35d0755 0x170253fc8990096 0xc82541c5c90b96)) (q (w 0xd45cc4a8d9152 0xfdc3cc80330612 0x238c1b84a95842a 0x2b40c288d90506) (w 0xa0e36886cf0c9e 0xb0c41b8a6f1099 0x21c419043718582 0x2b1e472883694df))) (q (q (w 0x4b2565c6811a89 0x12c0964ae3934a 0x23541bb808695d3 0x161625e858486ef) (w 0x16bc576c41f0739 0xbe41e48619040e 0x3d419b8c9b141a 0x2bce11c86ce941b)) (q (w 0x10ea57fc3d30201 0xb540084b038366 0x96409e8a1a960b 0x1b4212cc879124a) (w 0x175a583c4d10472 0x248a585c1dd0bf6 0x1444ab81fb0192 0x2c3613e862292af)))) (q (q (q (w 0x154e4738553106d 0x2b6c2fd8f2d1e3d 0x7740f286a90dea 0xb84173865d058a) (w 0x12144ff4b199d02 0x161c57d8adb0b42 0x10258fc5e10c12 0x224c2a988611632)) (q (w 0x154e2f087cb100a 0x7544c1803512f1 0x257c430834b0572 0x2ac46da8dcb0652) (w 0x324426c84df0fd2 0x27cc65786050eb2 0x154c45c868b159a 0x224c2f08a1f0e86))) (q (q (w 0x1f2c4738837100a 0x2adc485889889bf 0x22d22a9c2150572 0x137e40284df19d6) (w 0x6023a1c9651055 0x16d4103895f85ae 0x1aa446b8659109a 0x22b40758ae09307)) (q (w 0x21343318371137e 0x2b8644188eb05be 0x39a426b86fb1e3d 0x17ec2d5839b1c22) (w 0x22b456d83cb1306 0x7942c988a509fa 0x224c2f08ae103ba 0x173c12e88b5022a))))) (q (q (q (q (w 0x239c41b88051106 0x26542c946fb89be 0x164e44984cb114a 0x22d24c1c6031955) (w 0x2042c98983135e 0x20dc34084df100a 0x2d622c9c6fb11ce 0xdc417046fb937e)) (q (w 0x1bea1b8c4df0b26 0x19dc4484593820e 0x20dc34082150612 0xf5237dc37111ce) (w 0x2b86432879100a2 0xdc437d81030b26 0xdc626f88e7106e 0xf544cf87ad1169))) (q (q (w 0xf6402887048b27 0x422c9c1070b26 0x27b237dc43b1a5e 0x2cac3a683ad875a) (w 0x27cc33186050eb2 0x129c568861b0c3e 0xf2c5d2852f18c2 0x22d437d88830b9e)) (q (w 0x41c4568593133e 0x224c07580ff0206 0x198c1d68b2a8b27 0xf2c63084a70c3e) (w 0x3c7c38985311cfa 0x27cc30287590e9a 0xeb629785cf195e 0xb94426824b0629)))) (q (q (q (w 0x1fa405a80b304da 0xeb4568850b01f2 0x10ec4f98f1f0e26 0x1aac5d2852f0a62) (w 0x45444988ad0796 0x2ce44188370d16 0x2140598e4b16b1 0x42059c8371172)) (q (w 0x2142f082b9026e 0x142c09d87e8816b 0x1aac29183ad030e 0x2d1c10b88ad174a) (w 0x224c03c81b306b6 0x220c2c9868b022a 0x1bba09dc83705b2 0x164c05a813b0166))) (q (q (w 0x163441b88b9010a 0x67475586aa8167 0x22e434580c9114a 0x21437d84df06e2) (w 0x239c26f83710166 0x24ac45240b5900a 0x2040ce8a270fd2 0xd6c1818215000e)) (q (w 0x164c34580b3016a 0x137c1b888b9010a 0x2ce40288e7106e 0x22e4059899f1169) (w 0x8c2059c80506e2 0x3a9c5fc40b58096 0x305c4f189f31b26 0x4ee34582c90682)))))))) (q (q (q (q (q (q (w 0x18b20c3c50d1a65 0x39241ea419d8876 0x9b615c89fc842f 0x26341c481c511a9) (w 0xb962f18a38838b 0x207a0a7c0b3029d 0x8e218ac0b31e32 0xdc625786d500ee)) (q (w 0x17b226fc5df1325 0x164e36e8dd30e86 0x22945fb86030861 0x2cc40f8805062a) (w 0x745824315916a 0x207c15c873914be 0x35d218ac3150166 0x17ec218462d87ee))) (q (q (w 0x1c1619b8b488df7 0x143a1cf191149 0x2cc40f814f0f96 0x175a059c31510c2) (w 0xeca0a7c1f91bca 0xdfc1bd827302d6 0x224c08b80b3048e 0x144528f111726)) (q (w 0xece16c8414862b 0x7740f888eb103d 0x201642680b3082b 0xc543e582e11d5d) (w 0x21343f48c0b114a 0x27f651d8266931b 0x22944c682c31d5d 0xc543e587e91816)))) (q (q (q (w 0x179466a498d909a 0x17e66b805e9473 0x1944540828f07ad 0x175c2d184710cee) (w 0x2c162f082af1c12 0x27f6209806513f9 0x27f40428b050781 0x1140258b390452)) (q (w 0x17c45a89b70bc2 0x34c40f8a391106 0x224c157898d029a 0x17ec40283750166) (w 0x1a4418a87cb0d52 0x3fc4df405f909a 0x7cc0088ac7100b 0x21402f80b303ba))) (q (q (w 0x224e1ba83150f96 0x1ebc1038d551159 0xb5c1b381810f4a 0x28e444188e7106e) (w 0x2cc157805f1126 0xdd418a87cb010a 0x17844874837916a 0x224e059883703ea)) (q (w 0x1f2c4db80450021 0x460598837062a 0x18c4402821904c9 0x214157805f0022) (w 0x7d41ba83150f96 0x224c05988370c22 0x23dc46c8e508023 0x3bcc0948882810b))))) (q (q (q (q (w 0x34c31f88a50fd2 0x2cc008881f01b6 0x4602f83150f96 0x5344808bf7103d) (w 0x994145864e80bf 0x4a60fa86110bc2 0x2854309860b1c25 0x229204dc0b30136)) (q (w 0xaac04d825b1e22 0x2fdc40f80b310c2 0x440a6805f109a 0x21841a88e8e80bf) (w 0x2cc15583870022 0x9aa04dc01110c2 0xaac4f985fb1e66 0xa2e059801110c2))) (q (q (w 0x27c14586dd1171 0x2cc15583510712 0x265a145c01110c2 0x274a18ac17502e6) (w 0x73c04388cd0cce 0xd4416b828b062a 0x2cc02f809b1d1e 0x207a04dc01110c2)) (q (w 0x26e059809b139e 0x2f42145c81f16b2 0xa2c3a188b900be 0xa2e34d837680bf) (w 0x218436e88d51545 0xdde02f80b30022 0xaac4ac809f0489 0x218436e809b0166)))) (q (q (q (w 0xddc03d805f0022 0x171c75487968023 0x2cc20a801080bf 0xca008c09b109a) (w 0x28fc4bd409b94fe 0x712059c9a50422 0xd4c1c441c58dba 0x1c640d78965124a)) (q (w 0xaae43c8262848b 0x1ac0ea837b053d 0x1ae08d89f900de 0x1d52037c4610eed) (w 0x128433241d59012 0x14146258de6853f 0x27621a9cacd09ee 0x20ea1bbc1a5178a))) (q (q (w 0x14142af44158682 0x264292445788ae 0x16c2250c55f0ab2 0x23e2292c4470896) (w 0x281c040888d18ae 0x2023a1c3b50b02 0x1604263851718ce 0xe8a2c0c743076a)) (q (w 0x11a436d89e5116e 0x1d0e617888a8747 0xae44b6859f19a9 0xe8c44f874310b2) (w 0x11a461c83fd0102 0x1784266895700a2 0x1d0e15c8aa88747 0x17840288f330459)))))) (q (q (q (q (q (w 0x20ac48088448f2f 0x15740c481990fc2 0x1f0c0088449088a 0x1f0c13b8859113e) (w 0x216213bc0110f2e 0x222c0028a730846 0x9dc1d187c30b02 0x2c5c2f082dd113e)) (q (w 0x16e42e7820710f6 0x9de22584470a4a 0x9dc44b85cb0a49 0x132c4ab42779a0e) (w 0x11142e68b4e8747 0x14045fa4423888e 0x16e62e88b4e8b03 0x219439e84ad1c49))) (q (q (w 0x2114417888f042a 0x198c16182c10946 0x9dc11c8449088e 0x12b658b889f05c2) (w 0x222a2e6c1f50bad 0x2c3a4479798d6 0xbc39247cb801e 0x19b40df8a8d0c5e)) (q (w 0x25943fe869d1a32 0xbe41581c30dba 0x42263c4c70021 0x1b7c00841c38386) (w 0x132626480108dbf 0x42370c6e10021 0x6f400841c18382 0x146628c8010837b)))) (q (q (q (w 0x4236dc6db0021 0x146c008445f88be 0x145e28b80108a37 0x42231c4630021) (w 0x14fc00845638ac6 0x14ee29d80108a7f 0x4229ec53d0021 0x15a400845438a86)) (q (w 0x15062a080108ad3 0x422b0c5610021 0x11ac008446988d2 0x15ae2b5801088d7) (w 0x42237c46f0021 0x130400844cd899a 0x130e26180108983 0x4225dc4bb0021))) (q (q (w 0x72400845678ace 0x144628880108393 0x42289c5130021 0x6dc00845398a72) (w 0x6d60da8010836f 0x420d8c1b10021 0x71c00841cb8396 0x15de2bb8010838f)) (q (w 0x422b6c56d0021 0x15cc00845718ae2 0x15be2b780108ae7 0x152a008c5750021) (w 0x15442a6454b8aa2 0x11c62a884708a9b 0x148228fc5510a3d 0x15440e745218aa2))))) (q (q (q (q (w 0x13562a884d4839f 0x1b8a267c551099d 0x178458e45518aa2 0xfbe03d83ee8aeb) (w 0x2bfa371c6dd0ff9 0x5dc18a4725898a 0x1d0e2f28742862b 0x2b62128c07904a1)) (q (w 0xd5c2c947e186ce 0x1fa620888ce8b27 0x2a523fec37513ed 0x6640494809883e) (w 0x10ec29a86548127 0x15dc0bc81cb010e 0x10bc005481f8ada 0x2d02415c3fd07f6))) (q (q (w 0x11142dc482f8a7e 0x11a432b4837888e 0x15c4055856c9077 0x21361e986fe908b) (w 0x218607180cf0e91 0x227a2c5c1f90b15 0x218440b4879962e 0x145c2b64861895a)) (q (w 0x15ec292488388c6 0x7e456d45258b96 0x224e29f8878911f 0xf4c2ed83af07e9) (w 0x229623484c70a72 0x22b658b86db113d 0x1d2245ac3d50ba5 0x1604445474981ae)))) (q (q (w 0x22b6456858190c2 0x111c22488610f2d 0xe5c34287ca8f2f 0x14fc25784870912) (w 0x130458b889f0b7e 0x1e6c23283d30b02 0x1cc038806d0f2e 0xf9420384050802)) (q (w 0x174c10b8c24872f 0x168c58b889f0472 0x22b401881f916ee 0x12b440b88610352) (w 0x150c36a4217872e 0xf96462856c872f 0x225c43088371115 0x4ad842e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,5704785945),(3,968384433756758169),(5,128657491853445),(6,1153051262348558529),(7,128657491853459),(8,9445732883617782431840),(12,9224480051020600803506),(15,8560226109437932511365),(16,1044961022799298693),(18,125358554259597),(22,1148524020402397338),(23,140200686084253),(24,15638241382),(25,100617126215782),(31,3579082728196762968068),(32,1148534464755277849),(33,53332018462745),(35,8560248627436069265541),(38,905319193217540233),(41,900803498022609028),(42,139650124718206),(43,9408947487359381135462),(45,7084410014100092207265),(47,77380661200134150908846116),(53,413797648472187309437575947209886192959492),(55,9445881513400400945254),(58,1824000733125787664),(59,13423403111),(62,193138293128650122745717465117),(63,1144045712696524903),(64,14362927207),(66,631420753558776215540413472915),(67,11678236816),(70,1026937271796375576),(73,247617327481424539268325548057),(77,869295345208860774),(82,127554490237073),(86,1153052362330144913),(89,7121267467951726141593),(90,1044931881580306577),(125,14647102120587623063570),(126,212949262803023434589264822288),(128,9076770979995400216723),(132,9076667379610173989008),(136,819742003801809042),(137,963857191877664914),(145,7969961814379738636420),(147,977387234293719193),(148,1153047410500821165),(149,13423091849),(151,698125016612954162),(155,1044961019443748997),(156,128106460422247),(157,4685855843575465959469),(163,120409074008211),(164,8043595654541740228692),(165,1148517972080861209),(167,125906229125222),(168,869297544030855325),(170,547231461933678811951114969221),(171,14832353435),(175,459410047307833399),(179,571991241227755547),(180,8560320691077555593380),(190,102266795630643),(192,1148520721599053990),(195,5167751197),(206,633902378359392499852666716262),(212,15369789542),(213,15772442726),(214,11073445941),(216,88521357631584),(218,88521357598816),(219,106113677910112),(220,117110874513472),(222,88521223381088),(224,88521223315552),(225,106113677893728),(226,140200685994137),(227,88520954880096),(228,106113677860960),(229,106113677795424),(231,5940563246247708852321),(234,2211045117290069552535895816839186),(236,116561655931021),(237,49515893028487522547644576202355933219),(247,128658163130471),(251,815242252733530140),(256,1031419433027993733),(265,11745419366),(266,12282290278),(267,15368765519),(268,100067035111527),(284,17114718310),(288,1058452027854962863),(290,1153027620029702301),(292,2877984843563289427984),(295,815246101090500636),(296,936859234150260876),(298,102816619552918),(299,128654740119717),(300,8117436689976502100125),(301,6494033124647932264501),(302,463926291855745069),(310,140750441898137),(311,75566940555438365129195685),(315,6912860213),(321,633902378359595186579071369408),(322,77380624464303882124263527),(325,77380661402819776862339216),(333,106115624050841),(335,4501446958981254103063),(336,11879686302),(338,8560190076241860485272),(341,58337570657905630082474124),(346,1153052360249286801),(359,1044961021390299300),(370,1031448572972007557),(374,9076870068534930620518),(382,8191322751510859112615),(385,104465886920854),(389,9076667379610375471257),(394,102816619438239),(396,1837511532880502829),(397,7248551965),(398,1107989974220185766),(401,104466155389082),(415,32439284260889),(417,864790645331607616),(418,69825498406943),(422,124258102992998),(423,463924643527991334),(425,4685909886771397009453),(440,5192928282311992406034847274434750),(441,9076870068534930358374),(443,53330676457497),(446,436899745752399889),(448,9482495749231985606809),(457,13221642372),(458,13355860100),(459,9445881514498905596000),(460,15234908292),(462,1071984267951915110),(465,1044961021927170201),(467,6778691661),(469,140200686051481),(470,1416237533059142987785217496528239093484986392),(471,1053962173867958469),(473,1107986124788408467),(478,954846692409614360),(480,954875284611965060),(481,125357748953229),(482,1026937276696404100),(483,1026937276964839556),(486,179226167279687),(487,179227241021511),(488,179227241136199),(489,118210990497894),(490,14362935495),(491,100067236438119),(492,15638012006),(496,80273207730201),(498,633891799004123791236437123168),(502,77380034168492421826535621),(503,139648782508177),(507,16577388646),(517,1824016129241759820),(518,35737819275309),(519,13758513284),(522,609136625364445089288950341687),(523,572010484829167638),(524,14698037380),(525,15771779204),(527,1908838),(528,1787984580960362514),(529,463926292661264457),(536,7248453661),(538,1026942225304035460),(540,1062975419631042693),(541,12953460894),(542,427876053152079903),(545,869299193499590809),(550,7010587004609114628248),(551,29139205824517),(552,75566497671438363855782042),(553,7248388125),(555,53331481927712),(556,274854729019146898384798203934),(557,436899746289295377),(558,4058752127208773902383),(559,114912724066400),(561,14027432032),(562,16577650790),(564,14027399264),(565,114912455172192),(567,14026940512),(568,941364485729419361),(572,6174711827),(575,14647120165776485146642),(581,1126021967399051411),(583,67626139820100),(592,262472608174219037550970257440),(597,122610110759111),(598,6845751369),(600,999917878962077846),(603,3984965149814424313933),(605,119311441764448),(608,119311441666144),(609,119311441272928),(611,119311307448416),(612,119311307055200),(614,119310501748832),(615,977398781112287329),(616,17114783846),(618,977397680794959969),(623,1031448573777617060),(629,9076816020391130185906),(631,16040943718),(634,549494685581025309),(636,140203772993638),(638,118211795673241),(648,121510733455456),(649,121510732996704),(651,121510330736736),(652,121510330343520),(653,121509793472608),(655,995415378645057633),(656,995415378107793505),(658,6913040463),(661,262472608100391528860559532080),(665,53330676260889),(666,16040452198),(667,131404995551334),(668,122610245099616),(669,140202699612256),(670,122610244640864),(671,140202699579488),(672,122609976205408),(673,140202699120736),(677,1004422578033639521),(678,1144036915529629793),(679,1144036915530088606),(680,141304291393633),(681,110513872101478),(685,3579091739247529959453),(688,122610379268192),(689,141302211256416),(690,15905841244),(691,122610110439520),(692,141302211158112),(693,122609573568608),(694,9445732885817342951520),(695,8191345279406278180960),(696,9445732885817342558304),(697,9445732885816805687392),(698,15369535661),(699,9445723876418527690848),(702,30529029805962833669799940),(704,794703),(705,3984965150914137309189),(706,7933059333877948137574),(708,1031442525658071142),(709,1031441426146566246),(713,1148553157863235756),(715,53199119402182096639008866),(717,887268507200036900),(718,963858841145106578),(722,1062975419295572070),(726,1144045712696500327),(731,1058448728716058778),(732,454910296977907782),(733,9445881498006969516134),(734,8781505959783715651686),(736,9408902454660233035878),(737,1062975419899781222),(738,34088551882774),(739,1153051260469248145),(742,129757741424742),(745,140203102093414),(746,1153061709117907046),(747,129757741351014),(748,1108014716520022118),(749,129207046316134),(750,968384433957838950),(758,77380661402803833541066908),(759,499958389490360388),(760,77380661420849018376011920),(762,131403183644839),(782,1062977070777794662),(784,1648378493627318318),(785,1648386740300103726),(786,9445881511200907837542),(789,8781695138458540515430),(790,869297544701984870),(792,15369347174),(793,9445881521096176820326),(794,9076829499850306502758),(799,110513066713241),(801,100065961246871),(805,8191322758109136601190),(830,129205167038566),(833,74357387415896648360018022),(849,9372053977219313320068),(858,262472608100391528860559532077),(867,35738289037351),(868,1144017121837039660),(869,100066027544604),(874,1153061708313116862),(875,7674638256168789745804),(877,17249067104),(879,141304358510688),(880,17248559200),(881,140202632290479),(882,3689546993468761587716),(883,2576140874392781290742434289270809),(884,216056316706820),(885,218255339962372),(886,9408740302525538148403),(887,125906363531366),(888,1806001730732277836),(889,1783468336479453200),(890,224852409729028),(891,1842015131635269648),(893,15905497117),(894,140750441898144),(895,74357129229059453252870342),(896,1751943139087859728),(897,1765453937969971216),(898,69825834000439),(899,127555630833766),(900,69825297080375),(901,14832058476),(903,1787958192144269316),(904,9224358429639325401245),(905,3350807),(906,3579087232899458981913),(907,125905893884040),(908,1153027620029702304),(909,237713202408993703785947955224),(910,3557138437),(911,125907236135014),(912,4649079464410648657936),(913,3252517),(914,9076766468696171503718),(915,3350821),(917,3252519),(919,3350823),(920,3219755),(921,102264380358714),(923,218256615251986),(924,125906229526664),(926,1148548761762881719),(927,6778748973),(928,1783483733065187404),(929,110513871962265),(930,572024229395660831),(931,3350847),(932,99516071166031),(933,7248552027),(934,3252549),(935,1144000627283624062),(937,3252551),(938,32947139744651717431099436),(939,102265050800156),(940,1783483732595425356),(941,262472305979671137239970709532),(942,1769972933713313868),(943,1837526928123871308),(944,32039854998555396720361488),(945,486435492557258781),(946,463922444504809545),(947,109960961753160),(951,60452784982333112796184708),(952,94567798964268),(954,1148555356886458470),(955,9445881513400602271846),(956,139647775703166),(957,1153061708111528038),(959,104465886789734),(962,125354124542052),(964,1062975421309165769),(965,85771705942044),(966,7933005275836261277832),(967,117657543147606),(968,100615918256230),(969,116558031519828),(970,1153052362329661542),(972,1044935730877825126),(974,125906363768934),(975,9445881518898898723006),(976,1108016365586137190),(977,869295345275969638),(978,968378385771675801),(979,98965845475380),(980,1031424929780793446),(981,15302230123),(982,125907370434662),(983,104465887019110),(984,855784546460942438),(991,83572682686488),(994,968378386040152217),(997,128657491853391),(999,574464024742419781414476505113),(1006,105562915242048),(1008,9445881486460889432218),(1009,1053962173263609884),(1012,8634121187518869840077),(1014,100059853537308),(1020,100065357103158),(1022,869289846576422965),(1023,15369429173),(1026,1148520721598849171),(1028,100617125937177),(1033,1126002723126517919),(1036,1108014716520284262),(1039,633895425929192633554361434208),(1041,56631627194404),(1045,579426064126848921316006887557),(1047,77076990962255236231798880),(1048,8412616112100734443564),(1053,9445795942808189010016),(1056,57181383008292),(1058,9445732885817342435424),(1059,69823350923296),(1062,74357129229059453252870246),(1064,1071982619825324134),(1066,2211045117290069408411910976716804),(1069,64684910749630317694517270),(1072,1744975),(1074,140201021595750),(1076,108312365498509),(1077,56523665410635824920395908),(1078,1053962173800874068),(1079,117110270763052),(1080,120409073868932),(1081,1107991623756079261),(1082,172883715272957970601425180759861584084996),(1083,135802438246554),(1084,2080847),(1086,1148545463496261734),(1089,9445732883618118344800),(1091,140202900504678),(1094,1031445275377049801),(1095,129208187396277),(1096,140202900643942),(1097,122609975689295),(1098,127557375934609),(1100,104465887002726),(1101,572010484224925741),(1102,990910679573217413),(1104,1044931882184392837),(1106,70125925753896397955711072),(1108,106115691405456),(1110,2105423),(1112,4630945797),(1114,1148543813423792230),(1117,110514207752337),(1119,628939434347187993419564957849),(1120,8449599696438547857609),(1121,423386197889835030),(1123,900820541996081253),(1124,633895425966095133299887906992),(1125,131403519107230),(1126,9076653868811560362128),(1128,2877912777172151681040),(1129,1067482316853887130),(1130,140200686117008),(1131,884795),(1132,140200551866512),(1133,125908377215149),(1134,1941626),(1135,1153027619291340945),(1136,32039854985043495507607556),(1137,140200551833744),(1138,3691421732),(1139,450613),(1140,1108003718585311379),(1141,3959857188),(1142,139648514072702),(1143,53330676531229),(1144,1153051262348198033),(1145,1153051262348337297),(1146,9224480046622621261971),(1147,8707655931444088512657),(1149,1058473471150235812),(1150,53330676531225),(1151,12819243169),(1152,483381),(1153,127554490146961),(1154,1044961022799421613),(1155,55531042054180),(1156,125907034874022),(1157,106115691372688),(1158,8191327264458147430550),(1159,127554960015524),(1160,1153027620231028896),(1161,55528894382125),(1162,11073396786),(1163,53332622442525),(1164,128106527227976),(1165,1810540),(1166,1941725),(1167,75318694191126),(1168,696349),(1169,8560262138231461576836),(1170,106114751766686),(1171,120409074065540),(1172,12550840484),(1173,8187977757),(1174,9076798002144061595846),(1175,1810485),(1176,9445777926758532939921),(1177,9076798002144061595798),(1178,122604070322286),(1179,35737349365785),(1180,1153027619761266848),(1181,140750441865376),(1182,129757741858980),(1183,436900847075991581),(1184,436900846606229533),(1185,9076770979996407218326),(1186,69823350890544),(1187,32039854985043496313012240),(1188,1126035158719414404),(1189,1153047412648313005),(1190,1153052362061512897),(1191,1031434827734499481),(1192,1049449226176331828),(1193,1153052362330144961),(1194,1450142),(1197,71335183677958597983772873),(1198,56631627382820),(1199,140200283398310),(1200,1026920231916568620),(1201,108314177724548),(1202,106114550341789),(1203,11878793260),(1204,869294245496012936),(1205,252568180981081323446043262992),(1207,5839167556),(1208,963854442695827542),(1209,7932969247040450445456),(1210,70126110063690805182267524),(1211,97318457319579),(1212,1044941228704391304),(1213,106115154436246),(1214,9076622340864248823952),(1215,53332018634788),(1216,1126004372998103194),(1217,56631627259949),(1218,12282405028),(1219,34088551882790),(1220,139648245415964),(1221,7674638256168252833925),(1223,9445881521099196866743),(1224,8559901795280186941477),(1225,8560320698775009566884),(1226,5704687621),(1228,794709),(1229,753723),(1230,8188108845),(1231,8523653165),(1232,1153061705292841117),(1233,1148520721598988442),(1234,106114550341785),(1235,9408807852129016725648),(1236,1148518522240098454),(1237,127555496943752),(1238,69826370871351),(1239,74357387487973486938742937),(1240,77078097870493995576549554),(1241,7563957798874498965637),(1242,3800484189480675581997),(1243,15369347208),(1244,110513200857246),(1245,1107991623756079254),(1246,990910679573217461),(1247,140200283398294),(1248,572024229395619902),(1249,35736275591185),(1250,6510256196),(1251,4228112409),(1252,95118897062021),(1253,117110874611776),(1254,110512596877470),(1255,12550840493),(1256,1148524020133937302),(1257,1126002723462176941),(1258,218256615301124),(1259,990910679573217437),(1261,1044940128723001480),(1262,1044931881579372553),(1263,130307430506668),(1264,753715),(1265,69822948237334),(1266,1153061707910348975),(1267,69825297104947),(1268,571991241496346666),(1269,5704810549),(1270,468414498119122961),(1271,51682885672982),(1272,16040427691),(1273,1040492),(1274,4095654622005155168302),(1277,59380540940324),(1279,13221798034),(1280,116560379936796),(1281,65289927305007551975219255),(1282,1148528418180448422),(1283,129208187396292),(1284,95668317429913),(1285,77380661402802184005238956),(1286,572004985794387993),(1287,74357018553099709329178777),(1288,990910679707459765),(1289,1044961022799683717),(1291,815242252733153308),(1292,8449599696438547857613),(1293,66498041364285305107202188),(1294,14295916676),(1295,26642653229),(1296,193137991266184148706750873616),(1297,311984466277949306299178270736),(1298,1153027620230922385),(1299,1031441426146705561),(1300,9224389968582357172326),(1301,1126006022265561242),(1302,57430876315712655801376914),(1303,59380608049188),(1304,7010587004609114587238),(1305,968374537145335961),(1306,486445941139406884),(1307,10133700633),(1308,110512731095193),(1309,128655344099495),(1310,8707786537483153735837),(1312,1153051262549885121),(1313,9445602264932857208983),(1314,3837359656632313913361),(1315,572004985391734809),(1316,55531511914569),(1317,116560447045685),(1318,824254399589310608),(1319,75564985024913520790339741),(1320,855784545655709849),(1321,7969961829224420925593),(1322,486445391383535689),(1323,50583374045252),(1324,35738288889881),(1325,118209782268051),(1326,1107986125593690175),(1327,15369412786),(1328,16846201013),(1329,6174728277),(1330,53330676416541),(1331,55529297059885),(1332,1153027619291398207),(1333,60480052568134),(1334,47832447057945),(1335,9224358429639325401220),(1336,1153027620298219680),(1338,391847256133091353),(1339,116560312827959),(1340,50583239565348),(1341,193135270555792614949463916548),(1342,8255144021),(1344,1148518522240049296),(1345,9408902433218614861925),(1346,55531042127945),(1347,7248511027),(1348,8523710556),(1349,1130507972357013670),(1350,9224241334399142150288),(1351,117658147291287),(1352,35737819144217),(1353,6778478637),(1355,1112510068736827588),(1356,30240126844950),(1357,1941596),(1358,9445800448059164459184),(1359,8188076061),(1360,6510043165),(1361,140750441922733),(1362,15089873544343584096289),(1363,3210102802482041643047),(1365,116560715481141),(1366,105014568083506),(1367,9445777926760882086064),(1368,8523595838),(1369,963869837133758550),(1370,1044945626281066641),(1371,13490241681),(1372,11073413173),(1373,71335183677961896250147016),(1374,1144045712361414830),(1375,1126006022265561258),(1376,77379443674465396205240374),(1377,753717),(1378,14831755317),(1380,140750441922720),(1381,1153061708312830135),(1382,1040476),(1383,1062975421309100233),(1384,47834460635158),(1385,6174711876),(1386,9445881489759692783776),(1387,8191327264458348740791),(1389,129208187396260),(1390,15772459172),(1391,105565330604085),(1392,9408803348528047005798),(1393,7969862730238389305480),(1394,140750441676945),(1395,3837283095438648680465),(1396,972865490711134353),(1397,633895425966095133300089233584),(1398,130855172620390),(1399,131406605836410),(1400,131404458352762),(1401,9445881521099733975142),(1402,1107989974220161199),(1403,129757741613220),(1404,129757741613093),(1405,9076856556085707235506),(1406,1810559),(1408,7248552021),(1409,106114751668377),(1411,1153061709118160998),(1412,26940182568977),(1413,125901397082149),(1414,1648386740300103743),(1415,1044931882184147077),(1416,216057726263300),(1417,1992455546986249207812),(1418,311984466314865314643757482000),(1419,1040463),(1421,423386199232012313),(1423,9076856556085908562098),(1428,14610307748470075277357),(1429,38387305910397901178519568),(1430,102266795950134),(1431,302088805457422456064091668524),(1434,8191345281055680061594),(1435,100067101286444),(1436,1044961020786090148),(1437,486444289992597540),(1438,1153061708850094270),(1439,1058450378587562157),(1440,8191327264457341984921),(1443,968378385771675807),(1444,69825834000446),(1445,539807147055730798064091488402),(1446,6510256187),(1448,9076856554436439793842),(1449,5704687645),(1450,486445941139087396),(1451,69825834000443),(1453,67077457846357),(1456,130300315967573),(1457,753749),(1458,495453140528439334),(1459,1148524020133920928),(1460,9445804950007443751057),(1461,106115624181920),(1463,7181475932),(1464,1026937271796531245),(1465,572000037991850009),(1466,105565264257088),(1467,70126147164364328548991108),(1468,1126004372998078611),(1469,14757827656764711682078),(1471,1053962173263855674),(1472,1053962173263740972),(1473,1053962173263904832),(1474,1053962173263806516),(1475,38387305919409498479771664),(1476,463926291855884326),(1477,77380660758732454326886425),(1478,572010484828979259),(1479,53332018872349),(1480,436889297707253777),(1482,1004359347591520278),(1483,9076761955202617360536),(1485,32946327961800136819097604),(1486,14610393306415957008400),(1487,53332153114653),(1490,6752080344761529720905),(1491,954862087452164228),(1492,8117288055794293727372),(1494,69825297129531),(1496,2109620689871418346621656369348612),(1497,237708063957665923211175624720),(1498,69827175915551),(1500,2576168109073645564602134200680478),(1501,35738087579673),(1503,69826370822199),(1504,237708063994631475549702422552),(1505,59929558425677),(1509,99516339650584),(1511,1004350551364132889),(1513,14462819353826146312208),(1514,53330676416537),(1515,8707894651364685979701),(1516,12215132311),(1518,122604070322238),(1519,1148524020133961894),(1521,1044961020584534149),(1522,14610172622886114959385),(1523,34088820334614),(1524,40134322102289),(1525,217709007192109),(1526,549493036850831410),(1527,564532698138107373520033136656),(1528,425883413369146834369548369936),(1532,20272937941219549022894557490112069655),(1534,218259836542994),(1537,55529028624429),(1539,3837386685926659637270),(1540,4685927911616139403282),(1541,5704736797),(1542,12147990612),(1544,8707732492637753811089),(1546,8188076117),(1547,8523522077),(1549,1837535724686655533),(1551,999917878962077875),(1552,1044961020786155693),(1553,140750441783456),(1554,130307497607301),(1555,572024230268117079),(1556,572024229194113079),(1559,116556756066369),(1561,1071986469256953937),(1562,499933647189983279),(1563,68916889258322026468835528),(1565,8523522113),(1566,38387305919409498479984711),(1567,571992890495377430),(1569,55528894382085),(1570,128654404575399),(1571,8707854107422362206348),(1573,69825498456095),(1574,53330676473887),(1576,57181383196717),(1578,53328260309014),(1581,4058752127208774099017),(1582,4685909891718998056985),(1583,69826371108955),(1584,4058752127208035762198),(1585,4058752127208505663558),(1586,38387933023129164310626320),(1587,990910679707459780),(1588,14647169698224553762867),(1589,51682885673030),(1590,100066162573463),(1591,74356907868128918665347224),(1592,9445881521099197046974),(1593,486445941139406916),(1594,9076770979996407218271),(1595,752161617890566214),(1596,53332622417945),(1598,6778749005),(1599,69825297104949),(1600,314468809833471633321965903888),(1601,3726625151741696655376),(1602,837725059920863261),(1604,2877930791569721524228),(1605,554002134774620228),(1606,58337164622344032837402711),(1607,1783492529762345038),(1608,745501),(1609,794715),(1610,35738087776304),(1611,963822003008692294),(1612,391843406298685448),(1613,391851654649405465),(1614,15369461941),(1616,3800421132487614578713),(1617,8043699253277296402579),(1618,14462814860124271362078),(1619,463922444504735766),(1623,876589),(1625,1153052360450842800),(1626,8523620437),(1627,53332622319625),(1633,9076798001594171465926),(1638,91882088771732427979923472),(1640,468429891147571236),(1641,218259836543013),(1643,55531042054197),(1645,468430992672432175),(1648,7969817686545936883848),(1649,53332018634781),(1651,8449581680390435315910),(1652,9445881521098995540151),(1653,6778429485),(1654,5704810525),(1655,55531042054173),(1656,6509994013),(1657,968391031162069145),(1658,59380406591561),(1659,57181383073837),(1660,876645),(1662,7248511061),(1667,811061),(1668,8523620381),(1669,972865490711134341),(1670,9445881518899100082366),(1672,40134322102277),(1673,1031438677367636101),(1676,1148555360443310255),(1677,1153027620029784240),(1678,114905475432540),(1679,6510256181),(1683,1067478470241067140),(1684,1026920229701976092),(1685,9445777915215808602288),(1687,125907571703941),(1688,572024229798092847),(1689,6174646317),(1690,127554959843461),(1692,140200014921903),(1693,77076917049169904617586839),(1694,53331682893849),(1699,125356473090076),(1700,8523726942),(1701,116561924391109),(1702,1107986125593821343),(1704,262473817026211141840735059986),(1705,1783492529426800718),(1706,463926292795432998),(1707,9076622340864584482952),(1708,999917328065290387),(1709,127558718242949),(1710,106115086336028),(1712,1044931881580241029),(1714,864793944805900352),(1715,1022438076189417623),(1716,135252481073327),(1718,1107988324952621200),(1719,117110069239860),(1720,824257699868868660),(1721,866596112242180292797012377630),(1722,1107991623756079270),(1723,1044945627421900945),(1725,1112518865903722660),(1726,1144042962843959422),(1728,3837377684774920298501),(1730,100065826226228),(1731,436896996301971481),(1733,74659729681894429093560452),(1734,463926292661215268),(1736,125909249663177),(1737,745557),(1740,140204578537530),(1741,1062977070777917636),(1742,8191345281055680061597),(1743,75565759788164616591442071),(1744,74356907868130567932788888),(1745,38387121451959413522022416),(1746,6778789965),(1747,986392784549593245),(1748,14160724053),(1751,67076988043309),(1752,1112518865903722669),(1754,69827176415279),(1755,1062946280693801093),(1756,12953567392),(1757,869297544165146778),(1758,1148553157863170223),(1759,1941563),(1763,14966841471),(1764,69822948237350),(1765,32439150157850),(1768,1153052362061488304),(1770,391847256133115929),(1771,69825498636350),(1772,995412078766850101),(1775,30239120105491),(1777,69825498669118),(1778,1941631),(1779,27203708975713964217704478),(1780,1007669),(1781,884789),(1782,1941557),(1783,486444290798067748),(1784,129754184654981),(1787,55531847458889),(1792,1148542163887808695),(1793,83015275585544),(1796,8560320691627646886052),(1800,1053968221517553861),(1806,109413689352324),(1807,70730720768154582065520804),(1808,855784545118765200),(1810,1148520721598955670),(1811,3837341646082565283910),(1813,1765480330611736622),(1814,7969853718641088053381),(1817,619044377030187124733630783666),(1822,9408969999860027023510),(1825,1053962173263577112),(1826,12818325536),(1828,1153061708313092311),(1831,8707894651364685750405),(1832,1148522371134759059),(1833,1148548761561784510),(1834,631424986976139913709242269847),(1839,941309501624598596),(1840,589330793883374830065117896774),(1841,8781713156152967176329),(1842,1044961022799282309),(1843,7379400247656378327068),(1846,117658281517142),(1847,38387896255756103330775116),(1849,64683877601354501627150358),(1850,102264380358709),(1851,218256615178244),(1853,10537345108),(1856,434195),(1857,14610172622886114959389),(1858,968374536876777616),(1859,116560380502100),(1861,12282405037),(1862,436899744678412305),(1864,10537345076),(1865,1026922973514604573),(1868,499958389288804420),(1871,6752080344761731047497),(1872,3837386685926861209608),(1873,64987585048016421076328506),(1874,105565331554368),(1875,5704884269),(1880,8412580045369557647398),(1883,240187571330339487295050465325),(1884,8412670159699074383969),(1885,67076987985997),(1887,999917878961954963),(1889,14462598670296438546457),(1892,99516876472364),(1894,463922444504834121),(1895,1026920231111262236),(1896,7969961801734012739720),(1898,100617461899308),(1905,1053962173263970376),(1908,98966314582044),(1913,125906632220845),(1915,815237304729763868),(1916,99516272549916),(1917,12147957788),(1918,117110136307736),(1919,117108525695000),(1921,9261296970277639069883),(1924,51683154124870),(1925,51133398310982),(1927,959366236902408220),(1934,91813382119446),(1935,1837528577391312941),(1937,38386936952996779717402652),(1941,1053968221181878363),(1945,1351733),(1946,391847256401567769),(1948,3837283095438648614929),(1950,50581696077846),(1952,255039224433914812507084685316),(1953,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec2ea86890d51 0x22b42dd877712aa 0x12b6256887b10f2 0x12b6256858108d1) (w 0x111425685b910f5 0x225c430888b088e 0x11a40084217842e 0x9dc3a48816888b)) (q (w 0x72c00844ad842e 0x84418e45b988d6 0x21642dc89731216 0x3afc25687c3000a) (w 0x218444582d10d0e 0x85c13b8817115a 0x6dc00844ad8982 0x12cc3e5811108be))) (q (q (w 0x1b4c33886990d36 0x13044568b17113e 0x41421d4111895a 0x1440e4812d071e) (w 0x18bc04341058982 0x19c4259810b08bf 0x19fc36986d50222 0x16e40828b17113e)) (q (w 0x21e2082c8ad0982 0x22b42dc810511aa 0xa041eb41058982 0x7e42f1894f0462) (w 0x143e18051095a 0x9dc40b88611116 0x4160828859042e 0x2fba085c525042d)))) (q (q (q (w 0x1c4036810b020a 0x101c202840100e6 0x130c60f8a5e820b 0x2fbc03b80050f86) (w 0x222c082887b0846 0x1004202807110c2 0x205c203806d00e6 0x2422085c21704ee)) (q (w 0x205c225844718ee 0x108c5f785cf04ee 0x1c4430888b042e 0x1b40398401080a) (w 0x21ec0858859080e 0x222c64b8893020a 0x1b6223844910c2 0x1b2038c1b7010d))) (q (q (w 0xae41c4406d8b02 0x4160fc896080e7 0x2cb2085c6dd00e5 0x1404085835d06ae) (w 0xd741eb80a48223 0x85e0fc88d506be 0x9de3da80050fed 0x2dd406980051795)) (q (w 0x1006150826a8503 0xe5a202c4e909d5 0xbbc2da43978c72 0x53407244078cc2) (w 0x148c6ac880c81cb 0x111e10a87a08847 0x1eb410a8a5b07a9 0x112e23185768893))))) (q (q (q (q (w 0x29ea256c06d1445 0x1b442a44eb80da 0x160603686f28a4b 0x1c022dfc06d0eb1) (w 0x1b403a463980da 0x1a16036870280eb 0x1d7a379c06d0ded 0x1b43ae46f780da)) (q (w 0x1bc603686f08e03 0x1d6a205c06d0815 0x1b43aa470380da 0x1d5603689468e93) (w 0x2e723acc06d17a5 0x1b45d9475b80da 0x1d7e0368b148ebb 0x14aa3bbc06d17f1))) (q (q (w 0x1b4644452b80da 0x1e6e0368c8e8f2f 0x354a3e1c06d1aa1 0x1b46d147cb80da) (w 0x20de0368e82902f 0x2a9242ac06d1441 0x1b42be485980da 0x21860368c648afb)) (q (w 0x3f243cc06d1781 0x1b475b40fd80da 0x1ad603686b490f7 0x379a445c06d11a1) (w 0x1b438d489380da 0x225e0368be48e37 0x320244fc06d1d85 0x1b47a048ad80da)))) (q (q (q (w 0x22e60368bb0916f 0x320a462c06d1e45 0x1b447048cf80da 0x23860368f1e91a3) (w 0x1d82124c06d0491 0x1b4597476180da 0x251e0368bea91f3 0x226a4a7c06d1651)) (q (w 0x1b4604489b80da 0xc66036831892af 0x24a0afc06d02bd 0x1b403e409380da) (w 0x25660368b7280fb 0x306a373c06d0dcd 0x1b41d6496180da 0x4ee036813a875b))) (q (q (w 0xd4a0eac06d03a9 0x1b43a0435380da 0x1d06617881a80db 0x23c3ae496d83f2) (w 0xea43a685be811f 0x1194240884c8ebb 0x26362688af2909b 0x22924cbc1cb1449)) (q (w 0x11941e986ff07b2 0x14446be46ff8902 0xed44468a070a2e 0x120c28888c0914b) (w 0x27de56d8e1e93b3 0x21b24fcc1c712f9 0x1d224fec69f0d42 0x28862168a158bd2)))))) (q (q (q (q (q (w 0x111a511c7830c41 0x72c454444787ee 0x21b2512c7190712 0x195251fc6090c1e) (w 0x29ce2a186cd12aa 0x1b0e32b86c30ca1 0x1b4a53dc04f0455 0x20ea53fc67f0a7e)) (q (w 0x235c424483b8bca 0x2a961448086952b 0x32541bd80950491 0x21b2124c2c90656) (w 0x42554c6130c16 0x11a41fe4ac788de 0x2bce2f2864e95b3 0x2bfe06e8e510f25))) (q (q (w 0x1002582c3330ea9 0x8f404380611552 0x5fc18f823f10da 0x1a74169832109da) (w 0x522200c6cd03e2 0x2ee276817f0176 0x2ec0168dc71155 0x6dc0e58086805b)) (q (w 0xb60168aa28293 0x1f9258aca5f0119 0x3bcc606808d0a66 0x194a58bc85d1156) (w 0x23bc3f24b198542 0x1a744c08329181a 0x2ec016885d162e 0x2c7655888aa962f)))) (q (q (q (w 0x22ac19b8e8b1065 0xb4c19483210d3a 0x2ec0168b1d10ba 0xad446c402d8a46) (w 0x100429d898110da 0x16dc58b802d0d3a 0xc92016c2d30176 0x15cc11381570432)) (q (w 0x67c3e3846f0096 0xdec1698189032e 0x217460687e503e2 0x23641ab83670542) (w 0xb44c6832906d6 0x65c53640bb8d3a 0x55e4198e870f8e 0x1f92200c0bb1545))) (q (q (w 0x100442e815715fe 0x1b4c340867f1146 0xb6016869d0176 0x1f947438a590f8d) (w 0x3a2c4198c0d066e 0x217205dc02d1156 0x22a20abc0bb048a 0x2a8c38c826b013e)) (q (w 0x217415985fb03e2 0x13042b642458176 0x28942838a888803 0xacc0ab87e5048a) (w 0xb445580bb10ba 0x2ee0958390805b 0x2a520abca810f8d 0x5dc5524245805a))))) (q (q (q (q (w 0x9ac132809f0b6f 0x289611c87949303 0x308a552c53f095d 0x7c412285fb1302) (w 0x2172122caa30566 0xb442482450492 0x150c369402d9066 0x2e452e424586de)) (q (w 0xb6745802c94bb 0x7c410a841f121d 0x1a6c34c886c921f 0x8e41ec806f0506) (w 0xe2c1b0843a80df 0x10ea141c1bb1342 0x26861c4838b036e 0x2bfe48581cb1275))) (q (q (w 0x235421d81cb0721 0x31c42a54b1786c2 0xc8c12b8928963b 0x10ec40981730d3e) (w 0x5ce16983890716 0x166212bc2b90389 0x14fa590c1e9074a 0x22da49fc523127e)) (q (w 0x24a454a4b238112 0x200430189fb03ba 0x12e254ac8a7005a 0xe446378bd90ace) (w 0x2c8e1948b228acf 0x2c962f282b915d5 0xe22593c5e513c9 0x81c1144b299216)))) (q (q (q (w 0x1b8c0388010965b 0x1c6234853f0b72 0x1a44453899d1001 0xb426885931092) (w 0x267c455499d952a 0x229c0168801133a 0xffc06b8d26933b 0x2cbe0288469099a)) (q (w 0x17742ed84370c2d 0x26342ea854a8bbb 0x177435486891663 0x1f1c03789df165e) (w 0x17242e8804110fe 0x22ac26888a70c06 0x20044ce885d16e2 0x21a2eeca95005a))) (q (q (w 0x21241b48955016a 0x1a440ee8b070baa 0x107c3548a2f0d12 0x20045b888ab0c06) (w 0x2a5445385dd005a 0x2d402087c6816b 0x267442e8b711156 0x187205ac02d1002)) (q (w 0x8e42e9803107da 0x1754319819c87db 0xfb4304886d0d36 0x67605a81a91b22) (w 0x1874326842f1575 0x2d40d4803100de 0x53c05a406f8472 0x21740ce83d4829f))))))) (q (q (q (q (q (q (w 0x174c11c80411c92 0x28fc016814f1156 0x177605a81f90bae 0x22aa4cec1f90169) (w 0x175c2fd819d13e6 0x26320cec0b5133a 0x4dc5bb49df8a76 0xc44ce82b9033a)) (q (w 0x17743e380b50352 0xf547248a3e833b 0x174c268823900de 0x22aa037c19d016a) (w 0x1e4a037c06f029e 0x7e4172814f818e 0x17743e3806f0352 0x10bc6a5406f816a))) (q (q (w 0x17842d58adb050a 0x2d46f286b103f2 0x31c3e3419d80de 0x10bc0a3886c8ba7) (w 0x2b6c2d58793050a 0x1bc01681f90872 0x2d40ce85df0d62 0x23f42e945dd9bca)) (q (w 0x2b6c3c9828508d2 0x1ac416e896d0872 0x2d40ce85df00de 0x177442483311bca) (w 0xa3c55e419d90ba 0xae46f285a30c9e 0x1ac40fc85e11212 0xc7a0cec0b5033a)))) (q (q (q (w 0xc5421d42859152 0x1ce22e9c93b1a36 0x42a2eec2bd0146 0x67445585dd11aa) (w 0x85c1c7410b816a 0x42c10bc5e10572 0x2d4037819d1156 0x1c6260807080df)) (q (w 0x22ac01682eb0295 0x42e037885d033a 0x1f1a2eec2491091 0x21ea085c10b1d0e) (w 0x19324b6c50509ee 0x55a4cec5a1085e 0xb44016804111e6 0x42c419819d1156))) (q (q (w 0x1be05a806f10ba 0x1aa43488a0b1091 0x42c419868105a2 0xb42fd819d1156) (w 0x704043402d80de 0xb4480881a80df 0x2aac40d40b59092 0x55e2e78c5a8217)) (q (w 0x67637780ff0f51 0x1fbc00288ed0fa1 0x251a3d4cac30a16 0x77451c48ed943e) (w 0x28fe3808e2a9417 0x2a5620f82150bb1 0x1e3408383ef12f9 0x179423483fe87df))))) (q (q (q (q (w 0x9ec2f78720965f 0x35542d889ed02da 0x15ec1d08ecd15a2 0x1b8461145ef8796) (w 0x214c30186c88e43 0x1fbc2858c0b19fa 0x361c04946c980aa 0x1fbc605885293db)) (q (w 0x22f40fc80551252 0x38c3bc46c98d92 0x1b2636488ab019e 0x1a1c4858af512e5) (w 0x2bd630c815692e7 0x17ae2f585e902ad 0x1e42599c68d0d52 0x110c2264b438096))) (q (q (w 0x22aa221c3511456 0x2d1628a8a2b958a 0x2d146be851d1455 0x219c50d8055104a) (w 0x16f629a85bc80ab 0x75229bc5370ca1 0x18042fe8c911d02 0x2d166f58a2b85ce)) (q (w 0x13342bb4b4f99d6 0x20925acc469037a 0x5543bc4b5d8d92 0x5560a08d7d027e) (w 0x5541ba815900a9 0x10cc057808680ab 0x26cc00e826b047a 0x4fc09e8779004e)))) (q (q (q (w 0x2a3200ec06502b6 0x286c02e8063124e 0x746be86a10282 0x7602a825902a2) (w 0x1de403181f30555 0x104c20e823f1946 0x18443ca401d803a 0x19623183c080ab)) (q (w 0x254a0a8c2150c59 0x180c59d41558dc2 0x31a4036415983ce 0x28bc2fe82df19a2) (w 0xaae0678f0e84b3 0x4621e0c6f116f5 0x2bfa047c117011e 0x259c64644338dc2))) (q (q (w 0xdd45ad85010c06 0x1b841c4462d8d16 0x26ce15c843312a7 0x103a50dc43b0711) (w 0xe3a5afc0cf01c6 0x288a5b6c6e10392 0x1a4c25183cf0ea6 0x14a44e086bf0cb6)) (q (w 0x2dce04b85569447 0x32dc1f5842913e9 0xf241ce85c91446 0x11642ab82070c32) (w 0x9ec32d84a30b5e 0x230c07b89e705e6 0x270434a86bf0d26 0x410749f58a52)))))) (q (q (q (q (q (w 0x1cb421483eb007a 0x1d44b588610df2 0x17242ab89f50c72 0xf242d7839d08b2) (w 0xbcc251820704f6 0x196c34a86930c32 0x270435f89e701ee 0xf662e85291186)) (q (w 0xb9207bcb730ab1 0x2f45bc42e583f6 0xca40c48db8817b 0xe7601e83371022) (w 0x1eda14dc29b1021 0xca41ce829b14da 0xf468487d5066e 0xe762948d488537))) (q (q (w 0x1f6c01e833716e9 0x303222cc03d066e 0x1acc15c8c8d0a02 0x128e22c803d073a) (w 0x1f9406781f71251 0xb4c52f87eb0c5a 0xd0422c84a30fb2 0xf614d8d09007a)) (q (w 0xf20fbceff0f65 0x11a4326429b91ce 0x128e0a2832288b3 0x239c2d7cef90fa9) (w 0x278c4e787d88c5b 0x1a4e31687b301ea 0x1a4e349899f0fa5 0xb4c3498a5f0fd5)))) (q (q (q (w 0x1ecc07a89e30fb2 0x30fc04746938c5a 0x17141a483470536 0x1ecc07a86930faa) (w 0x1b8456445c58c5a 0x1a5623485768d27 0x11bc45446b3898e 0x15c423484d28d7f)) (q (w 0x25444544d38ae6 0x2186138888a8df3 0x25ae14c82970b01 0x238c46c829100b5) (w 0x279e235808680b7 0x1b3c422805b0ae1 0x16e33f84c314fe 0x289c4fac0810339))) (q (q (w 0x21a511c05109fa 0x2342513c1c7036a 0xf8a536ccaf03ca 0x2a921f1c42b084e) (w 0x109e25d84810cfe 0x17f412c8cd30f35 0x1aac2e885050d52 0x2dce4e384ac954b)) (q (w 0xe1a04dc7a30135 0x1e8e025890b0166 0x19b43d182210615 0x1e8e64287d88617) (w 0x89c05982fb070d 0x129a185c30b0572 0x2dd61e5834f0cbe 0x1e3c3b38e9f0ef1))))) (q (q (q (q (w 0xae451c4b798192 0x10740f7840496f7 0x1a8c05f8d59117e 0x2de205fc077099e) (w 0x2fc0f7c07719e6 0x178432386d70046 0x12c11382310602 0x714485835b06a2)) (q (w 0x49c18582b91b72 0x362a05fcb7b0136 0x2fc37041279cca 0xc2e4858386817f) (w 0x2cc11384058096 0x88418543818702 0x269405f812d0096 0xe1a05fc3810422))) (q (q (w 0x40c21d89a505fe 0x2fe1c08211017e 0x2ca110c3cb180d 0x2ce05f893b1606) (w 0x2fe02884cd0259 0x2082093c669024d 0x3643c7430b8bc2 0x242c18143818192)) (q (w 0x876059821d0096 0x1d9a323c97b15c5 0x267c3fd48bf804e 0x3243b34ae383e6) (w 0x2c0e43f80b3004e 0x26a5bcc0270165 0x2b1c4854b7b9d3e 0x2df60e48b6d0dc2)))) (q (q (q (w 0x132467084190a9e 0x2cc1128b7b0392 0x32404d807719e6 0x33cc581878f0d62) (w 0x2de4064809b00ee 0x2dee1d58778844b 0x8960648b79044a 0x228c4558e9f1365)) (q (w 0xb6407f8a5b13a2 0x9c3c94b938136 0x87c58182251726 0x248a112c5e50166) (w 0x20406484cb008e 0x2dd2265c09b09fa 0x8bc3b3878f040e 0x191c67080eb0876))) (q (q (w 0x26c27e8979134a 0x7ba581c4cb0192 0x2c0c264809b0756 0xd6c52841ef8996) (w 0x2cc01381ee8997 0x294610d838683df 0x23ac4244b038166 0x2dd605981dd06a2)) (q (w 0x206c5ba8b030605 0x2de43c980c701fe 0x8944bc89a503de 0x8444d28a5083df) (w 0x2d344d942258166 0x1a8a4bcc351101e 0x2cc0138979018e 0xc0417d835106ba)))))))) (q (q (q (q (q (q (q (w 0xc0468f89b28603 0x26ca112c1ef044a 0x7bc2468743099e 0x11bc2bb4301844a) (w 0x1b842a784e51216 0x7241d58b7d16da 0xc0411284cb0876 0x1e3c20b8b7a8757)) (q (w 0x3ac07f83ab004e 0x7bc05983010c8e 0xd7420c854c83df 0x19e425c80270986) (w 0x296c03b86470606 0x1c08386871466 0x26c11284cb03de 0x49420240078166))) (q (q (w 0x2cc0038223043a 0x26e617887e800f 0x222400388570192 0x1143b382d91502) (w 0x6b411840b38096 0x20144d4884312aa 0x2054064809b1112 0x215c06382d901fe)) (q (w 0x173c2e480b3000e 0x14f44718d0c8167 0x338c4448c250c8a 0xa443f809b0b56) (w 0x3443ef80d9024e 0x35c15d8955102a 0x2cc3b381fb026e 0x173c2e58857110a)))) (q (q (q (w 0x1f7a059c0070b92 0x4dc14a8a6501a2 0x49600388570ece 0x49e1578ceb0ff5) (w 0x1d9c0d6c045161d 0x22140938ceb0ff6 0x1143b34125824a 0x7be45f8230824f)) (q (w 0x22244d482bf05c1 0x6d409684c90136 0x49c0f789550206 0x26e0038857024a) (w 0x2054092c0d70ecd 0x1bb416f409b8136 0xb7a093c681060a 0x2b8c4448127057e))) (q (q (w 0x24640ee821f0ece 0x49e09288150136 0x210a0f7c0b319ed 0x41c10ec9bf1202) (w 0x1a2460a86da8447 0x27bc29186d90daa 0x1a0410e80eb05fe 0x87406c887e843b)) (q (w 0x81c2bd85b30c32 0x89c05982231102 0x1140f787fb055e 0x17ec6db87de83df) (w 0x1fec15789f3168a 0x24640f7888919d6 0x49c09288150136 0x1bb4170409b8ece))))) (q (q (q (q (w 0x30bc4448681060e 0x205407f82d9091a 0x4960038857018e 0x26c09280c910fd) (w 0x24043d1884e8137 0x26543724125818a 0x212417382e1058a 0x32409289010b1a)) (q (w 0x49612380b1100a 0x265466b82c50dc9 0x32445582e705c2 0x4960588247024a) (w 0x49e06487a91155 0xdec1bc829700f9 0xb1416187f50fb2 0xc1c19480c505c2))) (q (q (w 0x4940938681100a 0x1f607f82d90136 0x2c4a092c365010d 0x55c1a7812784f6) (w 0xafc4fc8d0a83df 0x338c3bc82e10986 0x13f408386871156 0x198416281ee843b)) (q (w 0x3a04175801305c2 0x262410e88b30ef2 0x15a4011898a83df 0xdfc14a8a9f038e) (w 0x8740cf86da843b 0x1a0430c86d91596 0x1e3c2d9869d06ce 0x2a044258181040e)))) (q (q (q (w 0xafc32e86610586 0x1ac403e80b305c2 0x88e261882e843b 0x338c112caa11091) (w 0x13f408389bf0446 0x23ba10ec077043a 0x88e67189011d46 0x22cc1c08c2f1145)) (q (w 0x1f9a17fc00710be 0x217c10e830181a2 0x20741ea87ad000e 0x20721d5c2ff01ae) (w 0x1e3c063840580fa 0x1ac4003885f0756 0xeae1ea87ad05fe 0xc1c4e6859f0d85))) (q (q (w 0x34e407f80790576 0x258c1f8878f1502 0x2044d785e30772 0xbfc3408051033a) (w 0xb64172878e87e3 0xfc445d8a810cee 0xeac028819d0102 0x338c18043ab85fe)) (q (w 0x3641fd88a3099a 0x224440e878f0102 0xbfc33b82d105b2 0x20410a430180a2) (w 0x2a0450288bb07e3 0x244a180c2ff0602 0x22bc168881d057e 0xabc0d643fb8756)))))) (q (q (q (q (q (w 0xb643c783fb1006 0x2a0403c8ae087f7 0x33ac45744cb85fe 0x8c4559881d0756) (w 0x133e025807912aa 0x12c3c780c712e9 0xbfc540807912aa 0x139400484ce89cb)) (q (w 0xbfc54083ab1006 0x1e3c0f88404899f 0x133c1568d350462 0xfec540804b0996) (w 0x1ac4003885f0602 0x180c52a42ad85fe 0xc041c088a28603 0x220420f83ab115e))) (q (q (w 0x1f9a180c2ad0bca 0x1c42f821d1cda 0x3a2c40e438185fe 0x179418088030702) (w 0xf1a156c2ad083e 0x1b0a180c0090192 0x3fc183821f0436 0xc0421784370d02)) (q (w 0xab41d582ff05b2 0x3244dc83c48437 0xb6407f89a90436 0xab41d582ff0012) (w 0xc0623780ae8437 0xab410d80290725 0x238c33986d08437 0xaec6ab863d0c92)))) (q (q (q (w 0x27fc11682270d02 0x1a0410d83b312e2 0x130a10dc2ad05fe 0x107c383422d9332) (w 0x1dc1168a52855b 0x217452d82150912 0xbfe003821b0192 0x178c118826f07fd)) (q (w 0x38f405583c91d62 0xfbc4be88ff0202 0xbfc028878d098a 0x12244748207042a) (w 0x1a1c08382d914b6 0x16d2080c21b000e 0x23fc51c426f8792 0x12cc0bc89b885ff))) (q (q (w 0x41c17f87a50cf2 0x1e3426280270d0e 0x1dc52942ff808a 0x41c3d2877f0cf2) (w 0x294c2818da88703 0x8540438077038e 0xe0471681770422 0x3443ed8045025a)) (q (w 0x1f7417f80d910ba 0x1c10d81070202 0x1f7406c885d045a 0x40610d80070202) (w 0x8b64a08b4d0fb1 0x8b40688b4d0e65 0x34411187e4845b 0x148c11687931036))))) (q (q (q (q (w 0x1a1c474807705fa 0x13f418187a50f8a 0x86c083877f1e86 0xb9475c42238202) (w 0x1e342628a090246 0x1e9433b8f4300a2 0x41c27e83030422 0x1f92111c2230436)) (q (w 0x206c45580d1043a 0x23434388e90f26 0xf2452984c5022a 0x3d0c27e858d0b6a) (w 0x15ec18182070202 0x88c083877f0b96 0x87610d87a50cf2 0x294c262809b19ae))) (q (q (w 0x1e9433c85b50792 0x172c2bd8303040e 0x88c10d81070efe 0x1e9c06887d4845b) (w 0x148c10e8941045a 0x172c2da83c905fa 0x3d0c08082230af6 0x81c3d2868711d2)) (q (w 0x86c083877f0606 0x15040e38e20843b 0x130c09184b31a16 0x41c3d28679043a) (w 0x25f210ec21b0d0e 0x342c71681c705f6 0x130c10e8687020e 0x71c09642238436)))) (q (q (q (w 0x1dc5a0422d8096 0x21c05f82fb830a 0x84410a822d12fa 0x130c11181231466) (w 0x87410d8687020e 0x85417d80868447 0x12c0918a330422 0x41c0968d0b00a2)) (q (w 0x402091c21d0436 0x8740c4832906f6 0x26fc3ec41238246 0x30bc0f7812d9202) (w 0xdec0cf87e50faa 0x87419481010136 0x34410a84c50446 0x19c44a480d71466))) (q (q (w 0x19e42448687020e 0x7be10d8123097e 0x2092116c93f0d91 0x7bc25c822d127e) (w 0x12fc61781070d0e 0x404671821b0246 0x872116c2230a06 0x1fba17dc1011c8a)) (q (w 0x35c61787d5025a 0x34417d819f0fca 0x48c25f82230202 0x3a42096c21b020e) (w 0x1e2c4df87331202 0x1e4c20c822d0a9a 0x48c25f8223025a 0x1a1c0f784b9030a))))))) (q (q (q (q (q (q (w 0x4b610e821b020e 0x1f405a822d0fa9 0x40435889bf0d8a 0x12e409184bf098a) (w 0x314083868703de 0x87452d80c7042a 0x20920c2c12d0436 0x1f2116c81b185e)) (q (w 0x4040c2822d18fe 0x12e429184c50652 0x854083868703de 0x4b410e8a5b018e) (w 0x1f610d8123097e 0x85452d82ad0729 0x48c262807d00ee 0x3643d3407d8436))) (q (q (w 0x35bc3ea41018192 0x1f4531881a820f 0x3ba4080881b0a06 0x22ec01589cc8247) (w 0x4b609b87a68057 0x183c361418592aa 0x7be2c6830b12aa 0x26dc0f78069015d)) (q (w 0x3ba40a6846f12aa 0x2a04183804b038e 0x1e9c16c80ff1352 0x7be09188250d02) (w 0x86e02884cd15b1 0x7bc3d380c90e81 0x1b6c1b7839683df 0x1324014822d0b56)))) (q (q (q (w 0x61408181b51a16 0x1634091830b025a 0x4b60f781fb0012 0x1bda0c2c7011949) (w 0x7742cd41b58e5e 0x209409186da83df 0x4b408a8101011a 0x1b4c2a1845e855b)) (q (w 0x2a0447186730da2 0x23441286810246 0xab409681150202 0x1e9c10383b2855b) (w 0x205403e80231aaa 0x20405780251176 0x127c570895508de 0x2094340807d1042))) (q (q (w 0x4b408a8101011a 0xab40e3804b00f2 0xe6c72f40af8246 0x48e73d87e48203) (w 0x19dc18180571499 0x1f424f8a8111c6 0x28e202bc21507ee 0x11b400f412d855e)) (q (w 0x86e2f2821a803f 0x2734043801f12e9 0x2ad200fc5e512aa 0xab61ad890b0876) (w 0x13c217dc4bb1421 0x26e402942fd82f6 0x5d40048205044e 0xc0c1c7859d0396))))) (q (q (q (q (w 0xbfe2268876840b 0x15321c0c2d71aea 0xe5e25a84b109d2 0xeae08684bb1285) (w 0xe0c128c46d04a1 0x5241c743839216 0x12f404043c58dc2 0x12f403b43c787fe)) (q (w 0xfee69d89be87df 0x11fa202c5e30461 0x329221bc0b701ea 0x129c3b2870101e6) (w 0x1f4a226c3cb1e16 0x1dc2127c7f1049e 0x2d4222fc0cf01c6 0x10842df41ab8356))) (q (q (w 0x1fc4562880088ff 0x132e36d8b068913 0x133e3f88ed504ed 0x1fc2272c6db14fd) (w 0x13a6400845f88be 0x11a42b644cf899e 0x153648087f48a7b 0xb84267454f899e)) (q (w 0x355409381568b37 0x35b46a68b42824f 0x360409383f7042a 0x166c33082c5058e) (w 0x17442a782d705d6 0x7a093c4cf00fa 0xb745408d3900f2 0x16342a782d7099e)))) (q (q (q (w 0x20409387fb00a2 0x11a00fc07d093e 0x127c04087710bca 0x2e6a023c0c900fa) (w 0x2d5416282c71162 0x2322cdc2df19a2 0x1fdc00f880b008e 0x49c3fd858d022a)) (q (w 0xf644818d6c803f 0x1fec00f83f7042a 0x29200fc54f024e 0x8541d98d6d0c6a) (w 0x1dc2023c3f70062 0xecc6b680a503f6 0x9540928302814b 0x49407f8770824b))) (q (q (w 0x29433480211206 0x178400f88070a9e 0x201a010c01f100e 0x1dc2052c01f0bc2) (w 0x2002092c0c91426 0x15e40928127985e 0x201c023807d069e 0x84103854f003e)) (q (w 0x49a010c7f7014a 0x1fdc01087fb1446 0x4da010c01f100e 0x201454087710576) (w 0x201c05280211016 0x7e2a782d7003e 0x25543b881fb1ac1 0xfec0bd80c1134e)))))) (q (q (q (q (q (w 0x34e44df8c45064e 0x1a741b382d70302 0x202c3408b1f0bc2 0x9dc400854f05ae) (w 0x3343b84021803e 0x1ed44ac87d301be 0x9dc40080210fee 0x2c7c7084021803e)) (q (w 0x178433584831b36 0x49613d820c814b 0x1ba42d885b50e52 0x16c409285b4824f) (w 0x1b1a0bdc3cd024b 0xde20c0c20d04f2 0x194212ac27d04ea 0x255c14a85fb08d2))) (q (q (w 0x225c311837f13e6 0x6042d9861904aa 0x7ac0f186e90e52 0xf6c2e5857b0b36) (w 0x3a045fe878319f2 0x244701830c8303 0xdfc1bd829d0652 0x153c16b87f7112e)) (q (w 0x9d639d801f0f6a 0x11a440586db0b75 0xa5413988fd1692 0x202c34e84ca8607) (w 0xde45ea83290672 0xfdc10a82750606 0x17947408bfd0302 0x153c3fb84cf05d6)))) (q (q (q (w 0x201c00f82770f6a 0x12ec63341818042 0x1994162806a8607 0x1d941bf8d110122) (w 0x188444b875b0af6 0x136c35c8db51562 0x255c300850f09b2 0x2d1434589f3159a)) (q (w 0x1e0c3b5873b19f2 0x188a035ce8117fa 0x2d9410a425584aa 0x9e41bc43fb840e) (w 0x132e2bd85b319b6 0x219411c8e5507a9 0xfec71282750996 0x1e0c67c85d104aa))) (q (q (w 0xd9c3408e8117fa 0x1fec035880b0d3a 0x9dc01088070302 0x1fdc267801f0f6a) (w 0x1f8200fc54f05d6 0x25945b340218dba 0x843fa8aa10fa6 0x151c21d84ed1a32)) (q (w 0x1b7434d86d30a76 0x86340801f06ba 0x1acc40181570ff5 0x606017854c80d7) (w 0x29fc0a4851700d5 0x1ae67886dd160e 0x263c30c81810fa6 0x1b74340835d1a32))))) (q (q (q (q (w 0x15320c0c01f0af6 0x6060c082558d3a 0x9d636e869919d1 0x6043ba866f1121) (w 0x15e40354181803e 0x18643408d1906ba 0xbc3e986dd131e 0x1d94401402f803e)) (q (w 0x38043fd84730902 0x2c1c307802f0f12 0xd7436e86d30a46 0x9542a68681003e) (w 0x9d45c08181100e 0x5242b9402f803e 0xba035c6dd0dc6 0x202a010c8010042))) (q (q (w 0x3c22017c02113e6 0x17ac1f187490a5e 0x2ed45f841818796 0x157421684f70346) (w 0x187c32884550aae 0x309c29486190bd2 0x20ea12ac5fb0d16 0x264440343e38dc2)) (q (w 0x1dc44758d2f0092 0x1a1c47488730fea 0x33c43e982551006 0x1ed42fd85e507c6) (w 0xdd44b38899000e 0x37c3e94255803e 0x23a44a9877119e2 0x812265c01f0d0e)))) (q (q (q (w 0x2e242c686e1040e 0x200c1e581811d3e 0x9543fd85cf0996 0xbc00389671132) (w 0x7c16e880106ea 0xab2010c0211016 0x1532017c21507b2 0x86010801f06a2)) (q (w 0xbc6bb85cb0209 0x13a20c0c5c91216 0x24043f840218042 0xe2c13f896484ab) (w 0xa1c22142ad8712 0x2afc16b838512ca 0x2afc1568a4f05bb 0x7c12a87f505ae))) (q (q (w 0x845a987d284ab 0xe2212ac7f104aa 0x31543e942ad9486 0x26944b281490f6a) (w 0xe1600f80eb0422 0x10ec07480231751 0x3112074c387000e 0x122407444438bee)) (q (w 0xc1c1c28021091a 0x19cc3338305003e 0x1532074c98504aa 0xc1c22180e9145a) (w 0x9543398667060a 0x1532074c9850fe2 0xc1c22180c10646 0x1fc412a8667060a))))))))) (q (q (q (q (q (q (q (q (w 0x30607482d9130a 0x1fd448089850fe1 0x30600f80c106a2 0x7c074c6e11341) (w 0x7a12ac01f0866 0x1343c64385805e 0xfe4103826e809b 0x179455b857b004a)) (q (w 0x7e40c08383009e 0x11b448087f1020a 0x304010848d070a 0x7c1a887f51216) (w 0xca45c68802804b 0xd7440583510fea 0x26940264181803e 0x7c0128a70809b))) (q (q (w 0x3f430f864a804b 0x45c23c847301d6 0x6fc3e98503171e 0xd1429180250312) (w 0x8417586bb0d7a 0x1a5c48580890652 0xd7440583510fea 0x60402687b5093e)) (q (w 0x7c1ac835b04aa 0x23a40138770804b 0x9601280c10d0e 0x13601380b90ee1) (w 0x95207ec97f0041 0x3040ee802112fe 0x6045c7824e8303 0x94401847504aa)))) (q (q (q (w 0x3a7c40140258042 0x943fd83f70d0e 0x1fec74f82148303 0x1dc1cb424f804a) (w 0x200c003821509aa 0xc1c184835b049e 0x1ac40128021091a 0x201a127c01f0302)) (q (w 0xb643b8890703f6 0x3040ee8021049e 0x39ca127c0250ff6 0x23ac3f88ec9021a) (w 0x3ac06081dd0042 0xd443fa826f849e 0x36344034345803e 0x23a43b8821503f6))) (q (q (w 0x77401084171006 0x93c07580250ff6 0x1fd46ba80c1068a 0x8600f818104de) (w 0x9606081dd01f9 0x202c168804d13a1 0x943f880c10042 0x2f0a00fc255003e)) (q (w 0x2be447240218a12 0x201c2fd801f0fe6 0xa2c5c040258bfa 0x1ac371846f08c6) (w 0x2bda026c67f0a7e 0x17ec01287f1020a 0x298a012c5fd100e 0x1fec1e684690e2a))))) (q (q (q (q (w 0x7b2035c01f0fe6 0x335c6c683eb002a 0x16c4104806b0742 0x195c30c84550b66) (w 0xae439187530c9e 0x7c3f9811504ee 0x19fc2b3406b8af6 0x2a144e2880308e6)) (q (w 0x1fec41880771716 0x163436e806b0bca 0x45413b82b91506 0x1702035c01f0fe6) (w 0xae43a4806b083e 0x16fc08a82770bf6 0x1ae65a880b0042 0x142c3e981c30721))) (q (q (w 0x1b841f18831092a 0x1d244b3858d00d6 0x45413b80050bf6 0x118c5c040218042) (w 0x1f4c0e18d9d0ae6 0x11cc279850b0dc2 0x12544e287f50a46 0x1fcc5df86b90926)) (q (w 0x1ae08a8277003e 0x125440184f30099 0x45413b86dd12de 0xe6c035880b138a) (w 0x179c34685e9004a 0x946c98020804b 0x9606987d28043 0x92026c01f166d)))) (q (q (q (w 0x1ed402687f11256 0x1a9453e40218042 0x7241c840218042 0x148c2b740258dc2) (w 0x1f4c06987f080d7 0x3f621d8a688183 0x239c3f8810502d1 0x1fcc67a88070bc2)) (q (w 0x1fec010848d003e 0x1f4a082c6db00e2 0x13cc2858571037a 0x41413b84c319fa) (w 0x41636d80210a7e 0x33f428588e70181 0x8400f87f304ee 0xae436d83908183))) (q (q (w 0x148c58d41698182 0x5240e486e30f6a 0x200c23a80c102d2 0x7e00f87f3020a) (w 0x7c405802113e5 0x16fa00fc0211602 0xf52010c68d0d1e 0x107c36a86250a7e)) (q (w 0x329a060c6db0472 0x180437b410581ea 0xf9a0b4cb6f0d4e 0xb2c37587c30072) (w 0x1d4c6ef82f307a2 0x1aec2df827b0c3e 0xa6c5c383470a4e 0x1a4455240398ba2)))))) (q (q (q (q (q (w 0x7e00f88008303 0x1012127c0050119 0x5c08e425580a2 0x14b40b840178752) (w 0x76a078c0f102ce 0x160439886e90842 0x2a644c3816b0d0a 0x131c4ec41678582)) (q (w 0x76e04c876082e3 0x16fa137c6db16b1 0x2b34669858f17da 0x27cc2fe860105be) (w 0xa2e16082778d16 0x279a1a2c96715e5 0x5242b885770a86 0x13b40bf854a86b3))) (q (q (w 0x136026845e82ff 0x3c21adc77713c5 0x7a078c1910692 0x1a5c20a401f809a) (w 0x203401e881c809b 0xd4416b8a4e807b 0xa6c419419185ba 0x11a403242dd9146)) (q (w 0x1be0d8806e80cb 0x19741c1c1e505bd 0xe164a786a90e1e 0x1b521cbc4bb1405) (w 0x9e410643a9963a 0xf9e13e845c84f3 0x180c2ca440586f2 0x1d9220bc57b0ba2)))) (q (q (q (w 0x11f403a84a702da 0x9ec0928b130e5a 0x28fa219c3cb0b62 0x180c4cf874b0f56) (w 0x1a12221c2470b1a 0x157222ec193034e 0xe7c221445f89b2 0x149c62f4443882e)) (q (w 0x138c26e855688eb 0x75c588820c88f3 0x138426d855683af 0x11e434687008913) (w 0x1224657870088f3 0x16cc1d281d70cca 0x110c2d883dd08f2 0x17442bd8417073e))) (q (q (w 0xe9622f855e83af 0xe940c981a70b01 0x1cac3978caf0dee 0x16c41ee839f03ae) (w 0x174420b857b0886 0x21ec0f0820c8327 0x11741d28603145e 0x16cc1ee81930e52)) (q (w 0x15ec2e884430b62 0x10120c9c417073e 0x17440c982970af6 0x75e6c287b88327) (w 0x2c82106c0af0f6d 0x12ec3e443a58ba2 0x79c73b43dd8f8e 0x1f443db875b080b))))) (q (q (q (q (w 0x1a1c496853f1dfa 0x88c3e387c907ba 0x14fc36d8370882f 0xcdc24087d10cfe) (w 0x1ee43e387c907ba 0xcdc5ae43718652 0x10140eb44439806 0x75e221883d0eb6)) (q (w 0x14fc257867109c9 0x2072202c4c30cfe 0x228c41a8c0301b6 0xdc419481d7080a) (w 0x20920ebc077082e 0xdc64cf86c902b2 0x104202c4bb1259 0x91c1b8867f0a7e))) (q (q (w 0xdc60c983db00ee 0x105e34e8a931095 0x9740a5831d1039 0x18642d98207048e) (w 0x97636d857b0da2 0x105c12e86810295 0xca40c985d1048e 0x9744cf88b284bb)) (q (w 0xdec14c81d706e2 0x15ec1ed83a506fe 0x26d41bf41d78326 0x78421941d783ae) (w 0x17441bf82991046 0x15ec0eb83a51aaa 0x11ec079875483af 0x9761e587650952)))) (q (q (q (w 0xec1f480970235 0x105e066877886e3 0xe5a219c9011d25 0xfcc02943978902) (w 0x110e283855a87e7 0x1eda159c2b3003d 0x11e640d845f800a 0x122634e83570da1)) (q (w 0x28a4249c2db0f4d 0x85434144cb8d3a 0x24e400f44498892 0x135659c801e899f) (w 0x13866da80f70d09 0x138e164834113d1 0xd2e37b87470695 0x139643d85051a65))) (q (q (w 0x1ad2274cc93081a 0x2c0430285ff1926 0x20842e8881489db 0x14a651380108a07) (w 0x58416680fb12d5 0x21f410382f905e6 0x16341bc837b0616 0x36426540fb8352)) (q (w 0x204406084ed1036 0x207407d83290352 0x57c4078705104a 0x206a07dc1151022) (w 0xe7c1d086b50606 0x1a3c27985950736 0x174435486af0cb2 0x2044657881d0c06))))))) (q (q (q (q (q (q (w 0x3ec0a587b68617 0xbac1238705104a 0x205418588211022 0x181426c889281f7) (w 0x2514566837b176a 0xcdc34589f31562 0xca42798f3c8617 0x12c4369805b01d6)) (q (w 0x143db84c30db6 0x1dc29f84271036 0x209434e881d0cfe 0x3ec124880f0616) (w 0x324c272405b9022 0x16e408840d00b6 0x1b4c00888ff0cad 0x1b6c23484c10a7e))) (q (q (w 0x1a3c33f895110f6 0x17ec30186050d12 0x2b3435786ab104a 0x1b6c2b640fb881a) (w 0x11a4116853f0997 0x13043018821111a 0x132e23484ca845b 0x8b44f988250a7e)) (q (w 0x25b407d84f30982 0x2074206805b01f6 0x131c23c405b9022 0xcd444940fb899a) (w 0x143a116c37b06fe 0x5940b0818d13de 0x1f54137882488f3 0x1d54449819b128a)))) (q (q (q (w 0x8b444f87b708f2 0x13a438086f10eda 0x20442068caf00b6 0x25444ad426f89e6) (w 0x1aa42fd86031042 0x13cc6c984dd1036 0x15dc593806e88f3 0x13a407d84690db6)) (q (w 0x1f5446288251022 0x11e413785090a1a 0x204427480fb09e6 0x1edc040821a84df) (w 0x8b436d889f07da 0x181434788210e02 0x1aac41285fb0c06 0x10341378acd0d5e))) (q (q (w 0x32bc02d84e9093e 0x624035426f9022 0x196c553834e80d7 0x2b9a1f6c3cb0cb2) (w 0x1d541168097812e 0x1aac3548f0b0c0a 0x2c1c2e783cb07da 0x203c412869d0db6)) (q (w 0xca41958337066a 0x9bc40a8caf081a 0x9be408805b09d2 0x324447084530ded) (w 0xa6465788790de6 0x584461432b86f2 0x2834412445382ca 0xdec229832b0296))))) (q (q (q (q (w 0x16c274840d04de 0x16e17582471022 0x52e0e486df071d 0x147a137c79d0f5d) (w 0xf5a23cc40f0832 0x1376238889500f6 0x7a272c6551ba2 0x1445141f583ea)) (q (w 0x241400f452d8f92 0x153600287cc8a8f 0x153e005800f0729 0xd6a2adc2bd0ca1) (w 0xb2434888d71926 0x1414566435b8682 0x3343c2435b86b6 0xd54251456781be))) (q (q (w 0x82c51f81568947 0x167e2f08db08b3b 0x30dc231811f0add 0x16ee057880c823f) (w 0x179e40d80050419 0x2e12294c4690a51 0x272c17445f78a22 0x1896498801e8c47)) (q (w 0x1012308c611003d 0x136438146358d0e 0x240477e87b68c7b 0x131c4604645877a) (w 0x2b6c79588d08c8f 0xb1417381dd03ca 0x192624e82e1058e 0x2dc07c871311c1)))) (q (q (q (w 0x1d942548f0b0676 0x1eb41d683cb1562 0x192425d83dd07aa 0x3bf43db86470f82) (w 0xef424680a50bc2 0x32bc34586ab09e6 0x18142fd899f0f9a 0x1eec16b82eb13e6)) (q (w 0x63438d40a58c8a 0x30a4206837b0656 0x1a2c05287b9066e 0x34c40c686f8814b) (w 0xcdc382894506f6 0x2ccc3e040b78d16 0x31d21d6c8db0b9a 0x1ae403b87c907ba))) (q (q (w 0x236c2cf85cd075a 0x12343e687491442 0x10b42fd801f0d16 0x3a2c3db43ad93e6) (w 0xeb451583dd803e 0x1ee427f89f3077a 0x29434586ab016e 0x34c419c8b48814b)) (q (w 0x2940fb40b78d16 0x21641bf40a5877a 0x2dc345835312c2 0x22b42f48d4886a7) (w 0xde41bf81a70aaa 0x2a7c0fb41a78a0a 0x29634580a5077a 0x7a0ffc1ff003d)))))) (q (q (q (q (q (w 0x183c4ce42b5856a 0xef61e58a6a875b 0x19161ff84c10101 0x21c404380590401) (w 0x51634e8321028a 0x15c2017c02f04dd 0x2c5c4d042018a72 0x17c0ee8a7a8c93)) (q (w 0x2943de405f8bca 0x192636f86488c97 0x2dfa335ce670fcd 0x35cc2ae468391ae) (w 0x1a8e016881a8abb 0x215a35aca270895 0x1b0e56287db16b2 0x1f9a362c721003d))) (q (q (w 0x12ca363c7b301ea 0x120425d867f0a7e 0x17a42868a3e8ddb 0x1a4464886a90d56) (w 0x150407e86bc8de3 0x7a07ec6e10a46 0x178c1d1426384c6 0x10f60b7843c8747)) (q (w 0x1be613d827d130d 0xe2211ec23d003d 0x1ff400f470786ae 0x1c6c0b781848e27) (w 0x47400a803e8e2b 0x225201fc97f0a02 0x199c4394721840e 0x366c32341918322)))) (q (q (q (w 0x2b344f984f30bf6 0x1c3c0104647876a 0x273c00f47238c0a 0x326c1e487ce8e5b) (w 0x92c46b823a8e63 0x92e158801e8477 0x7a0f8c1f1003d 0x7f400f42af855e)) (q (w 0x7ce0f9801e83fb 0x7a158c613003d 0x9ac00f460b8c16 0x996132801e84d7) (w 0x7a309c615003d 0x9a400f406180c2 0x99e133801e84d3 0x7a121c2470485))) (q (q (w 0x91c30b406380c6 0x1836306801e8c2b 0x1a211fc23f003d 0xa8c00f4069848e) (w 0x986130801e8547 0x7a12fc25f003d 0x17400f405980b2 0x185e4b4801e80bb)) (q (w 0x7a3a0c9ab003d 0x274c00f4747936e 0x1d8651e801e8e97 0x7a3b3cb3f003d) (w 0x91c4f842a18542 0x96e12d801e8ed7 0x7a3b6c8f7003d 0x249400f477190d6))))) (q (q (q (q (w 0x1de65b5801e8eeb 0x7a3bfcc11003d 0x308c00f478d9842 0x1e76488801e8f1f) (w 0x7a3d1c2471889 0x91c0a347a99546 0x11461238450828f 0x7a3d5c9c9003d)) (q (w 0x228400f45978b2e 0x1f0e6f8801e8f6b 0x7a318c631003d 0x3a2c00f47d39c12) (w 0x1fc6779801e8fc3 0x17d231fc63f003d 0x36dc00f45f5848e 0x1fd646d801e8fe7))) (q (q (w 0x7a2bac575003d 0x252c00f47f791f6 0x17b612385ec8ff7 0x7a38cc719003d) (w 0x19f400f47958f2a 0x16962d2801e8cfb 0x7a38fc71f003d 0x4a400f45cd8b9a)) (q (w 0x216042801e8253 0x1022c9c2470b25 0x260400f4041848e 0x2006512801e8ffb) (w 0x7a401c90f003d 0x2aa400f48079c9e 0x20be58c801e9017 0x7a02ac055003d)))) (q (q (q (w 0x91c102401d803a 0x4b6096801e840b 0x7a0d6c1ad003d 0x51400f42478b3e) (w 0x302c14087da803f 0xa062a68862828b 0x1efa2a6c0db1df9 0x3c005859f87c2)) (q (w 0x20c60718a1c8f7f 0x1ee2140c281114d 0x212e4148833000a 0x200a435cb610b51) (w 0xa421a48738b96 0x4f43b844358936 0x1db404287f3063e 0x9e42d940858642))) (q (q (w 0x33323b6cb0d0937 0xde41bd8cdb012a 0x1e0c394876d012b 0xb1c4ea86e90e76) (w 0x78c0f5857b0b96 0x172c2bd80948edb 0x22ec0158d26812b 0x8ba015c0790b8e)) (q (w 0x1443f477187ae 0x180c3b147838f82 0x1fce55e86508ec7 0x1f2e3e58da50041) (w 0x21e645481cb0df9 0x1fb243dc6f311c1 0x1f2a43ec3750582 0x369c3df489597fa)))))))) (q (q (q (q (q (q (q (w 0x3a0444a489f8ece 0x20430785c2912b 0x5c44528a071afa 0x11a42ef83b519ce) (w 0xfdc54a45c3898e 0xff41f8822a9143 0x7740f38035055e 0x239c41e82e7023a)) (q (w 0x170c45e84c708d2 0xf3459685b487e3 0x79c37482af0ea2 0x166c0ee81e303d6) (w 0x1bfc2e5857b1d02 0x22f42f283f1093e 0xfc624683db0b86 0xdec1398b090539))) (q (q (w 0x108439d81e706fe 0x144461b429d9d02 0x26cc41e43fd8976 0x1d4643385c391ce) (w 0x222a14ec2e7053a 0x9cc08e89c70076 0x52411e8264914b 0x20f40ee83510f3a)) (q (w 0x240447382e710a6 0x22f430886e10566 0x22941bd48b1853a 0x22c4433837f1167) (w 0x1e5a458c3f11112 0xa5c1bd8d11138e 0xfc4444837f0532 0xd438b43f19162)))) (q (q (q (w 0x1c5e17381dd023a 0xae42f082a50789 0x22f415c87168f2f 0xa761f88867053a) (w 0x1d421f8c463155d 0xa7614e88ab000a 0x32bc38787230f35 0xddc14e4385870a)) (q (w 0x11c42d686508e2f 0xeec56e877f04ca 0x15d40fa86110c62 0x1b23a8c5e10572) (w 0x115c3a88caf0e1e 0x17f445e87f51112 0x266c475850503aa 0xe1400e885311ae))) (q (q (w 0x1c5c433844f1926 0xfc3f788ab1d02 0x765ae829d19e2 0x2022077c0ef022d) (w 0x170c412429d8572 0x37c20b444f8d92 0x1fbc00288ab082f 0x742278867032e)) (q (w 0x20f40c8893a889f 0x209448088e710a6 0x69443381890d92 0x7422781990fde) (w 0x75453c8874803b 0x27543a2870109c2 0x82431041918b7e 0x1ba442a878702ce))))) (q (q (q (q (w 0x9f427080f700ea 0x6446f1852708ea 0x7143f740f78e8a 0x59e15981c9196a) (w 0x45c075897b0d95 0x1c4c0b387b30312 0x64401f81488323 0x1c4c0c481670f66)) (q (w 0xfcc25a416791da 0x8a405c8139013a 0x1f0c10c878b044e 0x17ec33f826504d6) (w 0x124467e87e708e6 0x1f5415981f114c6 0xbac08a850102ce 0xf5a04ec7ef0c92))) (q (q (w 0x242447881cf0106 0x1fac36e821703f2 0x27467e85fb0c06 0x14040b387d505d6) (w 0x44408a87ef0c92 0x1fba04ec7ef0c92 0x27604e87b304ae 0xba2088c1670b5d)) (q (w 0x9ac01180e705aa 0x7c415987d5091a 0x17ec30181670faa 0x19dc2d441398222) (w 0x646013802905d2 0x64407382d514bd 0x1fac0b387d5091a 0x4462fd81110272)))) (q (q (q (w 0x27608889f30139 0x1f6c002862d0f65 0x13342654111813a 0x27bc5688e670a46) (w 0x26fc3d280eb0fce 0x1fbc1b380050f66 0x1f6c16b848d185e 0x1f5c28084f3013a)) (q (w 0x3be43d941118222 0x1f6448080050faa 0x27604e87db0222 0x2d8a088c16d0309) (w 0x1a04122409d813a 0x59e157883a8273 0x11943f785c50fcd 0x118c417416d89a2))) (q (q (w 0x1a6c3f185430562 0x8e4583877b0daa 0x1a6c3f141858db6 0x1f520c8cb070ef6) (w 0x14044758a49142e 0x1f7c11489b303ba 0x54410a85530fb2 0x71615c809d083e)) (q (w 0xe8475d8e991771 0x6a433287eb08ee 0xb245df833f0af2 0x5b4345841f082a) (w 0x3a210bc5c5013a 0x1b8432a846f1152 0x1aec19483c4848b 0x9f634586190a6a)))))) (q (q (q (q (q (w 0x11a43ec82170fbd 0x107c13e8655048a 0x7143eb82b9013a 0x62412d42178dc2) (w 0x91644d803f807e 0x32743f586030e59 0x9ec2f486e684fb 0x1f646e48bbf0e12)) (q (w 0x2d6c12287d504fa 0xae41ba809d042e 0x7160e287d70d16 0x7143d98cb50049) (w 0x2d6c23741c58572 0x1f640c8869111aa 0x12246e886550bf6 0x134411c86dd0b82))) (q (q (w 0x107c15c81c50fde 0x240c02b4191813a 0x3bda0e2c41f042a 0x1f5c27682af035a) (w 0x1ecc04e841f038a 0x85e0c887db000a 0x2c1c2f8846f14e5 0x1f6434e898d0baa)) (q (w 0x85c3eb86db02be 0x30ec3f784d1038a 0x143d9809d083e 0x1f620e2c1910fb6) (w 0x17ec23788d711b2 0x61440082390caa 0x23b43f786db055e 0x7143ea8c2f1a3e)))) (q (q (q (w 0x123420f81910fb6 0x150c3ba409d813a 0x1443928922830b 0x1b7c2f6419187b2) (w 0x61456a41c586ae 0x1a7436f81490da6 0x12042c2418586ae 0x27415587e4842f)) (q (w 0x38c1f08efc848b 0xfce06d827d819e 0x1ae20b6c16d0fad 0x1d426c87870c42) (w 0x2dc566833b115a 0x18442eb40758d16 0x5b61fb816c882b 0x85420f82af0451))) (q (q (w 0x239c3ea444f83ba 0x113c3eb8477848a 0x113e12287d505ce 0x1f5225ac3d50699) (w 0x51c3ec44cb85ce 0x1bd40ee89f70632 0xc4509878b0162 0x1fac0d4809d0fca)) (q (w 0x132c0ef81e503ce 0x113e12287d5089e 0x216a265ca1f12d5 0x5943d984fd0746) (w 0x1f5c265818f02c2 0x27422787e511ce 0x1a042f641618fb6 0x1f643eb87ef0db6))))) (q (q (q (q (w 0xcbc19a833b02cb 0x3243c5432f8652 0xcbc26544e181b2 0xcbe3ed837b06fe) (w 0x1f92265ca1f0b01 0x13863d9809d09c2 0x1d6c206832d02c9 0x138450f81a1112e)) (q (w 0xcbc0b083790652 0xddc27041618fb6 0x1f7a0b0c7db02c2 0xfcc3f241658eca) (w 0x5843ea832f813a 0x109471341618fb6 0x129a212cf0b0e06 0x63c44541118222))) (q (q (w 0x129e73384a689c3 0x24043ec8a1d1c01 0x1f9440383f30faa 0xd9c05e4553813a) (w 0x10b4599844c8b03 0x131c35487e70fbe 0xddc32e86630976 0x24bc44e82e11586)) (q (w 0x16043c580d90f66 0xfcc3ea89010fb2 0x1ac42a9866f0cea 0x1f6c04e87e5089e) (w 0x19ac47c444d82c2 0x359c26b85cf1286 0x126470887df00ee 0x24bc34585750fea)))) (q (q (q (w 0x19a42c383f30faa 0x2743f2858d089e 0x154e3f781610fb6 0x154c17381dd1279) (w 0x2ac426c8a208aa7 0x16064f9868b0d76 0x11342a983f30fa9 0x11363ed809d0fca)) (q (w 0x1f6c19789010fa9 0x113622686ca865f 0x1f6422687f10fa9 0x5843088161065e) (w 0xcbe44b89c282c3 0x1cec04a875b016e 0x33e43b682c70842 0x1f6c47382e705c2))) (q (q (w 0x113622781610fd6 0x3e410e821b094d 0xcec1e4844d0f66 0x1ca404a81250652) (w 0x1db439d879b0e1a 0xb1c0f584210dd2 0x1f5c32e8663058a 0x239c17082e719f2)) (q (w 0x1fac227857b0b96 0x1c0a04ac7db02c2 0x334c2cd40f98852 0x25604a87d482c3) (w 0x25210ec5fb04c9 0x32bc3ae4095848a 0x1c741c2444d8852 0x9143ea83859d02))))))) (q (q (q (w 0x1fa43f1444f9926 0x5b40d480310356 0x1f8a0d5c09d0fca 0x1e2c40386130c1a) (w 0x1f9433a8483090a 0x113c0fa4485813a 0xaae15587d4894f 0x154e04e87e50eae)) (q (w 0x168c05086dd0fe5 0x15d42f088690c4a 0x8f4050c2b304d6 0x154c15984a704ca) (w 0x113c308844f012a 0x23ac58588d6889f 0x1a743198184894f 0x1f620c2c6df038a))) (q (w 0xbec45a41c5894e 0x1f6434886ab09e6 0x6140e287d50b16 0x2743f2809502da) (w 0x185889e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,5704785945),(3,12953510041),(5,128657491853445),(6,1153051262348558529),(7,128657491853459),(8,9445732883617782431840),(11,97926090784102505085403161),(12,9224480051020600803506),(14,17046683673),(15,631418639119246568749073285164),(16,26576117836),(18,106114684493920),(21,633894216708157554252724945041),(22,140751716917332),(23,1031434828539945062),(24,15638241382),(25,100617126215782),(28,172883715272957970601425144729415633281040),(30,7896026217644439642164),(31,53196315114235139595796505),(32,1148534457574465561),(33,53332018462745),(35,1031427131287216230),(38,74357498213433237096063031),(41,900803498022609028),(42,1153052361859317804),(43,1148518520562253926),(44,79724056453164),(45,864790088193048621),(46,86321394720812),(47,77380661200134152318492773),(48,112709673787436),(49,86321126219820),(50,954878033189175392),(52,918820095353978925),(53,8117540284307367256097),(54,217710416633932),(55,95668317429856),(56,9445881501855260352608),(57,17181450430),(58,38387305941917050518102032),(59,13423403111),(62,12282175574),(63,1144045712696524903),(64,14362927207),(66,42374213552410235785430042566517301292),(67,11678236816),(70,1026937271796375576),(71,29016581061174612428267542),(73,30226724546072329909936153),(74,12886179868),(75,468414498118836241),(77,900820541056540744),(78,10469679132),(80,71335072835339276883558444),(82,83571407069208),(86,1153052362330144913),(87,824257698123489332),(89,900820541056557159),(90,140751716958292),(91,8523358255),(93,1153031468723077257),(94,137451705688211),(95,905311496300576864),(96,1148527868893773920),(114,810731505609375773),(116,12953567328),(119,47830903496723),(120,572010482681241625),(123,95043827631324189314992213101654453389833914351239172),(124,32040076413534074370039836),(125,8006792250477536354356),(126,67405547412749969133617248),(128,941360630995689542),(130,3800452665382795665433),(131,117110068379676),(132,9076667379610173989008),(133,116560716267604),(136,2555846082366163931532538006831174),(137,963857191877664914),(143,37887501119561020261478456815992889440),(145,116558500888604),(146,88859885128367218314625058),(147,257522661627091293990350372868),(148,1153047410500821036),(149,13423091849),(150,110511925698604),(151,698125016612954162),(155,1044961019443748997),(156,9445881521095505600608),(157,572003885880107053),(162,864790639962226747),(163,120409073803309),(164,106114550341728),(165,9408708776785370882144),(167,954862637073596500),(168,106115422937190),(170,1071986469257093216),(171,495452590436966473),(172,55530236583981),(175,56079455576119),(176,14647183224417605451829),(178,60452046828804900620222492),(179,1153051260468592684),(180,1837535724955205722),(182,135800155848732),(184,1031444725486919776),(185,1153027620231143605),(189,6612793470969416142468034628861986),(190,102266795630643),(191,122609909063777),(192,454916893577797685),(194,1148543809530675228),(195,5167751197),(200,74356907868123967842713702),(201,3800484196077745479725),(206,1031424930250555494),(211,38387416599872842165133360),(212,15369789542),(213,567042432198347945149155033116),(214,1044931880841945132),(216,88521357631584),(218,162185079373900),(219,106113677910112),(220,117110874513472),(222,88521223381088),(224,88521223315552),(225,106113677893728),(226,8449446541058418057244),(227,88520954880096),(228,106113677860960),(229,106113677795424),(231,5940563246247708852321),(234,269902968419188923580549472274),(235,31133566426178101128306720),(236,116561655931021),(237,3911115112128210075697),(247,887299843549888613),(248,12148056108),(249,11074052140),(250,15369281580),(251,117108189134872),(254,99516876365868),(255,125906229436460),(256,77379370009135779463561312),(258,2854805758491315520767784835422093813304000557),(262,824257692217802776),(265,11745419366),(266,12282290278),(267,968391031363125350),(268,100067035111527),(269,110514207400032),(270,792727003912314924),(272,3837386685926860963862),(273,100615582384214),(274,954865382094176285),(278,3320756242577218707488),(284,17114718310),(285,90068884478223824697204770),(286,102816082649132),(287,129205167022124),(288,1058452027854962863),(289,128654538793005),(290,12147982364),(291,135805525598252),(292,4362559543),(293,106114751537196),(295,1026937271796539457),(296,110511657197708),(298,1031434827398938777),(299,17114341529),(300,31435797989174198067961892),(301,6493974536619681030188),(302,2150190462048136690001355865268240),(303,130303604662316),(304,130304007315500),(305,792727003912568876),(306,1062946280492531756),(307,8707655929794820931628),(308,1062946280492335148),(309,1062946280089681964),(310,140750441898137),(311,125906833563750),(314,140203504705719),(315,69825766793266),(316,1324092928687398946),(318,117110136307777),(320,1026937276159164516),(321,1153061705292685465),(322,9224241334399142281360),(325,69825766809653),(333,69825498636343),(334,106115153838105),(335,4501446958981254103063),(336,11879563308),(337,106114751782956),(338,8560190076241860485272),(341,117108457766940),(342,1153027620230979735),(343,1450028),(344,15906480172),(345,12953460780),(346,1153052360249057324),(359,1044961021390299300),(366,7896161326732772384852),(370,125909249630341),(374,9076870068534930620518),(382,75566055071195379098968215),(383,74658179966225108746682520),(384,6493974569610130817120),(385,990910129817288800),(389,69823350890541),(394,102816619438239),(396,224304331923501),(397,7248551965),(398,1107989974220185766),(401,104466155389082),(405,29016618026729151119212568),(407,1783461189653831697),(415,32439284260889),(417,864790645331607616),(418,9445804952206466089004),(421,2150158270166100473065945606504478),(422,124258102992998),(423,463924643527991334),(425,69825498456109),(428,633902377252655413823825887328),(429,572010482949873692),(440,3837251568588969656337),(441,9076870068534930358374),(443,53330676457497),(446,436899745752399889),(448,7121298999197706797208),(449,29140413947909),(450,53332354179117),(457,13221642372),(458,13355860100),(459,64987622018051469314842679),(460,15234908292),(462,69826371133527),(465,125908377215129),(466,454917443333496837),(467,6778691661),(468,633902378359559146783848513633),(469,74356870965626973914816608),(470,9445804950009323208909),(471,1053962173867958469),(473,1107986124788408467),(478,495452590638293065),(480,32040076422541273759055902),(481,125357748953229),(482,869299193499730016),(483,574468561203061794159583101031),(486,179226167279687),(487,179227241021511),(488,179227241136199),(489,118210990497894),(490,14362935495),(491,100067236438119),(492,15638012006),(494,824242298182533144),(496,80273207730201),(497,1062960025931481184),(498,633891799004123791236437123168),(499,468430992672546863),(502,4538362960727824130103),(503,977399330935201895),(504,9445777926760680521824),(505,14295670849),(507,16577388646),(509,824250548412547173),(510,68916852360329179306721376),(512,77379443800615123703898208),(514,9076798001594171441248),(515,3837386676579804274711),(517,222658218901580),(518,35737819275309),(519,13758513284),(522,125905088069676),(523,139652272201854),(524,14698037380),(525,15771779204),(527,1908838),(528,1787984580960362514),(529,64987068525668260530012212),(530,2150192938532899581043749792825372),(531,1148536116775272544),(536,7248453661),(537,125356808249373),(538,15302631621),(539,119989208389033215431745559),(540,1062975419631042693),(541,12953460894),(542,52230493741087),(545,436900846270685213),(546,9445732883617312669792),(547,130857253134438),(548,9076829518543212183654),(549,9445723876418326364256),(550,28110846098315351779811332),(551,125904551157788),(552,75566497671438363855634477),(553,391847256132952095),(555,53331481927712),(556,9445804952208547586144),(557,436899746289295377),(558,1765464384605634593),(559,810731501515186228),(561,14027432032),(562,16577650790),(564,14027399264),(565,114912455172192),(567,14026940512),(568,941364485729419361),(570,69826371133531),(571,10469433372),(572,995412075680399457),(575,32040260867456313921413138),(578,1031440323613917212),(580,9445881518900173611195),(581,1126021967399051411),(583,67626139820100),(585,842272098378350644),(589,727941992397229695916493422626),(592,262472608174219037550970257440),(593,986394433816969375),(597,122610110759111),(598,38083487868852574695440400),(600,999917878962077846),(602,1017931176953176166),(603,3984965149814424313933),(605,119311441764448),(608,119311441666144),(609,119311441272928),(611,119311307448416),(612,119311307055200),(613,238716072038219792),(614,119310501748832),(615,1153027619761160236),(616,17114783846),(617,633892403614634591978979000416),(618,1044961020786016300),(622,70125409195515590086549601),(623,1031448573777617060),(624,19646852556846721954684944),(625,69822948237354),(626,633897239760571841378322800737),(628,53330676473901),(629,16624427273292065200537604),(630,436895897461645357),(631,16040943718),(634,549494685581025309),(636,140203772993638),(638,118211795673241),(641,1026930678283706420),(648,121510733455456),(649,121510732996704),(651,121510330736736),(652,121510330343520),(653,121509793472608),(655,995415378645057633),(656,995415378107793505),(658,269902968419044799595709349892),(660,77379443782593026330927200),(661,32040113293503725050454064),(662,963886878691082305),(665,53330676260889),(666,16040452198),(667,71335183583371458252169318),(668,122610245099616),(669,140202699612256),(670,9445732885817342894176),(671,140202699579488),(672,122609976205408),(673,140202699120736),(675,1044961022799421484),(677,1004422578033639521),(678,14295670808),(679,128657491853511),(680,141304291393633),(685,8781713156155115053201),(686,105785658232683075817701406),(688,122610379268192),(689,141302211256416),(690,15905841244),(691,125358621040740),(692,141302211158112),(693,122609573568608),(694,9445732885817342951520),(695,8191345279406278180960),(696,9445732885817342558304),(697,9445732885816805687392),(698,15369535532),(699,9445723876418527690848),(702,3726688208735562776580),(704,572012134499074092),(705,3984965150914137309189),(708,1031442525658071142),(713,1148553157863235629),(715,53199008586589874149933100),(718,20937491124075682171474582873693413415),(719,83572682686529),(722,1062975419294990380),(726,1144045712696500327),(731,105014837387408),(732,77379443782593027605930080),(733,810732049928732724),(734,855780697969082470),(735,217710416576588),(738,702631366697082908),(739,1153051260469248145),(742,129757740843052),(745,140750441898167),(747,129757741351014),(748,1108014716520022118),(749,129207046316134),(750,954865381221605431),(755,954863738396614708),(757,490951190168395849),(759,38085000704554443385512009),(762,131403116503085),(763,70730314867715269238456372),(773,15906725932),(774,130307900350508),(776,15906676780),(777,130307497500716),(778,1067481769849749549),(779,869294245026005036),(782,1062977070777794662),(785,959372285894344768),(789,8781695138458540515430),(792,15368765484),(794,8191322759758202986592),(796,213858098855952),(798,32040076422542922892279836),(799,110513066549292),(801,100065961246871),(802,574467049787523849988632010848),(803,8560320691627378073696),(805,105563317854232),(830,129205166456876),(833,1053962173263855724),(834,215507366297616),(841,106115624075360),(842,9445723876418057928800),(849,140751716122676),(857,9445723874768790487136),(858,77379369995618930515976288),(863,941358437811839072),(865,5192772273754867972523330799837212),(866,106113610285100),(867,7895909108656132816919),(868,17047134334),(874,1153061708313116862),(875,7674638256168789745804),(877,17249067104),(879,141304358510688),(880,17248559200),(881,140202632290479),(882,3689546993468761587716),(885,218255339962372),(886,1148536116774879328),(887,125906363531366),(888,567514579903823901),(889,224853215133712),(890,224852409729028),(891,224307486343244),(892,61026586763311),(893,15905497117),(894,140750441898144),(895,968391031362732128),(896,216061149134924),(897,32040076413534074370097180),(898,69825834000439),(899,1153061705292931248),(901,14832058476),(904,9224358429639325401245),(905,869282694717415468),(906,20937491106743614927065002408197455896),(908,1153027620029595692),(909,29017724844893168734535704),(911,125907235553324),(912,127557375762471),(913,4538389963632011264004),(915,3350821),(917,3252519),(918,12550840364),(919,3350823),(920,70122383470058209267867673),(921,102264380358714),(923,218256615251986),(924,125906229526664),(926,1148548761762881719),(927,6778748973),(928,127555496640556),(929,110513871962265),(931,15369044012),(932,4021867644610805334060),(933,1126002723462176812),(934,3252549),(935,1144000627283624062),(937,3252551),(938,3911115109377417396240),(940,1765480877145907216),(941,1783495275789672464),(942,32039855012065095822385156),(943,38083524784860919274651664),(944,8707786537482549698604),(945,3726625137997734248477),(946,463922444504809545),(947,1058450378587562028),(949,16040419373),(950,2555846084482005364178889004703781),(951,60452784982333112796184708),(952,8560109002102114680935),(954,106114751643692),(955,2474723869777703130305468794372119),(956,106115624075308),(961,954873082366459969),(962,125354124542052),(964,1062975421309165769),(965,85771705942044),(966,1044961020786155564),(967,140750441676844),(968,100615918256230),(969,116558031519828),(970,1153052362329079852),(971,69218382739866198041886816),(972,1044935730877825126),(974,1153027620230922284),(975,9445881518898898723006),(976,1108016365586137190),(977,128654337433645),(979,98965845475380),(980,140750441922604),(981,91269196980268),(982,125907370434662),(983,104465887019110),(984,855784546460942438),(986,1044931881714360364),(991,1053962173263577153),(994,968378386040152217),(997,26575937633),(999,574464024742419781414476505113),(1001,8560320691627646812204),(1006,105562915242048),(1008,12282404908),(1009,1053962173263609884),(1012,8634121187518869840077),(1014,100059853537308),(1016,125906632220716),(1018,125908377215020),(1019,1058473471150161964),(1020,100065357103158),(1021,1153047412648312876),(1022,8707723487087766544428),(1023,15369429173),(1024,1153061708177915948),(1025,100617461481516),(1026,1148520721598849171),(1027,8707894651364685422636),(1029,1067472972682002476),(1033,1126002723126517919),(1035,4685927911613991731216),(1036,1108014716520284262),(1039,633895425929192633554361434208),(1041,56631627194404),(1045,579426064126848921316006887557),(1047,9445804952206936621100),(1048,14295916725),(1051,1783461189653897245),(1053,1153051260469248096),(1056,57181383008292),(1058,9445732885817342435424),(1059,69823350923296),(1061,954868686333870134),(1062,999917329072070758),(1064,1071982619825324134),(1068,1842025578270933025),(1072,220700573614456848),(1074,140201021595750),(1077,69219341984054532075429973),(1078,1053962173800874068),(1079,117110270763052),(1080,120409073868932),(1081,824258244658372652),(1082,172883715272957970601425180759861584084996),(1083,135802438246554),(1084,1153027620298252384),(1085,4021795557326933180432),(1086,869294787197820956),(1089,9445732883618118344800),(1091,140202900504678),(1093,220701673461628944),(1094,1031445275377049801),(1095,129208187396277),(1096,140202900643942),(1097,3320756242576816054302),(1098,6778789941),(1100,104465887002726),(1101,69825498357805),(1102,990910679573217413),(1103,4138082032883903588031648078766124),(1104,15772082278),(1106,2693508388479106809881),(1108,106115691405456),(1110,38387305887873854989656080),(1113,2693517395678361550873),(1115,31132127499067310207008772),(1116,257522056869060610790890029060),(1117,110514207752337),(1120,8449599696438547857609),(1122,4685905389770114441244),(1123,900820541996081253),(1124,633895425966095133299887906992),(1125,131403519107230),(1126,9076653868811560362128),(1127,454910294695854096),(1128,3911115109376611991556),(1129,1067482316853887130),(1130,140200686117008),(1131,884795),(1134,1941626),(1135,1153027619291340945),(1138,3691421732),(1139,450613),(1140,1108003718585311379),(1141,3959857188),(1142,5704687661),(1143,53330676531229),(1144,1153051262348198033),(1145,1153051262348337297),(1146,9224480046622621261971),(1151,12819243169),(1152,483381),(1157,106115691372688),(1158,8191327264458147430550),(1162,11073396786),(1163,53332622442525),(1165,1810540),(1166,1941725),(1167,75318694191126),(1168,696349),(1171,120409074065540),(1172,12550840484),(1175,1810485),(1177,9076798002144061595798),(1178,122604070322286),(1179,35737349365785),(1181,140750441865376),(1182,129757741858980),(1185,9076770979996407218326),(1187,26575806509),(1190,1153052362061512897),(1194,1450142),(1196,69823350677529),(1198,56631627382820),(1199,140200283398310),(1203,11878793260),(1209,968380035039117456),(1211,97318457319579),(1213,106115154436246),(1214,9076622340864248823952),(1217,56631627259949),(1218,12282405028),(1219,34088551882790),(1220,139648245415964),(1222,1153061709118423142),(1224,8559901795280186941477),(1225,8560320698775009566884),(1226,5704687621),(1227,1153027620230799456),(1229,753723),(1231,8523653165),(1232,140750441922656),(1233,1148520721598988442),(1234,106114550341785),(1238,69826370871351),(1239,74357387487973486938742937),(1240,77078097870493995576549554),(1241,12953509984),(1244,110513200857246),(1245,1107991623756079254),(1246,990910679573217461),(1248,572024229395619902),(1250,6510256196),(1251,4228112409),(1253,117110874611776),(1254,110512596877470),(1258,218256615301124),(1259,990910679573217437),(1261,1044940128723001480),(1262,1044931881579372553),(1263,9445881521097921052768),(1264,753715),(1266,1153061707910348975),(1269,5704810549),(1270,3689785710638700666905),(1273,1040492),(1274,8449572665492921065608),(1275,8560320698775345209508),(1277,59380540940324),(1278,1130520068394278996),(1279,13221798034),(1280,116560379936796),(1282,1148528418180448422),(1283,129208187396292),(1285,110512731004965),(1287,74357018553099709329178777),(1289,1044961022799683717),(1290,4095668131704525652012),(1292,8449599696438547857613),(1293,140750441922718),(1294,14295916676),(1295,26642653229),(1296,4095668131704727093292),(1297,1031441426146582681),(1299,95668317397088),(1300,9224389968582357172326),(1303,59380608049188),(1304,7010587004609114587238),(1306,486445941139406884),(1307,10133700633),(1309,128655344099495),(1312,1153051262549885121),(1314,3837359656632313913361),(1315,572004985391734809),(1316,55531511914569),(1317,116560447045685),(1323,50583374045252),(1324,35738288889881),(1326,1107986125593665599),(1327,15369412786),(1328,16846201013),(1329,6174728277),(1330,53330676416541),(1331,55529297059885),(1333,60480052568134),(1334,27203635085143882028302354),(1335,9224358429639325401220),(1338,391847256133091353),(1339,116560312827959),(1340,50583239565348),(1341,8560194570494498078865),(1343,9445881521097653338208),(1344,1148518522240049296),(1347,7248511027),(1348,8523710556),(1349,1130507972357013670),(1350,9224241334399142150288),(1351,117658147291287),(1352,35737819144217),(1353,6778478637),(1355,1112510068736827588),(1357,1941596),(1358,9445800448059164459184),(1359,8188076061),(1360,6510043165),(1362,549494686386561077),(1365,116560715481141),(1366,105014568083506),(1368,8523595838),(1372,11073413173),(1373,71335183677961896250147016),(1376,77379443674465396205240374),(1377,753717),(1379,9445732883614561083488),(1380,140750441922720),(1381,1153061708312830135),(1382,1040476),(1383,1062975421309100233),(1384,47834460635158),(1385,6174711876),(1387,8191327264458348740791),(1390,15772459172),(1391,105565330604085),(1394,140750441676945),(1396,972865490711134353),(1397,633895425966095133300089233584),(1398,130855172620390),(1399,131406605836410),(1400,131404458352762),(1402,1076416942367760457),(1403,129757741613220),(1405,9076856556085707235506),(1406,1810559),(1407,1153027620298219616),(1408,7248552021),(1410,262470491963639815252983660560),(1412,26940182568977),(1414,1648386740300103743),(1418,7822234736650462175256),(1425,57731557906280920406761476),(1426,77379406898120326785867969),(1427,1153061706299678895),(1428,1153027619761291408),(1429,38387305910397901178519568),(1431,972888033585070176),(1432,77380661420833627024703585),(1433,58830785011785),(1434,8191345281055680061594),(1437,486444289992597540),(1438,1153061708850094270),(1442,55528894332957),(1443,968378385771675807),(1444,69825834000446),(1445,539807147055730798064091488402),(1446,6510256187),(1447,6778429469),(1449,5704687645),(1450,486445941139087396),(1451,69825834000443),(1453,67077457846357),(1455,14295867573),(1456,130300315967573),(1460,9445804950007443751057),(1462,869299193499557984),(1463,7181475932),(1464,1026937271796531245),(1465,38083487868852574695399440),(1467,70126147164364328548991108),(1471,1053962173263855674),(1473,1053962173263904832),(1474,1053962173263806516),(1480,436889297707253777),(1482,1004359347591520278),(1483,9076761955202617360536),(1487,53332153114653),(1490,6752080344761529720905),(1491,954862087452164228),(1494,69825297129531),(1498,69827175915551),(1501,35738087579673),(1503,69826370822199),(1511,1004350551364132889),(1514,53330676416537),(1515,8707894651364685979701),(1516,12215132311),(1518,122604070322238),(1519,1148524020133961894),(1521,1044961020584534149),(1523,34088820334614),(1524,40134322102289),(1526,549493036850831410),(1534,218259836542994),(1537,55529028624429),(1541,5704736797),(1542,12147990612),(1546,8188076117),(1547,8523522077),(1556,572024229194113079),(1559,116556756066369),(1561,1071986469256953937),(1562,499933647189983279),(1563,68916889258322026468835528),(1566,38387305919409498479984711),(1569,55528894382085),(1571,8707854107422362206348),(1573,69825498456095),(1574,53330676473887),(1576,57181383196717),(1584,4058752127208035762198),(1585,4058752127208505663558),(1587,990910679707459780),(1589,51682885673030),(1590,100066162573463),(1591,74356907868128918665347224),(1593,486445941139406916),(1596,53332622417945),(1598,6778749005),(1605,554002134774620228),(1606,58337164622344032837402711),(1608,745501),(1609,794715),(1612,391843406298685448),(1613,391851654649405465),(1614,15369461941),(1616,3800421132487614578713),(1623,876589),(1625,1153052360450842800),(1626,8523620437),(1633,9076798001594171465926),(1641,218259836543013),(1643,55531042054197),(1645,468430992672432175),(1649,53332018634781),(1651,8449581680390435315910),(1653,6778429485),(1654,5704810525),(1655,55531042054173),(1656,6509994013),(1658,59380406591561),(1660,876645),(1662,7248511061),(1667,811061),(1668,8523620381),(1672,40134322102277),(1673,1031438677367636101),(1678,114905475432540),(1679,6510256181),(1684,1026920229701976092),(1685,9445777915215808602288),(1687,125907571703941),(1688,572024229798092847),(1692,140200014921903),(1694,53331682893849),(1699,125356473090076),(1700,8523726942),(1702,1107986125593821343),(1706,463926292795432998),(1708,999917328065290387),(1709,127558718242949),(1710,106115086336028),(1714,864793944805900352),(1715,1022438076189417623),(1716,135252481073327),(1720,824257699868868660),(1722,1107991623756079270),(1723,1044945627421900945),(1725,1112518865903722660),(1728,3837377684774920298501),(1731,436896996301971481),(1736,125909249663177),(1737,745557),(1740,140204578537530),(1743,75565759788164616591442071),(1744,74356907868130567932788888),(1751,67076988043309),(1754,69827176415279),(1756,12953567392),(1757,869297544165146778),(1758,1148553157863170223),(1759,1941563),(1763,14966841471),(1765,32439150157850),(1768,1153052362061488304),(1770,391847256133115929),(1771,69825498636350),(1772,995412078766850101),(1775,30239120105491),(1777,69825498669118),(1778,1941631),(1780,1007669),(1782,1941557),(1783,486444290798067748),(1787,55531847458889),(1806,109413689352324),(1810,1148520721598955670),(1817,619044377030187124733630783666),(1825,1053962173263577112),(1833,1148548761561784510),(1840,589330793883374830065117896774),(1841,8781713156152967176329),(1843,7379400247656378327068),(1847,38387896255756103330775116),(1850,102264380358709),(1853,10537345108),(1856,434195),(1858,968374536876777616),(1862,436899744678412305),(1871,6752080344761731047497),(1872,3837386685926861209608),(1874,105565331554368),(1875,5704884269),(1887,999917878961954963),(1894,463922444504834121),(1895,1026920231111262236),(1896,7969961801734012739720),(1905,1053962173263970376),(1917,12147957788),(1921,9261296970277639069883),(1925,51133398310982),(1934,91813382119446),(1945,1351733),(1946,391847256401567769),(1948,3837283095438648614929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f540e286a10355 0x6ae339867114c2 0x1f9c2fd870b0605 0x1e2c2e28807077e) (w 0x19ec16b82db0fae 0x5b4227809d0fca 0x6143f7868b0352 0x5520b6c1ab090a)) (q (w 0x136435c80310c32 0x2b344f988c50bf6 0x2543ea81c502da 0x1fbc345844f013a) (w 0x191a0b6c245030a 0x4d437a41858bbe 0x372c0f281df0e06 0x4d6475899b0632))) (q (q (w 0x6ae370887901d1 0xca41ab8ab10fdd 0x1e240b241c5812a 0x1a7453f86690fce) (w 0x1b8404e87e50b26 0x2d2c1904165812a 0x3c0c05e82bf10fa 0x1f9c24084bb05c2)) (q (w 0x1fbc0c287df0eca 0x136426d81c502ca 0x254279870309ae 0x1f642fd816d0fca) (w 0x17fc12287d5026a 0x4d604e844f0c0a 0x1aac4f083830e45 0x9143ea8e81026a)))) (q (q (q (w 0x1aa46f487d4826b 0x28209ac135048a 0xacc30881f50252 0x25422781350dc2) (w 0x109c03880768143 0x4a615c809480e3 0xd741e28dbd1a71 0x4a604a81290d02)) (q (w 0x1f9c73384c70889 0x186411c8a6b00e2 0x1f9437186d50292 0x1b7405087eb013a) (w 0x2c941ac4071812a 0x1b742638469164e 0x4d473380c0826b 0x14fc3f386c70952))) (q (q (w 0x52c03885230a76 0x4a43eb809d0fca 0x2ba2038c0950572 0x1bb436340c18992) (w 0xb2417a80eb0182 0xd7c46a87d90292 0x1f5c038832906ae 0x25404e87e50252)) (q (w 0x221c337898c80e3 0x12cc25c84bd00ee 0xaaa060c67f0902 0x2bb42bd88b71b02) (w 0x12f425587df0ba2 0x2843f5809d0fca 0x2da2094c2f3040e 0x17643f141358bca))))) (q (q (q (q (w 0x25415c841f1ba2 0x12fc09487b28297 0x4d40a580771286 0x81c06085450d9a) (w 0x2243eb82c905e6 0xd5c46a835d0fb2 0x1b7404e87e50652 0x30604a82b90cfe)) (q (w 0x12243ec8a930f51 0x19fc05087eb012a 0x25436e87a88253 0x82c10484ea826b) (w 0xe943ea8bdf0fae 0x15ec04a813514ce 0x52e10380a10fd6 0xbc445b83a50f51))) (q (q (w 0x1f6471287d705de 0x21c10380890296 0x4a430c862f0b66 0x1dc4a184bf0f66) (w 0x152404e87e50fbe 0x1b7433f80eb0182 0x1fac2bd85cb012a 0x13c04341298142)) (q (w 0xebc23089e507fe 0x37420a5c5e5097a 0x52c0948239083e 0x1f942a285490fc6) (w 0x30459e82b9013a 0x25436e867f01d6 0x12e41f782388253 0x30409486d50966)))) (q (q (q (w 0x120404a86dd01d6 0x30633f809d0fca 0xd743ec8be70fad 0x4a604a832906ae) (w 0x2843f58a930269 0x4d438387d8826b 0x25415c86dd0252 0x19fc3cf40c18182)) (q (w 0x27415587e48253 0x4d466988ea826b 0x17f430084d70b7e 0x1b20a5c0a10fd6) (w 0x1994475847d0842 0x1f5c2bd82c9026a 0x1f8c34c82751662 0x1fac30085fd0296))) (q (q (w 0x1f9c04a86dd0142 0x235c34880710182 0x19b40bf832080db 0x36641ab84890daa) (w 0x25436e806d0fb2 0x1e72036c0710182 0xea43eb81791806 0xd5c34e8acb0daa)) (q (w 0x25436e80a10fd6 0x1b6036841100e2 0x52e4758cd30f95 0x1fac03681658fb2) (w 0x1b609a80710142 0x5743af81a3022d 0x1b1c53a805f010e 0x82c15c87430f66)))))) (q (q (q (q (q (w 0x1b7435883750582 0x399c3178071012a 0x15ec2d9820714d6 0x172c30c80c10fce) (w 0x2843f5806d0472 0x35d202fc2450faa 0xc3c02f87d70d02 0x15ec2d98207012a)) (q (w 0x1b411c85cb0c32 0x1f540b280a10fd6 0x2843f58071048a 0x1b6161827680bf) (w 0x9943eb823309c5 0x267c2fd82b3130a 0x1f5434b80950d52 0x1fac02f87ef00da))) (q (q (w 0x1f544cf81f10142 0x1fac02f87ef00da 0x33ac09a40718142 0x1faa060c0a10fd6) (w 0x1aec37c80a1102e 0x71421e868b0652 0xd443eb805f0fde 0x1f6404a88a90112)) (q (w 0x72c56340a180e2 0x1f9c05086e10976 0x7143eb85230b8a 0x2743f283511152) (w 0x1fbc03887d9012a 0x87c328409d80be 0x27c0558de504d6 0xc5410881cf00fe)))) (q (q (q (w 0x1c3b38db90702 0x11dc3eb89b302a2 0x1f6412287d5013a 0xacc02f87ef00e2) (w 0x1e7202fc0950182 0x25637080718292 0x1f4204ec1c300bd 0x20f400380a1803a)) (q (w 0x1444fa89ae8157 0x306111849f099a 0x22aa09ac51900bd 0x2d3c66b805f01aa) (w 0x6d20a8c6c9104a 0xf2c59981251e16 0x54445e80470166 0xb0c3548853085a))) (q (q (w 0x2b0c32e8661058a 0x20f4111888905c2 0x17a092c6c9104a 0x19a45a982e50e9e) (w 0x20f451180c11156 0x30609286c9104a 0x30445e8b4f1311 0x28605086c9104a)) (q (w 0x17a060c3291131 0x4965a780d581aa 0x1b244128a23117a 0x54641e801d0fa2) (w 0x1a3422b82730941 0x67c53288ef0a0e 0x222420b805f153e 0x743e8807d02a2))))) (q (q (q (q (w 0x2840558867107a 0x7468f88aa803b 0x239c36488250142 0x64200ec6c9104a) (w 0xa3c11540a188ca 0x17c50e89d68157 0x57613f808682a3 0xd320b2c1bd00bd)) (q (w 0x20aa0b6c5790af6 0x11941e980a1141e 0x131402885e50bb6 0x6160f387628143) (w 0xcaa0c8c9df0039 0x10341bd8a59031a 0x4cc098887a837b 0xc4418986ad046a))) (q (q (w 0x18144f941318d22 0x66c3aa4133915a 0x32440c388928387 0x61e0de833506fe) (w 0x7a432c875d0b29 0x1cfc42086a90a1a 0x6f66488caf0c06 0x2032070c0e100bd)) (q (w 0x13a441941c580b6 0xa840f9826283bf 0x8266ec881083d3 0x217a10fca8705c1) (w 0x1e0c42b42238a5a 0x8d615086d68467 0x3c3df83950435 0x93c453400b8016)))) (q (q (q (w 0xf94225400f90c6 0x132435a424588c6 0x9de234865484eb 0x100213fc95900bd) (w 0x14d432742ab8a72 0x11bc15e865285df 0x1c611e807085e3 0x25ca17dc5171431)) (q (w 0x98a181c82d057e 0xc4630b82b31476 0x156a189c51500bd 0x23742eb431588da) (w 0xcd61e383f88633 0xd664af87a31345 0x92131c2b304c5 0x32d445340258572))) (q (q (w 0xbc21c0c00f1366 0x13cc30c8a890bf6 0x3f419485730d76 0x1b8423781cb132e) (w 0x19cc54540fd8d16 0xa0c550805e85e3 0x95c00e4283803a 0xe0e29f801c84af)) (q (w 0x18042c78bed0e05 0xe9667c86ab0d52 0x1ac436d876d1001 0x17ec1608cf919d6) (w 0x1d6a1d4c65d0d52 0x7405b8ab1065e 0x2ff429284d90752 0x33e46758e8103d6))))))) (q (q (q (q (q (q (w 0x197435489e1058a 0x222a197c2e105ce 0x4744e382730122 0xcba1d4ca5906fe) (w 0x19d417d432f912a 0x339c503854f0fd2 0x131c1da84690bbe 0x132c445417182e2)) (q (w 0xf1e16b87b085f7 0xf4e20184090c0d 0x29ba1f2c6db0039 0x16041dc886d0652) (w 0x1aac3c682cf0cde 0x177c0ff85a30fee 0x9920ffc68b0b1a 0x200c3b386510b5a))) (q (q (w 0xca414a85e503e2 0x17c0cb8a5906fe 0x11a40ff808d181a 0x1b6c00e881b05a2) (w 0x229443f41ff8d46 0xdfc19b883303fe 0x1a8c36d801d14b2 0x206c606805f032e)) (q (w 0x1a8c36d801d162a 0x1a2c46e881b05a6 0x7fe35186db003a 0xcc4046858d0b01) (w 0xee642486970d56 0x6840c7888b06f1 0x2124198837b016e 0x39ec02f43ef8772)))) (q (q (q (w 0x1cac24d804687f3 0x20dc5108661058a 0xbac2c68c9105c2 0x1a2c35580b70d52) (w 0xde4198884906fe 0x155431e43f987f2 0x1aac0d388c487ff 0x86c43f41a78d16)) (q (w 0x11c3e287650102 0x69c64984db00fa 0xdfc355842d07fe 0xde419888490652) (w 0x1aa405283f90bfe 0x32440e140478d16 0xfe42ff8047034f 0x1aac21680b7014a))) (q (q (w 0xcec1bf868b0d52 0x69c02f404786f2 0x206c3f880d30bfe 0xcc419d8849008e) (w 0x2dc052837906fe 0x1a2c35486ab085a 0x34e062805e808f 0x2ac43c981331922)) (q (w 0x1f42f08b2b026e 0x10b405b85ff0532 0xa5434586a90d56 0x91c04488cc8267) (w 0xb5c194833b1116 0x11c09983b90b02 0x1aa405b85fb0d56 0x11e052858d0d16))))) (q (q (q (q (w 0xc2c351855103fd 0x20cc124884911ce 0x11e3588375008e 0x206c06b814f1035) (w 0x53e1a987468267 0x1bbc0598051017e 0x62409b879301fe 0x20cc1bc837b052a)) (q (w 0x2fe2e4813311ce 0x204028814f0435 0x2fc194826f0166 0x239c419807d093e) (w 0x11e05280470266 0x1aac19b830b0b01 0x297452c40bf8d16 0x3034014805f01ce))) (q (q (w 0x35ec33b80bf1066 0x1aa42fd85a30b56 0x163434585e103f2 0xa640d8047022a) (w 0x1a8c2a881ff07dd 0x132a073c3750d62 0x1aac1bd8581031e 0x65c28741338d16)) (q (w 0x1da43be837f07a6 0x1d6c31c82fb143e 0x1aac21681330676 0x227a099c68b0d52) (w 0x7d413f82d70ec2 0xdec14a82990652 0x20cc09981a106fe 0x1aa405f8aab0bf6)))) (q (q (q (w 0xa408a858d0d16 0x11c0148377008e 0x39c5b88029816e 0xa4453808d065e) (w 0x14cc606805e8053 0x206c014801d0db6 0x11e453832f0d46 0x15c1d987ab0f25)) (q (w 0x206a02bc4d1042a 0x8c43a081dd11ca 0x15c41982af083e 0x206a046c029003a) (w 0x20cc47380bf818e 0x1e4c014801d00ae 0x11c3e3808d008a 0x3145a2805e80af))) (q (q (w 0xd3c43f408d817e 0x7cc113812d040e 0x15ec03e8793008a 0x8c13340bf855e) (w 0x35544518e531016 0xf5c43f828f051a 0x89c09682070432 0xabc3c9804503e6)) (q (w 0xa400e808d017e 0x229c02387c700ae 0x1b6c4c186a2808b 0x1144538029003a) (w 0x324c00d844c808f 0x180c6288a2f0e7e 0x1142e580470326 0x28141ea401b914e)))))) (q (q (q (q (q (w 0x224410a88650cee 0xa400e849f0036 0x1f402087c68037 0x114014801d0036) (w 0x11460188a68037 0x1b6a023c01b1066 0x7402386a303be 0x6e00d80450052)) (q (w 0xa400e86db0169 0x7436d86a2808b 0x21b2023c8e70052 0x1b4c4aa853b07e2) (w 0x178436d8b3d0272 0x11c419868106ce 0xa400e80450d3a 0x110c02f40458036))) (q (q (w 0x90c3fd871108aa 0x18bc291817f1346 0x11456586d30252 0xd9c16b869d0d02) (w 0x11e00d8029003a 0x15e01483590039 0xb5c34086c11361 0x236014801d06ce)) (q (w 0x7a05accf11035 0x7200fc36705ae 0x21c2020c0290082 0x15c02087c7026e) (w 0x23436c862f003e 0x1a74340886d008e 0x1784014801d06ce 0x1e42a5401f8036)))) (q (q (q (w 0x1043e388cd0f8a 0x189c2fc873d047e 0x6c20e85870c12 0xb5c34e8681008a) (w 0x11e014801d06ce 0x178440281370f25 0x7d4042805e80af 0x15c3e380410a66)) (q (w 0x1a74022801f0c1e 0xa400e836705ae 0x1f1a00fc0470036 0xabc15d8a810082) (w 0xb5c014801d003e 0xa6068805e803f 0xafc16882e11035 0x7ec174810a8083))) (q (q (w 0x106020801f0036 0x116022801f0449 0x11402f80cb0215 0x7e0208793003e) (w 0x10600f8a771065 0x1041698a5f0035 0x6e00f88330bba 0x7e179827108b9)) (q (w 0x1468f820d1019 0xdec1bc8701003e 0x2b4c32e868d0856 0x14043558c931602) (w 0x216474686f2803f 0x203462683330a56 0x10ac37b801f0bce 0x1a346498b0115a6))))) (q (q (q (q (w 0x347c00d85010d56 0x7cc135401f8036 0x10603c82a100b2 0x18422081ef04d5) (w 0x10ec0d98ed0808b 0x15e20987e8808f 0xc1a02cc4631a55 0x186168831d055a)) (q (w 0x1e6309860d0f7d 0x2dca042c5110f7d 0x240414c82970582 0x65c1bf8a5905c2) (w 0x65c1d4408d92b2 0x159c00d408d811a 0xcbc046805f000a 0x2fe480884e811b))) (q (q (w 0x1a1c08785410965 0x34621286aa818b 0x230433a8ded17ad 0x6c497808d098e) (w 0x125c2d440e7800a 0x14ec00e410b8cea 0x17c2458959021f 0x19a471989d70726)) (q (w 0x42c44e849d127a 0x17ec17381dd057e 0x3c0c170865d0d52 0x23407389011086) (w 0x39e002801b125e 0x6c073849915ed 0x197435485fb000a 0xb9c0ee808d05c2)))) (q (q (q (w 0xb9c12688b301cf 0x42e170865d0d52 0x336c08581a109c1 0x173c3548661049a) (w 0x197417381dd0632 0x42e073808d05c2 0x63c1f381330959 0x42c1bf83790342)) (q (w 0x19840ee83190b9e 0x240417388e70cba 0x2342c680e705c2 0x1efa046c377000a) (w 0x1bc02f40e78a2e 0x1eb424f83d480df 0x6c42e410b80fa 0x4ce617801a8253))) (q (q (w 0x23a209bc24f0035 0x7ec21c41398d0e 0x63e3088246829f 0xa920c9c5df059d) (w 0xaec2e341a7800e 0x70e15787fa8367 0x223a0efc8ff0ff9 0xae41f141ef8bc2)) (q (w 0x8360fc825483ff 0x23d2112c1f104c5 0x1a2c35d42278d42 0x91e2668528847f) (w 0x114a126c10b0891 0x1c3cb416382c6 0x9562bd8582849f 0xaa11bc23b046d)))))))) (q (q (q (q (q (q (q (w 0x132408f402b8576 0x8ee25e8932823f 0x72131c69d0039 0x19fc00e42678d02) (w 0x9c634c801c84df 0x7213fc69b0039 0x1b7400e428d89a2 0xab61b3801c854b)) (q (w 0x7215dc6cd0039 0x189c00e42398472 0xbee317801c859f 0x72185c35d0039) (w 0x13e400e431986ae 0xcbe2a4801c863b 0x721abc5450039 0xdb400e435986de))) (q (q (w 0xd7e1af801c86bb 0x721b0c3610039 0xda400e436786d6 0xdae36f801c86d3) (w 0x721b6c5430039 0x1b4400e436f8daa 0xea6369801c86ef 0x721d9c6cf0039)) (q (w 0x1ac403f401d8db2 0xee6358855080ff 0x17a09fc13f00bd 0x4f402f415382a6) (w 0x5060a0805e827b 0x17a1e9c51d00bd 0x33402f40cb8196 0x6ee0dd805e819b)))) (q (q (q (w 0x17a0dfc1bf00bd 0x37c02f40dd81ba 0x18e031805e81bf 0x17a02ec05d00bd) (w 0x144c02f41af835e 0xf9e28d805e87c7 0x17a0e0c1c100bd 0x56c02f41b18362)) (q (w 0x19e0a6806680bf 0x732034c14d00d1 0x534290415b829a 0x5360a681ce839b) (w 0x73e1f282390c99 0xfbe263815910ad 0xfe630c815710bd 0x43c4aa8a9d075d))) (q (q (w 0x1acc2f2856d02f2 0xbec04343ff88d2 0x18641de82388803 0x100e17d8376877b) (w 0x20ba204c95515d5 0x255465944138c16 0x179402c88ba882f 0x164322442792aa)) (q (w 0x21c4aa8427009e 0x217a213c5e508d2 0x4416484c114ea 0xd9c0bb8829107e) (w 0x15ca0bbc32906b2 0x21a21cc1c107c6 0x34c3ee443d8362 0x3b3442f40d38052))))) (q (q (q (q (w 0x21a221c5230706 0x32c3ee444586da 0xa8453d444981ba 0xa2410c8367010e) (w 0xa2613183250642 0xdba226c2ad0f5d 0xab41bb444f8c32 0x115e06f87dc88a7)) (q (w 0xf6422c4461819a 0x15cc0d882a088b3 0x17402f446d8cae 0xe0c11d890c88ef) (w 0x11f624084bb04de 0x108a242c23915d9 0x8fc35c881d066e 0x2cd2211c68b02ae))) (q (q (w 0x193c1dc85110ad2 0x15e421186190ca2 0x205403b839310e2 0xabc3fa83bf0b46) (w 0x120c1ba85750c22 0x7d43e987f7170a 0x2da220ac1f5082a 0x107c520442387b2)) (q (w 0x122e0dd83908913 0x107404182430945 0xaa615482ee8487 0xbb20c1c18305f9) (w 0x9fc13882ef8a9e 0x213a17ec28d0cde 0xc2c1d444978276 0x1efc5c1449984ce)))) (q (q (q (w 0x64414682ee8937 0x2cba177c3e505fa 0x10d62668051086a 0x179423486e11299) (w 0xd841af8086893b 0x1fc3b8804b06bf 0x52436244a18522 0x129e13783a88947)) (q (w 0x1012229c26708a5 0x1d92255c38304de 0x9bc1d941118222 0x9c477144b38706) (w 0x17dc35144bf84fe 0x1346002801a8997 0x211c40744d7814a 0xcdc1e3880c89b7))) (q (q (w 0xbfc6b443c78652 0xc7a17fc2d70422 0xdac1c744e1847a 0xa941bb44e38616) (w 0x12cc1ea44e98472 0x23440e44eb85da 0x296406f44f990be 0x143e1ba80050252)) (q (w 0x4a2289c23906ed 0x15f40ab451581be 0x201c1bb88210472 0x3bc378889307ca) (w 0x14540cb8c91126e 0x3ec25d8815103a 0x4c339866d0cee 0xcc45dd832d0652)))))) (q (q (q (q (q (w 0x235c21685fb0a1e 0x1a4435584f3113a 0x4a433c808d101e 0x37a009c375000a) (w 0x4a440780131542 0x4e0468375000a 0x14094853301bd 0x22444540ef86ea)) (q (w 0xbec1b680fb810e 0xdfc1f283770752 0xca4339866d032e 0xccc5488375038a) (w 0xb5c406833701de 0x37c04680130a1e 0x4e1ba80050252 0x203c1248d711019))) (q (q (w 0x4e04680130926 0x4a2077c3cd14d5 0x4c1ba800507e6 0xcb61c183a88027) (w 0x832287c36d0875 0xbf427445158572 0x1466146823906be 0x127c04089c10435)) (q (w 0x180425b81688a37 0x14c42978b2b0de6 0xabc3088e60896f 0x94408832b0aea) (w 0x2042195c1150bc2 0x12dc04b837b004a 0x14c419588210af6 0x1af430c861b0c3e)))) (q (q (q (w 0x173c1e58dd7047e 0x101204bc51b102a 0x12a2195c4bb152e 0x146e40687b701ea) (w 0x14761b7836d1435 0xdb413f84a71039 0x15ec0438b8502ae 0xd7c28c82fb059e)) (q (w 0xe32253c6190dc2 0x2084253868b15e2 0x205431d846f0dc2 0x93c40644a788d2) (w 0x8fc07a88210652 0x173c1e58c6114d6 0x2efc407424f902a 0x27fc4068143166a))) (q (q (w 0x21c2eb861d0f5a 0x190431d8637094e 0x2e142b9848308de 0x14d427781490996) (w 0x13241ea87b7049e 0x123430c86e1098e 0x132c2b84143903a 0x1b8429a84ef0292)) (q (w 0x1b8457e8570894f 0x132c29e824e89df 0x5240e486290f6e 0x1b840a184a709de) (w 0x24d440e848d0c32 0x20e20a1c6190d16 0xb0c160884f089a 0xde2226c2e1057e))))) (q (q (q (q (w 0xc82253c98710c2 0xda427044cb827a 0xd9c26544e184c6 0x248476744cb84c6) (w 0x6e00d83750502 0x20c435584f31379 0x6e1f9801a8503 0xc12277c5f50609)) (q (w 0xab4183452186ba 0x3144dc452584ce 0x38c06787848a53 0x63475387548a57) (w 0x1034347868d0336 0x13b428586ab030e 0x6c4d988628337 0x14c60e58ae489db))) (q (q (w 0x22a424b852b114d 0x6c431853106be 0x218c4d084ed1072 0xa8c0a444978036) (w 0x19a276c3890716 0x8940ef8023087e 0x2740e585b703e2 0x13b43c7801b10c6)) (q (w 0x6c4318023892e 0x27142158a148397 0x378c29588a71602 0x21a215c341177e) (w 0x24c694443f837e 0x7f43c280cf114e 0xa6c215884f1252 0x1dd459441fd8396)))) (q (q (q (w 0x2a8426781af037e 0x7f441c85d3109e 0x7f60e5801b10c6 0x186185826700c1) (w 0x213c16982630641 0x1dd44bb81af1542 0x218c1c4838b0546 0x6fc1c842a38036)) (q (w 0xd7c427824b1542 0x218c0fe82a30632 0x1dda0fec1cb0036 0x235c64982f50c0a) (w 0x213c34882c91542 0x6c43183290632 0x2a840d7843a8497 0x204c0ae82848547))) (q (q (w 0xa8c42782d304c6 0x92c1c4838b0152 0x6c43180611072 0x218a030c1fd0396) (w 0x213a054c01b02e6 0xe241c580a90546 0x2a60e5801b10c6 0x72c49d8a9f037d)) (q (w 0x20e448580610d16 0x576054801b10c6 0x72c0ae8d0906b5 0x6fc37e415d80c2) (w 0x57442788a91a12 0x218c0e580610152 0x148c22740618036 0xca42548c610153))))))) (q (q (q (q (q (q (w 0x3744237851882bb 0xbda0b9c2390caa 0x220c61b41cb81ea 0x1820fec4bb0706) (w 0x18600d88630dc2 0x92e546813d010d 0x229a142c6e110c5 0x1842958d4713da)) (q (w 0x20e4295838080c3 0x2e43c242a380c2 0xa8c1858267060e 0xb4400d8863004e) (w 0x20e44c280611072 0x2ed408b402780c2 0x9bc0bf4061811e 0x5fe131836f06ee))) (q (q (w 0x2db2151c2d309c1 0xa94136884f0506 0x218c15c80270f9a 0x237c1af426d8036) (w 0x1f3415282b904da 0x9b600d8863004e 0x9b2141c2bb0ae5 0x9c3e68efb1a12)) (q (w 0x9c3708022804f 0xea200dc01b10c6 0xc641bb40238632 0x22a412f8322804f) (w 0x97e0a0847700be 0x274136c71910c5 0x4bc23b42bb90c6 0x208434882c306be)))) (q (q (q (w 0x2082097c3290036 0xbde431801b0e26 0x1f346ea8397115d 0x6c41086b301aa) (w 0x229c09a812f0652 0x27415d884f05ee 0x2bfc41c412f90c6 0x2743ce8863025e)) (q (w 0x239c41c412f90c6 0x6c41082ad0577 0x8d217bc375001e 0xd74043805d08de) (w 0x213c124883906b2 0x2343e6816505ee 0xdd4007801b1042 0x2f40148784846b))) (q (q (w 0x8d405f80bd84c6 0x2343e68375001e 0x35400d8821025e 0x2084097808d0f9a) (w 0x2f2097c2850036 0x1f341ba800f046a 0x6c410812f011a 0x4bc04687cd01aa)) (q (w 0x208405f801b1042 0x77410e40bd8036 0x21c53c8cfd047a 0x9b40df81af0eea) (w 0x229c280801b1042 0x213a097c0bd10c6 0x229c05e812f169a 0x229c65a8863054a))))) (q (q (q (q (w 0x37c3c2412f817a 0x1d9a097c12f019a 0x3543e6421d855a 0x35400f4235811a) (w 0x4bc04687cd017a 0x208205ec01b1042 0x5ca097c01b0576 0xc64349417386d6)) (q (w 0x107c0b9426d813a 0x2c3463042858572 0xaee07a8a750796 0x27415c86e10721) (w 0x6c476882085ef 0x81c110435d817a 0xab4292830501d6 0x218a110c26705ae))) (q (q (w 0x229c00d8821046a 0xadc1c3423586ba 0xb5c6b4824b037e 0xc2c480884f04c6) (w 0x6c4108267046a 0x26cc11a435d825e 0x20841ae889b025e 0x91a05ec0bd0036)) (q (w 0xffc597423586da 0x59c028891d06bb 0xe1e48e856c8703 0x2fa1ffc36d0ae5) (w 0x1f422680b30442 0x6c410808d0f9a 0x1ca059c885025e 0x218c039c36b0616)))) (q (q (q (w 0x2ce09780b30443 0x32459783b70f09 0x1442668b53114e 0x6c410808d0f9a) (w 0x44a059c0b3017a 0xbc416c84990706 0x524108897b060a 0xdac0038267036e)) (q (w 0x2cc11041138616 0x17ac06040b3825e 0xabc5108749047e 0x6de39b85be8183) (w 0x27cc0608221995e 0x2b34740850d09fe 0x2f404687cd00fa 0x4bc059801b1042))) (q (q (w 0x62468840c1910a 0x29b41a886e50ef2 0xb0c162884f05ce 0x3a04170850d09fe) (w 0x218c00387cd159a 0x208405e88850182 0x30609780b30036 0x1e4470e81030611)) (q (w 0x2041db83f7042a 0x14427e821b165e 0x3c04684c70f9a 0x2cc00d882110c6) (w 0x522007c0c1025e 0x1c1a8877905fe 0x6c05f88208167 0x1ec4b98204817f)))))) (q (q (q (q (q (w 0x1b8424e83c5051e 0xb5c1a880b30572 0x3040078007017e 0x1462007c01b025e) (w 0xa941ec84231ba2 0x98c1b484028167 0x6c5618820817f 0x3e05e800f0a0e)) (q (w 0x6e1488367010d 0x2f615184cb010d 0x114a060c13f0f4d 0xb3c417410384c6) (w 0x43c1f3891d0016 0x11a4008857706da 0x2cec42b400b87ca 0x20bc1588b82825f))) (q (q (w 0x21c08782fb0826 0x131c0d881c10ada 0x4d41f286b308d2 0xa3e06e859e840b) (w 0x11dc060c0df0181 0x138426580870382 0x133434a42a3901e 0x8d6041823485e3)) (q (w 0xb3c1b685610825 0xf16158849a860b 0x126a1ecc4630935 0x12ca15ac413056a) (w 0x56a201c271059e 0x14440c18571108a 0x220c201849b04fe 0xe0c23e84810976)))) (q (q (q (w 0x10ae15884408307 0xad4167849b075e 0x5e40ad810f013e 0x36ba220c6b308d2) (w 0xe8630183a11916 0x40c15684ef064d 0x9d2193c26704c6 0x19f405f8b850a2e)) (q (w 0x9d6131828d0322 0x1102226c50d18f9 0x15b2073c10f01ce 0x11a40738883010a) (w 0x9c43df4085898e 0x10f42b940e784fe 0xbec5c1810f0872 0x195421ec60b0562))) (q (q (w 0x215c2f2846902ce 0x4a4408820919ae 0xb4c05e444f92ce 0x2f40a2883e817b) (w 0x5162fd826b00ba 0x114e09481f119ea 0x59c32a891d0879 0x114c42b85e508d2)) (q (w 0x10f60078967089e 0x10f2227c2390f29 0x130442f443d87ca 0x2e0c0878a630ada) (w 0x59c48e860b0562 0x3c677885708d2 0xf94094843d0a16 0x114e10a8484887b))))) (q (q (q (q (w 0x115a23ec0d50879 0xe7c34788d10162 0x1a9c5b781e303d6 0x115a0f5ca3518e6) (w 0xab416b8321027e 0xe94475439f84c6 0xb0e41f82c30d22 0x2bb20fec3e503f9)) (q (w 0xca4103836f172a 0xb0453a81cb01ea 0x20a41cf82c2874b 0x217c1ea83bd074a) (w 0xf94102885703fa 0x1234007847d0f7a 0x7f621e81351022 0x215a102c2110a41))) (q (q (w 0x172c2e8823904ee 0x7f213bc3e50b92 0x7f60078811169e 0xe7e07180cf0fb9) (w 0x20420fec1fd087a 0x180c6f781e71df6 0x1b0c40843a5801e 0x20ea1d2c3a51df6)) (q (w 0x255402c82cf0c2a 0x11a411a8b2f082e 0x215c26680510bca 0x3c1d2850b1492) (w 0x2bb202cc12903fa 0x17442f783bd042a 0x127c007885707aa 0x1661f28058874b)))) (q (q (q (w 0x8e440c8dd11705 0xe8221ec28d083e 0x6c1d443a18a16 0xe0c13782630966) (w 0x8e411a84168037 0x6e402c445788d2 0x11f63018cf480b3 0x15b40d883e30811)) (q (w 0x13042f284690022 0xb3c32640118706 0xf9c204c91d1706 0x100420b449787c6) (w 0x125c26981b10382 0x217c2f28469179e 0x4a423e88570022 0x7f402c87bd1052))) (q (q (w 0x180c21883e5001e 0x4600781fd0252 0x1acc23481b1082d 0xf2c21e44018472) (w 0xdb408784a912aa 0x81c576443d8a46 0xca464d82f90796 0xf541de843d06de)) (q (w 0xbe642f80f510ae 0x300c1b7c0e11021 0x4441481fd001e 0x145c2888408887b) (w 0x13c1ae81b28813 0x1acc2b6836d02b6 0x131c2f284690812 0x1ef4007818305f2))))))))) (q (q (q (q (q (q (q (q (w 0x10f400880591052 0xdb4269401187ca 0x109c30a415b8362 0x20ec16782fb0472) (w 0x125c0ad8955082e 0x217c1d285e508d2 0x4a4008805903fa 0xbe623e81288367)) (q (w 0x11a426084970ad9 0xe0c17c88570bca 0x6ce0fe800f0366 0x2d1a102c2670409) (w 0xf940d942f986b2 0x4bc4fd84008367 0xdbc301813503ce 0xf9400781fd0366))) (q (q (w 0xc9c5478524825f 0xb4427a8691107e 0xd0a0d9c1851022 0x215c26089b91d7e) (w 0xbe44aa82770742 0x204416881b30706 0x7f40078129030a 0x166097801100b2)) (q (w 0xa9c30a84090489 0x9dc4508469039e 0x2d544fd88570b92 0x440f383ef02b2) (w 0x7f4007860300b2 0x20441688622825f 0xf9402c8011025e 0x17423586d68023)))) (q (q (q (w 0x132c27082a1010e 0x1424010405982ca 0x2d5435786a90842 0x75447240219d02) (w 0x20b20acc835025f 0x113c0ac85ef025e 0x842fd860102ce 0x4be7408cf91b26)) (q (w 0x59402e804b0601 0x13840434159855e 0xa424941858996 0x2034124880f030a) (w 0xa677d8159025e 0xbc425f81911dc5 0x113c48e860b0562 0x59401485cb0ba2))) (q (q (w 0x133400540299242 0x17bc04d400b82ca 0x1f401085fb089e 0x172c46384848043) (w 0x2bc00583d50042 0x26c22740219df6 0x142c5248a9b02ce 0x8609480290042)) (q (w 0x3a0467c8d9308fd 0x17ec67a402991ca 0x174128826b0f06 0xabc3dd80bd0382) (w 0xa43db81f10492 0xa600287b9074e 0x1abc3c185fb02cd 0x4a4014850b1492))))) (q (q (q (q (w 0xb9c0f188d0825f 0x1424740899519f2 0x143db8ac309f6 0x195430c83fa8367) (w 0x26e42f284691a9a 0x21cc40185ef0f06 0xabc0d981f105a2 0x84296812f04ce)) (q (w 0x2dfa010c3e50252 0x20b41f183e70492 0x56400585710036 0x1f4261838302ca) (w 0x20ea005c403093e 0x2b1a097c469070e 0x13cc5244159838e 0x130c0b2800b0ae2))) (q (q (w 0x924421400b8706 0x2c2858a49105a 0xabc09781590036 0x1f426183830252) (w 0x4401083e5093e 0x634467400b801e 0x16cc105802906f6 0x8e419485cb0af6)) (q (w 0x12cc1d480890c32 0xf943dd82630036 0xe0c13787b90492 0x15ca014c129000a) (w 0x2924279850b00de 0x2734043878308de 0x7c416882f9040a 0x2c01483e50366)))) (q (q (q (w 0x4a400780210706 0x20411c400b8022 0x11a411a821b082e 0xa647681c48043) (w 0x11f4416819b1df5 0x861f280290042 0xa61ea809b08a5 0xf94014843505e1)) (q (w 0x2bc1688205144e 0x3c010847d11da 0xf9422b40218022 0x63660181c48053) (w 0x91a0d9ca931085 0x6c0d9812f054e 0x3c23e83e502b2 0x4a401084c30706))) (q (q (w 0x78411b401b8016 0xf3c045882304a6 0x1cd46358893119e 0x102c3a9871502c6) (w 0x251c67c8d93045a 0x1ee40cd83a7081a 0x86002847d0c06 0x85411c8d4d082d)) (q (w 0x56c043408b84ce 0x33f401584f30a16 0xf94234808b0102 0x14b401082d1040a) (w 0x11f43c186030f6e 0x4a4005800511da 0x86008801b001e 0xf94234891b0ad9)))))) (q (q (q (q (q (w 0x841c184c10c06 0x2c00d847d0f06 0x2e0088129001e 0x6e042860b02cd) (w 0x107c40c8dd10031 0x860c8828d0472 0xe02015c0d50015 0x32442ce408b8992)) (q (w 0x12ac40e834f19f2 0x9d4226857b00ee 0x924045880f102a 0xac007800b11ce) (w 0x3c0c683e50022 0x36c005402b85d6 0x566092800e8117 0x22c01585bb0016))) (q (q (w 0x7dc005402b8022 0x22e0078b4f0056 0x2c04583f30f6d 0xa8a015c0110056) (w 0x23409a80e10492 0x326440e408b8026 0x222c1f281830076 0x65c0468115102a)) (q (w 0xdfc19983f30116 0x22c0cb8a591522 0x214182844082b7 0x22c15783e5025e) (w 0x21608a815b098e 0x1cfc65780f918a1 0x22e30186a90d1e 0x23404280e100b5)))) (q (q (q (w 0x61a02dc00b0022 0xdb42b640f9832e 0x8e422c8417123a 0x6f20adc46907ca) (w 0xf6c263815b0b96 0x21407c805a82c7 0x16e008802b0016 0x98c15680c10641)) (q (w 0x21640688d7101e 0x1094081899b101d 0x12ac40e83cb077a 0x113c40a850300ee) (w 0x17ec2fe83e502ce 0x1234070880d010a 0x4c046800f0016 0x216008805b0056))) (q (q (w 0x172c28184c702b5 0x3c005848d0116 0x214008802b011a 0xd32042c00b01c2) (w 0x203c33786f102ae 0xef40b6810306ee 0x2074133881507aa 0x9cc1f281830036)) (q (w 0x203452c837f0652 0xfcc0cb808d022a 0x12940eb88808037 0x196c0b7816b0042) (w 0x296435484ad0d12 0x235c14a82970532 0x65c00983d506fe 0x12340b183e50c06))))) (q (q (q (q (w 0x16c00d83e50306 0x454005800f0022 0x8a005c0850056 0x145c225401184c6) (w 0x8604e838c8037 0x14c2011c2fb0939 0xae005835f06d6 0x2e01580e90015)) (q (w 0xcb2015c2b30041 0x2e9c23b405b84de 0x126428784e2810b 0x504190408b86d6) (w 0xc6c2c882e68183 0x33406f83e081f3 0x30615680c082b7 0x144a0b1c0cb051d))) (q (q (w 0x347c4084167851a 0x18fc524885682d7 0x20fa0b5c50102d6 0x354094414b8296) (w 0x20445a787bd02d6 0x1ef40b5812901b6 0x14040a286ae82d7 0x259c01f881103e2)) (q (w 0x17ec61941458252 0x66402141878abe 0x10e0058129028a 0xda41798721010d) (w 0x148c00e832906ce 0x8e432884550aae 0x516131828d083e 0x17403182190edd)))) (q (q (q (w 0xc820c6c26b04ca 0xb6c09f81851646 0x5140c681f30fba 0x204441482c11886) (w 0x103a0c8c263022a 0x6145c1813f0082 0x87416b80c10642 0x7ac2fd8191055a)) (q (w 0xf6c4088cf104c6 0x174053842a8323 0xd5c1cd80871706 0x15f400e8595065e) (w 0x72c6ef832910be 0x8a41038213130e 0x107c14682c10462 0x76131867d0472))) (q (q (w 0x148c1ab810510bd 0x126c241814109e2 0x740c682b10c16 0x33c41318b5503ba) (w 0x20a41608c4307b6 0x1a94552401d822a 0x1414279801c814f 0x20440c880a709ee)) (q (w 0xac42338044803b 0xb5c06081851706 0x13cc053801d043a 0x204467882630322) (w 0x1246b28184803b 0x264451a4045809e 0x204442b80450bca 0x1f7416d84e0809f))))))) (q (q (q (q (q (q (w 0x8bc0a281f307ae 0x204441482c10462 0x1741e98c46820b 0x3040c28b83075e) (w 0x17ec082821d05ae 0x17941318967009e 0x311a027c857008a 0x2e0c1d7805d0562)) (q (w 0x87416b80c1030a 0x264416f40c184c6 0x30441481058582 0x1794022804f09e6) (w 0x33c44b3801d10ae 0x272c118401d9022 0x17242e88857008a 0x2044678814b003a))) (q (q (w 0x10c1cf896702d6 0x76005800f02d6 0x76a021cb010251 0x67c532855f1926) (w 0x17405e40458a02 0x11477d87bb04d6 0x7c41578b4d1bee 0x10c2fd85fd0c02)) (q (w 0x352022c129003e 0xc6c0fb404f8636 0x2c14253404f809e 0x1fe205ecc93189a) (w 0x174031818505ae 0x5bc44540c184d6 0x23bc48b845b04e6 0x516283819f14ca)))) (q (q (q (w 0x2f4060416b81aa 0x1eec21081dd0162 0x6043e5825908b6 0x18040a285fb014e) (w 0x3843db40bd8bfa 0x5140b580bd0183 0x1f2a027c2af009e 0x3a3444540bd82c2)) (q (w 0x23bc1398507189a 0x16ea0a2c19f06fe 0x2d3c0a2816b81b6 0x2f4060418181aa) (w 0xf743dc40c1891a 0x6040608145169e 0x2e12027c045009e 0x61c18d40c18cfa))) (q (q (w 0x67c2838239055e 0x5162e585c901aa 0xfcc3db80f903ee 0x3c022804f028a) (w 0x4a2022c01d0016 0x13e299800502b6 0x7600e80450016 0x1ec2022c03b0ea9)) (q (w 0x2bc0e240f981d6 0x3843018042828b 0x2c0078ceb1022 0x33ac0a24181803a) (w 0x3c00e81811df6 0x13c67587b6830b 0x1ee4046880c809f 0x13c0708042830f))))) (q (q (q (q (w 0x3c0c081850c06 0x1dc2021c01d0016 0x180c18d404f93b6 0x3c021801d0303) (w 0x239c416401d8016 0xea40bc843e8087 0x98c18c80bf071a 0x1dac0bf40bf854a)) (q (w 0x2fc3368877063e 0xae4152831904c6 0xe440df835e817f 0x6bc1c541798712) (w 0x5e415b843b06be 0x7400582a50302 0x1c419417f801e 0x8e415c80b28303))) (q (q (w 0x9e13180268167 0x10fa0c2c8d7101d 0x85c40e418d835e 0x122a0c8c0eb01ea) (w 0xacc0bc419b8566 0x5fc00e8179854a 0x8942f98310833f 0xd7c0ef809f0146)) (q (w 0xacc3d483910632 0x28e00e82a503e2 0xc8a0d9c2fb0c9d 0x33c4005415382a6) (w 0xc641c441bd833e 0x67c0de8aa1101e 0xa940bf82b30016 0x2e0bf80a3003a)))) (q (q (q (w 0x9bc13f83570751 0x28e4f9800a803b 0xbfc0c6417f8c06 0x5fe0bf800e833f) (w 0x2ac20decd090015 0x10bc61b41c18eb2 0x51440841c798ce 0x21c11e8322828b)) (q (w 0x73e6bb89728397 0x2a0eaccb50015 0x371c6ac41d7959a 0x342409141398272) (w 0x3a091c1d50016 0x207a0edc00b0516 0x77e370851708c6 0x26cc0078b4f0fd9))) (q (q (w 0x3020f0c37511ce 0xe5c0ef880f07fa 0x107c0bf800b0976 0x25403885bc8183) (w 0x291c3e7880f0652 0x107c060881d07aa 0x1b840bf82af0016 0x19b4333831e812b)) (q (w 0x3f445480711b42 0x5fc25d8397101e 0x326a038c00b0dc2 0x93c060c4a90d6e) (w 0x1c440e80f50796 0x2c40a809500ee 0x106c033831080e3 0x38c0678b5f0256)))))) (q (q (q (q (q (w 0x6ac17b878f0a62 0x2032033c6e103e2 0x26cc0bf806700e2 0x5fc0f080670f6e) (w 0x1274577812e80cf 0x2c3458067098e 0x94370817f055e 0x194c20983c480cf)) (q (w 0x15ac29c86b90c32 0x1a1c06284af0a46 0x5fc00584bb0902 0x33c1f987dc80e3) (w 0x136c408409581c6 0x23421982c28257 0x4be005864b001e 0x123409780950255))) (q (q (w 0x3ce20d5c1890016 0x32441bf88ad0132 0x3c2e5837b089a 0x8f414940998016) (w 0x186c04c806f03bf 0x35540ab82070c32 0x5fc40888150796 0x624005800f0af6)) (q (w 0x81c30c81de83c3 0x2d3c6aa815700de 0x13e40f0808d10ae 0x15ec325817f012a) (w 0x78600781ab0016 0x120c59a83170b2d 0x27c41782b5123a 0x21c30c852308de)))) (q (q (q (w 0xd941b1823f0d7a 0x1c40d581e10652 0x15ec0bf82af0d16 0x2c00785cb00ee) (w 0x104c2b081c6813f 0x14e435c849b0c32 0x6c06284af0a46 0x5fc25d84810d0e)) (q (w 0x33e425b40c58016 0x20440d08d31175a 0x1a2c27c880f0256 0x3c2e5857b0016) (w 0x12340bf812f0fc2 0x2620d0c00b0c96 0x12dc12e4099832e 0x194c22a83e90076))) (q (q (w 0x109454485fb0c02 0x186430d80990077 0x205469883cb02ae 0x15ec34584f91022) (w 0x6ae00785cb0016 0x9ec30c861b0075 0x2d3c1e58d5502ae 0x13e40d5808d10ae)) (q (w 0x27c06281a10e5a 0x12342bd85cb00ee 0x5fc157868b001e 0x2f7201dc00b0c96) (w 0x27e0868ebf078e 0x4ac03887b5072a 0x2c157868b1022 0x8540bf8803083e))))) (q (q (q (q (w 0x1c625d81890076 0x14d4062c36303bd 0x3c0978b4f00de 0x5d407d41ab82fe) (w 0xce41e3833b126e 0x186429a823f00de 0x1c409583d515da 0x12340c481ab1022)) (q (w 0x5fc401864b055e 0x19c005803b042a 0x126c288820080e3 0xf6200dc4bb0036) (w 0x2bf44078573166a 0x4ba07dc81116ae 0xc3454780fb0642 0x8fc35c83290a46))) (q (q (w 0x19bc33a86770c32 0x6c1ea834d15da 0x22841fb821500e2 0x1a2c246803b1006) (w 0x6e005806702fe 0x4bc40783311021 0x3244022403b8016 0x56c0cb844d0236)) (q (w 0x3c40888150676 0x182022c00b0c96 0x26f4022808d169e 0x1ae45588db50c36) (w 0x2b5c07585230ac6 0x12ec24086871286 0x2c32580770d16 0x2640684045801e)))) (q (q (q (w 0x20541e581570c36 0x2c2bd868b1022 0xd2a030c00f0b96 0x1d94254847b01e6) (w 0xa7a038c3cb1562 0x12dc2df837113aa 0x2a2430080710a5e 0xf2c30f861b084a)) (q (w 0x215c5a781571b02 0x1cb427c8061011a 0x172c02281a1061e 0x3c246817f0af6) (w 0xbac005864b0d16 0x1ed404f87a6808b 0x5fc4088b57101e 0x12ec10a800b0d16))) (q (q (w 0x1ed406687dc80e3 0x3c038808d169e 0x107c005864b055e 0x1c610a817f1006) (w 0xca401d8d9f1461 0x19bc33b8619047e 0x1c41ea834d15da 0x6c0228803042a)) (q (w 0x2c033817f091a 0x204414588288037 0x55c07a80c08077 0x215c42f88290796) (w 0x61c19b87ce808b 0x2c32584f91d4a 0x3a038c41f07aa 0x17a01dc00b0076)))))))) (q (q (q (q (q (q (w 0x24341e1864317b2 0xcdc2918a590656 0xec0c38afd1852 0x1dc24084bb0d16) (w 0x1a2c140800b0c96 0xdca04cc4bb0016 0x18640758d671e3a 0xcdc291823f121a)) (q (w 0xec0c38afd1852 0x120425d800b0d16 0x25404c8465083e 0x9f403084f88077) (w 0x12342bd8045011a 0x116005864b001e 0xec022809500e1 0xeba00dc0670036))) (q (q (w 0x131c66183f50a72 0x1bc10880c48077 0x1af430c85230ade 0x2c345817f047e) (w 0x1ed40868394808b 0xf242da8207061a 0x11419487670076 0x1b441f82d70077)) (q (w 0xabc4088b4f026a 0x131c234800b02fe 0x172c2bd86870bca 0x2eb2030c00f0dfe) (w 0x1ae407812b00d6 0x19443a9861901dd 0x33e422685fb0b7e 0x2c00789f31922)))) (q (q (q (w 0x4c57e806b0076 0x5fc1578061011a 0x11a41ed800b0c96 0x1a1c24f85e5098e) (w 0x3c37f85cb0af6 0xec0f885288077 0xee263817f0902 0x74429781b504f1)) (q (w 0x186411f85b30d72 0x17ec2fe86010ca2 0xfd41cd895d0b2a 0x3c2bd85cb0102) (w 0x3a030c00b0d16 0x2e43d8406b969e 0x1143da83290fba 0x4bc16b806b026a))) (q (q (w 0x18440182151022 0x5fc157848d10be 0xbac2f284c708d2 0x116033801b0076) (w 0x222c07580910235 0x24dc05b83c70676 0x203c0bf819714b2 0x56c046800b16ae)) (q (w 0x2343f0881d00c2 0xabc175803b008a 0x2c033864b02fe 0x6c2f284c708d2) (w 0x1160ed88288077 0x114030c39f1021 0x1364214875c80e3 0x17ec353859504aa))))) (q (q (q (q (w 0x8fc30c861b0ca2 0x1a2c0c38c29066e 0x2c00785cb0af6 0x1bfc03880918502) (w 0x5fc157868b091a 0x131c23483db0016 0xd1c04740718bca 0x3d46ea806b0692)) (q (w 0x217c030800b1052 0x1a2c246809080d7 0xcdc398408f8016 0xfcc32584f9030e) (w 0xec038806b011e 0xf6c23484c70bca 0x5fc157864b0036 0x1c6a00dc00b00ce))) (q (q (w 0x35540ab827b0d6e 0x3c04d8ba5169e 0xee03e81150016 0x8543cc81210611) (w 0xec20f83f70066 0xf540b681b90b76 0xbac03382af001e 0x1f424f817f01b6)) (q (w 0x27fc59740338036 0xcc028812d0192 0xce00d84c902fe 0x2c007828b1021) (w 0xcc414801b01b6 0x47c486403b80ce 0x2032033c4810992 0x148c5588337024a)))) (q (q (q (w 0x2c0078afd00ce 0x2c38285ba80cf 0x207419b809680d7 0x2c34581590b76) (w 0x1c40ac806a80e3 0x6c01d80db00ce 0x3241c940338066 0xcc0288b2f076e)) (q (w 0x109200dc01b0992 0x4a2019cacd126e 0x2c00d803b982e 0x1ae333830c80cf) (w 0x1272038cc170015 0x1f607484a30522 0x6c03386e10059 0x2d3c40d406780e2))) (q (q (w 0x1c400d800f00ce 0x1122038c2f700cf 0x6c09b807100ce 0x414425408f8016) (w 0xd8c03540919022 0x24416b82110e96 0x47408b803501d6 0x1b442b883f0bca)) (q (w 0x594037864b19ae 0x3c4b3825b0312 0x1c4408806702fe 0x2c047801b026e) (w 0x1ae07e88a880cf 0x4a2047c06d1035 0x6e00d806700e2 0x11dc042831703d1)))))) (q (q (q (q (w 0x75400d406780ba 0x354091801a80e3 0x2140fb87c6810b 0x54c134408580e2) (w 0x1dd44548087047a 0x19a048c1af037e 0x20ca033c8a906aa 0x206a04bc07103b6)) (q (w 0x25e03880971402 0x2a245b7860101ed 0x6c036868b02fe 0x1fb204cc00f0016) (w 0xbd204dc37503b6 0x3b46ef820f068e 0x166445c86610afe 0x21d204fc00b001e))) (q (q (w 0x27c0f6800303a6 0x3c345807102fe 0x472001c00b0036 0x3c0788817006e) (w 0x8fa01bc00b0036 0x2c01b8347186a 0x166400a811c806f 0x39bc00180370cc2)) (q (w 0x1c9c005868b001e 0xe2001c6f70e5e 0xf440018017148a 0x16fc2aa874d0ea6) (w 0x1c405185fd1cde 0x2c007829b0d16 0x6c0eb84f70a0a 0x68c2aa81c08007)))) (q (w 0x45a01bc01b0016 0x64440a409f886e 0x39bc2aa80e1022e 0xc2e880a30bfa) (w 0x1a2c0eb84f70a0a 0x26c005801b001e 0x3810a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,68916630900304053713428508),(2,5704785945),(3,12953510041),(5,1867902),(6,1153051262348558529),(7,1867876),(8,9445840973306367795326),(9,12013019161),(11,97926090784102505085403161),(12,9224480051020600803506),(13,1867872),(14,1153041915560050814),(15,116560312934465),(16,9445602264932789518364),(17,905329639718633568),(18,12953264224),(19,9445840982102460817534),(20,905307646197547104),(21,9445602264927420383260),(22,140751716917332),(23,1031434828539945062),(24,15638241382),(25,172881056776389199139262751546009553600537),(27,14463274225634310889497),(28,172883715272957970601425144729415633281040),(29,116561118486557),(30,7896026217644439642164),(31,53196315114235139595796505),(32,129752103952428),(33,109963377180725),(34,1026926280371077173),(35,7969961819877162557576),(38,74357498213433237096063031),(39,8560149537797430116455),(41,900803498022609028),(42,1153052361859317804),(43,1044961022799683789),(44,497708419642519864682628874268),(45,9445858983856384753760),(46,79724055724060),(47,990879889287643164),(48,117110873784372),(49,77524495597596),(50,954878033189175392),(51,36558070232823748930920975100566405148),(52,918811848412078109),(53,7932969251439100551264),(54,69825766842421),(55,95668316930076),(56,1867861),(57,106115154034784),(58,38387305941917050518102032),(59,13423403111),(60,8744788135109963817004),(62,110513871388716),(63,1076488965479981159),(64,14362927207),(66,15301050392),(67,11678236816),(69,9224241332198910705760),(70,4362510361),(71,7822230205011543621691),(72,8707732500334132953116),(73,30226724546072329909936153),(74,14295761077),(75,125358554136604),(76,8412129663965202628612),(78,106113677393948),(79,119989208389033215431802905),(80,968384433689403494),(81,1867884),(82,83571407069208),(83,4021845124963602341941),(84,1153025966668111967),(85,8818588599115484266632),(86,1153052362330144913),(87,824257698123489332),(89,110513871634534),(90,954862083559292957),(93,1153031468723077257),(94,3837377684225902837813),(95,7121285454857947684892),(101,12147908636),(102,14295392284),(105,105563384447004),(106,14295441436),(110,12147793948),(111,14295277596),(112,14295670812),(114,810731505609375773),(115,1130515666857607233),(120,572010482681241625),(123,95043827631324189314992213101654453389833914351239172),(124,855784546460549143),(128,941360630995689542),(129,1153052359041409150),(131,117110068379676),(132,9076667379610173989008),(133,1031434278112796774),(135,122610244370528),(136,20937491124075077708564778857842417734),(137,869295344202006624),(147,257522661627091293990350372868),(148,14228652116),(152,27807581513141479828332560),(153,14228119617),(154,121510329843740),(156,968382783817932927),(157,572003885880107053),(158,102815008776220),(159,102814740275228),(160,120409073868828),(161,4848025797992390409435819585306676),(162,864790094769717293),(163,120409073803309),(164,106114550341728),(165,7084387449367006019637),(166,5940563244048148340765),(167,129757741654149),(168,990910679572578332),(170,1071986469257093216),(171,495452590436966473),(173,117102350663705),(174,633863385114819247494014689302),(175,56079455576119),(176,14647183224417605451829),(177,99516003393564),(179,1153058956312035430),(180,1837535724955205722),(181,959350837631959092),(184,125908377215072),(185,8560158541694794252384),(187,348486034023162925492795563587565005570073),(188,106111328157724),(189,6612793470969416142468034628861986),(190,102266795630643),(191,1867821),(192,954869234142969910),(193,633890287736096737166556397597),(194,102266661863476),(198,106114550341660),(199,16577765420),(201,125907840344228),(205,1153027617746944028),(206,1031424930250555494),(207,58337681401427613747183644),(211,1044945077666242735),(212,15369789542),(214,1044931880841945132),(215,106113677910044),(216,88521357131804),(217,9445795942806511280254),(219,3911115109377887281170),(221,106113677860892),(222,15301615645),(223,106113677795356),(225,140752857989164),(226,864791196093284397),(228,106113677860960),(229,7010605008011702435884),(230,995415378107310109),(231,70125630542929827496083620),(235,1867868),(236,116561655931021),(247,15772459189),(250,15369281580),(251,117108189134872),(255,129755862540384),(260,995412078767800384),(262,1031434827734581401),(265,11745419366),(266,12282290278),(268,100067035111527),(269,110514207400032),(271,7248511029),(272,405365751462338578),(273,963886881375977558),(275,1108009767845453971),(281,954873085051469896),(284,16040050790),(285,9076798001594171465878),(286,102816082649132),(287,8523726910),(288,1058452027854962863),(289,986394433816879149),(292,4362559543),(293,75564985011397773837336604),(294,1108011415837794406),(295,33234614845373203191244281526606004249),(296,110511657197708),(299,12953264254),(301,6493974536619681030188),(302,2150190462048136690001355865268240),(303,586850077621892256734734811164),(304,130304007315500),(305,16845856894),(306,1062946280492531756),(307,16577388670),(309,1062946280089681964),(310,869297540876206108),(311,16577650814),(312,16846250110),(319,16846119038),(321,633897541549340921010334974048),(322,106111328632928),(324,38551689105137481685269871835701108780),(326,16576921702),(333,69825498636343),(334,106115153838105),(336,11879563308),(338,17248559230),(340,9445795942807652130918),(341,77379370009135229238321248),(343,1450028),(344,15906480172),(345,12953460780),(349,60814736653244685496054321486259175449),(359,16040943742),(366,7896161326732772384852),(370,125909249630341),(374,9076870068534930620518),(375,589330189420595642534363709536),(379,12952797212),(381,16040452222),(382,9261337509270549151846),(383,855786745819947160),(385,64987142371189699713089587),(389,106115691372670),(393,121510733455388),(394,8781713156154645291153),(396,106115691405438),(398,131403384602726),(410,70125556787483128968052839),(415,32439284260889),(418,9445804952206466089004),(423,463924643527991334),(425,69825498456109),(427,122610245099646),(429,572010482949873692),(431,106115691053182),(432,106115691176062),(437,141300197212256),(438,122606217838688),(439,959372278041575452),(440,3837251568588969656337),(443,9445859000902036734078),(446,436899745752399889),(449,122609975935072),(450,53332354179117),(457,13221642372),(460,15234908292),(462,69826371133527),(465,125908377215129),(468,9445859000900962992254),(469,74356870965626973914816608),(470,9445804950009323208909),(473,9445859000902036996222),(476,141300130111585),(480,32040076422541273759055902),(483,463043981889210116470131384372),(486,179226167279687),(488,179227241136199),(490,14362935495),(491,100067236438119),(497,121510732496924),(498,17248010336),(499,121509792972828),(502,4538362960727824130103),(504,9445777926760680521824),(505,14295670849),(507,16577388646),(508,72241213793185400758018112),(511,77379369959565393478533216),(513,1153050711652548704),(514,9076798001594171441248),(515,3837386676579804274711),(522,4706086068967380030001993300213804),(524,14698037380),(527,1908838),(529,9445804932963335544934),(530,2150192938532899581043749792825372),(536,7248453661),(540,77379443796107671557111836),(541,12953460894),(545,552179290609664534924084453440),(546,1004398384079945824),(547,130857253134438),(548,105565263495196),(552,75566497671438363855634477),(558,1765464384605634593),(559,810731501515186228),(560,117110873784348),(562,16577650790),(564,14027399264),(566,5192881236359259210943741563338780),(567,14026940512),(568,941364485729419361),(570,69826371133531),(572,995412075680399457),(580,1153051260939149414),(583,67626139820100),(585,842272098378350644),(588,9445858987704877244542),(589,1053962173263904920),(592,4848075321335953630440586065682535),(597,968391031161602144),(600,999917878962077846),(602,1017931176953176166),(605,119311441764448),(608,119311441666144),(616,14227611673),(617,633892403614634591978979000416),(618,1044961020786016300),(619,116558434132033),(622,70125409195515590086549601),(623,1031448573777617060),(626,633897239760571841378322800737),(628,9224480028478732746854),(629,42540367076656659825509152104693678176),(636,963875885453852697),(650,1031434828539928729),(652,8560208090637752320102),(653,55012766304930989133578292),(654,9445804928566228402272),(655,995415378645057633),(665,53330676260889),(666,16040452198),(667,71335183583371458252169318),(668,122610245099616),(675,1044961022799421484),(678,14295670808),(679,128657491853511),(686,105785658232683075817701406),(690,15905841244),(696,9445732885817342558304),(697,9445732885816805687392),(698,15369535532),(708,1031442525658071142),(719,83572682686529),(722,1062975419294990380),(732,77379443782593027605930080),(735,217710416576588),(742,129757740843052),(747,129757741351014),(773,15906725932),(776,15906676780),(789,8781695138458540515430),(792,15368765484),(794,8191322759758202986592),(805,105563317854232),(833,1053962173263855724),(834,215507366297616),(841,106115624075360),(863,941358437811839072),(880,17248559200),(885,218255339962372),(893,15905497117),(896,216061149134924),(905,869282694717415468),(911,125907235553324),(919,3350823),(920,70122383470058209267867673),(921,102264380358714),(924,125906229526664),(931,15369044012),(934,3252549),(937,3252551),(938,3911115109377417396240),(943,38083524784860919274651664),(949,16040419373),(956,106115624075308),(969,116558031519828),(970,1153052362329079852),(976,1108016365586137190),(977,128654337433645),(979,98965845475380),(982,125907370434662),(984,855784546460942438),(1001,8560320691627646812204),(1006,105562915242048),(1008,12282404908),(1018,125908377215020),(1019,1058473471150161964),(1023,15369429173),(1025,100617461481516),(1035,4685927911613991731216),(1036,1108014716520284262),(1053,1153051260469248096),(1061,954868686333870134),(1062,999917329072070758),(1064,1071982619825324134),(1077,69219341984054532075429973),(1078,1053962173800874068),(1079,117110270763052),(1086,869294787197820956),(1093,220701673461628944),(1094,1031445275377049801),(1101,69825498357805),(1102,990910679573217413),(1108,106115691405456),(1110,38387305887873854989656080),(1117,110514207752337),(1124,633895425966095133299887906992),(1125,131403519107230),(1126,9076653868811560362128),(1129,1067482316853887130),(1131,884795),(1138,3691421732),(1139,450613),(1141,3959857188),(1142,5704687661),(1144,1153051262348198033),(1145,1153051262348337297),(1152,483381),(1157,106115691372688),(1162,11073396786),(1166,1941725),(1167,75318694191126),(1168,696349),(1171,120409074065540),(1179,35737349365785),(1181,140750441865376),(1194,1450142),(1198,56631627382820),(1209,968380035039117456),(1214,9076622340864248823952),(1218,12282405028),(1225,8560320698775009566884),(1234,106114550341785),(1238,69826370871351),(1241,12953509984),(1245,1107991623756079254),(1253,117110874611776),(1258,218256615301124),(1262,1044931881579372553),(1269,5704810549),(1273,1040492),(1275,8560320698775345209508),(1278,1130520068394278996),(1280,116560379936796),(1283,129208187396292),(1285,110512731004965),(1289,1044961022799683717),(1300,9224389968582357172326),(1307,10133700633),(1314,3837359656632313913361),(1317,116560447045685),(1323,50583374045252),(1324,35738288889881),(1327,15369412786),(1329,6174728277),(1333,60480052568134),(1338,391847256133091353),(1341,8560194570494498078865),(1348,8523710556),(1350,9224241334399142150288),(1359,8188076061),(1360,6510043165),(1365,116560715481141),(1366,105014568083506),(1372,11073413173),(1373,71335183677961896250147016),(1376,77379443674465396205240374),(1377,753717),(1380,140750441922720),(1382,1040476),(1383,1062975421309100233),(1384,47834460635158),(1385,6174711876),(1390,15772459172),(1391,105565330604085),(1399,131406605836410),(1402,1076416942367760457),(1405,9076856556085707235506),(1406,1810559),(1412,26940182568977),(1429,38387305910397901178519568),(1444,69825834000446),(1446,6510256187),(1449,5704687645),(1451,69825834000443),(1453,67077457846357),(1456,130300315967573),(1463,7181475932),(1467,70126147164364328548991108),(1474,1053962173263806516),(1480,436889297707253777),(1483,9076761955202617360536),(1487,53332153114653),(1514,53330676416537),(1521,1044961020584534149),(1524,40134322102289),(1541,5704736797),(1546,8188076117),(1547,8523522077),(1566,38387305919409498479984711),(1573,69825498456095),(1584,4058752127208035762198),(1585,4058752127208505663558),(1590,100066162573463),(1591,74356907868128918665347224),(1596,53332622417945),(1606,58337164622344032837402711),(1608,745501),(1609,794715),(1613,391851654649405465),(1614,15369461941),(1616,3800421132487614578713),(1623,876589),(1626,8523620437),(1649,53332018634781),(1654,5704810525),(1656,6509994013),(1660,876645),(1667,811061),(1668,8523620381),(1672,40134322102277),(1673,1031438677367636101),(1678,114905475432540),(1687,125907571703941),(1688,572024229798092847),(1694,53331682893849),(1700,8523726942),(1709,127558718242949),(1710,106115086336028),(1723,1044945627421900945),(1725,1112518865903722660),(1728,3837377684774920298501),(1731,436896996301971481),(1736,125909249663177),(1737,745557),(1756,12953567392),(1757,869297544165146778),(1759,1941563),(1768,1153052362061488304),(1777,69825498669118),(1778,1941631),(1825,1053962173263577112),(1841,8781713156152967176329),(1847,38387896255756103330775116),(1850,102264380358709),(1856,434195),(1858,968374536876777616),(1871,6752080344761731047497),(1872,3837386685926861209608),(1874,105565331554368),(1917,12147957788),(1921,9261296970277639069883),(1925,51133398310982),(1945,1351733),(1946,391847256401567769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x101c4ae80150235 0xa6c03883cd002e 0x3c2e5800b0036 0xb2c16686eb1a22) (w 0x1d4c01b809f0cca 0x1c42df87010e9a 0x3c2bd800b0d16 0x5600d850509ee)) (q (w 0x75a00bccf9001d 0x2140018017002a 0x1de2001c0971aba 0x1de200bc351033e) (w 0x378c2ac83290312 0x6c0bf800b0a4e 0x5fc4378106806f 0xa7400140978006))) (q (q (w 0x5842df409b810a 0x1c400785fd014e 0x27e00d850509ee 0x2c2e5868b0d52) (w 0x36040bd40b7801e 0x1cca000c57b0002 0xb8c0ee826b00c6 0x404c89d50162)) (q (w 0x5a42df872f0ea6 0x45400b8037191a 0x5fc2e582b300da 0x1a9c30085fb16de) (w 0x1a2c1ba82eb016e 0x3c005801b010a 0x600180970136 0xde40e884d1029)))) (q (q (q (w 0x2124047817f0fc1 0x5fc005800f002e 0x40018085022a 0x28dc4dd400180e2) (w 0x21607081068007 0x352429180e1006d 0x5fc3ca8619073a 0x1c400081290036)) (q (w 0x23e2fd80378016 0x20a2022c08d0089 0xf445228039115a 0x1ae423a85bf0ea6) (w 0x1e5430c823f073a 0x2c345801b02fe 0x114047800f0ba2 0x400785fd0c02))) (q (q (w 0x26b440640398bf6 0x1e5477d86191022 0x2c00d83b902fe 0x28441a408f8002) (w 0x18641ce88e5105a 0x6c1dc817f0f2a 0x17ec2e885910016 0x27c5664097801e)) (q (w 0x192c04780970133 0x6c1dc85fb0072 0xe605180010016 0x4038836f0251) (w 0xde41be888a811f 0x203419b801501e2 0x1140478d3101c2 0x6c038812902fe))))) (q (q (q (q (w 0x17f401c800b0d16 0xdea00ac00f0002 0x378c698870108ba 0x23c77d880d066e) (w 0x17f401c868b0036 0x54325800f0c02 0x352200ac00b0002 0xd1430c8a6b187a)) (q (w 0x2c00d817f10ae 0x3c30085fd0bf6 0x2c04c8014808b 0x28c00780390b96) (w 0xf1c0758b90802b 0x186411f8475115a 0x5fc4078795006e 0x18042fe85fb0772))) (q (q (w 0x294007800116ae 0x200c00d808f0016 0x4a40b5801502fe 0x400a82eb00e2) (w 0x2c2440b4037811e 0x2c0d28bd51896 0x294698800f0036 0xdc047800b0d16)) (q (w 0xbac038812902d6 0xde0478001002a 0x3a1408680410fb9 0xb5c11f83290f62) (w 0x3c1ce885f0296 0x400d800b02fe 0xee43ca86190a6a 0x5fc000801b0016)))) (q (q (q (w 0x9ac03187dc8073 0x2c416382e303ba 0x6c005800f01ee 0x36040bf80010bf6) (w 0xee40368045013e 0x18042fe800b0d16 0x15ec0bf801b055e 0xdc00080390b96)) (q (w 0xe600780150bf6 0xb7c04482bf1199 0x2c5a4832900ea 0xfdc00786010bfa) (w 0x2f2020c00f0b22 0x1c40058acd014e 0x102022c00f0036 0x23432580450b96))) (q (q (w 0x2c00780370072 0x60518001002a 0x600081bd0035 0x18c4000400b8b1a) (w 0x19ec3508b84801f 0x284c64e849315f6 0x203c24084650002 0xa6c1ad80e1103a)) (q (w 0x40d4803100ae 0xd5c341401585ee 0xecc1ea85fb0c12 0xbb415e80ad0846) (w 0xa9428c802705fa 0x357400a828d0472 0x40d4803100ae 0x7e40a18154802b)))))) (q (q (q (q (q (w 0x148c0a485710976 0x17ec73785d70552 0x143427f89f3195e 0x342437086ab09e6) (w 0x6a401880570d16 0x34f200dc001001e 0xaf40b9865508aa 0x6c11c82a50a32)) (q (w 0x6a40188057002a 0x3c0c51440158002 0x6e00081a90976 0x1e201bc26d101d) (w 0x17343d3828d044e 0x6a40188a13082a 0x9240e2880f0002 0xe608a8811101a))) (q (q (w 0x15c11c881905dd 0x414681a90062 0x169c06783928083 0x6a40188a1303f2) (w 0x5600a80390002 0xc613f82711709 0x95c0128d0901a9 0xe40e2800e8073)) (q (w 0x153201cc0150f6e 0x93200ac039002a 0xbe00083f7005e 0x5c425a4039802a) (w 0xd4c4078afd0036 0x1edc00981a916ae 0x4e000800f1022 0x6e0008239088d)))) (q (q (q (w 0xe440880af0026 0x23c40004013802a 0x18e2f18000808b 0x2036c3b50001) (w 0x7e400040718762 0x1e62f0800080eb 0x2044c6110001 0x161c000408f8a8e)) (q (w 0x2662d58000812f 0x204dc5a30001 0xefc000409f8b42 0x28e1dd80008143) (w 0x2053c60f0001 0x7ec00040ad8406 0x2c62d38000815f 0x205bc6090001))) (q (q (w 0x284c00040bd8e8e 0x31652f80008183 0x2068c4d50001 0x356c00040d59b22) (w 0x3b6697800081d3 0x2077cd130001 0x35ec00040f19326 0x3de446800081e7)) (q (w 0x207dcb770001 0x1fd400040fd9576 0x41e2ba8000820b 0x2086c8f30001) (w 0x2f8c00041158fee 0x4760e180008237 0x208fc7390001 0x175c0004121829e))))) (q (q (q (q (w 0x4962c480008247 0x2005c00b0125 0x1eb400040938352 0x4b63d080008257) (w 0x2097c8510001 0x2b3c00041378ffe 0x52e50380008287 0x20a7c2e50001)) (q (w 0x7bc0004153833a 0x5864fb800082b3 0x20b2c4df0001 0x1540004169888e) (w 0x5ae1d6800080ab 0x20b6c20d0001 0x1c7c0004173849a 0x5fe3e9800082f7))) (q (q (w 0x20c3c18f0001 0x7d400041898b4a 0x6461f88000831f 0x20cbc86b0001) (w 0x3274000419d8746 0x68656e8000833f 0x2006c00d0001 0x5c4000410b8216)) (q (w 0x15e02b800082e3 0x20c9c1930001 0x2b405840018a2a 0x33c20c40ad8142) (w 0x15c036814b0936 0x2b6049841f015a 0x2b40a5c3f702e5 0x54009803901b6)))) (q (q (q (w 0x27cc2fd81228027 0xe60098f33002b 0x52056c9150245 0x192c04688291572) (w 0x5ce6498384802b 0xf52009c013001e 0xf9402082ef0806 0x5c404980570472)) (q (w 0x4e01c8013083e 0x48a01cc31909d1 0x15e2fd804180ea 0x4b201cc2630071) (w 0x63c091412d8426 0x3440ec826a834b 0x13c42918d4881a3 0xe4c31580c30c32))) (q (q (w 0x48c04f80fd015e 0x19ec2088013083e 0x27e2328093090e 0x206c406813b101d) (w 0x30c0be80ac8187 0x694009809f0d42 0x27c0b9803c813f 0x22a40e5409f834a)) (q (w 0x50412f81bf035e 0x27e6f2809e815b 0x48e009812108f1 0x48c009809301f9) (w 0x27c2088147083e 0x5cc06140fd834a 0x159400981a501fa 0x21b204fc09f09e6))))))) (q (q (q (q (q (q (w 0xac43058a890a02 0x27c00981a50bf6 0x3f60b9881a813f 0x27e04f8013196a) (w 0xb4c33d40418082 0x21b442484870d42 0x2d6c05380b711ae 0x27c00980930d16)) (q (w 0x10602085fb08ca 0xb7428080571511 0x10604f80410026 0x23b45ad85fb0349) (w 0x4a400f88110d16 0x36fc42440578026 0xa9415c80270c9e 0x107c14680130472))) (q (q (w 0x63438940278082 0xe4407409f96a6 0x59a01cc28d169a 0x374417e812f155a) (w 0x107c11c82a50572 0x5ea091c0390582 0x20742808a570736 0xa3418e812c825f)) (q (w 0x4b404f812e825b 0x4bc4768038825f 0x9e02080270246 0x20cc40688ed013d) (w 0x4c020812d004e 0xe60388098804f 0xe4a020cd870015 0x27e06282d501d2)))) (q (q (q (w 0x107c04980750162 0x2d6a013c02701d3 0xe6c2fd8501091e 0x3a92091c0b10136) (w 0x4b60138013003e 0x4c09480930245 0x4b4013841f00ea 0x4b66f281fe804f)) (q (w 0x14dc115412f804e 0x144234821b055e 0x14052818f0112 0x4a420f8811038a) (w 0x34c00a40a58026 0x4bc00980a50266 0x2960598015804e 0x203c02c814f0925))) (q (q (w 0x203400287b702be 0x4a40498811038a 0x239c42540058026 0x160148013000a) (w 0x12014c17d05c1 0x160138015014a 0x1b8434986bf0911 0x9c04e89f30bf6)) (q (w 0x134232881c802b 0x1edc40783410e62 0x107c0148093101a 0x560138025002a) (w 0x17c0ec82610311 0x4c12d82a1027a 0x7140998ade8053 0x3e0098015001e))))) (q (q (q (q (w 0x15200ac45f1021 0x13aa026c23907ca 0xa34049823907ca 0xf940b582fc80ab) (w 0x3c02a80930472 0x16013841f000a 0x140098c171035 0x1560138284801f)) (q (w 0x9c02a81c50099 0x224068400f801e 0x4c5a98832804f 0x3a4007800511ce) (w 0x3e0b18448800b 0x136002802f00ad 0x3e2017c02f0009 0x13e411f8ad10652))) (q (q (w 0x4ac09286190792 0x20fc16b821502d2 0x2044094864b1202 0x156002801309ae) (w 0x63c0d888cb0451 0x8540b4841f0052 0x23b4480883f00aa 0xbc09488110412)) (q (w 0x13400984d7000a 0xa4017803a8053 0x338c05a40138026 0x4c00d80048053) (w 0x42c02881528027 0x4e00280130037 0x8540a58125172d 0x4c00282d107ee)))) (q (q (q (w 0x39d2002c0050036 0x2b406f8085019a 0x19bc33b80190626 0x5fc08a80990cd2) (w 0x18c036818f01e2 0x4c0b980848027 0x19dc04b80188027 0x2b443640198cde)) (q (w 0x454058809b00e2 0x19a00dc18f00c6 0x50405683210122 0x18c1588038805f) (w 0xbc00c4039831e 0x27f400d86690cee 0x2a24144401b8072 0x53c04d89270bf6))) (q (q (w 0xbe002818f00c6 0xc94546821914f5 0x139c01786770077 0x27f400d84f30a3e) (w 0x18c159818f0072 0x2aac002881b02e6 0x5cc00b401b9036 0xbe009801b1036)) (q (w 0x8a43c982870211 0x48407982651aee 0x7742fd80630566 0xbc42488eb11ae) (w 0x4c40d81730036 0xea009c0131402 0x19bc33b80190282 0x1403181230cd2)))))) (q (q (q (q (q (w 0x4c159818f0072 0x1e8c6dd4017802e 0x10ec024822b07ae 0x107403182430832) (w 0x660028141028e 0x51c00c80af0831 0x2e1404b81228033 0x5cc00c819300c6)) (q (w 0xc943b583148037 0x1a7c12088d30496 0x1a245b08142805f 0xbc5c284510cde) (w 0x5cc3d38493027e 0x6c057801900c6 0x36e200bc0170026 0x6e1a882ff031a))) (q (q (w 0x5a017c66f01a9 0xb8440740178036 0x4c60a865d0d22 0x3741cc4017802e) (w 0x19dc091401b8196 0xe60318075018a 0x2c201dc01b0245 0x1d404f80c50cee)) (q (w 0x6cc043404980c6 0xe400b404d8876 0xae402740138026 0x1403180511b72) (w 0x4e00980070376 0x2e1408780190185 0x247405b80a70ae6 0x2740ff84690dc2)))) (q (q (q (w 0x26cc009807d010a 0x21f417040178026 0x4c00b89b30033 0x4c09b80488027) (w 0x5e46481cc8027 0xd5c1b08c6d0475 0x9bc1528017003a 0x3dc00982b91a12)) (q (w 0x203200bc063097a 0xa43db881b0016 0x2e009849f002e 0x6645508003101d) (w 0x4c67886870f6e 0x1d40b240038016 0x2e07180cf0732 0x10441340178006))) (q (q (w 0x1eea014caa11092 0xa401cc7c71816 0x5c001819f0026 0x18c03a81ce802f) (w 0xe001801705a2 0x115407a891f0669 0x33c469e881d101a 0x5e002806d0332)) (q (w 0x774020c5fb0131 0x1edc16082df0d5e 0x1b428380170f72 0x5340418108802f) (w 0x22ec076838f0f4e 0x99c03682b9054a 0x2046788d090616 0x4c0018017000a))))) (q (q (q (q (w 0x298c40e401780c6 0x5c05a850719e2 0xa2001c0130006 0x2c03a819f130a) (w 0x67c00980390026 0x282a001c0030016 0x206c0c088e50572 0x5b2005c257196a)) (q (w 0x2c2628051008e 0xf2005c003033a 0xc005825711ce 0x20d45cf8832802f) (w 0x674009800b002e 0x400180070006 0xe09680018006 0x9c4257802f0a9d))) (q (q (w 0xd7c00e805b0ce2 0x13041c1826f0b72 0x882005c00106d6 0x94422240179d02) (w 0x52405380690ae6 0x4c01181ff01de 0x4234807d06d6 0x20400081ff123a)) (q (w 0x600180050016 0x8aa001c1130115 0x99402e821900a6 0x41c0c7826b0142) (w 0x1415c80010112 0x6468480848017 0x86411440139a12 0x14044818f04ca)))) (q (q (q (w 0x63c03c8026803b 0x9e00082b30047 0x25ca009c01301fa 0x1e9c08d80c10cee) (w 0x205474f881d0272 0x1403c800100ee 0x14c03f8e628053 0x2f404481a10142)) (q (w 0x5cc002818f020e 0xa403c82b9034e 0x4e0098001000e 0xae440d81730045) (w 0x4e65a80010026 0x9a014c48d004d 0x4c0bc400b8016 0x203c2918010804f))) (q (q (w 0x1edc1528aa118f2 0x1140bf8470805f 0x403c818f023a 0x4c05a82a50112) (w 0xbca013c029004e 0x68c3aa833d0416 0x1e0422a82bb0aba 0x1814380800d0ee6)) (q (w 0xcfc6498caf0bf6 0x2fc40781850592 0x440a85cf0f6e 0x4c4068005054a) (w 0x29d2013c019004e 0x2a7c40e865d07da 0x1edc406802f04de 0x33c40028001102a)))))))) (q (q (q (q (q (q (q (w 0x632013c013004e 0x1e415c838f034e 0x4c18582a50002 0x148c68e4029804e) (w 0x1a242fd8499001a 0xa942838a9f0d5e 0x9e00980270052 0xe3c27282cf0941)) (q (w 0xa9400080790572 0xbec4d24029800a 0x1e415c802909ca 0x4c00282a50002) (w 0x1e0138007004e 0x66c015890b0015 0x1b8408e846f00f2 0x1014676881a8017))) (q (q (w 0x2c34586b90a46 0x61c0aa839b0c32 0x403b8089020e 0x542005c00500f2) (w 0x12ec2408135113a 0x203c03580208027 0x2032010c6e10276 0x206c15c80211276)) (q (w 0x4e370809d0026 0x2e40aa8aef0961 0x27cc44e80e50bf6 0x142c40d84bb0902) (w 0x4c01286ab09e6 0x1dc03c868b0016 0x1c40e80050002 0xb8423783028017)))) (q (q (q (w 0x1b84000811d11ce 0xfac01a80bc8027 0x41c08e839b08aa 0x9e2e780218dc2) (w 0x4e00280070026 0x400980271101 0x2e002800b000e 0x1aec26c816f0781)) (q (w 0x17ec32786190d72 0x1aac4f98caf085a 0xae403c86e10d16 0x2fa2005c00b000e) (w 0x2ac03f4013832a 0x1405081a100a6 0x20b46838156804f 0x1adc1274029800a))) (q (q (w 0x20341e58c9b0a36 0x1400088150f6e 0x186447380288057 0xac4f985fb0c9e) (w 0xae44d986e10002 0x94005800700f2 0x1c010400b800e 0x2e1423784388043)) (q (w 0xe0c02d840306be 0x1472012c03106d6 0x3cd463083290c32 0x9440e83cb01ea) (w 0x20542e7836b006e 0xc4001880d0002 0xb240984025800a 0xca42858013101e))))) (q (q (q (q (w 0x9bc02d881b0022 0xdac03b84ab0706 0x460028001102a 0x146c63083290151) (w 0x20741e580f51936 0x203401080250022 0xae40c880310006 0x20543db85cf00f2)) (q (w 0x1c005836b0002 0x19bc04d4003800a 0xd7c026836d0752 0x4740c3818f08de) (w 0x2c044836b00f2 0x24741414011800e 0xd7c237800d0caa 0x860008042801b))) (q (q (w 0x3615c836b0019 0x198416281e5024d 0x3a041e582e105ce 0x142e788e7106a) (w 0x942558a4a804b 0x1dc010801916a6 0x2c00880030002 0x1c0398005000e)) (q (w 0x2bd408140038016 0x3456440118cc2 0x2c0e4836b00f2 0x12001c0070006) (w 0xe4c0cb400798c6 0x38406e86771402 0xc065807505d2 0x3ea005c68b1a12)))) (q (q (q (w 0x1e406b839901b6 0xc06380750002 0x6600582f6801b 0x193c04c80270059) (w 0x1aac2fd850b021a 0x1d434580010d52 0x1b8403c82b90006 0x2e00680190016)) (q (w 0xc08f80010175 0x1d7a000c2a50572 0x12a41b8820b02de 0xe07a8ca11936) (w 0xf2c79a80f502b9 0x2006c0050b9e 0x10bc26e40018016 0x1e4082811d020e))) (q (q (w 0x226c0e2400b800a 0x23442b40198002 0x2a010c001102a 0x2e00083b90032) (w 0x5c403b818718dd 0x6600284810976 0x960e2808d15bd 0x4325800b0032)) (q (w 0xe6c01a8ea08033 0x9e0028107017a 0x173c00c84f9004a 0x192c00581710042) (w 0xfa005c0050002 0xabc00e4019855e 0x4a400a88ed00f2 0x1fa005c0010016)))))) (q (q (q (q (q (w 0x684327847100f6 0x63c15781050146 0x1e4044811d020e 0x5cc408401d800a) (w 0x741a980258002 0xd3a00ec0010772 0xeac27c8ea113ba 0x28404d83930af2)) (q (w 0x61c0c782af0736 0x173c03b8089020e 0x1403c81710042 0xe640b040298002) (w 0xeac44e85391396 0x1a1c24086350976 0x14000817100ee 0xf2c78580168057))) (q (q (w 0x1814279802b09f2 0x1e440889f3159a 0x140b880210052 0x22742cf40178002) (w 0x1a1c24084bb0756 0xae002817100ee 0xcc14c8b2b04b9 0x181401584f90796)) (q (w 0x2bf46988caf0d52 0x12340058029002e 0x5c401085cf0d16 0x4002864b003a) (w 0x5e01280188017 0x96c132823d00dd 0x20fc044818f055e 0x5c60b88ed1202)))) (q (q (q (w 0x2c09484d7002a 0x252005c0010c96 0x23a00bc00b0002 0x3c00540198036) (w 0x5c0948c170002 0x4230400b8002 0xe6c4f58810802f 0x4a403c81070032)) (q (w 0xa8200bc001002e 0x11a441d846d06da 0x661f2808900c6 0x467880cf1021) (w 0x12ac1fc864e8037 0x1f742bc801b07ca 0x28404d807710ae 0x5c044800b020a))) (q (q (w 0xabc083818f00f2 0x4a200dc001000a 0x41c1cd801b19da 0x9200bc001002e) (w 0x6e00b8001012a 0xf2c2e7800d0005 0x1bc1ff4003800a 0x20fa006c2a712aa)) (q (w 0x1448082e10022 0xc41480610002 0x1dc42b84ab10be 0x2c00d83e502e2) (w 0xe00280010f7a 0x1e401280750075 0x5c00181291242 0xf9400640118002))))) (q (q (q (q (w 0xaac03784d2801b 0x2dc24d82fb021e 0x3432b81910caa 0x400583e508d2) (w 0x239c4808ac0801b 0x82400682330886 0x2c1f281291022 0x3a006c0050002)) (q (w 0x1e4006800f8002 0xc1a006c0110006 0xb8441482bf04ce 0x5dc2b9817511ce) (w 0xf943de895506da 0x82440884690016 0x17ec10f401b8002 0xf94408801b0cae))) (q (q (w 0x18c094850b0016 0xea200dc00108d2 0x20ec079895502ee 0x4234806307ca) (w 0x126c13f810f0df6 0x6c0ac80750326 0x43de81290016 0x16d413d86848037)) (q (w 0x45c1ef818b0b62 0x1c0425c80eb0232 0x18142ff84730cbe 0x4c24a8d930922) (w 0x88c218826f0706 0x8cc03b85cf14c6 0x44006850b0036 0x2c00b80030252)))) (q (q (q (w 0xe00080050f7a 0x9a006c1f702b6 0x472008c0050b9e 0x1eda009c1070202) (w 0x34001853319e2 0x60c008881c802f 0x2c0b883e5102a 0xc006808d002e)) (q (w 0xf2c00940118002 0x1f040c185cf0f92 0x5c005817107ca 0x40028011001a) (w 0x1a3c3028110801b 0x109435586af0cb6 0x12ac2e7881d0796 0x5c46578077102a))) (q (q (w 0x3400b848d0016 0x10945614011800a 0x173c3e483cb195e 0x5c403b87c10956) (w 0xc0058011011a 0x1400b800d091a 0x186429180068023 0x39c1bb83a90796)) (q (w 0x64419485cf103a 0xf9452c88150306 0xa54133807902e2 0x2c0468937038a) (w 0x44001800d002e 0x6da002c001000a 0x32446578ac30a1a 0x4400287b71d02))))))) (q (q (q (q (w 0xb3c7214005801a 0x18c32683e307ce 0xf9404484690032 0xabc01140078016) (w 0x4a400a88ed000e 0xc002801f09a2 0x4a400a8b530002 0xa002c001000a)) (q (w 0x12001c00507e6 0xe6c0204007801e 0x142c56986af00f2 0x4a40028075000e) (w 0x514001c0010006 0x77404d40058002 0x197435482e70bf6 0x32406c839905c2))) (q (q (w 0x3643d3800300f2 0xc06d80030192 0x1c0008128800f 0x41c0d683928017) (w 0x360018079055e 0x14007c8ed0015 0x25f2006c00d000b 0x61c05e825b0096)) (q (w 0x2e0058003055e 0x2a008c0011d49 0x4407f82d9001e 0x40018811001a) (w 0x2e00381328003 0x1c08380650239 0x34004800b07ca 0x140038001003e)))) (q (w 0x1606380028003 0x2c2001c0d70005 0x1e400183990726 0x800500ea) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  intro h3 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h74 h81 h84 h92 h94 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,(R u37 Z1873 37),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z328 71),Z4106,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨Z523,Z1385,(R u62 Z2341 62),Z3382⟩,⟨(R u71 Z748 71),Z1641,(R u57 Z2499 57),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1002 84),Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z364 71),Z4131,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1209 84),Z2183,(R u121 Z3150 121)⟩,⟨(R u74 Z574 74),(R Z1496 u94 94),(R Z2379 u126 126),Z3488⟩,⟨Z775,Z1726,(R Z2588 u122 122),Z3916⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4052,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1064,Z1957,(R u120 Z2895 120)⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),Z2254,Z3245⟩,⟨Z635,Z1566,Z2415,Z3608⟩,⟨Z799,Z1760,Z2643,Z3948⟩⟩,⟨⟨⟨Z289,Z4072,Z289,Z289⟩,Z1118,(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨(R u74 Z485 74),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2287 37),(R u120 Z3310 120)⟩,⟨(R u7 Z710 7),Z1589,Z2463,Z3689⟩,⟨Z871,Z1831,(R u120 (R u84 Z2686 84) 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u37 Z1885 37),(R u120 Z2780 120)⟩,⟨⟨Z334,Z4113,Z334,Z334⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z3105⟩,⟨Z531,(R Z1391 u92 92),(R u62 Z2346 62),Z3388⟩,⟨Z758,(R (R Z1654 u92 92) u94 94),(R u121 Z2525 121),Z3825⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4035,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1910 37),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z368 71),Z4135,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1217 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z581,Z1553,Z2388,Z3500⟩,⟨Z780,(R Z1734 u33 33),(R Z2592 u122 122),Z3924⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4056,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),(R u120 Z2903 120)⟩,⟨(R u74 Z470 74),(R u57 Z1248 57),Z2262,Z3252⟩,⟨(R Z647 u69 69),Z1572,Z2427,Z3613⟩,⟨Z803,Z1765,Z2647,Z3952⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1126 u94 94),(R u120 Z2054 120),(R u121 Z2936 121)⟩,⟨(R u74 Z490 74),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2313 101),Z3319⟩,⟨(R u7 Z720 7),Z1594,Z2469,Z3742⟩,⟨Z883,(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4019,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u84 Z948 84),(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z340 7),Z4117,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z540,(R (R Z1469 u30 30) u157 157),Z2356,Z3427⟩,⟨Z765,(R (R Z1658 u92 92) u94 94),Z2554,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1933 101),Z2843⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,Z1222,Z2218,Z3211⟩,⟨Z602,Z1557,Z2401,Z3519⟩,⟨Z788,Z1750,(R (R Z2615 u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4060,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1098 u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),(R u120 Z2908 120)⟩,⟨(R u74 Z477 74),(R u121 Z1265 121),(R Z2272 u124 124),Z3259⟩,⟨(R u74 Z679 74),Z1580,Z2435,Z3644⟩,⟨(R u1 Z814 1),(R (R Z1791 u3 3) u33 33),(R u60 Z2661 60),Z3959⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4088,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1135 7),Z2059,(R u121 Z2940 121)⟩,⟨Z499,Z1358,Z2325,Z3324⟩,⟨(R Z728 u143 143),Z1600,Z2484,Z3750⟩,⟨(R u84 Z901 84),Z1855,(R u101 Z2729 101),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4024,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z969 u81 81),(R u101 Z1898 101),Z2806⟩,⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,(R u74 Z2158 74),(R u121 Z3142 121)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1490,Z2368,Z3449⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,(R Z1047 u5 5),(R u101 Z1938 101),(R u120 Z2889 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4152,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u120 (R u84 Z1226 84) 120),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z625 u5 5),Z1562,Z2409,Z3545⟩,⟨Z795,Z1754,(R (R Z2620 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z285,Z4068,Z285,Z285⟩,Z1105,Z2026,(R u57 Z2923 57)⟩,⟨(R u74 Z481 74),(R u121 Z1277 121),(R u37 Z2278 37),Z3263⟩,⟨(R u74 Z696 74),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u1 Z827 1),Z1817,(R u120 Z2679 120),Z3964⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R Z514 u3 3),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2333,Z3351⟩,⟨(R u71 Z740 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2488,Z3756⟩,⟨(R u84 Z905 84),Z1867,Z2748,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4009,(R u1 Z15 1),(R u1 Z15 1)⟩,Z910,(R u37 Z1875 37),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨Z525,(R Z1388 u92 92),Z2342,Z3384⟩,⟨(R u71 Z749 71),Z1642,(R u57 Z2503 57),Z3821⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4029,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u84 Z1008 84),(R u37 Z1906 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4132,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3155 u126 126)⟩,⟨(R u74 Z576 74),(R Z1497 u94 94),Z2382,Z3491⟩,⟨Z776,Z1727,(R Z2589 u122 122),Z3919⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,(R (R Z1072 u69 69) u81 81),Z1958,(R u120 Z2899 120)⟩,⟨(R u65 Z430 65),(R u57 Z1242 57),Z2256,Z3246⟩,⟨Z638,Z1568,Z2418,Z3609⟩,⟨Z800,Z1761,Z2644,Z3949⟩⟩,⟨⟨⟨Z290,Z4073,Z290,Z290⟩,(R Z1123 u94 94),(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨(R u74 Z486 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2290 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z713 7),Z1590,Z2464,Z3696⟩,⟨Z873,(R (R Z1839 u44 44) u164 164),(R u84 Z2689 84),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z336 7),Z4114,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z532,(R Z1392 u92 92),(R u62 Z2348 62),Z3390⟩,⟨Z759,(R (R Z1655 u92 92) u94 94),(R Z2537 u81 81),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1019 84),(R u37 Z1911 37),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z369 71),Z4139,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1219 84),Z2201,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u74 Z583 74),Z1554,Z2389,Z3501⟩,⟨Z782,(R Z1735 u33 33),(R Z2593 u122 122),Z3926⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4057,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1083,(R u37 (R u7 Z1974 7) 37),(R u120 Z2904 120)⟩,⟨(R u74 Z472 74),(R u57 Z1250 57),Z2264,Z3253⟩,⟨(R Z651 u69 69),Z1574,Z2430,Z3632⟩,⟨Z804,Z1773,(R u60 Z2649 60),Z3953⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4083,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1128 u94 94),Z2055,(R u121 Z2937 121)⟩,⟨Z493,Z1341,(R u101 Z2316 101),Z3321⟩,⟨(R u7 Z722 7),Z1595,Z2470,Z3745⟩,⟨Z884,(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,(R u84 Z950 84),(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨Z541,(R (R Z1470 u30 30) u157 157),Z2359,Z3430⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),Z2560,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4041,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u101 Z1934 101),Z2850⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1223 120),Z2219,Z3226⟩,⟨Z609,Z1558,Z2404,Z3522⟩,⟨Z790,Z1751,(R (R Z2616 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨Z189,Z4064,Z189,Z189⟩,(R (R Z1100 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),(R u120 Z2909 120)⟩,⟨(R u74 Z478 74),(R u121 Z1268 121),(R Z2273 u124 124),Z3260⟩,⟨Z680,Z1581,Z2437,Z3645⟩,⟨(R u1 Z819 1),Z1799,(R u120 Z2674 120),Z3961⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4090,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1137 7),Z2064,(R u121 Z2941 121)⟩,⟨Z500,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3325⟩,⟨(R u71 Z733 71),Z1603,Z2485,Z3752⟩,⟨(R u84 Z902 84),Z1864,(R u101 Z2736 101),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z997 84),(R u101 Z1899 101),Z2817⟩,⟨⟨(R Z360 u136 136),Z4122,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1204 u20 20) u56 56),(R u74 Z2161 74),(R u121 Z3143 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1493,Z2370,Z3469⟩,⟨Z772,Z1712,(R (R Z2567 u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R Z1049 u5 5),(R u101 Z1939 101),(R u120 Z2891 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4153,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u120 (R u84 Z1227 84) 120),Z2250,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z626,Z1563,Z2411,Z3547⟩,⟨Z796,Z1755,Z2639,Z3944⟩⟩,⟨⟨⟨Z286,Z4069,Z286,Z286⟩,Z1108,Z2029,(R u57 Z2924 57)⟩,⟨(R u74 Z482 74),(R u121 Z1280 121),(R u37 Z2281 37),(R u120 Z3298 120)⟩,⟨(R Z702 u94 94),Z1585,(R (R Z2459 u64 64) u176 176),Z3666⟩,⟨(R Z833 u145 145),Z1818,(R u120 (R u84 Z2680 84) 120),Z3965⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z515 u3 3),Z1378,(R u62 Z2335 62),Z3359⟩,⟨(R u71 Z742 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3757⟩,⟨(R u84 Z906 84),Z1868,Z2753,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4010,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z915 u81 81),(R u37 Z1879 37),(R u62 Z2773 62)⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1165 71),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨Z526,(R Z1389 u92 92),(R u62 Z2343 62),Z3385⟩,⟨(R u71 Z751 71),Z1652,(R u121 Z2516 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1009 84),(R u37 Z1907 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z366 71),Z4133,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1213 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 Z3166 62)⟩,⟨Z577,(R Z1498 u94 94),Z2383,Z3495⟩,⟨Z777,Z1728,Z2590,Z3920⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4054,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1962 7) 37),(R u120 Z2900 120)⟩,⟨(R u74 Z467 74),(R u57 Z1244 57),Z2258,Z3247⟩,⟨Z641,Z1569,Z2420,Z3610⟩,⟨Z801,Z1762,Z2645,Z3950⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,(R Z1124 u94 94),Z2052,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u74 Z487 74),(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3317⟩,⟨(R u7 Z714 7),Z1591,Z2465,Z3701⟩,⟨Z881,(R (R Z1840 u44 44) u164 164),(R u120 (R u84 Z2692 84) 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1889 101),Z2786⟩,⟨⟨(R u7 Z337 7),Z4115,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1172 71),Z2117,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z535,Z1393,(R u62 Z2349 62),Z3424⟩,⟨Z761,(R Z1656 u94 94),Z2541,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4038,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1220 84),Z2214,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R Z597 u92 92),Z1555,Z2392,Z3505⟩,⟨Z785,(R Z1737 u33 33),Z2594,Z3928⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,Z1089,(R u101 (R u71 Z1988 71) 101),(R u120 Z2906 120)⟩,⟨(R u74 Z473 74),(R u57 Z1251 57),Z2267,Z3257⟩,⟨Z652,Z1577,Z2432,Z3635⟩,⟨Z805,(R (R Z1787 u3 3) u33 33),Z2650,Z3954⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1129,(R u120 Z2056 120),(R u121 Z2938 121)⟩,⟨Z496,Z1353,(R u101 Z2317 101),Z3322⟩,⟨(R u7 Z723 7),Z1597,Z2482,Z3746⟩,⟨(R Z885 u20 20),Z1845,(R u37 Z2710 37),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z952 84),(R u101 Z1895 101),Z2798⟩,⟨⟨(R u7 Z342 7),Z4119,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z546,(R (R Z1472 u30 30) u157 157),Z2362,Z3445⟩,⟨Z769,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,Z1025,(R u101 Z1936 101),Z2858⟩,⟨⟨(R u1 Z401 1),Z4147,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1224 120),Z2220,Z3227⟩,⟨Z618,Z1559,Z2406,Z3524⟩,⟨Z791,Z1752,(R (R Z2618 u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4066,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1102 u30 30) u150 150),Z2011,(R u120 Z2910 120)⟩,⟨(R u74 Z479 74),(R u121 Z1271 121),(R Z2275 u124 124),Z3261⟩,⟨Z682,Z1582,Z2439,Z3661⟩,⟨(R u1 Z823 1),Z1813,Z2676,Z3962⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4092,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨Z503,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,Z3327⟩,⟨(R u71 Z736 71),Z1606,Z2486,Z3753⟩,⟨(R u84 Z903 84),Z1865,(R u101 Z2742 101),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4026,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u84 Z999 84),(R u101 Z1901 101),Z2821⟩,⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1205 u20 20) u56 56),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z1494 u94 94),Z2373,Z3472⟩,⟨Z773,Z1723,Z2577,Z3910⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4049,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1051,(R u101 Z1940 101),(R u120 Z2892 120)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4157,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u120 Z1228 120),Z2251,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z628,Z1564,Z2412,Z3548⟩,⟨Z797,Z1757,Z2641,Z3945⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,Z1109,(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨(R u74 Z483 74),Z1288,(R u37 Z2284 37),(R u120 Z3299 120)⟩,⟨Z705,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z864,Z1819,(R u84 Z2683 84),Z3967⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4104,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨(R Z519 u3 3),Z1381,Z2336,Z3375⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3810⟩,⟨Z907,Z1869,(R u62 Z2758 62),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u37 Z1880 37),(R Z2776 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4109,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨Z529,(R Z1390 u92 92),(R u62 Z2345 62),Z3386⟩,⟨Z754,(R (R Z1653 u92 92) u94 94),(R u121 Z2519 121),Z3824⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4034,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1908 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z367 71),Z4134,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z579,Z1499,Z2385,Z3496⟩,⟨Z778,Z1729,(R Z2591 u122 122),Z3922⟩⟩,⟨⟨⟨Z182,Z4055,Z182,Z182⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R u120 Z2902 120)⟩,⟨(R u74 Z469 74),(R u57 Z1245 57),Z2260,Z3251⟩,⟨Z644,Z1571,Z2424,Z3612⟩,⟨Z802,Z1763,Z2646,Z3951⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4078,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,(R u120 Z2053 120),(R u121 Z2935 121)⟩,⟨(R u74 Z488 74),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3318⟩,⟨(R u7 Z716 7),Z1592,Z2468,Z3703⟩,⟨Z882,(R (R Z1842 u44 44) u164 164),Z2700,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z538,Z1447,Z2351,Z3425⟩,⟨Z764,(R Z1657 u92 92),Z2548,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4039,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,(R u120 (R u84 Z1221 84) 120),Z2217,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z599,Z1556,Z2394,Z3506⟩,⟨Z787,Z1749,Z2613,Z3930⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4059,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z1997 71) 101),(R u120 Z2907 120)⟩,⟨(R u74 Z476 74),(R u57 Z1253 57),(R Z2270 u124 124),Z3258⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1579,Z2434,Z3641⟩,⟨Z806,(R (R Z1788 u3 3) u33 33),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4086,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1132 7),(R u120 Z2057 120),(R u121 Z2939 121)⟩,⟨Z497,Z1355,(R u101 Z2322 101),Z3323⟩,⟨(R u7 Z725 7),Z1598,Z2483,Z3749⟩,⟨(R Z887 u20 20),Z1854,(R u37 Z2712 37),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,Z961,(R u101 Z1896 101),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z343 7),Z4120,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,(R u74 Z2152 74),(R u57 Z3118 57)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1487,Z2366,Z3446⟩,⟨Z770,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨Z152,Z4043,Z152,Z152⟩,(R Z1046 u5 5),(R u101 Z1937 101),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z402 1),Z4148,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1225 84),Z2221,Z3231⟩,⟨(R Z621 u5 5),Z1560,Z2408,Z3525⟩,⟨Z794,Z1753,(R (R Z2619 u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4067,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1103,Z2022,(R u120 Z2911 120)⟩,⟨(R u74 Z480 74),(R u121 Z1274 121),Z2276,Z3262⟩,⟨(R u74 Z685 74),Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u1 Z825 1),Z1814,(R u84 Z2677 84),Z3963⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1143 7),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 Z2332 62),Z3328⟩,⟨(R u71 Z739 71),Z1614,Z2487,Z3754⟩,⟨(R u84 Z904 84),Z1866,(R u101 Z2746 101),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1000 84),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R u71 Z362 71),Z4130,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1206 u56 56),Z2170,(R u121 Z3149 121)⟩,⟨(R u74 Z573 74),(R Z1495 u94 94),(R Z2376 u126 126),Z3475⟩,⟨Z774,Z1724,Z2586,Z3914⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4050,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1058,(R u101 Z1941 101),(R u120 Z2894 120)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4161,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1235,Z2253,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z631,Z1565,Z2414,Z3550⟩,⟨Z798,Z1758,Z2642,Z3947⟩⟩,⟨⟨⟨Z288,Z4071,Z288,Z288⟩,Z1112,Z2048,(R u57 Z2926 57)⟩,⟨(R u74 Z484 74),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),Z3300⟩,⟨(R u7 Z707 7),Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z869,Z1822,(R u120 Z2685 120),Z3968⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4105,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),(R Z2086 u33 33),(R u121 Z3037 121)⟩,⟨Z522,Z1384,(R u62 Z2339 62),Z3380⟩,⟨(R u71 Z746 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3813⟩,⟨Z908,Z1870,(R u62 Z2762 62),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
