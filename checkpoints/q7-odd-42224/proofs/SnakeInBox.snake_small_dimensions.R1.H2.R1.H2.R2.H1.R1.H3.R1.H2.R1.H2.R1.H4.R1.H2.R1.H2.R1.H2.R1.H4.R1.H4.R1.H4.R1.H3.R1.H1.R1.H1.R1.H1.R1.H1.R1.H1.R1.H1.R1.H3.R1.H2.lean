import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1795488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522841) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 13087752250) (lf 1318945) (lf 1318945)) (lf 175926223028272) (lf 1585320401323032608)) (node (node (lf 253959) (lf 3211601) (lf 253959) (lf 253959)) (node (lf 15637815463) (lf 15436734566) (lf 15637815463) (lf 15637815463)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1369121227842879504) (lf 14430150867) (lf 16175194349)) (node (node (lf 972865490711134356) (lf 139648178307096) (lf 972865490711134356) (lf 972865490711134356)) (lf 7010609527555859234970) (lf 6107586587) (lf 1139548160517701820))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910173) (lf 13893107776) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 15369789603)) (node (node (lf 1140957193) (lf 3539287) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 1679437) (lf 15906726115)) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 121510599237829) (lf 2023603)) (node (node (lf 102815008776339) (lf 16107405340) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138589) (lf 68725987057749) (lf 2072817))) (node (node (node (lf 319495) (lf 3424567) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (lf 125908377182341) (lf 129757943210210)) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577771) (lf 16913399932) (lf 130304007577771) (lf 130304007577771)) (lf 15906611405) (lf 139104396091627)) (node (node (lf 84023517546408279781031942) (lf 14362001415) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824083) (lf 119311441649815) (lf 16577781943)) (node (node (lf 103914654638229) (lf 102266661453876) (lf 103914654638229) (lf 103914654638229)) (lf 35738356211743) (lf 121510330736797) (lf 3416479))) (node (node (node (lf 13490069641) (lf 3473729) (lf 13490069641) (lf 13490069641)) (node (lf 55528357404677) (lf 117661166649416) (lf 55528357404677) (lf 55528357404677)) (lf 44535120453641) (lf 9076870068535266394278)) (node (node (lf 15944596496403) (lf 3342703) (lf 15944596496403) (lf 15944596496403)) (lf 7449468971) (lf 53331750363153) (lf 9298240007368016167084)) (node (node (lf 18143619768329) (lf 98966247473176) (lf 18143619768329) (lf 18143619768329)) (lf 1396149973036613654) (lf 15101272277) (lf 16980599019)) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (lf 106115691372719) (lf 69825364418591) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 116560715481146) (lf 53330676293663) (lf 53330676293663)) (lf 175926222913568) (lf 15101304993)) (node (node (lf 9961593105864873607174) (lf 3277139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127555161342088) (lf 16913129596) (lf 127555161342088) (lf 127555161342088)) (lf 876635) (lf 15638241481)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 12953460911) (lf 14430134419) (lf 16174948529)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (lf 9224218816401005428890) (lf 16846135515) (lf 1720444884832075838))) (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (node (lf 88521223381137) (lf 125357211287616) (lf 88521223381137) (lf 88521223381137)) (lf 55530236715013) (lf 8634112179769926238370)) (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (node (lf 1053944579064422562) (lf 125359358771296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436448781) (lf 16040943787)) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 990910679573217476) (lf 1859795)) (node (node (lf 981886983952621714) (lf 100067101294636) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 68725987057693) (lf 1974465))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 15302418532) (lf 2886000675) (lf 2886000675)) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (lf 130304812916909) (lf 1695823) (lf 139104127639725)) (node (node (lf 100615985504407) (lf 15301640199) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 16577798361)) (node (node (lf 6936696433977169445004) (lf 109963242962996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638576148527) (lf 9298167940976811344028) (lf 3522821))) (node (node (node (lf 24740152582149) (lf 3227973) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239724199971) (lf 16107765832) (lf 30239724199971) (lf 30239724199971)) (lf 57729796874249) (lf 9076870067985174806694)) (node (node (lf 46731190509587) (lf 3424627) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 123709085524113) (lf 1957999)) (node (node (lf 1261021641035644936) (lf 10201096216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015642742935) (lf 14564368537) (lf 17114816699)) (node (node (lf 6375858207) (lf 12214460470) (lf 6375858207) (lf 6375858207)) (lf 140200551866551) (lf 105785658223678075989245982) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 53328528777233) (lf 126456320278586) (lf 53328528777233) (lf 53328528777233)) (lf 565315) (lf 6913040483)) (node (node (lf 1695889) (lf 3473749) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (lf 1794253) (lf 1925227)) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (lf 16174686381) (lf 51132995624981) (lf 1007667)) (node (node (lf 50029859659795) (lf 109961632350236) (lf 50029859659795) (lf 50029859659795)) (lf 106115557187741) (lf 9224371956933029675162) (lf 17114718399))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938193) (lf 139650862661696) (lf 123705863938193) (lf 123705863938193)) (lf 97926681115943859833552900) (lf 57731139018789)) (node (node (lf 5436219409) (lf 3375457) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (lf 7315628109) (lf 1941613)) (node (node (lf 30238650343447) (lf 1597447) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 990910679573102740) (lf 2089207)) (node (node (lf 10477894764999764770828) (lf 116559775957036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9298023808194401632412) (lf 105180088500219139439820828) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3211583) (lf 40133852274697) (lf 40133852274697)) (node (lf 11476983971) (lf 1966275) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 13208364209916567371846)) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486540) (lf 909391) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 1966087) (lf 118209782145171) (lf 118209782145171)) (lf 103366241173652) (lf 119311441764553) (lf 8523849851)) (node (node (lf 8117414155484147122316) (lf 117659824472116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216705567) (lf 53332690034775) (lf 3227913))) (node (node (node (lf 9887797121270329483268) (lf 3457353) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10847144907794593103878) (lf 14228774996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12101532530700077023240) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 1728595) (lf 13503516619794991923246)) (node (node (lf 119307280507029) (lf 13892780056) (lf 119307280507029) (lf 119307280507029)) (lf 1107986125593821334) (lf 14564270233) (lf 2072701)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 9371954918371161129118) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 12885450816) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 6913024035)) (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 1794243) (lf 7449960491)) (node (node (lf 117108257235077) (lf 10469212167) (lf 117108257235077) (lf 117108257235077)) (lf 16174817457) (lf 12544200348022960848916) (lf 1666398938913718322)) (node (node (lf 102815008792731) (lf 117658213859356) (lf 102815008792731) (lf 102815008792731)) (lf 103916399599773) (lf 53332555816989) (lf 2089201))) (node (node (node (lf 882786900221427845) (lf 3506485) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8265006124671624773784) (lf 1695939) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 117111478853765) (lf 13134550210374361710628)) (node (node (lf 10805715081) (lf 3490145) (lf 10805715081) (lf 10805715081)) (node (lf 11068532859376786292772) (lf 139653278580836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 15906513101) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 1695751) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 1540282755446358086) (lf 17114783975)) (node (node (lf 88521223397525) (lf 16107536428) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244527) (lf 139103053766813) (lf 3260675))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528357404707) (lf 17047249022) (lf 55528357404707) (lf 55528357404707)) (lf 1646665) (lf 13208364209366475784230)) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (lf 3288719403) (lf 1958095) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 17046683655) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 123709622509721) (lf 8523833451)) (node (node (lf 2214846487) (lf 16107601972) (lf 2214846487) (lf 2214846487)) (lf 96114251522628260181950494) (lf 53332690001951) (lf 3162383))) (node (node (node (lf 112711552966797) (lf 3260747) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515811) (lf 15034081376) (lf 15503515811) (lf 15503515811)) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 29139004465157) (lf 3375485) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 6107619411) (lf 140203907735783)) (node (node (lf 88520954912905) (lf 125354526933016) (lf 88520954912905) (lf 88520954912905)) (lf 11585104751532957909034) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 9371810785588483047582) (lf 53332690051105) (lf 3408153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749213) (lf 109963645616186) (lf 35736342749213) (lf 35736342749213)) (lf 175926223028256) (lf 15101321437)) (node (node (lf 385055) (lf 3244369) (lf 385055) (lf 385055)) (node (lf 15637733513) (lf 1966159) (lf 15637733513) (lf 15637733513)) (lf 647245) (lf 16175145189)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702701) (lf 14698586323) (lf 16175194289)) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (lf 9224227824150620029098) (lf 104576584825608357357961242) (lf 2089087))) (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 15772475619)) (node (node (lf 3288473613) (lf 3490139) (lf 3288473613) (lf 3288473613)) (node (lf 1053937981860438178) (lf 16107880534) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448837) (lf 16846266603)) (node (node (lf 117110136283269) (lf 12080701492) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 121510599237781) (lf 2056419)) (node (node (lf 120409073901723) (lf 138548935098396) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472885) (lf 53332555767837) (lf 2072801))) (node (node (node (lf 581639) (lf 3473719) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 15033172035) (lf 2617548835) (lf 2617548835)) (lf 8412670172896167502018) (lf 127558718603460)) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059277) (lf 17047617662) (lf 103915460059277) (lf 103915460059277)) (lf 14832738445) (lf 132507057873069)) (node (node (lf 87421443301523) (lf 14362402902) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 121506840682637) (lf 105565196386356) (lf 121506840682637) (lf 121506840682637)) (lf 69823350956087) (lf 139103053717661) (lf 3449251))) (node (node (node (lf 13490135177) (lf 3506497) (lf 13490135177) (lf 13490135177)) (node (lf 55528894275589) (lf 123158724870216) (lf 55528894275589) (lf 55528894275589)) (lf 57729796874309) (lf 8781695141208057757862)) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 12396576851988690042896) (lf 9298240007368015970476)) (node (node (lf 10330320810210796666888) (lf 100065759117336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 123709622493337) (lf 16980598971)) (node (node (lf 6375596059) (lf 12214362166) (lf 6375596059) (lf 6375596059)) (lf 106115691372703) (lf 105784551419033653416149022) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 117660227125306) (lf 35736342732825) (lf 35736342732825)) (lf 12953575601) (lf 15101206689)) (node (node (lf 1187975) (lf 3375445) (lf 1187975) (lf 1187975)) (node (lf 15570616456) (lf 17046683727) (lf 15570616456) (lf 15570616456)) (lf 12175328519692063703106) (lf 16175145161)) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (lf 16174686383) (lf 14698569875) (lf 8892402629997261095088)) (node (node (lf 17044376608787) (lf 105563585773596) (lf 17044376608787) (lf 17044376608787)) (lf 9224227823600260169882) (lf 14832853147) (lf 1720444884831944766))) (node (node (node (lf 78582687194285503361908741) (lf 3244337) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677893785) (lf 126456722931776) (lf 106113677893785) (lf 106113677893785)) (lf 55531042086981) (lf 1876069)) (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (lf 6241755205) (lf 15772442795)) (node (node (lf 17044108140563) (lf 12483354682) (lf 17044108140563) (lf 17044108140563)) (lf 3691405347) (lf 990910679573217428) (lf 1859763)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 68725718556749) (lf 1843393))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 15435874371) (lf 6644097059) (lf 6644097059)) (lf 8412670172895966150788) (lf 61029942616103)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 846773498580123788) (lf 663631) (lf 139104396091621)) (node (node (lf 118208171548823) (lf 15301927012) (lf 118208171548823) (lf 118208171548823)) (lf 1387137825643986964) (lf 9076798002144061472918) (lf 1908953)) (node (node (lf 8117288054694580748428) (lf 12080242740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638576148511) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3375433) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540137507) (lf 138551887888456) (lf 56628540137507) (lf 56628540137507)) (lf 12101532530700077023300) (lf 1908841)) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 8855446076609906966728) (lf 69826438324327)) (node (node (lf 1261025489527685128) (lf 13087473688) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855784546461073558) (lf 15101272265) (lf 16846250171)) (node (node (lf 86441664369572614550798358) (lf 13893025846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866543) (lf 140202699612375) (lf 3195157)))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 16107651130) (lf 53330676293661) (lf 53330676293661)) (lf 581699) (lf 7181475939)) (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 125358553464916) (lf 32438613270563) (lf 32438613270563)) (lf 1925325) (lf 7449976939)) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 1531274456545771588) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 10469629980) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665325) (lf 1810525) (lf 17114587327))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454621) (lf 13422362691) (lf 123708011454621) (lf 123708011454621)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 9731940489) (lf 3408225) (lf 9731940489) (lf 9731940489)) (node (lf 59926672416805) (lf 126459138850916) (lf 59926672416805) (lf 59926672416805)) (lf 7315496973) (lf 68726792478821)) (node (node (lf 47830836387863) (lf 1597575) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 1761367) (lf 2023655)) (node (node (lf 10478164982626875818004) (lf 117659287601196) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9298023808193998979228) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 9740205138888510980100) (lf 3244351) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235113123) (lf 16912449603) (lf 15235113123) (lf 15235113123)) (lf 7896134315035445444742) (lf 13208364209916567371814)) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (lf 1062952877763674252) (lf 1712335) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 1966215) (lf 118209782210711) (lf 118209782210711)) (lf 12148162708) (lf 14564384981) (lf 8389615723)) (node (node (lf 8117414157133615890572) (lf 123157382692916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672815) (lf 69825498701915) (lf 3326217))) (node (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 10847144912193109417990) (lf 14362001487) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12101532530700077006856) (lf 15638257893)) (node (node (lf 29138736029701) (lf 3449251) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 5839167571) (lf 13503584176538449985582)) (node (node (lf 88520954929289) (lf 116558433779736) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220062870) (lf 8265118743802991411352) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751548590) (lf 9371954918370892693662) (lf 3277079)))) (node (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 53330676293649) (lf 13087801408) (lf 53330676293649) (lf 53330676293649)) (lf 1630403) (lf 7181459491)) (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 1925315) (lf 7181459499)) (node (node (lf 117110136316053) (lf 10470088732) (lf 117110136316053) (lf 117110136316053)) (lf 16174686353) (lf 1531274456545656852) (lf 2056439)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021037) (lf 68725718605909) (lf 2089185))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773776) (lf 14227767363) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125907571875973) (lf 13134568224772871192612)) (node (node (lf 11879456905) (lf 3514795) (lf 11879456905) (lf 11879456905)) (node (lf 11068532859376786292748) (lf 16108011622) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14832738501) (lf 68726792233005)) (node (node (lf 47832447049751) (lf 1695879) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 1540282755446358038) (lf 17114783959)) (node (node (lf 88521223397517) (lf 138550008840236) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244511) (lf 123709890928845) (lf 3285391))) (node (node (node (lf 13490004101) (lf 3375425) (lf 13490004101) (lf 13490004101)) (node (lf 55528894275619) (lf 13422420040) (lf 55528894275619) (lf 55528894275619)) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 14161240211) (lf 3211631) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 1712209) (lf 130307497500845)) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (lf 1396149973036711974) (lf 14564384969) (lf 8523833435)) (node (node (lf 4228128799) (lf 138550545711156) (lf 4228128799) (lf 4228128799)) (lf 106115691405495) (lf 69825498701855) (lf 3211535))) (node (node (node (lf 918828891648401540) (lf 3293515) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282355879) (lf 15301640271) (lf 12282355879) (lf 12282355879)) (lf 8560226109437932765320) (lf 1908967)) (node (node (lf 46731190509573) (lf 3391869) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 119307280490633) (lf 126454038577176) (lf 119307280490633) (lf 119307280490633)) (lf 11585104751532957909018) (lf 6241869851) (lf 208915598770268)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 1585320401457348688) (lf 3424537))))) (node (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 12482895930) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047604256) (lf 123710025212065)) (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (node (lf 11812520072) (lf 1966287) (lf 11812520072) (lf 11812520072)) (lf 745551) (lf 15638241481)) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 14295916691) (lf 16175177937)) (node (node (lf 972865490711134344) (lf 98966515908636) (lf 972865490711134344) (lf 972865490711134344)) (lf 9224227824150620029082) (lf 14967087323) (lf 69826438225983))) (node (node (node (lf 2483200005) (lf 3522861) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 55530505183301) (lf 15504007331)) (node (node (lf 5435957261) (lf 3277149) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6241787981) (lf 15906726059)) (node (node (lf 7822122132367603810436) (lf 12214255623) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 119311307415701) (lf 2056403)) (node (node (lf 120409073868947) (lf 139648446742556) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472861) (lf 68725987057741) (lf 2072769))) (node (node (node (lf 1122439) (lf 3506487) (lf 1122439) (lf 1122439)) (node (lf 2885984291) (lf 15033983072) (lf 2885984291) (lf 2885984291)) (lf 7822338331541218279556) (lf 129757741859012)) (node (node (lf 7674638256168252833928) (lf 3457381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304812884139) (lf 139654889193596) (lf 130304812884139) (lf 130304812884139)) (lf 15906480269) (lf 139104127639781)) (node (node (lf 100615582834835) (lf 15033171975) (lf 100615582834835) (lf 100615582834835)) (lf 169328347856932) (lf 8191327264458147414166) (lf 2023657)) (node (node (lf 121508719763613) (lf 12080144436) (lf 121508719763613) (lf 121508719763613)) (lf 69823350956079) (lf 139103053652125) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10773348923200854310916) (lf 125357748158536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 44535120437257) (lf 9076843046387410583718)) (node (node (lf 46730922074131) (lf 3359091) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 12396644407632502292496) (lf 9298226494919463764140)) (node (node (lf 10330320810210796666888) (lf 102264782405656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642841255) (lf 14564368585) (lf 17114816747)) (node (node (lf 4228112407) (lf 13087719478) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 105785658228184424664121374) (lf 3358995)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (lf 12953559201) (lf 8302034753247350751392)) (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (node (lf 127555161342088) (lf 17047347326) (lf 127555161342088) (lf 127555161342088)) (lf 1695949) (lf 1974505)) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 8043744303020015894674) (lf 1007715)) (node (node (lf 32437673631771) (lf 10469531676) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 14967070931) (lf 1720444884026638398))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 123705863938201) (lf 16107700288) (lf 123705863938201) (lf 123705863938201)) (lf 46734412128261) (lf 59930430971973)) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (node (lf 59926672416811) (lf 16107962464) (lf 59926672416811) (lf 59926672416811)) (lf 7315497029) (lf 16846250155)) (node (node (lf 30238247673875) (lf 12885426183) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 972894631594852500) (lf 1728691)) (node (node (lf 51129237069845) (lf 13087637548) (lf 51129237069845) (lf 51129237069845)) (lf 139100905906333) (lf 68725718556701) (lf 16175079617))) (node (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (node (lf 6644129827) (lf 15436636262) (lf 6644129827) (lf 6644129827)) (lf 1630279) (lf 61029808365607)) (node (node (lf 3422724115) (lf 3408231) (lf 3422724115) (lf 3422724115)) (lf 1062952877965025450) (lf 647239) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 15435874311) (lf 118209782161559) (lf 118209782161559)) (lf 169328347742228) (lf 9076798001593970114710) (lf 16510681304)) (node (node (lf 8117414157133615939732) (lf 13893009460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705591) (lf 9298167940976408625308) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 3408201) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628540203047) (lf 139651399532616) (lf 56628540203047) (lf 56628540203047)) (lf 12101424440460528091144) (lf 57731273498697)) (node (node (lf 15944596496389) (lf 3506547) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 8265082710607389065360) (lf 69826438324271)) (node (node (lf 1261025489527668744) (lf 109961363914776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1107989974220161190) (lf 123709622395033) (lf 16846119099)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 140202699579551) (lf 3277077)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 35736342700049) (lf 138550948364346) (lf 35736342700049) (lf 35736342700049)) (lf 680003) (lf 6778806307)) (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (node (lf 58826892337187) (lf 126458065109076) (lf 58826892337187) (lf 58826892337187)) (lf 1794255) (lf 7315742819)) (node (node (lf 117108525703317) (lf 10200743943) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 1531274456545771540) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 13892812828) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665309) (lf 53332555817045) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3424565) (lf 13221601413) (lf 13221601413)) (node (lf 106113677861009) (lf 13423370312) (lf 106113677861009) (lf 106113677861009)) (lf 125907840344261) (lf 13134568226422340206660)) (node (node (lf 10805715085) (lf 3440993) (lf 10805715085) (lf 10805715085)) (node (lf 59926672416781) (lf 16107995236) (lf 59926672416781) (lf 59926672416781)) (lf 14027432133) (lf 68726792478765)) (node (node (lf 47832447000599) (lf 13422362631) (lf 47832447000599) (lf 47832447000599)) (lf 12148170915) (lf 52232641470535) (lf 2023639)) (node (node (lf 10478164982626875817996) (lf 123156845821996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1564735) (lf 139103053766869) (lf 3227907))) (node (node (node (lf 9731907717) (lf 3277119) (lf 9731907717) (lf 9731907717)) (node (lf 1017911383730471075) (lf 16913031292) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 8486430125394151096454) (lf 13208337187768711561254)) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (lf 1062952877965025420) (lf 1695943) (lf 132507057627309)) (node (node (lf 6715326495144419672198) (lf 16912449543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241173652) (lf 119311441764505) (lf 8389615707)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 53332690034719) (lf 3178765))) (node (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419427) (lf 14362992726) (lf 11745419427) (lf 11745419427)) (lf 119310502125705) (lf 16175145191)) (node (node (lf 46730922074117) (lf 3187075) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 6107603027) (lf 13503584176538181550126)) (node (node (lf 119307817394327) (lf 117657945423896) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 1794139) (lf 208915598884972)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751548574) (lf 1843297) (lf 3326231)))) (node (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 109964048269376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1728707) (lf 15504023779)) (node (node (lf 927837191354318982) (lf 3473751) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 123159664394326) (lf 129205167038635) (lf 129205167038635)) (lf 1925339) (lf 109412288176133265261609002)) (node (node (lf 99516339626117) (lf 11543085063) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320592) (lf 121510599237843) (lf 2023651)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021021) (lf 68725718605853) (lf 2089153))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (node (lf 8265006124671624741008) (lf 14228676692) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 14026940553) (lf 3539297) (lf 14026940553) (lf 14026940553)) (node (lf 11068532857727317475340) (lf 138553901154406) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 84022336846697872777953286) (lf 14227767303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388627) (lf 1540278906820018198) (lf 17114783927)) (node (node (lf 86322065875085) (lf 139649520484396) (lf 86322065875085) (lf 86322065875085)) (lf 69823350956091) (lf 123709890928797) (lf 3326211))) (node (node (node (lf 10268844169) (lf 3408193) (lf 10268844169) (lf 10268844169)) (node (lf 29140078338053) (lf 13893173320) (lf 29140078338053) (lf 29140078338053)) (lf 57729259987013) (lf 131407143526599)) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 53331750395977) (lf 139104127393965)) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036711958) (lf 119311441666201) (lf 8523833403)) (node (node (lf 6375612447) (lf 139650057355316) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 69825364451415) (lf 3244303))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (node (lf 15503646887) (lf 15302516836) (lf 15503646887) (lf 15503646887)) (lf 8560262138234951729288) (lf 15638257865)) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622125) (lf 6107586579) (lf 9372026984762365821102)) (node (node (lf 119307817394313) (lf 16107372568) (lf 119307817394313) (lf 119307817394313)) (lf 94905178124557991190806554) (lf 6376087635) (lf 16980484285)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (lf 35738356162593) (lf 1585320401457348640) (lf 3473689))))) (node (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 13893058618) (lf 53328528793625) (lf 53328528793625)) (lf 1441187619047604256) (lf 15101321377)) (node (node (lf 647215) (lf 3195219) (lf 647215) (lf 647215)) (node (lf 15570698406) (lf 16912449615) (lf 15570698406) (lf 15570698406)) (lf 876623) (lf 1908965)) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 14698602707) (lf 16175177905)) (node (node (lf 972865490711117960) (lf 100066027552796) (lf 972865490711117960) (lf 972865490711117960)) (lf 9224227824150619963546) (lf 14832853203) (lf 1720444884832075870))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (lf 55531042054213) (lf 15772442787)) (node (node (lf 2214731785) (lf 3211615) (lf 2214731785) (lf 2214731785)) (node (lf 1053944578930204834) (lf 139652339056726) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7315529805) (lf 16846282987)) (node (node (lf 7822230218758660702340) (lf 12214919222) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 121510330671253) (lf 2056371)) (node (node (lf 981871590655615122) (lf 98967589650476) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996946589) (lf 53332555702301) (lf 1974497))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 6644080675) (lf 15301640259) (lf 6644080675) (lf 6644080675)) (lf 8412634141899923931268) (lf 129757943210180)) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (lf 130303739125901) (lf 8707854109071898083468) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 15033491552) (lf 118207768879251) (lf 118207768879251)) (lf 169328347856916) (lf 9076798002144061571222) (lf 2023641)) (node (node (lf 121508719730829) (lf 13087703092) (lf 121508719730829) (lf 121508719730829)) (lf 69823350956063) (lf 9298167940976811344076) (lf 3514795))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 57729259970569) (lf 9076870068535266164902)) (node (node (lf 29139004465171) (lf 3391859) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 123709085556881) (lf 9298240007367613317292)) (node (node (lf 1261025489527685140) (lf 105563317338136) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 100617327796375) (lf 119311307448473) (lf 17114816731)) (node (node (lf 6375596055) (lf 109963377180726) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 105785658228184424395685918) (lf 3490067)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 35736342732817) (lf 125356808634426) (lf 35736342732817) (lf 35736342732817)) (lf 869299194305052832) (lf 1859683)) (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (node (lf 15570698376) (lf 117661971955796) (lf 15570698376) (lf 15570698376)) (lf 1679555) (lf 1908937)) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 1744981) (lf 1007699)) (node (node (lf 32437539397651) (lf 13087506460) (lf 32437539397651) (lf 32437539397651)) (lf 106115557187757) (lf 14967070875) (lf 17114816735))) (node (node (node (lf 10000343173) (lf 3326257) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 138551351017536) (lf 106113677893777) (lf 106113677893777)) (lf 55531042021381) (lf 59930430971941)) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (node (lf 59926403964965) (lf 138553498501216) (lf 59926403964965) (lf 59926403964965)) (lf 5167947789) (lf 9224444023324234498218)) (node (node (lf 47830433718291) (lf 12886007872) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 990909030104334484) (lf 1126035161941164210)) (node (node (lf 51129505521685) (lf 13892943916) (lf 51129505521685) (lf 51129505521685)) (lf 9298023808194401697964) (lf 68725718491165) (lf 1144052859925168320))) (node (node (node (lf 40133852209157) (lf 3522875) (lf 40133852209157) (lf 40133852209157)) (node (lf 87650737709102135901454371) (lf 1966147) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907596) (lf 778319) (lf 132507057823917)) (node (node (lf 100615985488019) (lf 15436144742) (lf 100615985488019) (lf 100615985488019)) (lf 12617949362) (lf 123709622509781) (lf 2056315)) (node (node (lf 8117414157133615939724) (lf 116560312827956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705583) (lf 1826911) (lf 3178761))) (node (node (node (lf 9887797112474236461060) (lf 3424585) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10846928735012479320070) (lf 14227767375) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12101532526851584983048) (lf 132506789404901)) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 84122774184073) (lf 10201194520) (lf 84122774184073) (lf 84122774184073)) (lf 1107989974220161174) (lf 15101272217) (lf 9372081034554964132026)) (node (node (lf 10805829783) (lf 117659958689846) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 8265145767599913156766) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3359011) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528744465) (lf 139650460008506) (lf 53328528744465) (lf 53328528744465)) (lf 811075) (lf 7181492323)) (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 16107864148) (lf 58827831877675) (lf 58827831877675)) (lf 1925327) (lf 7315742763)) (node (node (lf 99516071190661) (lf 10201653272) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 1531270608053633044) (lf 679987)) (node (node (lf 87421711769747) (lf 116558702215196) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 68725987057755) (lf 2089213))) (node (node (node (lf 13221666949) (lf 3473717) (lf 13221666949) (lf 13221666949)) (node (lf 123705863905425) (lf 1695811) (lf 123705863905425) (lf 123705863905425)) (lf 125908377215173) (lf 13134568226422340206628)) (node (node (lf 11879456909) (lf 3473761) (lf 11879456909) (lf 11879456909)) (node (lf 11068262641749675245580) (lf 138553766936676) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14832771277) (lf 68726792429645)) (node (node (lf 47830836371475) (lf 13422878792) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 52232641470487) (lf 2023607)) (node (node (lf 10478164982626875768844) (lf 126455380754476) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356244535) (lf 121510733455517) (lf 3252619))) (node (node (node (lf 10268778629) (lf 3326271) (lf 10268778629) (lf 10268778629)) (node (lf 29140078338083) (lf 17046683715) (lf 29140078338083) (lf 29140078338083)) (lf 8486466157489704943750) (lf 13208364209916567142438)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1827023) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 16912539772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617949332) (lf 15101272279) (lf 8389615675)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (lf 96111964126363120197550110) (lf 69825498701911) (lf 3195149))) (node (node (node (lf 95118293049477) (lf 3244363) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282290339) (lf 15033172047) (lf 12282290339) (lf 12282290339)) (lf 119310502109321) (lf 16175145191)) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 5704933395) (lf 132507192090855)) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 6376104027) (lf 208915598884956)) (node (node (lf 12819095707) (lf 16107618358) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751483038) (lf 53332690051153) (lf 3375385)))) (node (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 12885549120) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 15772459235)) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 125358687682646) (lf 102816082649251) (lf 102816082649251)) (lf 1053962173398220994) (lf 16040960235)) (node (node (lf 117108525670533) (lf 11543830572) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 119311307530437) (lf 2023635)) (node (node (lf 120409073885339) (lf 126454307012636) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138605) (lf 53332555767885) (lf 17114734817))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (node (lf 8265006124671490523280) (lf 14362001475) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 117111747289221) (lf 1062977070778040516)) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511147) (lf 139653412798566) (lf 103915728511147) (lf 103915728511147)) (lf 13758931085) (lf 132507057873125)) (node (node (lf 84023517438318590189256710) (lf 14228185172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 1540282755446259734) (lf 16577781975)) (node (node (lf 121506572230805) (lf 100067638165556) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211759) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3440961) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 53331750395921) (lf 9298240007368016167116)) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (lf 1396146124410372118) (lf 14564384921) (lf 8255266875)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 52232909938719) (lf 3260687))) (node (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 15435874383) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560262142083443769480) (lf 16175145189)) (node (node (lf 46732801122309) (lf 3441021) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605713) (lf 102157552558725185994768402) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 138548666662936) (lf 720660063086346376) (lf 720660063086346376)) (lf 105016045559979) (lf 6376087579) (lf 16980353213)) (node (node (lf 14966841503) (lf 12482797626) (lf 14966841503) (lf 14966841503)) (lf 1441187619047604256) (lf 1585320401457250336) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p1795488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146a642c2190805320e3d08ac2990313cc5534c7f82ce31f6094836e98f705441b84c7981ee145a63bc14d06dd05ce0b982848c8b191455c48a584ee0db243cc8a50f77122c3dd887898eb01e416a4c7385da09441544c718c822ae2637c1f503512bd645d87fe87ff0dc41b68129076a059c1ff87c595ea1fea3e1c835106e1f0c3e288ff118a1de4386863698db0e6c14e82d298d7314c14586410c8612f401884449643089c5904c69829a0dc2633c03f00820d7a632c7510bae1684631c78b180b30143bb4c618c6e1c343ba4c5f84322da43ba4c5d81ee0d3262dc909112d316619c83db0709315e06a858b034d31561c68b8e90ab02241ec87df11ba21523f4c6870515040e00181030f6223d43f44c538882190a628c6f70c46197a627c201080531361e1840098972c2c61e4907920e24244184c4995ee23e2353c6a70e5d311e185809c988b04642964c438c4a09e43324c4186ba0d6c09c826d04d62bc261fc8f70f6519f622b867d08a530f63a88774847f23cc47f42398472023411f4c3b8152029c20341f983f2163c2f84c3989e614ea61bc46f015611aa61ac0f7068e1c5c28b4c338eba0de2618c7110f152bb638687110c722bb41a24c2f8e361d32616c757076e1ddc57f8404985723fc447c8f3111d2f2e0f78bca98530f341ae4c278e221dda612c80f013a06641f38384901f0a644074c238c421902610c29b0701307e43a848a983b0e4c1c2480f87ca0e0a3e3c7c7101d306e198835087db0c8c1a543eb87d60fb404e4c1985360e2260bc3b507860e1460ac7630ed22b125e4c33903320f9c5e44bb987ba2ee2609c5d70f152fd60f68385071207c45fa4c1186060272607c73706dd30361f4836e981709ec1f2836a9813042c1a84c0782420d4a602cb4d11f1300e1ed836e98031a3c5fc4bff84f602725fdc56917f52ff6592851697f704540c14bf98e6e1d32166c29b05992fde1a0833f002d2fd6177809c97a7012c5e94bf38c3a18fa5f8c6d90c81202e47e880a97df2e441a64bed8d9619025f5c311051d2fa639e83f106dd2f9e13e828a97cb0ea41a74833869a1f063e0883297c72eac23e847f086a13ba5f0c10706a52f7e3b4838a97bb114439f85488f831f045ad4bdb8ea21ae43ba4bd98b5a2f5e3ab877697ab1c3c3bb4bd38e9a2f46399873508ad2f065e08ba2979f1d3438487330e6a120423f841908ad2f3638e86409797182c11d4b3f86e60dbc13b8b3e97930dbc38d8384978f22cc2ff490191c624025e2c4370c852f0e13b833b06e12f0623f847d086613ba5dfc419083611f25decaed0c712eee198834e97730f7c04e4bad84f62eb41f08bb78e420dca5dac27706760daa5d9c8bb12052ec61748baf83e202725d6c3e106d52eae26984d508fd20463e5881097530c2404e48c191fa23025d3c335069d2e963e088b30c012e8e23f847d096a112a5d0c7c311692e7e2d481b6973b13cc28b4b9b8e76151a5ccc7ef100723dc401482391fa208a5cbc337020e0d425aecb5d11192e565ca830d062228b25cac9ab063226e25c9c6850e992e46569885c971f0ccc1a74b8d92fa1e844bf4a3d947a005a5c5c50501b9230e47988c294032804495801697130c641464b878d120a2a5c2c64d0f11207e46e881e97071e1c5c0cb4d11612dfe395864296fb18843214b7b83f2069a5bcc16716ef20f448487f696eb022424587db11ee21d25b9c49d0b952dc61b6837103f6055a5b7c7290a3e190a5b6c40315f20d725b5c5bd0a552da657f840896cf17f45b2c863117322ec45c4b638ad21d325b0c5fd16bf23ec5aec8fd11652d6e42e840896b314042a44b57866e043c1a84b558f122cc65988906919f23cc4674b53888214ba423c7cb108d2d463438640969f168c10985fc969b24244834b4b919e23cc4864b4986620dba465c8cb0ca52d1e282872e968b187433986609687175c3e688970a752d062eb85fc967f0cf400b4b3d921a2106479884096770cc413e836d0cca199c31182f70df92ce629d8b37921a2cd6479889a9667140c3974b319212216a597c7cb10752cb62808542965705a4594c833164f23f43fc48e58d621dd2318c7190eee239448488f88c5b18b447f87c3106a223c1a286310a2518b63bb877b0e2218bc31683450a262c965848838964716b43bb4b21846e027258fc7cd09e22c764728718963713cc2d685149633022402987d911ea1f3a58bc12106a91f8e03a82d48f7f02243df87e2962b16a42fe4b1384be0d12588c25104fd2c3633f8b0c961f108428b4b0d8d9e1902319c6330ef52c2e56c88fe96131f1c4494b0786460d1a582c21916012c0e57f84029603100c3bb8aff90ba2bf647e88fa95f724244654af990b62bde484883c95eb23cc42f4af3836e06cc036818f031a2bc600180890f6623dc3ed47b780061ed63db87b495df18dc576c83715d7238c4624ae986460d12573c32106892b96190834690cb1f2c4324ae390ba2b8647e888c95bf000c24587b511e221da56ec0df06a52b6e42f8321068a2b663e188348f7b000c3df87bc95af1d5c3ba4ad5907a0d72569c8fd106508c604483010fb223d441342238462088c04e4ad18cee09f41464acf9406283c50484270a25126e24d8016959b04ec2ec83c10a761c5c1ae4acb8b3217442fe4ac9886e14a2563c721069d) (ReplayFast.packedGroup 6 0x1a0c68ec6bf1767187c320489391262ecc3bd4d1b8eee346638785129a2f13cc29e4d058d722ad2675c03105091a0630e865e8b9b1a0431f45c98b9a12442e44cbb80b60a2a60bc23f068d20d6495809c847f20d411f8776974b04a42e785468dff187430f86fe97430a6c1654b018536095256ac4f90ba214e247dc7510f151ec647a87b1000521a6478886891370b6c1ad48978402180241ec1290a791f4647887d08e7315c4347806309011be639c86f90cbd200639c86250e5d1f6e235853918b621aa3e1c5fd0b0f2e8444d440d839a07242c384c30b8d089e2a4854b0a0e17c20f6c1ed12b61f6c0f98a31044e277420683568c8b2e9447d422783e228c411089a5044a07bc1008981009a2b520f9c0b9005e05e403241ed8fb607c40f781f3012e02e4100804d12b62a340f68ab10446089c4d2898100ca00bc3228ad513b919161a98b3f063e1cb4198833313f6285c1db8645154e04d465c8b7702d519162ab854683db0fec3ed80b90402256c2fa87c300ca08e4017803103da27741a983570e5a0cc419981c5075627ec50b852f158a0edc54d85a10eae2c020f6c7c3130207c40f78201009a34146818a9b009a07c40f687db14da1f0c4c083fb0bea08e405c895b00ca00bc01881ef1a0a225c0f98645154e14043ffc5530a8d191602681f103da1f6c53687c313020fec2fa82390172256c032802f006207bc6828897005a002432289fb06de1cac396833906e614bc50b8267050609f42c985c30c862afc5628ab9089e2f5c3368cba8c8b07b40f88097040204d40b587f70ffe242445d883d10720d741db8a171002074429783990e521cb439289bd07162c4c15186a50c89200641c890310c608042c981c50b862b143bd8409068a1ac417d82b31001225e10087210e3e1c6c39987370e6a2afc4fd8aa7089e04d40b587f7121220f444b835d0a7a0edc2798a17153633ac1c247c3843e26940bc817d03e207bc3e18caf182e34566418ac4982f305c4ee8d050b521d3438f87350a562a9c54d80fd09e6344e1a38d11964a145260bcb3f0e991f0e65785f51a22015c0bc817d07f607b40f881ef0f861d343d787210ee21dfc60b47c382fa30bc2c98057043e05e41fd87db012e02e44ad8a59151a1e843e18d130982172c2e685870a5a1d3422387210e6e2cfc36789fb07660edc5fa8a168f8705f43d08ac502f21f6c5368707062226f43a6871d0e661cdc59f8641157e27ec4ee8ab90cda0c8412f86b90f862c4a688c593043e05f42fa87db012e02e41008ac30d1a1e846888d15158a0bec1888405137a217447e88fb0ef61ae455c8bcd0e993456546868d0f423444689cd15092612dc6894d158b9613b424e8d138e161bfc399874c9a231e8456285930d622c0c3bd4d0f884e2ae260bc95b14b2305c4fd836f176a1c7c06e8016982f0edc60b8a1699ff1d5c678c5a90eed21f643e848a8fb71f6c653ca3118431ea45614ad59a0a03bc68047db8fb602e402680630d1e1d1c4c0873713f61ccc38d872107f607b40f8809712b62a3456a83210652277450b8bf5071633741c98b1104720a1c3d3831c95ab1cd4553873713f604d438d871f0e42080456a89dd167e037c0b187f70ffe242445d883d10c60d7c204826705f60a1a59fc72106a52b5609a81ed03e208046818a9b19fe037c077852b134a07141c28ca7142d1f6e0f881ef12b6296402d87db167e27ea3edc04d0402018c4c081ef03e21f6c50b8c2113ba34140f983b71a1e33c456a4d0f9a0203dc54d4c218d1e2d244fd874d06520edc2ad8ad595aa100a3edc0630d1e0fec3ed82390ad61d323edc063130207bc0f8805b14b2256c5fb836f13f607b40f981d5040201344ac8a57151633744ee83211a062a6c6788aa7026a34040b580df01e6038c3fb87ff1716242445d8017107a218c1208cb90812000c1df87b311ee1f6c04482ff137a0e646104d0d8732285a685c74d0d161eba684c6b10ef5341e0b587c50811341618f8321181e27ea681c0f71a0333ec0b64cff82ca33ee67d87fe99fb03dc1a34cfb917620e41a34cf98aca1d3267bc565197933c62808cf099eb170c2954cf389c211c25d7c37106de0bcc5d74cf18a8e11d42a64cc5998a3352677c76b18b133b6198835299d707142974ce9826a27ea673c3530e5a14b2672c3a106ad338e38887150ef23386462863699bf1c8466ec395069d336e2b8868f19b3018c23e4cd78c2e186456f4cd58b421452669caf9197133463878514999f04c40968af0999b099c1b84c9d884e3272665c3a7069d33262798cc78a2a331644988bb12061dda661c7170a2933062e7854c98571de46158514997f156c65ec68f0e9932ee47d86110caa23f44664cb9826a0d7265bc6870c8532d62278654996709dc5b8490186260c1404e48c592022312658cbb30ffd1fee47987fa90030b544de47cb8f962002657c68d158532b63ed808899572ca40b64ca98652329e1db8b6d826a2db23e6c83d0f9a216c2014ca587562c5a56ac85b154e1f3409a8ad49947138c044887f11ea1f62650c6dd18e9327e09483b506dd21de43b848a964f082c201488d964e223264ec6110c69326e0a6854899331a3c64bc5710e9932562fc8166992703dc648c21902cd31be06b8c6e991f157c3a64c8d81fa3222645c427173932262d18c87884e)) (q (ReplayFast.packedGroup 6 0x19c430e8bd38c86190425e844497a31f140b64bcf8b52084c0d94bc183ea035c0ac4bbf873201d41654b3b948629dc4a28af08fbf099c3ef835e8fc70e643f14b1186720a6c13b82550e3a0dc41b6814907ca027402e830f0509050e0848145028605fc605805d01392966186840e94ab110436f82d494a30a6c6ac8014949b0d046a3801294930d0469b85c10336004c3b58384948b0c8449f834714832b4c41f4a3d8eda164239fc5450a8e1cfc22a4a398c3e1cba51ac33907d22f7a50dc341067e12624f2c325064e1eda4e3c4bf0a5d26b626084bd0a5d0c4e02a80c4860b0e3c1828313131d13fe2e985d710fa1eec27f87bd0c2a2c720d0c3411715050e1a085050286068406e498f977202744b5c1990701253e19f83889297061c0bf855502b1250e396852e927f0c841ae493786420d6a331c6630e3a199a0d2c1a5093124ce00988d69033106429742658f621edc40c88770d6e0992498ca21053a002c510829b053a004c471491f97c62efa48dc39917ed245e3458bce92131d0459d48fd8732309247bc09317e923d626a8bd2802f254c00b48ed928e23b2475c95711d523a648b88e891cf249c47348e3925e238a46ec92311b9235e49f8a3c91a3250c46b48bb929e2342456c91b1175228e4a588ac913f256c4514889923e227a42cc937111119f626a867c893f24ec24f403b8076216220dc04b083523ce17b8bc091e313545e848ef80922c4222bc4d508ad114e26a845288ab135422a48879276221a24fc933093d005600a849e8017002c24f40138026127a00bca51002d23b6522801691d7295400b48e992d6005a473c9e5002d238e50d801691bb271c00b48d79482005a468ca4d002d22ee4c78016915b292400b48a394b2005a44fc9ad002d222651a8016910f28e400b48599262005a24cc499002d106e20d8016883b107400b448f891e005a20cc419002d107e20f801690af216442b482f90b220ba410c8591041202642c88088feb21643fa47d390b21f4a245c8ad09150226456808880072374001481d91e220723f8c8f10fe11f7647b87dc90cf23dc60f47b391ee1eca3f5c8f70fd51f5e47b87d68f9323d43e441eb90ce07aa015c8670055209643388248fcb23cc3f2486f91e621ba3f0c8fd0fc1212e47e884a8b0722ec2c147d991761f6243dc8bb113d21ce45d887290e3238c468481791c621c234ec9090d39093e484824e81a32424068471991d61c62409c8ed0e311f9e47787188fcb23a438c47e191ce1c6234ec8d70d39160e451858289ff222427f47dd910e13fa245c87b0915093e40b824e83d7204c0f540d18fca03423ecc7e701a102263f080888f931f6404447b98fba0222015c7c90055000e3dc800297831e4434f87010df92efe5df8bc097ef12645fb4bcf97562f3a667c03f199d31ae0058c6a984b0ce4612487589a221d266bc41719ad2fd604c8bf497472efc5d14b19807a2c625e9c41b17a531b63648c6c8cfb106c33e480f8672203a605c33918152f2e0608bca98530ca46144d718d062faa5c3c063170d1bd626886f484df0104137413d807e04f2138c04104e109ce020827289ff105427f46f389a21bca271c4cb09c51bc626886f08bd3133c2f445e3899e178a2f2c4cf0bc910c6208843080a700f402944e5899613922f3c4cf0bcd050601f8140827f00fc09f46ff89b21bfa6b4c3e91ad12d2639b8b4897cb0cd45f24bd188362f42222c41908890196022806489db134c27644ef89a613ba275c4d309d5055e023815682b3011c0ac4155808e0552588c2ed16211bee26c86fa84ff012413f45f189ae17c2286c41d0a19110e20c8442888f106422344498832112237ec4d90df918a620f86288bdf135c2f745f389ae17ca22bc41b08ad114e20d845288ab106c22a41f3808a07ca62bc1bf18ad07e626b81f89adf33443bb4d6d84fa0a1a66cc4f3026a14ea228c45119b135ae3f98387870e022261fc003187e1fba60bc5ad182d35a639e87690f29359e09a835e9acb04d450547b38f66000a6b1c05505090be637482f89ac30dec427c867109d357e191875706f60d144188849921221225d8c0bf176130461878c109abb05441b74b1d92122c72183c315060e02726adc29b070535663b583829aaf108428947b5861e02721fac0ff0326000c3da880487e70fd404b83f290eb122c378887511ee236a6aac5470e5219826a9c057030935463a1815306dd330e66183469a9f011c024895b0e7a0dd26a2c14d0a8920d641a809d0672351241aca071069353639487250d5d352e19c83991a8d352619c8d478ed60a741c14d45808e01241b54d438bc217745ba4d4184ce0a3240ac815011134fe2fd845b0a7120563ec88f5102934f63678646982f03f460b4d3b853a0e022a5c3cd158515162a2871f0a951f7e0948180870f23743ef4381870e1c9c1c04d398bae23ea5fbc58b1a6e072403b8bf69a6f16242c583849a6b283450b85d7141534ce3a88321182d112e20c844a91972424465483b90ce20ec1a24d318ea21dda697c1470a8d34b635886469a5713cc28a4d298062190a693c4d909aa199a5ffc36f06da05245ff440d881a03725a1c27b06d908fe3a8823e87c72d0c47c43e187c60f8404e4d258092012c3334ba9862e2ea21f8c3ef07e20272691c14d03093486528849e9a3f) (ReplayFast.packedGroup 6 0x156c345874c9d9f38e44814e759cea22ca766c5570e993b0e7618ecb8f4e284a764cb4b0cad3b1e4fe8ec58f52284a761ce99142a3adc2b48a090abe15c45018ea91d7d3b06064813c9d7f282c2798a0d0b42285c69a87510eee23e447f890318b6223c75ec8b91a7e144a75dc14d19361514396879306dd3ae63b98b5f0bf53ade7598a129d6b161c29c4eb38e6e1a343a64eb18b2616a4295811513113abe19d8a009d5b1a1c3a648c5918a1dea755c5d70bb221525bec67f16f93aa63cc8a129d4f30f41e18b0299cf046c6734ea58506061272ece5d0a7d1b5e22286d709761e04751c7230c813a865bc893e9d3f15242a181fd01a6055273bce77190939fe422884110f6243473f4b6596ca17fa113c5450a92089c39681ff1aa13a7622b855b08a901be3e487d500dd3a6e33d874c9d331e845094b5d96ba144a666c31f19993a3e3ac8e8e9d2f13cc29c4e9595f621aa45bc8b708d53a4e09481849d2314042944e8f8eb62dd2746c6230e5d3a2e08c852d0062060a622c43918893a2609a8e8799721c5c29d4e858e6a282c50687310e6e285c69a89df026a0f0c7404e838e2618ea740cc8510b6316c5a68e7f8a761c3c6094e7d8bfe22c445e8c5b165e14e438b83469cf733ec0b34c958642325257ccaf9127d39e610980fd081239de5c883469c6f08641098965131215a471b4e7595c21452567cae1159d39ce32888d3119e21ec48685390e1e389264ac0f7192a33f2738c35f16ee05a2737c5a31cdb13cc28a853915c22262735c0f7148939a63468a12911b082c28a888d02cd399e58e88309ccb14ec6c781669cc70cd46594e61841a059a72fc6410c8e1c74292874c9cbb21ec46948b7902e22da729c35319ce0cdc19a8e529cb718743324e598252173c39f4e55941a154c72a4e578e5a14aa72acd350bf92fb63418bec9ca7110420c4e518782393e104840295c7086407b840315c63352726cb25068d340e10c8d029c97100c5c88dbe988f1cd42a98b2c97a303cc4198409003e2f42176c2ed188d392613183489c7b007c0108e3c9ab70cfc6ad4e478682066c1c24e139972384c66c4c4784a20a8a18dc31b188d39160278af09c870c841e1835c9c830ccc1c9834e9c7f2b4c5708c3490c321c44304c038672300a71ecbfd06911f5e0d981b703c201c43eb8cac9c7720e471ccaf51172059c5d285fc9c6f0454295484390e2210a71ac037088d38ce27c84fb15bd177e29e853f09f61edc2ef4e3186760cf420c45df90ee177c3dc4e2f826604bc578413796ea21dc2ec87b7026e30e2716c32b065a1eca715c7290a592da65b4877a9c530c7c67e4e278ff622d2712c5d70f0d388e28d8dad08462dd2710c3a106a1387e28b8e1d911a05a270dc6350e26144a70cc37b019e385e1bc837b0d2e064c404887c9c2b13d42cd8e050eed384e43d884497072e0c2fd4e11930630244444e0f930e04744734e0d823a2162705c3a7177538261e683291b0e2cf465c4e0790de23fa582c5a11609381647f888f0a2537ce53b8df29c0713dc28b4e018b9e23ea6ffc1d903ce17f20ebc3bb03ae100a6fec11d0216235a0ebc1d706f537ee375865087970ca409883ca8c2b21dc30a87b69bf30cd447448d98d262dd235ec6bd09162362376c6ed0f1137de4ac8a5716e937d64a88a4f16e937ce4a28a4316e937c64d083a7137121e64cd83a71369081e103813102d516c643c85b083bf077c1bd4def9336042c08e88ec86fb2c74126837c9bdb132c26785fa9bd70cdc4734de9882a10442894dc998ce24926d0cda11b922dd26f3c05102d9379610a87b89bc7188420f4de1840a100a1e5c3cb06b935d654480150016004c475493394e224ca368c6cb0da11b4e36986dd1a411b2e36586d71a432a1469046d1956a29f43688015001635d26efc3d507a632b26eec9e510ed376e10984029bb3042c08e88e89baf36e419489e29bab16542fe4dd3807e00f40b54dd1894a128c28d4dcf917217fa6e6c41d083e1cba6e5c4cb099e17fa255c8670a2a12ac28b4dc9882a104428b4dc7840a0eec2014dc58db21e026e1c20503ce059a6e0c4f50aee14526dfc0f7160d36f661f814083bb076c0ee878a9b77134426787869b73105420b8b1c9b571d742ed8daa9b6f1f944864db5823a0d5a6d9c0f71b3d36c61de878a9b5f156c3a64dad89ea165428a4dab87a21e2a2e6c4350b9936a621084c69b4f01340b64933801624ca6d2c3bd164d351e5108d469b3f2c1c1de8d9e97c7002c5f14da38e621cdc4fd4da1807e00f40b447c18f822c1a6cfcb91080536366c685489b3b0f141e387b89b3723044364d9991222bac31c48c9919218e26cbc75d077a304a6cac0d302ad364e10c820b133536464f580150016004c4734d8f98b61fda6c6c1531b1717c42a14d8981e2168c28a4d878eba304a6c2c61d0ce2190217ac65f0cca0bd437e4d838f0e2cdc29c4d818f7a35fe2ca859f10f935f627084dd1aed35ee2ad86790e99325609a84f3106220e462d8af5161232526bcc6110ca9325666c8c950a2935de2e985db16e9034627b812d01a12fde4d789b90da2002c5fb4d758026228a6b9c4f70a29351e00a80130016238a612cb3d0f11307e40b87fc98130cdc6044bf7802600544444bf5819e2e660c98b99027d2f8e00a8013115924ce00a893297bf))) (q (q (ReplayFast.packedGroup 6 0x38763a986b50ee935963e488270eee1dec3a9875516ea1aec1804d359a820d7a694c21908112b3e22f8b1893133b2c76289fd1312280c32b89df141a0864204885f0ff62b3c7348a0513fe3a6450a865713be280c4c48ec513fa28342998d291412154c742874c9a53086420488631172217c3fd885d15fa168478182070c022da43bb84a70ea21d4c3aa87bb19cb22ac2f44acf9aca05aa4c4c92b1e22280c4c489c11d322854507c5a11a2126266728a0b0e6a3c4417d8cbf1a6a037c4c489fd1d9628347348acf141e0a3c1a9872b1a522802567c50f0cae277c3158f19159d34d65018f1119ca282c39a8ec513fa38743fc816d043234d270ec7351d3228545ea8d35941a155c7874bd595fa2b842d08bd519a933967888a030cae277c09a8d3513fa2cac4e089891c3a26242798e99142a33543d58a0c9313280c06f80f119ca2622595c135064203dc5958cfc9a6b284c32b89df0f32285c1e187a71a693c8e613835e9e232824788892a9c032d347004f2186421d4409a8cb9148a20fc42080ef15fa243461e877711f61e242bb84b10d2616c2788cf111d8d3c7e04780649e3b16943758b749e371cd42a98cf70e9a1e7433d84551e013c4678d8a0b0aa63c4278dca030432195c4ef813502d61fec42f84031e330f0c7544f1791f63c565988c849e27096c1a24ea99d52285a788c7351e1f39a43a64f0d96ee32e2785c5970b4a219a784cc5b0a7d3abe1a38eaf0eed35ee3998d7a908704d42278f090a7a1c5c389835f10861952784c8a1113a211c438835f0e2a1952500c335066e2802783ce9f0c0614aa782c2191e0716842fe4d359d3228543a887830cae277c50181350a66283469a8e879826244c488884710f63a1a5c0c78b170217f2780c5010aa61cd46238b591d3e07f42958eff8b0a17c2567ce99142a28242d08a0304322c14201870f159e217277ec789167a0d8277dc135089e345a71bc12116d5319607280f50f653096332865f04ce1ba4612893698c704542984a0392ca38dc501868f1d96325c39887351d8a282c50b8a0d0cae277c74c8a1513fa1ebc1e18c6318ca2822758c735197d318e2fa865713be3a6450a85690e9a1c7c39887a91d62285c69a89fd0ea20f0c6314ed78e6a323a71bc9651dae38da6cdc6351b3611aa75fc75515aa3b943bb413798b62bec40b8aeb026d38de7548a171d7e3a6450a87510cae277c76289fd0786100c734874d0e3e1cd45058a130f4e28346098c051d3228542c985a11c6e282275fce99142a157c2b785691d7d3b5e4b2885b169a3b1c32b89df1d3228547548a17078623ec77d8e690e9a1cd476b4efb8abe15bc69a4ef984563bde08a81809deb165c779c7550eed3bc63bb877509623bbe2cb88768bf31d4441f884115fa24343bb85f911f53bb657085129d7f3afc5044eeb876a08042074ee98802102472883bf04362dd2773c7330ce21d32772cafd11313ad675a85fa9d8717642e88b749d6f03bc1058cab99560d32757c0df0b2614aa732c34d068a388607989e49bcf32b43dc87b313ca038c1a34137884e19b4308844f193a18e456a8c370ca2195435b86b304c6096c17181369a2303dc688890511fe2cbc4478cc29a2303dc613877719fa1c3c6884b4b8d6621da32bc65712573b2c506492981be0d3232bc6571d8d23661988e208caf236449582670bea3adc2998ec312ca1cdc74c8a15125227fc50282191d5e164c2cb85a10cae282406f8a130f32285c69a875104fa33dc5088a03089e379c73286eb0c2e38945a586589ccb219c732885f080639f61e283c716e9399659a88cf0a7214fc38981330cb21bbc6564de789c201442ff88b1116a316c437853908da13c4210852e91b33a6450a85a51d5d195e49582670bea3adc2998ec312ca1cdc74c8a15125227fc502827d14223b945048cf71406113c50987a90f3227f450b8d3504321d4446c86571bce228445e8905122614fc2ff8c3d11f61e1c09984e10d260f145ba4de79d86259410c8eb710ca1f2c201816d02ce0ed42348129169239f44e048d98ea2235446688cf10ca1f2c57e890d080610240b68c3d0f0e0f141e380a911b1195e22786550cae1c4c30b86ef0a72399445081330f96379c5ba4ee59d3228542d08eaf9d5e284a662c4f30b423312771c6b116d13b6e27980f719a93abe2fa8eb70a663b0c4b28e99142a1ea43cc89fd142e34d410c875116c32d843bb4e55969a23ea571c4030f8a05aa495c5f51d6e14cc76189650e6e3a6450a892b1cd21d3450987a90f3227f450b8d3504323b6c4e08ae3141239542c98ee31d5e0cf41b68371076a04a47404eaf92563abc5b84ee3800e38a4770894316e1395674c8a15142e1d4472a8b5f96be1dda770c02f051538a6018828a95c713cc07b8ae319aa0ed444a836d165e38a276dc73706623b6c1b84edf80ee0b5416586a505513b761068b149db73b0c75b853306621cdc4958b711db3034c6764ed79d9634d2333c67b0ccd3b563c882f707ed3b4606f8cec9d6f3b445018e99142a284c3cc8a170ea21ea44fe8ec312ca1e9c506821914160d644948a051d6e1d2c2a98a090b422c143bb83c711f224144818afb10ca1f2c45c84090c0217f417d80b10f0a36743f88ed3009a11842348ad1051a284413386569da705b40b580e502813b465098a0b0e6e) (ReplayFast.packedGroup 6 0x187413f4fbb8c4a09e43304fa5872e2e9a380c68d0e023e9c7d2868d00ca023c05d827f0c422df432086cd08893c6639a8f189af319b46bc4cb3802232ca381c27d0cc61c0c1434b47968e37327dcc4210c853ede28481510a993ed66768fb3805e0a3a2a0c7370a821d327d8c4e1043618027d7cb751f5b13842ff4fab8732066c0e84cb58cda184465a4fa99e563bc2380c68d0e661d346c2861d0e0e1c043668643051e197c01884530aa611127d3c28f05160c2c3838c2304fd3e96017803116ff2dfc1a94fa38bae304c38785389f430dc40fd836c9f3f1d443c34e1b884e386a7cec3951ef93e6e29e887b10253e6622781351cba194270dc77911fe223c4618e1a9f2f097c1a54f958e5a0d4a322c5a90426191268dcae115fa346a677cc53088233bc30f8f938b8216dc0054f7d9efa1dd2462c52d0a5610842c988c50c693e46296852b0976111a7c7c04700920dc27c6cba71c1d3e2e19b810b06a53e2610685a90c893e1e14380bb06390fbe13d83ef06d93e164478add190d3d1e7a38c9c99670cec6594f83861e3d7602a828e914b0cec4524cef98a6047c394852e97cf1414069852e931f09f41b840d781ae2f9a18bc33907b60e441b7836d04f609dc7ae830d062e02744c781f519de0a8a34ec61115f61d445ba87b90d661bac34e881d0cb23e06124826e9eff0f1437787889ceb084c2d18e749efb1d5c4954f7b981236d45d388ec9ef30f346c34f77872a0d427bac0f10b5a224c28a4f7381e216b46634f718ec60ccc1cb83849edf261c1d58f6d98120d3c19a8e0f06ad36de3ae8d97065236da7b5caaf1ed31e845564f6781562c627b2cac10f2e2b0a7b1c6e90cc53d8654c8f5f8f422a5a76cced912153d761c88221081d3d6e7ad87a90f4a2b027adca2d0f4228ba7accc2114623d5e3cc8a2c9eab1e9c3d58a2c9ea72aec3d48a2a9ea328947a7c7a915453d362958529021e10627a5c8ff17b53d263d982950d393cd63a885d71e693d1e2d088c49bbf377c65685db0f1539d673a85fc98431e746104f4581be33127a1ca270f522ab27a0ca231e7f1ea454b4f3d9bde33b279dc5a317013ce61d383569e6f32c40b24f358b5208345b04ed995fa2f6a1b1c329079a0d8a225c48d09a6135422584789cd31a3c7344e81882a104428c4d27899e1ecc3db88a70bd20ef41bc840505b2028c3dc4d2584360ff41bc824505b22bc23afc387100e2dd40c9875f06f52f9e0fa815696e303cc027816c889700c42254b5590722b6458488ff1add2b4619d841a88eb1994331870316a902ee14380bb0515036613e867b0e9a2b4406c8b7106da0dac395804708ea19925b8c67b0e9a2dc413e82f70cba199402584748cbb09f433d865d16aa2f9c381828c96e309f433d86670cc23494229872b0ae22dc206ccad10cf61d3413e800d01b2199c23ac4750515036613e833d06da0dc40fd800d0cf6349c06c831b050d340e2eb8cf1842631ee3a88c1d8b522d823c8c75119e11a9e2eb8e8081b30cf41b682f70f220dc406c8b550d4e1bf2568c27d15a20cf463d4ad18cf609f4568828a96ab1cac311836d0f221bf22a0c27d0cf6199c33085410e560dc2568cd7b0cf61d342ab855f0aa62b4413e8d27009a01145f3854106e20dac395831f06760ce41da8661083624ac374879118d6015414383e105f61c0c60e8b5512ba262c4cb8d0313092d565168213080a21745708ed90eba2d5276ccab914da2a6c64689dc983b25dc5138a9113a6364c7254b55945a084c5aa840497cf011413e867b1a4e199c33287230e5618941b8836d1b9a07ec17b805501392b4633d874d04fa349c198837106da011c0fd8c1d17ce150433386650f220bdc3918625121202746e6831b00aa2b425f3c27d06620dc4023867b0e9a2dc40bb8be6983b09f41988ed906e111d623a845297c70ccc60e4995932a2f8a74dcb5d0bf52ede3998e9a86d72edc1b54f33919e2434469887b0a721c3c3c34e73889e175c739870d0e26360a798c7630eda35d2179c2ef05e60952797ccd10ee53cb61d38b169e571d4c35987748c2b16642e985fc86e7184c30a4309862e0c241f0809d02920dca779c14d0e8615545ac4b4b99c22f6a2cec59d1de516be1a6834501ce03e43888325184e1edc3ba859d0b5e2d2a794c25f0d720d14793c7110ee93c960a481849e23061c0f781829d8f14ac29480df08422ef41a64ec585ba18042fe80b103d21ee2754c2df05b6194a74cc27d0e820db2734c063051d282612d87b6844308bc1104a058dee188c3304a03862231d2110c2210139130e0e681c9098601ea4ffc0ab014e17fa322c6450ef5262642d8c84925739a47638ea91406195c4ef83c31312216c642892a93133aa432b89df07863b1474c8a150ea2262402689ff140a2bdc5a688fb0f121a4c78882fb189a21745708afd0eee12c42bb87bb11562824133828a9413195c4ef898914063a6450a836106b604d4098815f0e2e282c2f18cd50e6a282478cc5530e993c464c4804d051d3b1632b89df1d523a6450a875113120134501877511f22bdc78882fb051a099c76289fd07863a9c0b083609e233a6450a8ea90ea21dd448288650cae277c6268ec69e1f0bec1464ecb907e2bdc57e885b1aca100a742c5010aa614aa6b2c3bf07821efc3e488271aca165c2d2887d0602)) (q (ReplayFast.packedGroup 6 0x2afc545895914ae320c56281371d9730545584137884e13cc2d08513111604dc4484893912639863988cae91271d1c3988981005e256c47887211cc20d4c1a780df0226045c4d28ecb0e621cd4553802f153613cc38e86430c821084358877d158a16b444985189d97018c5d14e618e6239844c048c7825208040c04873889e13cc308866d084e18e445f88c718b621cc584853d08de145c094804d01be060a730c7310e6a2a9c0178a9b14da1ccc55f844f09e61c841a980df022e391455c866d084e145c445889115f6205c6bc846f04ce01341454e458e3a2f4a67dc2671af132de2fb851298e3041c44f4c2b80121fa602b87e9173f0a3c173827e959b1d5c2d68c2b0d621ae463847499746081e08b835280d715a465b402f8e622e7c4ee8acd157201ac00c8735154e1ccc55f8a8b12b2295c6d1802f0e9215942b4856114da2604558844f0cda210c09a826704da09ac145804d183e33ec3fb8169040e038c5784cfb95ee316c49f853f0a7a07a47224c1f89c2085c2388c1f02d500be3988acd15722e7c4ee806b0032256c4788735154e1ccc55f8da3196e260409a8cfb01be047c01b802f134a398457b8c5b127e3b2c536868f08f93b2e09a8a8b12b2295c227866d108609b4135853f0a7a07a427c84fb0f66229c65685e509c201443e68c1f08e139864ee832110620d1a67dc73100d632dc4c0871f0a5a10e40188cfb14d9391627d8af099f71cc43998abf1b461cd45538acd157219b44218267195e0a2a65bc0070e6a1cdc38f811917db015c7458bc59e2205625cfc06b02462cfa566c06b08821c7465b47df8e3a1a145e24745853a0e220f6c3951fa901ae6d187310e6a2a9c03581ed0fbe116456689810e662afc55c866d1086099c3a280ba959b1c7c2b481151f211f7e3988c151b461cc439a8aa700d61f7c08a8981026a07b455c812113ba0c84086889f01be1c8438e8ab1184228c410c8ea102ce0edc3fb87f912562bdc569835f0692099c12f8255053626f23efc73114da15940f68ab900d61c7c2958b6b167e277439885c3158a2ac42c98a6d0e6a2a9c6d18ac3184228c43ef825f137a0c443478e69050e0a3c4c08267009a04d410c8f2302d51f7e3988a6d0d1e159439a8aa712b6368c19087df068a018c4188bfb122e2bdc0948d348fbf0c845458981026a08641a2883110722bdc62d8af5117224fc566816702d618041df80f31ecd0f261db8a4485133c7c14441ed8d0e01ac3988735154e1ccc55f8a8b12b2295c6d1871d03da037c0908115021a27744c0889f064204d41208bc514da113c1a38a451cf620c441c81db15ee316c57a835f0a7a05a413684fb00a239120f6c7470e622b0c343806b0e3e1c74296852b097616dc23d86bf0c8101ae398895b11e22a2c4ac8a571b461ccc39b871f0e3a26947ec8ab100d6277419083c915861a345cf85690a5630843d085931eb22b141098bcb14da3e447d3805d03da190435887070c8a2da414384e11d961f7a0f6c1ed04752f2e031818708fe2f2c0c14b9f9b461cc44ee83210e6a2a9c4c080ef19f61f32579c68f00c6061c48f80c108fd0f263988da3134a3f6403589dd01be0f245618ab11516256452b8c211462084c1a6883915b21f1c42f88ff0f422b145cf88330806028c6b243c981be368c398806b13ba0c844d28fd915621cd45538733157e0d1c418883915f62bd41e48ab904be26f43e689811586184434683111cd20a1c5368267089e19b432a47cd826a39821e4cad911fe1cc438e86870c821ac45618bed158a16a43bd438d8f9a24da035c7311a2a3f6c39889a51fb22ac439a8aa71b461c847ee89bd06a6037c087811b113e26041208135041a16a4545895914ae059c3fb87f90ff62bdc4058afd10be06dc0358fdf14620e3450b832915e60f241ae4fdf9a520ad43bd4fdd8e621cd45538da30e420e7c1c98a31142e084c1db835301be046c4c08135164e1f140b34f238fee1fe457b8afd1e453f6e5d3873116ae227a7ecc73118293f5e585877a9db7023402e8159030936be2d985bb0029325621482630c7130563d38ac28caf1a1c398871d0c821b3c561447b951a0054009889e80c301844fd8c951d622a9a030c0f708b21cdc0308657064611ec51882191b7e340441c8af502ce04a46df8ad910be2a2c07b8e4b0f82371c1da82dd015222941b78b19067a006444f406180c211ee3d28a0f1589018639b868f146201846d78aa680c3086434780f706721cdc7eb827d12b614cc22b8061112a21943e5816702520dbc1da8c8480c30f940ad895b0a6632cc54685f509e603dc3478d8918f23b6c28a89a508422b1460a8593073a1e043d0847b00b6018444f809d029e2f2223dc47b0972030e27780c3051d3f5e1f2895b151a3e841b88fcb06da02740948a31076a018410c8c91051a1fec17d885f080d3f566048ba71b6a227a7e9c6110cda18da2c6c1ff0b1a17c27e8c5d71c253f3e13e87411cb53f36489884f18653f2e1ed833906d932ee3448cba9cb719cc72d4b0f8c1e1c4c58786428a9b1cb41b3854c9f930aa41674fc78c3a197c17a869f1b09114e02584529f8b0f846a8809c817702ec032828a87cb0ce413d83e506d93f0e294852b006e034c20f4fc18e5a150a7dfc4910b0a38d67428e350a513ef6004802f1dc200dc147864305ce) (ReplayFast.packedGroup 6 0x19d437382670f521e9c3cc8a2114f22a3413e8e4113d627341e189370bf20e327f9c67704fa1b9a337c4970d9e19bc17686e68553026c24b82a9054a09441608ff18d1a0a1a7f7c0df15c92d463108b5099f33c6467c84529fcf3e841f2809c983315ac2ab84529823100457f8bda974307940b3494f952e27644be8a0f15590bce4a78399001e0a6c1798c1917422ec460882d303323f9a7efcb9115c930661cc829b05e63f7c1c0494f8732003c0048c1905360bcc00a8fdf129d3fb657b836098c320dc56c8aeb11fe31827f5c90b0f113fa65948166911b0e64179888d174130fe39b8fca911b0e64007829b05e630fc19f8c1103320e041c48bb1111a3f9e26081ce9fcb2bdc5a68e431fc32e943c542eb85d61bf2634c73718d13b066f480eb0f6530fe1cc829b05e60b4a528cc3f1d810bce007800918320e6403c82f314a11ed614d800f001230641cc87b514a20e0403c8fdf833230460078c1117411ed600782f31fbe2ec41748fe103ee1ed27f1cac31a722b027f0c29b001e002460c8399039e253c2e080148c4f0c8465c42f38536003c0048c1907320cfc03c8075002a2ee41f58627129e1dac0fb88fd05e60fe27efc29b001e002460c8399067e2e845df8079002a189c4a782f303ee02720dfc529037e14b27eec439023e14b27edc0ef041620ca7ecc55f0ae2114a7eac79b13793f1e4ac879b12893f0e55c879915693ede0e681d1016a01ea7d3c3cd06b53e4e002800f10b13db65698afd184e0d1a5b9c49316e53d9e07c89e498330e640cf876d143630627a5c56515913d1e0728d729e8706ac7b643dd87ba0e02798c25d13c93c8e56c8f4a9e3f16843bc4f0d8d7621da76fc07705a937ae19a8dea85cb1e2c17287869d8b022446f4e1b8d72386a3bcc6b904be1de24a7c76b129d36462e085b71b211de63ab83ed16161de2761c29905953aae3b6819f070935663528d58845f08bc03981d29a5f14246974e9d84c60992740c3870fe60502738cab9078627ca731c3390e8614045ac8c471856011c0fc876d166616141c582531a1d398635b85a50ef538f63a88f2b187a1ddc35b859716e938865698afd069a0d147108fa89c6716a410985d7170133262d68cc8902b3e841b6825505de0fda3b7cdcd093612643b7468b8d1633e210ec815043938be6048ba71b6a23aa711c52b1f263e425bbc16b16ee0d8270fc501165a3a7c0fe8f91000e055270ac399070935d636a86c31ae937f60cf81d08d5f0a7436186f70d5d37de0cf8a3c9a7f1ca431f44ff9b7213fa145c0f1051532ce3998fc694ab10fc52a4c1f80a2307a0a1c00d0285328e0078cb29623003c58845418cf61502068c0e501a103663a080d88dcf135426c8662815f16843a8877711f22d347128c5b09e6175c47f888f0a26240c45c8d3f18260b9461c81e509a200fc2fe85fb015e128c65146e18dc2124c37344ff899e13fa6face811c4537663418fa69b47372c7624a55806a29526bec4cf1af911d63a084749b1b19b47a346d7899e3aaa224c6d7089135de2678ec29ac700fc7174d43899e350a5d5c4cf1aed247e5d5891e9a1f1ca47e14cbb80123b7a659c0111cc5327620a8e3299372a2c6fb4c6b950637d2615c7431b19294619f8a50975f3e3c5d74bf7997631aa595c00f1965280e36a8a02865b1d5470a40d1865a0342587c30f1ac51536390854c95e719b464e444b88962eaa1f7c73d07dd2b363a18c9a8ccf1ccc33345cd8d9a1732500c6c917ed23de04688f6922f1d0c7db48f19eaa3d0a369c1211bf91b2e0898dd88d931b2436946c58d8a1b2a446c76b1e6119f61998a008c17012c74e447b809619f222bc04b11e1115602584568693012c22a41378732074c0e680770336227a053ca8d001611ea017c02f1eb101861d08fd4805f368c09b80610e6200bc54d8735154e04d42798733157e2a2c30589dd064203dc1a4883110722bdc62d8af506be336477d816702d2370c13680a71c7a2c6232bccb9108e1f9a305cda3026e1cc40178a9b0e6a195c55340618e6201844468a3080c31cc46d18735154e04dc0178a9b00c22774390834f167e037c3058ac51cc213cc38e8c55073e0e8450b89bd159a2692446c731005e2a6c6d18735154e04dc03089dd0caf1c841a78b3f01be182c5628e61026a13cc3998abf0516269466f8a1706520edc3ab8cb9107e2b843f08611161e2ae2305c13507560e8c1cb89a51462285c1058329076e3c340b3428b8b5a2232030c1370e6200bc54d8735154e1ccc55f8da300c22a2c305868f0d0e343c5364061826e1cc40178a9b01ee368c1908735154e04d44ad88f10e662afc545871d0c1610843218ab9084e29b41458e71009a11f42b5806115610a2e3988137005e2a6c6d18735154e099c145804d1655182e07b8321026a13cc70f8c79003e222c44a8af718b61f2c65c835f19b23bec0b3826d03d2029c58c41378e622604017895b11e21cd439b8e61026e29b42b88cdb00c611fc48b8ab10f561e9c274860b030e061401b80d302b22e8c04b8657063a0a3a48bc57100c611fc4ad8a8d0bea2bcc48b8e6895e7336c25a857109de2bcc0608eda95e7001c66d84b500c615c42778af30182224e0698184826f1cc409b8ab9005e260473084590e661cdc6158e44826f1cc439a8aa7005e2a6c44989dd0e66)))) (q (q (q (ReplayFast.packedGroup 6 0x8a40c346738ce62fda752c0571aa62ec414246078ade2edc0a68eb117f20d2456685450e5a181c7528c688cd305341138bf90cbb19ec347834885ef1994331872b06e20db40a282f70cb91986133844d1ec511ee334847b0cc1153e2d9854ea033096c3de5017801a001445d501595ea059a809c1e910a93f2e5078956862f0c5c0248fcaa0233a7c296500f84fa16ec72d500d84f60272805c767087a190a6d7caeb0c752cb60e681d103de02d411e4ad1873a0e122ddc33d15a1153e2dd854f1b5e002c009841b165940260058013002a2342803c0130016005447650058832190a21ec441087a127c801c013002a1062800c43d0db6191a6a4c5c11a91303619c8c0c9fff31841a24ff98f3e2b027fac4390a613fce3b483390e5d012e023804b0a913fc6023804906d53e9e2108fa69fcf3ff41474fc584ce0ed41b54fb581ae0e127d7c19d0b213e9e2c985309ecf037c7b34b6584322d942014e1f8a02387c2a44f678b263a12789c7290d621902787c4371a7e3d2a2a8c5010aa100b60168fe685e700b41794e23805a388a5d4c02d175136be0168dae911b00b444647b5805a1ed2184c02d06110c5e01683169dd700b47e24cef805a33ba113c02d044d08860168220863700b418d400b805a002a009c02d002529260168a48828700b40a14901805a2402588c02d16210c160168304802b00b400a43e1805a0f825d8c02d17610fc601683f087d700b41f54bff805a2ffa41ac02d10690c1e0168306975f00b45d74b21805a2c8247ec02d11f92ee60168bb8921300b4484409d805a0272111c02d0445239647f88e495df2bbc1a248018ed20cfc40041a98392074c2c581a89a93047c21f8530949b00b46a48a4d0016373276bc4210a6139fe7958e6b84b60992731c6b70b61376629480370a552b2633d8f18847f08fc1a246af8c461dac35745518aa22b2205bc0b703a535d619c892a992f3a14086811f11ce106c7314c778f422682546c5fd094a17fa544c3bd08052a163e5886506e20db409483b502d6101c0268f0e95030ce41b84a7d8d1a2aea53cc3c3132929d633d873316c529c62eb8e7e94bb0c8407b8e7689a70eac2694a3784b6379a510c4f301fa1452503c22b14b127ae57e8d30939b2cbc57e8eae935f157c39a8eac932b04d4735497184ce026a49dc33306a524e62278538922f38fc48548d984862bc2443c24306bd136603b81d089af175c61c44d59ece0d32269c1131835125e2c98d30891b046c2b48e528897045c1ab402d950a00b43d48a20805b123453e802d150a134c26c868d0e160bec18887a10f4e1e644d78a8914f22a3435c8c1117b61d4422583b5077a23e462f89eb12562bec4b887371fe60ce4540836d06de099c0a6849714e91326094853e891b2a1426c84d3005a19fc3d48a210f4e29e43d08a890e160bec24684c9139a221c32089710e5634a41a9885d01be397c5ea8a7089932a1426c84d3005a19fc3d48a210f422a243858311135e1e6454687a714f20bec46c8a71122e135426b8c4714ea175c3a88a37127213243a68cf70ad229744b882191e2e34a462f8b61078a0f1c43186b50d76165c45c8fae922f2a14016867f1799236650780af12e23b5c53a48878c82191c5e6872b192e2d8c1a9811708891c063a18c768dcb0e5c1a8466f9e261eda24ac44f0bd10aa601982d481370ca47d3409982422362048c5d718263bac2fe402d85521ac4542849501221b3c3648d7514fa1a343d387990f5229e45468a21005a30f44828865013227343728c3d11fe230c47c8afb15ee099c7fd89eb04fa1cdc5408497013629d224bc0af14e233dc65a8a5c81373c64758866f14e102663d48a210f322a343d38a79092a125c2468e41074e281c4ca83bd1bb500b63468311005a27341a782870e42026a016c3110d1a1ea45108799151a1e9c53c84d509ae30f447c8af7169a1b941338ffb13d609dc165828f005a221c48b8a75015e365c538809912551b961888ff08d03312461e466f95e6297223bc2ff16e9026e26a809b09b21cac19883350cbe09fa048c66f150a02443d08a8881231ea45108497091a1dc43728799151a1a34340893b01363fe44e68fb504fe002419a8b7d06a611dc6ec873514ea02443d38a79015e29c43ef811b00c911de7568dd90a4a11dc0bd87008d03135426c87330d013ed634682770e0e1e9c1478fb514f23fd44434ff9892e12343b886e50f322a3434682670d6230f438387a711f2241453c8af710ca1f2c1478ff91ff627ac13b888700ae00c44b886430432321439583b51ffb1cdc0268c7d02d53fee19083c306b53fe63cc8a8d0ea21a3426a809b00223fd44f5827f07861ccc30e8c249feb001c3cc8a8d09aa024426b8737122e3ab453a80af14e21a2c2b480648cdf2a147fa8497091a19bc3724ff790ce0bf417f8cac9feb1e8454242a9950a1e8415446e7872e0d3a154ca85092e123415486e5092e0bb4337c67f0e0e0a1a225cc4d15fe30f2154c66f150a1b9c3d482c115120aa43588a210896026626a80990122135c3d38799188e29e45468a75187a23e45a68d39076a0f0c4f583390e6e1d34147836f0d1615a40ab800700c9112e3678a7d15121ac453887a70f3229e45468d8d015e297453a855b08951b9e3468a848cdf2a245428a810cde125c24686e50552) (ReplayFast.packedGroup 6 0x6362868737067a0dbc1da8371001a15a42b8855f0f8611cc4a683b504f60d640ad805d013a1fd41f38a5f14de24f451d8997031a24aa239c55f0ae215a428687c30e6e0cf41b783b5001a11cc4a6c17f17622532239c55f0e6e0cf41b783b506e209ec00680070ad215c4026805d050602741f381f7125603743ae83230e5213c45e984728f8727444e489cf130a175c3e1494d8ad20a3c346894d152e175c7f589a0929b157c55147f58bae02bc7f58c7720a1143639b833d06de0ed41b8827b018e003400385690ae2157c1ac815b20ee06b404e817f03aa0f9c0cb804d050624ac06e875d0e5213c45e9850d13ae292c53f8a9514ce2a8419186230bae365c09e891312163af43fa884f0fc235fc34d83788a1b15a449585710abe143419189d1139e276405787a113b514363ae84730bae365c48589110fc221ec3088539089e2992239d06514c22a7c308866d084e1f8458e886d1216222c2398cb70f1502fe39b8bc30ad2157c17b894d0a1a015c05f859993ae2a545509045133d143646e88d111ae411445640bf929a1cdc5e185690abe0d640bf850d12560ef46cc836b06de09ec395831f181624ac3ae82010ad215c42af815b003202fc5da86110b32175c6cb890b12221f8443d88b9082a13cc82f8dcb139e297c0c689968b33157c2b48bb50c2224ac3ae857120ca27444a08a3f14c216644cc85d30bb603f42d18a11191a096c445889510922c74432881109ee349c0db40bf8d0e190414780bf0e0e1ebc5f8831c9b3307c480d83f68a1b05fc4a68737178615a42af82f706723e3c1b78baf076a2ec405a850d1817237446888d7115a2d762eb8fea8a1b15a42b8855f00720a3c343868d08861244249850d0c521cbc3b18aa316ba2a5a5dac9d5209e2a4a508c5710abe41944e88a6113322a7c3368427191a18446cc494d8e6e2f0c2b4855f05ee2ed4495875d077a302c4eb894d149629fc54a8aa111760c8c27986230bae365c00c8a111226242c2cf8595109e1f841bd83790d3609340678ade98171cdc5da892b178615a42b8855f1816015c46888d710b2365c227891110f63a5a605c73720ee05fc826821f201a1d2c1744bb5a0ee0ce46058bb507ce3e3c04e4bc9820e045c476421d8806100405682fd043920b6088882c835b41dc0d64a0b8f66206c13741eb969a07aa081c025020520b608288ec8c2b046c1a945998b32282c6d888b08b4f268c56e8e748b332a3c5a7899889172d3462d88fb14d641e455241eb98b62bec29c870f0e261e2c7e28654835b087c04e418b889e175c29f8b35121a062a0c6c2130bae113c3ae83bd1b2e0c8c5c089131222243c2d3859910ca213c43d88b910e210141bd853f0a723eb40c680cf0e2604f43f787f310ce0e1c37582db0cb1062e10985d7089e14fc4508c5b116218547d685fd151a062c1e38bc883172cbc432878b18621e3420287590dde122c5ba8877105a07ac0c58301035a0d2c12b825d0f6d2f261e28b751d1e1bac7124bb5867241dc5da8ff106d640341b7821f03322f2438d817f07160e6402b849b05d941e62278fa29033107440c507780ba08a40bf4db1969a36c2811c21f204541d618d828ea0e7175c551500d9fe240341b542e986720d941fb82e9051941c63c48f7f0dd62eaa7f5c5a304262e0438790389b631d746d84a11942222ec02b875d077a05fc1008b808f87113c10985a30f863a5a79dc2131e75185e30b86eb0fc23faa821c5ad208541be7338ae8a0db1d442eb8d3116c23afc4818209043622e45ba906b89ba17ea834c0af1579419e2b4899699872b4c5708cc2a0cb15a454750638826105451f85d70a713c262278f08a0c3267c2278990a0bf00fc021853e983b084c60e44d7954a135c54c505d8f121e343a885d7154928862d18a20816f0ce4540904d1f1e00b40b880b6a0b7015c00b4fad84223eb2727c3c71c9d3a5e2eb8e96a0b32d3462d84131f4628fa3b0c03f0086345c4a045bf864e04f226ac4d5068914762da85bf0a3a1d84397849f00160054009841ea0af2a946cb8a149d833b0465650559a4a1002719c2090bf92d762eb84f3015e268c5358ab70426168c2138b5d0bf9198e3a88e328c47175c6c38b3718710bae33286630c460baa17bc27d0e823f6433d82f6a0a71d446645051954a2a6482289a2a09f2a7c4ce90458bae41125c8cb9115d13bb62138eec9d7b13cc485891115c221ec75e4cb38ce232ca826c1751c31412e082811111d54126082811111a1411e082811111ad2cc66ed8b311b2d411627990389bef140c6fb504381fa1d4460b8717198d03363a885a10eee241459788f9169a0d141a680cd064a03fc3d987b7195a36742ed88faa083074c01c85c5088538661148bae83bf077c70c503f97f23a3633a87ae8ec31d84746503d821e048c6e6503b83360372807c14d0aaa3bcc745841a8ce71cac13e8673201d40e607e8e74a06f1b7416a4d578b26355a81ac0bd0e15293624f8a4ca06709f4184503180ae018c7c84ce199c21dd2817c11900ae061a816c4bb0b8d40ae13e836aa05301740c25027846a089404e50258302061c0a5805d0139408e114809ca0431e643cd8aaca03f16dc21e4c638b86318a1f8cf8f07e22ffa80ec07300713aee2af8ebaa037023c11d4f63947210f202fc05f1ec534961048d249ec7)) (q (ReplayFast.packedGroup 6 0x36c411387c28cd31cdc5b1868d13b10c2e02c8737012a02dc2398cbd13ae27643e1868d1d1e052483a40598e6e025405b8ead00b2015c02e80630cd22d8c3468283061605140a4816f013a3e441f287290e5a205420e430b97860dc40c5c33d002d01661858737016e19a45b18cf700b21a344a68129154629f44d08a6912a2293c541818a929b060c5e1868982121a0e08c80168cd31cdc05b830b08e63acc3a6894d154511ce39b866887ef19743a6430b816e0fdc02b805d00c6089c031805d00ae1cdc04a8ead16c6045467a8f9105060514394872d083a00b440a4227816e089c39b809508e604a40a4809d07ca24ac1de8c3904f61a34185828688e71cdc5e1847303022ebc19e8bf90b331a3400b4473820a41242cc88ba87ef02dc1138737012a0fdc5b1811519ea1a34788818702521ebc1148a81013a13c41f28aa31256175c59c8d9687ef02dc39b8cbd016e1cdc04a82271d1e052409486831d5a3a5404e8229030e044423983f7117609dc3fa8aba87ef175c06f87370b320fdc13b88a5105a228459a87f5076a26e4597890d156a097c3444e958e6e09ec1f2892b077a1fd461ccaa30bae365c3118911152a21ec1fb47f58d1a30e2239c1490e6e412445284730fe93a3e34184550e6e060c5e18111209222ec20c8cdb0b3101663a1814d00b214045e18109201d089e3a182269c632bf45eb447b8dd211ea67ac1150306060483b8057175e1cb4718852c8d1330c41a5422780b20414113447d886e1a2423e4c3986360a32540c11519e90fde61c853f089e297a060c0c1175d089e0a68059044e2f0c088841a812b011c0248093012a3fc454083f68d0705140828182888b1a0c6b88a031a7a015c2224e8d9d1a1d32737c32320dd2bbe388870d15dd39b6198873716920db472ec12904ce3862264c99720c23a5a0f5cc5b099207aa70cccb5089e39726fdc40310b621745a68ad318620d126eac9e51f5136c639b8227829a089a494cb2f125214b26ccc29104a9355e0f2853a9a4f0cc43734cb79382365c4e84497892e14aa605c5a91ed916ee5468acb16e901663a1814d044e2fc40c1834900b216ea5f8c743029a060c0c080b9175d2f2610d8409176b02c42ff4b91887200e25aeca8d10ed05c62e98dd4827b1cb42dd8acc817f2e4454440b785ee02dc5588abf0abe2a9c39b80bf13ba04f4083811702e22d7209ec0bf19da277205fca310e6e15c4536844f0ad22a6c1ac815b027a269405f8171022204145aecbc3113d06363d08ac4817f06340bb8caf0292256c05f828e827b13cc10980fd0b4640e428a85d10bb2222c44a888f18b6204447f8d170366033c561813d0f421fbc562880317ae06520c6c737178615c4536844f0ad22a6c4ad9077031a013402b889f067a0dc4133827b050602740cb80dd0e522f4c55c866d084e32d474a846e831b1cdc657818c942313ec064853c905b0a14181830f013902fe18d8ac2816f1cdc05b8a11178602fc5e48cec817f1cdc05b8a111786157c54e85691522274c05f80df105a2d744cd40bf8ad202dc5488a110abe2a7405f899b01fa2d768298f6a9423251c0a481770e320a3c18d8aac817f15a405b8a910abe2a74279857114c6251c17b8aab0e6e41dc5088007067a41341b8836f02fe099c13d8283013a0f9c0cb8a0d01ba1d74191872917a62aa430880bf1969284639b8bc3016e23b402b818d0e331a3455640bf90e21c6205bc569016e02fc5088a23015e3d6a508c5d719da1cdc1988f8f0ad2041c089811702e22d245e183b511ae3734456874f1e750ba676c8d96817f1cdc2af8ced020e045c0b88bc311a102de2b485710e6e157c17b80b702e22f0c05f89c31456289450e8a230bae166422782e9131502fe2b4855f017e275c54a8aa109e6175c81c899f0222041445d40bf8ad215c42af80bf0bae16643e18b5d132e33c45088a968b33175c06f90470222041442c844f002e39b43d085a1209502fe06f85690ae2157c83289d1128228fc5309049133202fc828850d8f422a8a05fc5a304261d446788d31198e23e447f89030e262bec5a6888f11723dfc28d86011afa118c22d8dfa816f02fc023814902ee02dc0ba8a2c816f02fc2b4855f05ee02dc2cc81290ad215c42af87c30a1a2d7452f8a6f127a28ec0c5899696bb02bc1048a118f4241424a6c68d152e08262eb84f32072268205bc5690abe0bdc05b8a95154241a43d08aba816f02fc0bb8149008e15a428680b7152e05d63469074816f175c0bb81750292051402381290ae21cdc61c8899113a2cd45708871121a365c495833907ca027405b88a506da099c10480af09e641d400b8ac1073a01cc80e8d5703a5082633586870d1a2ad43088655089e29a205bc149008e1cdc09485d718722cd44868d9712560f9404e809f1142219427981770ae20ed41b48c130f1a1d643ad86ef0e960a3417d831b1fc629a41ce844f016e10142c982091d6a1374635450d82ee0524023855f08e6143414747f5808e0da4146850d86362a8a239c68d154502fe2b485710e6e157c17b8bc3017e270c5158a25143a28b451185d7089e1a3474b8b35121a0ba44c5818d00ae238c19e836f076a23ec7ad42e981fa39ba0c6c17f20ee386410f82e9201902fe2b487370abe0bdc05f833d06de0ed4286818d13ae2a545508b5d133d) (ReplayFast.packedGroup 6 0x17c109900f18d907e62d181ab0abe15c47ec87c313a227244eb84f3203636c44598eed13a9017e834805908921e844ec87a120d20f0c0ad832103f2319c0e4805f15e10726104899880bf1e845db845520d201640e480630d1e336c23f84b500be13ba0e4c7a10392114c36c8aa283930fcc3d083c30ee2151441f8ae10a1a410482a8129111a07242c6873e8a8b0fcc22983c30ee2390c7fd812904ce143482a888d0392151439fc8591f2640da2a2c7a10a8a222c2c6c58d01be044464588a28b1b416c0c145458bae316c5a68e970f1a113c3748667202e40dc45d43f388a61cfc28686d920a907e68348321078601640ad85330e6a1d340fc82f987e624ac3ae8b991062216c5838a890802037c10082fb030e060402282830252409449f883f1082212c48683790f120a4417c41f9a0d21e8402c89a10e6a1d3432e8ead0f420f0c0fc8129127e20fc569854513722b9c12f8ab48a8b1cd43a6865d03f2052c02385090ee2223481b841d0932362a0fcc7630a92151439681f90b1a2b42224c44918db1e844ec44498abe0f0c0ad832118ce1124578c92b109b21342eb84f32082365c6e28db70272244c20b8865165e213c58380ff1ad521363ae83c30642319c5398a3f173220c442d88b1160e2ba45448e51080203fc075821b1a4a213442588411216390c1348ffa88933f642b8855f20721b642248c768db30f0c820813b0272175c6e2832118ce1b64528883115e22b9c12f8a4694a30f0c820813b0bae3714279832118ce2bdc62d8b4d20b23fec74b8c130f1a099c3ac875b0dd20b8c327866709be299c5598427201a3a6a36cc3c3208204ec09c85d71b8a0c8463387a11b621b645278af08db30f0c2eb8af718b62d347fd8e970f1a193c55d44498786410409485710ee2415444681c90f421124528801688931a1c36c8c6d0892191a528c11114a141563d089b8a073157c286413f90722b64584885f010604fa816c4f10a8504061ad810106b92e663ae832107862bdc4248b4d1c860dec6d5878b019e15fc5cc4bfd9062216c5728e5101d62bc2217c0ff085e2ff46504e3389e21c3c7f04b1f86422c7c7f24e038bb638ca6b5c75d151241545744b2581fe10bc6508b250a3504fe2008e5105fe0bf46b5813e9bff03ac8164269800604fc1348d6a9a33086c20380b10c01328607f8e4891af2e9c5cb844b11ad1fbe5d38b970896238a3f5cb091025040683781010a2a1c3c81c87890fe60b8c1c34101a0de032409f87ef0fe61fac1c3810105c6009c68c4a5180ae01dc01c800519422942041c0eb1c05000e3de80030f661fcc09f808300fa37fc6ef87591afd241e57489071b2d32860d6844306063282837c4d1099e1e32578c83110b62b94573840101fe095c17f82fd15e1017e114805f020a3b6a834c0591d1d142639a8509028e1d3432e8548a06f0eb439f8057022201dc7888187030600e41148159013a3ac4181903708851cfe75686870db22f32083c1070a12051c0c180630e7d3b0e1818ec2a0cf279412b83449a6728bc08a8d330b52262a699c0df1a6541965858ae49dff1cd4742852d086e0d24623854903fa3bfa829c3410e5d3f8657b8b4d1fc224fa081c2430272040a827c8f90eed3a363998e8c8f6b1ed41cc872d0e4a140c282841d0706352414e800aa09b294c3a88db880f70eb425f807a83ef0e0c0fb8388a0930cd420c4fe587863f9226fc6f110ea238426f87bea08f2bdc5a6835d1cb223ea822c2130b523cea6aac83f121624fc49b87890252099c3748d54a08329c449f43f995ee316c5a683f89ceb168c1098b810e1e39d281cc4f309ee04fa6b9c0eb1ae507de0fb81a68cc31d7404d8b3d0f1516e68348aa087f324dc74b86610f1907263b1839d020a0d040cd8e4707120a7414c83f90392073403c85b90025371626684d114e63a5c59b878c98cf319c4a047458682066c3a2801298db1d8c1ce8dc50b72171403b8c6d00153dde08983331eed40b627b8d12a03b02c4118501b8bae2d3a807c0fd1fbf3f7c201500d8b3e21d27f5c0ab0c013f063908fc08cd304143344e758eba39d449580df0dc93f164fc8d0313dd2ed64c39067134626644c883c317693e1607e8ae49e772c0c6984d199a321e22785c03f00820d8276cc43d0a5d3a5601a844698cf00fc5388c669d1f1e844fb4db18f4232ca334c3410cd11b9619986e48cd3051c33443f983e20fe23f6c0030fda040261cc39d12552ed62eb85a11d7a34e259cc0ad1769294603b9040929b01dc0e981c90072162c81648738e4a037238cc3c3077a277a334c5092075145e7858cac816f079429f405980b202dc6578bf889a71d5c7374059816e01642398737197a3ab45db8bf906921a346d88a2d0f5e2ad43b884d31ed61a3455189a11ec2175c19885a3169e22d47c28a6888e70cc430a437f81be322a185c277114a188440a837f04a9016605b83590e6e3ab45db80591456286449689c3145211cc511830b009a018c1a48a1d1b62079c51244738e6e2d8c3468a2c86171cdc65e8bb708e6289451187371d5a28a45158a2d143a21cc12f82271355079e227866d02b613cc213887308de096c131886b10da316c5708d170a72145c0f380c914a1016605b8bb700b21cdc38c874c844f1a345f54059816e01644eb86690616015c02e80630692))) (q (q (ReplayFast.packedGroup 6 0x17c54c80e9139e08a45478d3912162bf446b8663132e044c1d389b117b62a4c34383530f5e1cac3208bd30e0e040e02b828e81d3000c511805913da0f0c02f8a99147624f40ad8321208a03a45478d3912262cbc4238ae5068a0d6c0818e4281d3016400189ed14460c8402f8a99078629bc51d893d0abe1cd47568a9301d2216c47c84010806394410d85f9113638f2074c73514462a643a88b1f0c223a3454a400380be000c51780af04522892001c05f01d215c4031868f0f5e000c12380af1d6207044e842478d1e018c2b889db038332f409fc72108ae081c23f8ba30e0a2f32001c0e900b2056c7588003015e1f0c4f7400380be000c0748eb100c615c402c89f9154a0f0c82090510252060c0e0818481d3017c0ad8247027e03a4123822913b62a9427985d714d62a1c52983c304d224ac82b875d0652188c6db89131d7a04e409d884f0b461654619837b0d360fde0c982f9901235fa134c4f30bae3ddc19985a682030f0c8228100827f017c00182470786056c215813f08921f0c828845312560e641fc413f848e0c841e1805902b614cc2af8735027e1d442d08d311bfe23e4482890315ee2d348268e3310ca22e47fd8e431b9236ec6898e511a3209a209fc55f0e6a3ab41238533078610ac02c815b14d6268c55b8427027e0e6417c874c848f01644fc80af13de08a62af87350e9a05f634687ae81d30f0c82280af0201000e00185bb00be000c51780e900be000c02c89e102fa0c8451785a10e6a3ab4514822901fa2d543c88f9711fe26ac4478c8d08a22872114c00303f2000c4c5805f00b227840be87351d5a28a451785a1084e08a412383f713fa0f345eb88f911fe223c719851287ef19a417988e2848f015c1138a2c845328bc4d5825f0d722f6c3f588fe82fb28bc2af80e9815e2892001c05f00b205f41fb83c300061cfc3a885a10452084c60e80af0f22173c26785db081a23e448288ff12061cd45a6886511723ab46978789080a180417d80b105be091c49080e905564072074ce6901d1091e5d3844b0b321d32074c5a1111e37a43a88921134e27244ea8ddf1912109c35c80e901f61fac12c87b28453017c001873f0f1a000c02c805f02fa14cc39f83f702b604062d08d31120622e470188ff111e37a41e1875111f22d343c4906f120a219457b8f0b189a346416f8101195a1c5c7168cd5004e144a001c05f00b205f41fb83c302b60c8421582290ea216843e180af1a6237fc39a823f11f223fc4818af7169a41347198b1f111e22e47858e4320de335412380ff000510ae109900e8453017c543895514a601640be83f70786056c4d1822908922a944959041025210ac4dd8bfd15ee316c5a68ffb1d2e4174133844d0dd2193c33385b88857255c446904b0306060402b81ad11d60a641a0819b10e60e22114c05f00b205f41fb85330e6a3ab455b822900c61ebc113868f00c62a1c4aa8a530786056c4dd813f17fa108457b87391ff61c246a042298e6a3ab455b85331346255c543895514a60c840ad8a6b084e04fc114892b173220c442d888b15ce32841a38e511512020c12d80df0402086c3d9902505ae32b2114c9570cd2223482588eb00ae01dc4a68f11007208a404e8443060612f463a413f950e255452983c313762ff412f8af715ce04fc72143f780b210ac1fb89be88572e9c2258b9711cd0fde02c86d913f2168469888f911fe240c45c842b13520fdc228c063044e1eba1fbc0590b4234c447c88ff120622e44478d73120a2cbc5a687351d5a27cc4f489e3124a279c2138c871f62144c07f84f10e2e0fdc2e788fb0cde36721fbc73507ee150a215c5a11c062d3439a8ead13e61d444f489e3124a097c35c87eb084210ac21389e70d1e1ce466d845109b611344fa8eb90c023dfc2e9821b0d391fae461888f1d06144a0bec55f02fa084c7e283c3201e1e3439f417d8ae2157c0ad8bb50db205f43c687c38b420f0c19080af18ce37fc5398a3f1a6223e4482890315ee2d344328b2f1172390c7fd8d191ca22b94134c0ff04d11e36057840d93a22e9c2258b9711a105f61e18fd90ae2157c0ad8aa50e7e112482083f9125604a4446817d044e2b020bed04b02fa015c47583410336103239fc9db174e112c5cb88ea87f326ec55285d7150e255452983c317fa2944245868707f216e236cc9f9015e27ba2ddc7ef1385017e02f8f5e8b1b197447a45458426376c1c6885b10c62d3445c8c130f1a3eb43ac82e30b7512d64328b2f109e35aa0fcceb11439017e02f81c98f4228b202fc05f20d20f0c0e48213201e07e43d08bb7096a27648398e74896b1e841e18213201e1cd475889d91d5a0d2473a83970b9e24ac2a18fc109e20d4c06f8a6906521d7455d8ab50c221fac64441f98786084c807855f03f239d42eb850c8393017c83487a1096a16343d0815b089230e40e444b5a0d2017c25a87a100b215142c6c9a1075631b22a2c7350e9a1e8417c839d13410be619085330786056c17c44b582b6157c2b88fd9096a31b4264c3ab18ed12d61e1832118ce1124495839d0736264c4c6899913062ff462d8a511b621322224c3c30642319c42643f393a23ac44e4420993223ac44cc405fa0d20f0c02f8ba7172e112c20d8209115a39d42e785d711a2157c7e0834e84132e5c5d38db50f42005a02fd0690786) (ReplayFast.packedGroup 6 0x22e453685710e72018c26d8897030d03fe02c800313f628c40e08ac515362ac42d08a8b14ae256455c80ff137a0fe442e883f1ca204dc1628905165e2b9c572800d01fa0edc68689a487f32bf468d877b08421ac46578646858b000c5588a3100b227ec0e08ac515362ae407f89bd005e04dc4828b2f15ca03f44d28ead0ae211143d7413795622b1472889bd06422a6c2d0895b1516295c4ac8bd70eee1dec50b870f0ea61d5468980df01fa269417986bd094212b42538d1b0a2620fc45988950c022cbc1008ae7026e00342e383b5123503fe19085a1005e2a2c52b89590d0e3ab42af8571154e29b42798d1301fe217457e8d1b0ef6108469640ff8b4203fc3bb8755058903fe72880ff11f2241447f890315ee2cbc44788b915ce3ec40068257077e3b02162ce510b421dec70e86bb04eb3fdc774426996261ae47eb40c98e4a1db43b58ed8801b009449f80c9001908ee5d38b970896227a0e0c003190504e60758e4d010502365de8ae680d719ec621400d8802100c49b80ad05b62362001c059000601ac046813913a6046c006856903820d4a10fc6b91d4d04e6046800300d62abc3a88a2700b227c4190856914ea05645558a9d01f620c447c8eaf0e3e05f207dc75107862bdc5a681c9127e14dc47d408d800601ac5578751144e01644f883c31522087c4e9808d04522a7413488f9120a23fc57b8b4d10ca223c47d87890bba178409c8e8d15563dfc37584f30ea20f0c4a28a4314ee3134201823b015a16b46568b7504ea10b407d851884eb38b4620413993e204e45484269811a34c461e85ad0d62266c43c811317b62ab4554868d0c820876395835280f7002403d41399fb202343a883c3043a2d3409c878915561ba433d87330cce197c13c872b040e2f84476421d8ea20f0c4a28a7702b6216c47c8c4d080634c461e85ad133621e47bb821d055a28340ee83291f9904e62b88a63089e13cc3a883c3128a290c53b8af718b62d3468b87891efe04ec09c823b0b5a332479d80fb041e31041958b3a84770f0c4a28a7702b6266c43c8f77043a283442e8329013619343f0421f800601644f88a2700d62abc5488945148629dc0ad821f0476070c7468aaa848f0f0c57b8b4d1ff61e24133847a84770c843a883c3128a290c53b84f109e613d427b8a9d0e6a3ab47f08aa9106223e45ed8f2b19422b9c7358c3c843f0c843a883c3128a290c53b815b0abe15c47ec8a9d14c613cc0e18aab0cf61ccc612860f0c3a18c43f388130fca2aa42cd85ab165e2c2447f8f2b084e10bc43e8ae7010640620e1c7510642305c1e18617039220c442d88f915ce2b940e18c3d1a620094075859b0b56099466b82430fce211c7fd41c986420f0c57b8b4d163a2e147fd41c38786100c10e81d903ba2cf472141c182363e5419b833517da23b209fc33717c102365d3844b172e23b203dc6870fd101ae7b4800380b2000c03d89e100d6046c7ca813f145e003451285690a56164c2eb8751023634c45b088f904022d340c38d3900ae18541e6867c80d7000c03d89c3027e01644f0815914ea11542b48321125e34cc03580630d1e33dc0618bcb08fa061c788847f0e3e28a43fa831b0e0a14ac0e088ef011a070c168406b800601ec4e1805913c204fc6998159144a15a45178751145a1a345b18c2f0e3a1c8438f806b0a5614b47c88593097607241da83cd13fa087c2e5858b1a6e0e2c1d982c50c8107262eb8b81118e41020e0ca2f135606b67918b12827f072403dc00300f604fc08d8b3f02fb05f45b1408d80c61a3c5e581c5030d003608d85550a0214b4295808d09760d5c0e285cb0b0a003430a872106660cd47e085470762106c0a58c4504760d24587865b1f0504fe03d800300b2056409f89db137e0f0c4e88d3912162bf42b489d90d1a198c5b189850e3e045424b413f800629d403d815908aa15a40d683c3064204fc82281c102b21ebc3a885690d1a2d8c38f806b043e266469c8913139a242a10fc71f0ad204547c8852b0a5a16dc21e86bf179904fe53a84550ad22af409f81c180c61a3c0e080c2827f2a942eb8a8712aa294c1e18a6b027e410424589a30252216c08a8c4f030106b60018a7500b227d403d815908aa15a43d7868d16c61c7c0d68063038311fc3848e68835b27bc2eb89f90ea227a44f1892513ce113c60e8987022a14ac2c98d911a621a4447c906d078a122a0acc17d1e31041e41888f91d5d01ee001807b0ad21e844ec811b0c2a1cb4295877f06ad03e65988aa2801b0034083408d8236061c0c0804500ae18540a3904880f7000c02c85690f4206d44fb83c3064201ec63b82131bb60e3442d885d10c6010457b8b4d15a622e4721850d0bae304c09c87590eb637ec572824301f22d348379059151a2b7a03dc569022a2a0463185c3035a14145e08159011a087c78881cd0396015c03d41ad8ad2045454085c317f60604394872d0a0a011402b8201035a2064201827504aa216c148829f109230cc49540c38ad2018c3478cdb08fe10cc06141b58b1a140439a8eb1188e2d6475681fd0be212442da8e34827f0f0c820813b0bae1512038c6011b4602c426a83870f92201c3ea8195036606d407c84a9056201c2074c25d00bf095c3d9400380be000c07489cf038215c4031868f197a04fc3d741c18006288c02c89ed0786)) (q (ReplayFast.packedGroup 6 0x249460d8be51812047401d4407971e24ac10c847d1b4a101c3ae8b810bb6133c5dd8f6f04620b7c16d8789167a026a24bc10b134111f63ae8b810bb6218c45c82a908f7037c1ab444d9c4e05b2225c5db1c062e04459841195c23342154c60102e2216c42e885f169a2b843fd82a8868700fc01e804116ed0aa66e9906f02da146c6e88411055101be00d806e815705b4055851a8553119415442f981be0d52154c4e3110221fc43387c90eb21bb209bc05918d9007600e8b1881570084055412787560d5c1d58ba70d950166001805912ce289c5118127141e28ba093c77100b23d6a074c5ff0bae2892055c51b0c0205b40558dd108ca138c02987d3110903360c9869905f101660018059019a25cc548893d147629bc54c82190ea203a41da83c3077a0f1c1e289ed12561cdc19c8a97024e0f9404a836f02520aa44d8825f04ae09745498ead026e36746f387b71072038c80a41378e6e24ac19c836f013e0bfc41a8c5f1aa2053c35881370ae50aa639b833906de04a4113804d0552265c0778f370f210aa619c8d4b0732280c7558932824f25cc5488343153203a41e189ed077a24ac19c8737078a0f1c1da8a6f147624f41f2836f0252112c56c885f11fe34a43c88c3d1a620bec4cb86b10b2616942cb8477136211341cc82a901a6049a23bce1d08ed1136537893d136208c41cc809f165a066441a444b878627b41de83b512e62a4410c8a6f147624f473283451b3a1c5c04f88351aa22a3c2eb853b1142316c3e588b1088727fc0b540e98ea229bc51d893d190a3c5c42d885d0ba62d345698afd0f1230f46988693096221f443b8e650886095c12e80e90f79110e43b86bd04b6098c0bec26501d327940718e76819b016406680f701d229dc5218945155e2ab40be83b507860ef41e383c513e224ac39b8339089a0dbc094847b136a095c12e8d110b56110c3fc8167042a112c6f3444395fa3874221447b8e6e0ce41b7812901ee089c02684511336364c2d681631eda1fe2228c3390732352c5018eab200d11361e189f1077a24ac19c8737076a03dc62e883915ea112c10a8833015231f40b1444b95b223fc69885ad1336166c61e84b10d6220e45848831169a0ef449583c5078e0ed43a88945148629dc07b8d9d0f7e37cc4578e1d1e561a5434989b515521e1c17983990cfe178c2798b9d163a10844f2863f00321c8c72388ec82fb1d445568947128a290c53b80f708921a342258dbf18ba33f4572892b0e2a27c422689b50622103455584510806100410a820504623dfc485890f15fa21c461e8ea90d6218bc0be8ea3155111463a8885b10ba2d3457e8f6d0f1230f42cd85ab0dd61af41318442889b03dc2258cfd064a31743a88945148629dc114825d1a22166c2d588771c3a23e44828b4d10ca1f2c47d8789080610046e182df042a379a225c75110622b645a6885f11fe1e242018401187a34c416f8215040a12c4349859b1be511264cd8d93088b16b479d417d91fa0c543f140e980b203340018a0f04323f2c5608db3125605f41da83c313f21cdc19c868d07ca22941b7812919261fdc3fd8c5b10be135c2048d5102a20bec04e8f5d11d50336001897712fe25f405789750e6a03341da83c312c61a3404a80e9077a24aa074c8a5015e25d419c83e506de35440a8809d06363d7447440cd8b4234c448188b911fe223c482886511f22d343a8891512d225bc47d87890bb610046b98d1905be033465687c9104e03a4180444395a63db41a3859b1bb910be43887fc801b2b940068ae680b31dc402c8f60885704d4820405980b23da2114ccfd1e62317202cc00305b203dc10c8db3125610ac1e183c704520e7402c422988560f1c1e183b505b208646d9892b01ee000c21780598876330c42e87f91166102402c8c91045217f221dc5a318ed10be07b843b08861fe46488129085e3a3a221c76301ee2b4c6618cfd18ba164c18f825f0f022b446ac819f0da110ee74782c520a910be39b833906dd0b163b182c505e61cdc19c8d4b15a2067c526442b85b2000c0bec21901ee100c73b885b10ba217c388871706420c941938b4d15a62b843fd8c130f1631e462e817d00b232442ed80291b79103633d8d6c87f30c8c25a42d980061e844be42c58b8a1b743c0427590b62d3461842299b46175c3f88141040f0c9c6ff41c18eb6174c3c5417d882a104451d8c7912d1016601f893d19262452001c003038200bc0be805881ff394413a4059800603fc4ee81c1158a2a6c55885a1146201644fd820711f223fc4818849111e22e411d8229154e13cc66a851301be009c16289bd05b224ec1d842d993ba295c4ac815b03563ddc50b83b70eae0ca41bc837b0526032c3f642c59516295c4ac821b1c82269450b8213162a2b2c1db87570652180461685d906f21f9425180b105b21a6c5ba421b82263ce2103c5a10eee1dec3ab86b1142e0ccc7208207137a1ae455c8b5118e20d4a09bc6850c8e190421d8de281ff07040018ac515362ac42d08a3100b227ec07f813710ba2b4c57e8d1b0c662b9a09bc3210b422c946ff8a8b14ae2564728813711f224144818af7165e22e45738ae504b600343db83bf0f72086c6d18408826f0c842d08b251bfe2a2c52b89591e561ddc3bd870f0eaa1adc689862d10fa037c3de825b15ce2bb441c8421084e) (q (ReplayFast.packedGroup 6 0x1644e983c305272eec4f84141842a32b2080c3a9074e112455740cd83362cb47d580dd00f21c94285874480770fec3c1850f00b200ec08080ab98da276a01dc03b02020fec3c18003028224ac5c680ab019a0a4c1ab82a9023a101a154c3fb0f06000c080803b028224ac5c680ab18ee0332149c1010076050449583fb0f06000c5c6843b019b02ac3ae8a53150e0a4c4fc84a3065211f45528eb114d63214154885b0b2a2bdc4248b4d185230cc1bd8789025a0332149c9a31f1633b439b80df052632145e1885f02521fec64842938896268a0a0c03b02020fec3c18003066605c41a7897f072a0cbc4d1403b820200ec3c183fb000605020bac8b91b9505c619986e682830f0c1de83b512560ccc1a9834f01be0e5c1c9839512fe27e44dd8d9313462d242d1812919221fe43fd880b10be06dc1588408820304043c183fb0a1e01643a8800312c22c143c183fb0a1e016408083bd13820f0c4df8339076a1cdc1b6800312c209f44eb8267043205044ea86110b421d440578d3116c20fcc47c87850cda232a0a0c33904321dc43c183fb0f5e1a1c49185a1015e34c44e889051aa21f2c18d8fe682031d440808b05043216843a883bd07860f141e3892b066613241a98dcb1e0a180406f85d717aa331c42e87f909ee34a464880b102e904062d0877100761e0c1fd850f00b2000c48a8969015e34c44ba88f911fe240c26a8b4d111e22e44b68fb10202258c67680df1b5a050449583bd11f6168469888f9169a1d441de87890ba6240c45c8fb111fe223c4248cd50a361c5c2118c3320e20b8434c88748283168469889031172380c47f888f120a2044432896f122a0ddc1998353069e037c1c9839519aa257c4ae84f704262f3c0ca81b7100e0ac41c383c50809019e1e189f880771e0c1fd850f007605045438a53000625fc4aa8059089a019c18f833706660cd4198892b11d61c644fc875d0156006425189a3154a36d426a83a714d632144dd82a910b62bdc4248c2906f204b414b82931b01019e3c183fb0a1e00ec0a0800300b211344bf8219150e294c033892b0eba02ac1de89a3199626ec642885b10be218c57b8849169a1fec45c90571b2e36ac0b884d514d60aa42cf8351065230a41bc837b025a0a5c1fb43518f121ba43c58219150e294c4aa89f90a822af437590710f7601443f98ed285530ef43ae8c8510b62d343c486e90432218c45c81710f1636ac4248af701562a1c52989550c023ec426e82a920e2039455e854113f20ca404d82e30ebd019e3c183fb0a1e00ec0a0800300b211344bf82df13460cbc2d1806685bf0e54717406782821e0c1fd850f00760164226800312fe08644ab83b5078627e439b83e506de229409482950472268c0788c910fee1fe43fd8c5b1016217c45a84d7036e10243008d5102a2019c17d84db013a0c4c4754295866633720bac03f1d0105062d087510f060fec28780590076113400182df076a0ef41e1892b066605044b187371f1e0dbc1f288a508f602bc3bb895d12ea24141098d5102a2219404e88e90812015417d897d0d1a0a3a0a0c78307f6143c16f85a10ea2016401d844d04321324300814101620d420a0cf050bae168410c86011b960f1c1e283c30ea205d43bb890511fe1f2c412888f1ba637a47a38d9d195a1f443f88141192205ac07880f518ca014c26e8d7d00de1ad414a82bc82eb3c142eb83bd12560ccc1e183b51c8226cc4d487351aa23e3c1b783e5114a054441a8889137201540ba44d58e6a156c68544c98b4227ac45943518eee2bfc69442df8b421d443c183fb0a1e016401d844d00060d4448a896f015e1ddc4ba88f9120a23fc4818eb1169a219444788b9020225b43c48d190802393c4b186e905be0cc42a0897b0dd62b746fa44b585b60b7c77e44a38bae3f4466c8497966e30c223ec3cb167a36aa23dc3951775113622683bd12560f0c4df83390e6e0ed44ed85a10ea2000c4b087af0d1a0dbc1f288a516be248c78285d713a235440a8831b013a3d7446e444d93b61d440018b0512c1112e08e88ea86a31d44582403b80763da216ccd271255057607a80e502ba0d741b0871106561e241718b3a826f0cc45d38def06a100ee09b82d900760e5c495843b899202ae2d180f1077a02aa1a1c74318fd0cbe2d180f1015708641a1403b85b2086409b803b065e0ed41e183bd12563dc40c4843b01e2168c0d9880d10161fec44788b3015510ee7b886e501aa2eec7c6432f84320cbc07885a30687376c1a182a8865f2e3c4958bbb0432100c43188b902e2217c3fd8dd30eba216c5a687891b0e36ac837884915ee3a3c1948c29013630cc1bd82e3052e0cbc096819302da201c40483870686014421d8d7e865f0864201885b10923a3c1948c33052e2bdc04d82490eba2d343c482e306f6218c45c817110be1fec6e98d871b5641bc07a80e503260cbc40288070c021edc1c384e1087728fc7588a32880f2e9c3d08497002d0aa643188b90432112c154403b826e00ec1e183bd12562eec72089a880770b6409b803b06ae2e9c21d87a106fb042c203432f909216542cf85a301be03d407285111836375c6bf88770f6e2024197819306f9101e08e80168077086401d847b068630ec2268d188687217c43187fb11723fac0b6403b971e24ac10c847d1b4a101c48e83431232) (ReplayFast.packedGroup 6 0x1e0c01d8083004213dc55d402180761e9c01d87a3052a020c343803b038603dc01087350aae2fe456089f70ea2079c57284f1039220c2010c1c300420a5401d8a69154615ac60082288043070c14a80830d0e18ac01d837f004225445418a4f15462b043a88d110b56166c2cc820f187a1ac435e86930c8e1e242108916804300ec041868706fe070c14a80f7076a0ef41e183c5125625445418a4f13ee2a8c39b833909e6113c1b781290a7a228444c8b2f0f9638fc67e816902ce00842c041c3852a020c343803b0bea0dfc19589511506293c5518ac109e6070a195c08300760b9e19589f6852b00ec3d3803b0f46020c343803b06fe00ec0418351080e0b9c55184f308762764041868700762b044fb8a69088a04d426489a1179a0a54358892b187a112e6248c288877101c1e1871913f226fc4f3875109923dcc66f898685cf101c4ec850f07f60b9c4be44078d0e1cdc10d8bf9087629ac4e4896d0aae1d446518ced14c213cc7b989911f1638321a8c08300760d4439a85571d590d461a8840715462b044a88a4f089627da10ec6870176128c10e8bf6880f0d440ad873716562a8c2038ac113b211144d0837d86fa33b2203c4f306a20ef44958ac113b20a543a88f7313410dfe39a8ecc86a3020c01d850f07f60d444be82e713b10d46041803b065710ec4be408380761e8c041426f84be26ca114ca7913ed083e3a88e1d10ce21dc114883115b22d3442f8f7f0282100a0f3c3c30a8a2b92041c1e70105080e2278c5b107a11320f3c7a70075020e01d878304062b0455a89d90ea2079c07b808315761ccc33d83cb13ee0f0c4ca8ae5154620c456985571c023552041c0f70ea200ec308808313ee0f0c4ca8ae5154620c439a8557163d020e3088a4f1506254401d821b041e29a43368427065a165461a8083106e2b6457588ff15e6325473f863883cf1d4455a8a4f12a200ec4be856f176e2aec308832b13ee181c10d826f154629a449584f3089e079c19184071f3601341168e92865700ec4be856f0ea2293c54189510bea070c2798aa30e6a2c7c41888f915ca1444698426f807625f42b78bb71576293c4a8878307f60d6439b809507ca181c10d8bf916422a8c534866b03ce09bc026888b06fd086e2b58c00828308140a0420380761e0c1018ac112a22a0c55a821b12560ef422285b517b6083c4828abb10ca0d445db8dc713ee155c1958aa28b6b26846f88477974e0df41ab420f97b623e457b8c5b169a083a10dcab51506254401d87831c8226e45ed8d0511f22bdc62d8b4d041e2aec1a88bb713ee155c7538aa3040a0caa107c751007611dc534856b1d62300455189f7026a0f0c1b08d170c9e1e22101c03b0a1e16d4495875d077a2b044a88a83156a25f42b7831d176e29a455d84771372086c4d08bd90b5a23e44828f3b169a219410782031efe08c420045b58a1e16d42b5831d12f916d672085b5176e2b045348ab5157611dc4dc45b58ade25f22d3c8471971167e3e28da48b3323e44828c5b169a21941f98f7f0f12100c37582151a85165644a888f165e23fc67e8c5d187a2f6c7958325064e3a722c6c4030802081410a823086ff0dfc0c3458193ca14322a2cfe1106115063a8823f0eee1c5447f88c30c7112d626684d1099e360a195c13507861d446088bdb096a0bfc47c87b915ee207465c8361065609c2225c3c30ea23bec4508899166a219457e890d0802100c61e8d3111f61e247bf80ad0d26112a26bc20b01e2135c591450d840a3792285c379049209c227bcee7183232ca274c7450ed6004a26bccb102cd11161058444899315ac5c9426195fe2c8a015c06d04c2013c01588c8832f053c0cb80dc89473b8405d447d973e38a218ec68f197a018c39084570e910b9e3d3856f0d0e3ab41858e69179a1c8422b8063170e0b9c1a7847f059213a418e430b8d0e3ab41858fbd167d11de5ed86b911fe230c579430b8d0e0c2a224c05d030d09be308844f09e60d6457d8b4d163a11246bc8f7f064a1fcc40f826e889b2bec3088d79199a2c72225c5ab1a851126279835918b607ac58e8d170bc216fa21dc7370ade3ab2203cab51342109c2d68e0516450fde2d5886687e713cc49c43cb84fa19ec39b8bb718320bac6b643518cf62edc60c8908865f166c3bb430b9c8a3ab2154cff117fe017411b81868203160427b8194807700ec7b5803b02020c2c4f8415d85fa11da080c03b0f060fec287805913a60aa40018977065e11241ca8a0d03561d445218a770652040442d885d15ee212457e8c2907960dec3bb8775025a15ec2d58e16820300ec3c183fb0a1e01644e982a9000625dc1978449072a28341948751020226d44a28a770802100c6e382fd05fe1efc4578343107e242c65c88fb02ba178c2be859b198d0d0e3a8884b15fa30cc1568774861700ec3c183fb0a1e01644e9800312ee0aa41978449035604044da83310e6e0d0c42e8afd17b62aa41858f3c86871e0c1fd850f00b200ec4e982a9000625dc19784490356100417d8aad0d1a33b414382771bdd0cbe1da83bd078628344f88333072e0e54557899b1b261d442d680f10eee241447f87cb111e34ac1a18a9c82030e4c08083bd14190aa601d82a91ed50ac66c9840285530aa401d878307f6143c02c89d3000625dc7bd8448855300ec3c183fb0a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8a341c62d0cfb1cdc19887a716560d4c339c123021e005a337cf171cb22b8a334c9d91c6e2682331c9f715460f0c09a8ae28cc3154c320903f0691196e2a987351c3d193626884cf14e63e644f446418aa614046238fbf1855010601f80411c3118e62eb8f168c6f13445398e7314ed18ce62d8afb0aee194437585b0894b109435b84a51b3515de2bb84f90a71181e3c183fb0c0e167c02c45798d6e15e2101c751047e34c438b820311f10c96227866d0c221d44026804f00a20a341338cb511aa233446988cf165e230457e887b121a0d341a286371e563dfc0af83250d6e177a317ce6513ca399a2bcc7171ffe08fc35985790b61181e30386178042273a303c59f001a00841738a5f15322a4c54882190c0e27b41e19045132e087c4d88609874e1782303c68d001a008430389b1044e382c0268143132d181e198873700421ae45ed88f9120a23fc57d88650f962a14461840304ce09f41da8a95169218443368d79025218d422f816a8bc30d5c1a783350da5167e3d382e687db1ae45a542e780422a5a0a1c00d04162eec676839301be24ac2cf816c824f070c22384bd059d03ee3368142805b1e14328400d824e1e0c1fd800d07f218240168a7500061e9c3d18abb0d0e3c644ec82e715462b0407d85c485531c943b5876d087a14a2116cec90f1106be1da83bd06da0ce44e0402d805a00343c183fb00061e8c3c183fb0006063e3d38ac0828b39bc2788ec6805b00343c183fb00061e9c55a8127001a1824317878307f6000c3d38a7515761e0c1fd80030f4e1d441fc802d13ee0f0c19081e7154603ec418885b11f22b9475784031a62037c38f8201035e164c2988cf7030226840e18bc1039500b63c183fb00061e9c4a88a4f15061d442fa850f06b21cdc10d860717f202545348aa30cd60514016892b028630f46988f2b0d6e164c0c789a10b6208b408a8cf50aea14c463781c30395063e3a881431a62164c61e86b71e562f6c19186110b3a21dc40e82a9117e32541f6825b04ca32740c78d610fcd0fb645f883107da18e406f8ed68553212457d8b4d06f232d47bf8f8082870c8c30888f911fe212457d8b4d163a230c1bc8cb51efe13ec64a8249141500b63c183fb0006051404a83e51642050c0168bdb13722c448178016805b113c308875111f223fc57d8b4d118632d43288f7f11f6099c37585e10bba00b404f8c6b084a185a0a2c3b5077a2294509833906de0aa40a286828c5f0fec3c180030c5b1e9c4ec4609801a008431943f98ade000a006c127171a0fe44b0802112e61d4400689790d0e2fe44b183c303ce25d42e28af7169a03ec49b878912f6099c3748733168917161908751106223e47578f131879079e39a81e6801b25841fc802112e618bc4b185c50c1225ec39981e7001a25d20f3c7510a02079c7f28593209d18264b083f9004225cc31785c512c60c843a88611001a25d42808735163e041a0f3c7510a023a1406f81e68b8b25dc3d3897c87f32e344b0802112e615844bb855312ea175c2b2896d08a625bc4b489150f060fec3b8875119e2257400687370c12025459589790b8a1a1c7e78cef12f623a422780c70a0a0cf40cb859507f225941f2819b013a2e2c04f81290a7e228444c8b3510ca2bf44868e4f1a620b9478e878687f3175c1de8d97120e122c489883107f20094583400d92c225bc4b4891512c60f0c8208d390276244c4328b2f108e0032304c771004225cc2b085530aca114c3c183fb0c1225ec2ab87ae8c1300844b9856112ee154c4ba85d70aca25b44b78969122a113c33681eb1ce6216c45888f90dde393c5e48e3c8b8b043408f88e888e703342e0844d8b6e1132093c12708e61e0c1fd80030ad2046c2e286150e5a14ac8188609030d171659f8eac80cf17140334473804218cc093c473004225cc5c6812712c60f0c4be868d0f4e3c643a6897712ea34e448988651bb625740908b3e824f258c1e185610aa625dc4ba862d12fe049c4ae81710a8a2592316c56112ee154c4ba8d390cc6242c4ae8afd02420d5c1d3895f17b625e43438cef06a63e2c6fc4473804218b423986338f060fec00187a7152d18b601089730c5a18be5fc868d12f918b639b83310aa6328c1a986238246043c47444b18962385a021c04300821952285c32915ee21245a6809b18661e2417186990a161bc441088e08c2f1adc31a45f98e82263a16cc3bd05b117160b887188b7f002c00a8dcc8447088c0e942f785ee2eda2c1c71106b9142e194875d0a16026a216c42d0a3513d627a8582805703b4015406f807a01ba016c33900590fc639e83f080e30b7403845bb932a3c822dccf0b188110a62a98c96805710a401544df89a2137a2ccc33b102916562cb8ebe81f30ef407c43cb8f4e0f2a18ec571063906d61e686608143154c0da406f814201ba1b9c41706e516060028ea4805b3e3c01645578cee1c0a162c39d058904e619381388a8b0ef45984509801e20b227bc7412065065e19e819689d3157c28444578ace3112166c393059911361cc84e8888b1d8c568443b8e4219ca203c6851e1d0dfe39e8ff2808f011c687406b8e6601aa1a8c73d18190cae1d18ba6852b0e7c1ab422988ae33e2107c3351e59070e25f8e9482d30cc46f540f7864e0d1a041c04702a6027201dcdc31b823682010c03b0f4e) (ReplayFast.packedGroup 6 0xb63a8800d0082097c131825b02ea00b40a28639128a2ab44da868d0622155c1438aab04ce113c3368cb5045a235437788650b19051612d826304be1d4451f8941153a321478b885d0ba62bf461e8fa91e5605f2016c00d02ea1cdc1da83bd12560ce40a284b5005905d63a88dbb14ee244410c8174805b0ce41e283c7076a1d4401685770432175c16f8b610b4a165c101c2031e561acc482890318be2cbc45c8b391bcd00b63a88611089e19b401682190bae16547398b610dd6169416f820390ee39f44f287b700a2038c680402d876a2ab44da822708a201346c9899b01de00b20a2c3c5078e0ed439b8a7312822a744d98e9904320db41b78aa104ce04a4308866d1546089c026816b1a0e1fdc3fd823115f622d43298b38808300340208145147e18e452141458ea2051439b850f0b3a18e4556868d0406155c55542038c722ab44a286370c22113c336820307da12944da8633062220c442d886b064a3994201847111060854272459d8ea2250454e8e210af321746424041801a1d440a28737076a0ef44958339008228fc25aca4320c622741b68e9910e2099c65a8a4a828b36ec53984b512261c5c41d404186720f141e383b5028a01042bb82190bae0b7c21780888aef3a64555442f842a1d4471085d709c22f1a020c3b5078e0f1419c8145085e25142eb8040885f19b430883ed076a0f1c1e28339028a1cdc287815b07f6088c4da8579114a3adc101836f1336164c06b83990d3a2cb2111c66d089e1d4410c8e210bae39cc2ca88b3151a17fc37584e11cf9051639b875112822a7410c8e2106de3a6442e87f902522a84694816b0c2219b402883ed046103ee0938607035e1b640a282230bf21844227866d0dda0034131825b0bf2113c30886f10dce097c2fa83590ea2143c217862f12560c8c07d8c3d0eee3cac35b8c9d0b621f8444c8576885f096c131825f041603bc201885d047f2b4c57e8347187a3cac2ce832704c9088e12f800d076a0ef449587a7044500b60b68d010fee1c5c62d8afb005a14e2111c5f90672158439b8223041603bc1b6836f04ce04a465a842f02cd05162b08751001a17e4308866d07da1b7431b862f12560c8c0a28593047d18be2b0862e8dbb003437883bd0dba24aa378c7a7149d1b7636c86e70bf21844227866d0dba1bb626884cf1e661942044c3c5078e1d446ce80891cca237c4188ad9169a23fc61e8f2b0d6e1bc46a187868dcf1e9c4a846dd8ac217d428786110cda0fb42bc8eb70c5f1e9c111c9b9134216f411145798cda18441f683c5078e1d440278051046236747ed8e650c5e15e463046d98f4e2a8a365c9f31ce218e42dd46a78c7216ec4f8469d821a047c47642df9ba6363c82f422387320bcc16f87250a0a203c00b8005023e01dc1114637841603bc5f7840285bf14ac6ec810d002d049e303800d02b6049c16f85530c6e196c33ecbb7069118de3c183fb031e198216fc12713b6003455282df13f2019c09a818f0d4e2aba16fc12713b62a945358ab7001a18dc557867d13460b7c4958685a0ae0ef478a467d8bae06ac06c8abd089e19b473681eb076a216c6ed46378c0e18dc00641278c0e1e0c1fd812713aa19f4341c66302b119be10c866e8cfb2a7c00686631552175c3c1867d1ce23c5a33eca9f001a181c3318aa90bae0cc4681899d162e0e5449583bd1e2d19a662d89388cc71e9c55a464d9bb23d32225c5bd16d6050e2948dd9021a1062093c607001a049c0a1815b0cb62b241a44143824e181c0068143089617e62b087a70bbf2edc55d4143801a050c006844b83f60ba64e889bf13a60b361e181350d4d07ee00681fb059a364c10c8f7b153a27c41ca8879026a24ac2258bda859b1664166863905d116661e18719130e101619983cb872a2c5a174c9f11336087c43c8f7a859b27bc4cc821f02423ce44d941fb84161a1434681fb1a0627c41e1821f026a2b8c4da8253809a2faa0fdc9ef153a0f0c8224143828606be3d38a688287050c105862d0ac21e9c33489a10e5a301a0a1c7a70c2219b43268663154627dc5278951009e014409a844f07863a9c42184030d6e1acc135826d10b6316c2ef41278c0e0034093814313920cc45308751001a056c33e8a630bae307478b8991077a2c5c1ca892a824f1e0c1fd81270cc21e0c1e587a71575049e28085530f0619241a486410c5a049c3d3820b0cd1049e1a48c470b9e1cdc2a987830c8214041fd83310f4e180c1a98e911bb219cc22388a504ee12f41da88fb1226242c4328afd080a2f6c17d89b9059a049c129859882871cdc303800d08a6050c31b868305d207ec4e889d30bae09f40d78f1683f70fec19885f91d32036413e81fb162e199c1ca8ed485d3275c550899f15560cc458b8395074e24ac17489b68d0706ac06c8aa11a062aaa31bc15b0d05050e3a8800d02b619b4341863702861a7449089c513a2274c22785d71ce608642ca8b6103d63c5c37585a510b622c473e8b391a511a7634e86cb0bae39b41da8f168d971a644cc469d93361a660908cec8287050c4e88d0313a5050e0068685041619b430887370ea20cc40a18791183a23e4482868d15f62a1482282670ca71e143294143835600343368a9d089e1a3434c89b517d601340a146998c222f6c47c890515f607ac43286510f0a0ac2342caad1a06)) (q (ReplayFast.packedGroup 6 0x27c41e18135045a274c10e814f04ce3fb442d414f86660d3c1ca82b0824f1a1c3a8815b0f060fec39b83390f5e056404a83e5165608a47e7812704320c2c31c84031e2e411451f89411542266442d885d19de2d3457e88d11efe1e246988505021a066c06e814f0dd6169404e809f17550c2e3c1815b16560f941fd809506720ed41b7812906161c8c30f86ff06490c2e6298b470ed61db421e863f0d621b3461e9009002623e42eb88bb1e122162154c68717f233b42928123021e107c321412782b61a1c39b8b2b07ca0fec04a83390552274c18587230e52187c37f8325076a0f9c18d8127133633bc34e88ed033603741b480ba824f082c077812708050c9619c836f06da035c1c2838b05da0afc3678d7120021c2c05e84ec8617314c47685050e5e1dac3b6843d200e0b26366863e855333b4091810f11d907ce12983230ea2216c6dc81f281a71cdc280804b06720d2477f8b59188e30ac06985850eda3a446ec872f0c421062144c43d04f31db459942478e5e07263b6843c8113244c485891110ca2bf445c8d291c3a02220dac87716ea21a402884e10bfe22f445a87cb10de2dc4218846c82fb0ce41e54041817e0074006815b0f0615840be868717f20104399861d0f4e314c0da892b0e32094c0e4850103ce012c4f489e3130e07cc225840116a209e47dd82fb0d3e0a2437e41c98d0e187462987330ac22fe42fa875108a60b240358e5b184a16f447380490a0a050a0dac6870c3a314c2b087a70e662fe43a88783036a0aa40d782470b8906d622981b506820cfc20d41af8e6601ac17a88e70ed606ba020c01d017e15843438bf902fa00340ad83490552158434385f50a1e1d44020830b0642171457b8b4d127e32e447d8131025a2a840e4857d0bc61f74453430b8ac21a1c5fc802c8593261c4c689930b762662020c5610d0e2fe402042a98ac2140439a8f07188d094e10580ef1b3d07ce19183bd0ea2216c42e8849169a2b4c57e837b11f62c1c61e8bd703c615fc07184b0836b1404397876b0552180c2a7417d817e007400683fb02fa24ac31685610d0e2fe40ad821d0f4e099c0248e531d5a048c0908e5f0e3a1c84321834f0a4e0ec4164828f03e6019405e860d0b9e06d44fb417d82fa18b20d7c50520a505f62b0868717f2056c10e87a70666099c1a98f1901be04844fb8aa313420f0c09a820b16f20d8205fc78307f6167c02c859f003a00340ad878307f61a1c01089cf1522087410c87af04ce02fc49583bd0806216c42f8af70ff6026c4f68bbb04ee33b436980df0762094c0b640bf82b608740248a9104321a1c3a8833306a60d3c1ca89970b5202fc4f6830b1f7a0f0c2b9874717be2f4c0928b8106921ca40698cc0817f0ccc1a7839506a6037c0ad8bf90ae602fc1da83e708060c6c093c85f051e1fec6d340bf969235440a8831b1f66049200ec00d0c0e049c00e8ab714a625540be8aaf043206bc49583bd0eba0c8c6cf8a89017e03bc07180f310b6096c3db8849169a20141bd878b1b56174c0c941af955e086455b815b0f060fec0d789f907860c840a289a308562a942a985010e6a196c1a4865d0f5e0e3473b826701be2814711420387862b6c64241af94d62abc4ab878307f61cdc19c8159154a175c0d783b507ce2b0418d8c8510b6122c2068abc835f3a641b7836d1cba2af20bec01d031d051610580ef1fbd050e0a1852a803b181c3c183fb003a1a0c303801d0aa61cd4280804b024e00340f3875102b61e0c1fd81450cb6279c4f489e3124a0d2401689f10f5e08641018987035e19bc0be8402835f154c0f389f1124a278c4f487510f060ed41e383c50e3206bc4d486b904be088c62f41af8d5e0bcc6c88428828b181c00e85530f06051411f417d90ba013c5698afd1baa3aba0a2c607024e0074280855302fa05140d7417d8c0e049c00e817d0a02154c3a883250f16173c33e8c46864b097c3a8800d1226242c4328b2f15fa100c757820b064618bc495417d801a154c3c183bd125605f411fc67d0c81088e5ed82ff120a1ee45978e64840703bc2d48ecf0f2105f60d78339076a1cd42a987510de205f42668dbb121e2edc438836d19f629fa0bec5530a02051412f862f0bf203bc10585530a02051412f83c5078e1cd432483490dce2d64094817d10ba1fe4204816300a208c20bec25b04c6097c11f41458bf218443368ec70b26150469884211252241207dc5931d8d0076093800d0f0600745238a7b153e1b2c532800d153e29ec52389490ea21cdc3318aa90432175c31c8b61076a0ef41e383c50b4a165c49583391d320dbc5598129089e14fc450889918b6219457e88b11a520574044cb3904610076093800d003a03ec0448a6113ce298c1e1863881131d440ba8089028a05f43534145947e05142ce408982ea1d441e183c7078a278c49289ef13e208642eb8b610b4a165c044826304b6080a044c42f04460222116c3c30b7503ee3a880410db205f407d8dbb13d2244c19085a682fb105420b89e30642195a07dc5f50b7600b2020c3c3005b1e9c4fb401d88a6049c3a8800d0c0e1cdc07d802d14b628cc49a8a6114c608642eb863916c20ed41de83c7078a169449583391d320dbc53381290c22007457e8e211f523cac131825b13ca32743f0401d843221743fc88b31a5205ac0b38b390039) (ReplayFast.packedGroup 6 0x407ccac71979019e2eb8066804301b401089ed151e00342cf82cd03e501b600e873719ee01b4111814e80db008400e873719ee00340ad8b2b0002086c0f9815900da306a051c0a3036d028617985930f6a050a04ac505002d01b654786d3048d000600e8eb1024e063c00e8459001a087c07c815905d2079c1048219028a02842eb82cd12560b7c4f989e907360e744d48095130e097c1e383c501de3adc7ed834d015220e458c8cad0f8e22e4000806d10062b2c0ca81b0828b2a7c4f783c3028a080c1d6826e84132a744f88aa9078604d41048a41127d08265738ae504be03bc4da83ad133503e600e800d024e11641cb83ab1256094c05082090f4203e2129c00d031e049c1cb892b00422a443d08252843f00740938c010f42159417341e78efa1dfc20341598f060fec02c8616824f063c00e800d0d1e049c557814f0aca2fe44fc82cd02b22a92093c275024e00740bac56502b31cd465e4127803a09d42b282b1003a1a3c13a856517f2143c006818f024e0ba40fd821903ce05642eb82cd0c7205d416f8c7b13c602244c389a907321c620acc94102b227ba0fdca9d148629dc11689f0824f007434782750aca2fe4287800d031e049c0fd81e6824f00340c78a9d148629dc55489f1026a049c7208395136a364c10f4275803a3ac40c7800d07f600845478a9104ea02844958395048f340c4cb41e78f0639c431c8a9e824f24ac19481271851063e3d1818f003a167c10d824705b2003400e856b0bea1e9c52789f7045a079c55142d98f4e2a0a162cc3d1a621ac42c98406848f1e8c2cf862d003a091c3ef84c885631f7c65e4247801a00743d382b112560ef41628df11b4a216c57b821b1d6227dc1238aa2858b0ac400e856b07f60aac1d88e370e3e32f2158c7a7072a26841c9800d0f4e082c4dc801d0f4e2b0455a821f043627da121c3950726260a050c3bd0561019e5388cb9092e3a2200ec01d0f060c6c12180a100ce007400682c505b21e841ba84531f9e1e845518a69155a2aec642844f10b6316c5a68fa2864b2a8c09a8a44858b028418d8067003a003416c832512561e8416243258f420d0a04ac095028a04d42158325133505164e88145133102564df89ef13e202544c3434388a60d0c1ba87330ec60ce413e80d9176e3a6428e8667073a23cc3c0434386860dd64fb8aa3155a10ac4ec4343956a29a45518aad1576175c336844f03d62622050c31b003a1e0c3d180a106850d8639b8ca305510d0e00e87a1001a007418d87a30686094c49543439f4a19cc3724325841603bc750431b8446007216cc7a300390b5e3528388858b2a8c1588aac84a72a8c55685451c12268412989f685633c546cb42758f0601644e7425386623292123c329197107ce0108a90812b175c0778ddb04ea39da033c01d001a0ef4495878300ce02540f982438f4602820f9c78307f631b43d18058812b02543d08a68812b0ed41e1822302b602540f98e8e812b0f0c0338c6d0ee21e8c3d08aa31ed627dc527895115061cdc19c80d9012a2aea111c0211ebd019e3b882d900cd07ce39b82c506721d8c2e1839d088a1e041c180d71ab20bb41ba41af8ef6064e35d86b510f905661e182190ea20c8420182031d4e3c5c73b885b04c61adc35980e309fd049e1de8751107e2bdc420884b15fa216c486837b1e5630f46988da511f615fc73140bf84fa19dc1434089878a0f1c5ed825f120a088c4328b2f081239942864041884a1adc2378e070ee90076006801d0082022455780bf12561a143c183fb024d053e0108a98817f1e0c1fd80bf024f00840ac8a98817f2abc0ad8aa5017e27e41e1842b026a276c538821d04ce0d8205fc02115322abc55285d708a629ac4aa8a53150e255c0ad87371f9e0ce45958abd0552276c04a848b1311025622785d704320ed41b6836f04ce04a429f88a1113a316c3e58871116205ac0b38b710bfe014407184691b3a195430c87b68113063c020c01d001a1e0c1fd80bf00820224495809502b20ef40ad8175024e321478b81b510b6175c1858af713de25c410e4127877a1a1c5218a9d13e20ca41168cb913a62bdc42d8da5133633bc0908f8b06a60cd44764095877a02240ad878307f61cdc3d78159012a2cac1548175024e321442d81f3169a32da093c15b077a1a1c3c18945153a274c0f982531b8e2a24200899b042a0bec67788ed018e049c4da82310d9e2c346b882d70dfe40d4032412783e62a2410a83bd0802371c1298323128a1d441a182fd121605043c588030bba064c6af825d04ae2cea044c78307f605641fd81270d0e056c3c18175029e0864044830b043a0ac43d780491ca6037c72f86b10e0e0a3c026816d0ff21fec57e885f0ef632142d485988113143c31581b507860f1c1e281af13ce278c49289ef0e6602244fa41b584321d4431c8c8513de28fc4a0885b10ba0c841018ea7071a2d3457e8e77004a090c3c480e30f6e1a4c77841af8432114c343850f0ea218ac3c183c3078e0f144f389e3124a27bc2eb8d0316c2261c2c98cef011227d430e806b0cbe06bc47386f70a0a0d04086819b01ba091c5f340898ea208642eb8b610b2e169422781b50dd60224712430b8ea226fc4e883c3026a175c74342b18d0e087419987af00920d4c2928fbd021e190c5be841e829f05d40ad8a43153a))) (q (q (ReplayFast.packedGroup 6 0x14cc26a8a6d1f621efc45785e91da236b2040c001182900a6007892b076e0ed40378b49025224ac3cd808101ea00a43ab81b119da266c7a2899881eb2d24198850f07f6056c0a88799177633b41d38125047200cc072c0091d620fbc041830f062613ac25c84931f9103460d889a081031dc41fd8081005300047c5802881030ec45dd402983560cc401788a5005233b2037c3b700d31e644fb400f801e133c0348a77043201bc4c980f1031d01be0348a7706660e5410c84cf05f2063a034c0010f362a2a01dc58f16f500a608e8e0f1a9e3732011c12906a1007e08e8354803728fc4a08b74801f003c105814f001e0864105800104060ed400783fd077e00a409a85330002082c0348219042a0814199824701f20e141c181890522006c35d86b5003e022463587a71be5007e09a84f30a660efc10c821511f2241447f8af718b61f2c4478cd90ec2007c01d81410eaa166c07a8c651c5a090c318401b800203e410a82050036022470e877b0b56082200dc8f9120a2bdc62d88250ec20aec15c850d0282008c00d8e2d110d00a6000820b043208541028fc70a1a00a40a040698ed207b44d240299f8e1efc1c388ab0bce3f1c1998247024e03e476583850706088c0c48291048200a40c9808902b2240a014c01b011238741fb877a803723e448280d1104a1edc15d80230571003e00785ad01e2006c1bb800100d22f540c781b110ba07a401f840905fe0b74014821a80d3003c2d680f1036a006c16e82ff001e16b41bb80011f8e00a410d81e5036100a616e85ad01e2241440881b3036e078415a8cad100604047ba401f80020f0466c81350bca345c453841310cd003e00d801f0812217457e8e1d10b6316c1998001048e003c01482f917a900a657e80890002080c1e08cd9026a179468b88a71156104c43385ab0141003e00f840910ba2bf404488631172000400782030b423c0c05081e919c9003e00f840910ba2bf40448863117200041e0800f0b423c0c0508ce4801f0f041df8001048e006c00f840910ba2bf470e808915c2208c42f885b06660ed40938fc71d9607ec1c2838303120a4406882230482003c5b48777035e1aec3878adf01ea01a428c8029056d003e19983b5048e049c1c18ecb04460a7c00783850ff601bc04f809d0332079a00fc01f00360b7417f82fb06ee000412581630372022470e87770ef6086c38686bb056602040f281e91e0a063c45888bd1166039407a8afb0f962b8468d816b1bd2064c43387d31042236c02986f308ce117c32882ad04e605120dcc90512061f2c45c8dd320263c0a0b1c24706660ddc1da850f02b6049c7e38ecb05260e141c18855045a07540f280df18ae035410f8009001e0a7c1508125013a067c0de81b9002a139c062804d02c61fe45708afd0eee1dec38786b11b521462125c5a10407080c765422d8666091c1aa42238666091c111401f80360b7417f8001078208b410d88f9120a23fc62d87cb111e007c27981351a5614f4289816b01ea2b3a00fc903117223fc44789050f96091c199801f1ba63c0c3df88af0bd20be46d6421b8112086c35d877a835f3f1c00f81fb0f7e02240d74247872a26940f9c7991341007e4818333076a049c7e381f303f61efc1c288af0312179c0ac8193003d090e125835e803f3b2c19983b5024e07cc1c181fb1f8e23fc4478905003e090c07a842c848723e419983b5024e07cc1c2818901a23f1c65681fb0f660904111401f8f7e20943e582ab10fa1a4417682f9003d08b61e0801b05ba0bfc000859b0b56086c48288ff0f962094037c5a1024e3f1c03741278ed23b2a037c7bf195a16ac2cd85a105560ccc1da81f303f60e0c43e81930d221d4c1768127003f0a440ad816702da01bc15e801f199e2c64120825908b2088c10e8ab884470d5410fc79b1bdd049e07a851118ca049c30d87e484370bfc70e820999361e64635420384061e7c4cd847b13e1080e4d0847b13ed07ee5218a570f3e293a0f9c395134a079e4d0879f1335006e1da814f03ce217400d82dd0811079e078800117aa079a00dc01b029d079e2d6880b15fa06cc59181890e9e2f8c7ea89b4803716b4078801b036b102442e8ae115fa3344591401b836200fc2d680f1036a241447f87cb1022223c0b681b70a3602a400d84af0fad06d60d8803f0b5a03c4591877b19a222543e5881102da06dc054801b09661f5a0d8c4d70e1e0a2a0c7cbd511663c0a0acc7550b3613d20a7c2431c822e9c7088db5130505160448c27049e2b7a093ce2d01f3295c3cc8a4e81432bf40448ae10eee1dec68d8de90ea612b43dd40898eaa0cba036cdbb0ea22a1a033c76b05ad00b683387b6804338b458e401d86b60d74136826b199d00060008735197e0072000c01d00021ccc67b8020801b04d40334001805a1e8403683c30112000400689d908562a8a036c02d00da3a3a044c02d0f463da2000c01d000200842b280f8805b0074010856508aa01b4006868f005a049c0508219028a27e44f780890bae10dc16284791206136c6e7414587860514552842b13b5051618581b5099e3c5a050caaf03f6274a044c9f113f2249c4f789bf13d224944f189f30432175c3a881b50112340c5b083b50e3226a40508986805b01b401081270bea003401687a715822a8c4ec8a4f150608b2093c01d0aca) (ReplayFast.packedGroup 6 0x230c48287cb04162da417e82ff0cda3f4c01586450c6a09642328ccf02d507ee0778ae515b2217c10181fb1bb5075e391900a825b100c42d885d15ee2bf42c18774816b1e5c05a820481f708640eb821a816b04b407d80b50f32341456040b58d62003c1fd868704862d443cc820919de02d439187670eca10f431f40b587f61cf44a980170a0a043419e819707de28e404e82a3016a17040dcc5b71a4103ee0968209048e1e643c190210496276402fc35915822ad402f825f0aa6140478c85df0cd606e430880fb19c5092e09686990411091e3cc879b0e7a0d643c1800f07f6056c343824319de3c64595824b128e1a7447682470a0a0cf40cb87690ece1d941f7809d054a401c2e080b48497276402fcac112a22a8c5278a8300a7017c02942478e7a251c34e88ed0a0a0cf40cb8a3907de027415180b50b8216dc80340b58a0a14bc21e819d146a0ebc05a4209801e0822121c7990d0e0cc41f78ced1f0e09dc36941d78d761ad4191875705fe0bf41598d7715d22d844188ad90b2e212442f81d716e908f643b87551de107364f281cc84371aec35a821905fe0bf41598d77043620c441c8ad918b62bd445c885f0bfe17f4201859710aa219c0f288810a7e05ac111c46109c5086e10c83451cca1c4443b859716c1014e10c8053043634a2029c21905fe0bf4111805310622b6462d885f11fe100c3ba86d710aa1c3c6ab422384321c4438b877511f2241462d886508061b5c6ab885480a70d1c1a280f301c6095c6b18de70f6217643e7805304461dd2029c8f9120a240c62d87cb117214fc0b585ff08c2014a02fc3230eae1dd462f88f9120a0bfc17e884910ca2cbc0eb8b0715d232b407980e300bd04b63cb812c836708640d9422d84be2b9a096c12d00d1088e3aa82159c3a1dd43bd87110b4a085210dc85d16d2317c5e88ad30b4a165c3888753042b21dc0e6c1cd068d07b60168876839b038c016412d825a08120decad315fa2b947b3877a825b40840de812d02b106ce09a81b4825b086410a840310b6217457b8ad315fa07340f6812d03660c843138b13153d06ce4ea89d10d7206ca096c85d15fa387442d8af71e16218c45c8ad30aa614040938321127e2b9c5898eaf025204b412b825d148e29ec3aa8b9b15be173c54641ed8432100c42e8afd0f0600bc10d85530a0207b4025892b0eae1dd43bb821f8d62164c5a8814284370864201885b15ee1e644ec8627154507b610c840310ba2bf442d8af70f0600bc0ad85530a02012c0f68593184e0d74050c12901422e6a0e6c2190806216c57b8f0b10ba2b4c0078a6f1476273c49f8ae7040604c412b82ff05fa073210ac799042907b62a881ec842b27645278a8312a207ec10141bd837a08163cc89b8837b056400782050432100c42d885d15ee2bf410481bd12560ca43ab8cb9042a1dd43cc8d04842b04843438f1919de3e2c1a9833511a108263cc8a96840b0edc0de892a84070864694885d15a62bf45738ae51c3a095c12e80e30f6e1ef4778875503262b7c2d28b6883f70f041df82ff1aca2c2c0f041ed8e76140429581431d3e20041a441e78d72097c7e941e195ce095c0e6cae704ba379a0dec3950bc106e6335868d0d0e2b0455a8d0504be3ffa014c02915c906d657c84028363098c504418d861e2efa05ac1d1016a073202ac6c914021b044dc404f826a3a82011c0550071003e01180011586000401187a715620864027800f0f42100c562885d141e2c145ea89dd0eae037c0788a17048e306a027c001004627ec3d38ab1009e06320d7c0011ec902862e780a080471e6401140a196ce100a011c02301e2082c007800101423d92092c125080504de0788b1a814316b420180a108222172050c2610805008e3cb802281030c8419189de80df1b1436886c11569008e007813700de276c7fc8aaf043202044fc84031c96217c49587fb00450206557800f14b901be09b806e809f0284040401d80a2013c00e4137826e0562040c00f0102132c2678b64826f04dc0f9418f87d20db209bc18f001e06c40078c1b0f36037c09b8bd50af1063e0d781b5072a24ac0078757160a000403484f30a6604d4194835d1c26195c41f8845099e105c4258ae110f60de41bd8761031d06d63cd8f7b01423d0a0d9cf27197106be00781af03630e544958757160a40820d7c1af0f363dea0d7c00f0432100c43188b91b96020403441a996061dd20c7c57f03c61a6c12685e5114e319425540a1801e086458284030e22334a040c00f000208642d08b0508061c443aa885b10ba218c57b80a111720d744558f05026217a2007c0810002003c68a40238046324a0c4c6a905e21bea0b1c49f002616fa0acc7991581053e16a82cb0d8631ca0a2c23d035105062d181b28103003c00087991ec9003e0008081001e27745078eca815302a468041278f322762092cf6d10b904060ed8ba081a319d437c4081801e01be3cd815b0a1e1e644a7401b94e6006a014c1351fd1003e000800f00521d3c0378a1707720eec1db89fb00020202037c0290e4e0ed4037871b06de04a4452879906fa034207ccadd02cd01be007806f125503d61db89f68053003c49583b907760edc014800113f624ac3ab808181022ac410c85a10eee2d8447f8903111e22e407a8aa71da2331207acab10b422a2c4ac877107f6)) (q (ReplayFast.packedGroup 6 0x12e0e6825d1cc901061df82fd080100fe3cb802a807b147c69f402b8412049c002803f00960564495879900560aac810803d0082016a02fc67b010501063c1802b05561e64495802f19ee056c595902100ea017c01e80e301e608643ab8453064625445278a83154629a455a80a9076a0ee41dd874b0102020c55d844f0cda010460f408384fa3a6439586648103086404040418cda184422780f30252057c1b5804104ce03846bc405f807a038c079802f02b62cac67b8bf90cd600bc10c875712a625445278a83154629a42ef8fc30152113c1da83b90776017c0948c1f01031ee411887b70812096c710885c80bf0dac1b782670e5a35e40a28142807b08641918b071a0220e456c803d1172217c6e5805f080501d63c1802f19ee1a1c67780bb0092091c3c1802f19ee1a1c8008cef1d5a081412580bb16de0cf40cb801303ae31cc13d872f0b6e0274297830f00ea18f4167404b824e00fc10480050f322b043c1802f1e3219746238793114a173c2a98b5902a2140449587990f3600ac1fd815b0eae012c6c98aad16c2164c2d48dd91159012e3c1802f1e3219746238793114a154c5ac850100963ab43cc8cf70f36050c2c9820301be14b47c881c3006202d40e280e506ce2c3c1428303010500fe10480050f321e0c0178cf70f3600ac1fd815b06ee1da419c83e907ca0d4474c8129007e086c06b82391b2628d41c2829d057e0b0c37d8d690b9e07f441a85ef092213ac0628ffd0fee1fec62d88b5155a17f404085a91581020607f8998807f1e0c01783e9114a0ce474c83510f36154c2808ead06fe011c3148d4b16e50016093802b05560204002892b0f361e644fb83b702a600fc10c8aac82a72abc0d98aa481c3233457e8e210fc23cac12d8c9c819b04d40d0403f876e06d401f813514e628fc0544005824e001404087990f362ab44fb80e100b703bc4d040398e5a1ca458040058ed20204093820900560fec0ad82f3073200e42b0805b012a1e6400b800500ee3b0c04580cd00160a74165830f07d625ac04e40cd873201dc7618005087e1704011894303a623dc04e40a180ee3b7c501808b0d86002a04ac399068211ca045c5b71bf9016e066869c80730824093808100560bcc3cc879b155a03340a9805b00722b0202dc08b00ee016a045c2f3012a141420e841b01150256179852d0a5612ec226841b0832022e022808b123d00e61048127010200ac179879901421e6c55680cd04321e0c01780950ed200146a480390e5a140c3da816307d60a740c6403980ee0e64296852b1c4600c42c9829d00720b4c17d8ee282a700ac104812701020bcc3cc80a10f362ab4066868f0cf602541cc82f3000a01dc761827f161e0fac04e87b5033234ec7114095812a3e4201cc39900ee00e452a829d0595033608f80cc81430bcc3b48783005e0fec0ad8687200233bc125879b0142033407a872d0a06058a07ac52d203e14aa070c219048a0382066c21901be0434468802911cd02861cc82f30d3a23b41a0844d0199020609382090f321e6c0a9892b01022ab410c85010aa6093406f8e850b2603d44fc83b7014206d207acbd7120a219407a424d84320d1c56c885f01eb03d4201424b8d8e2eca123c7570d0e037c0868b07040a2b644728b5082a71e0c093815b0412154c3cc879b0056054c5568d93005e2b0428089f7134203bc2d48e3b15c9054e2808783005e154c02582f30286170422681531fba106420d901082a7154c3c1802f02a50816677841f2009049e1048783005e056c0938799048e2cac10289d8848f1e643c1802f0aa6140478c804b0cba311c3c78793114a07ec4ec4245826a2a8a093c2090056003c093892b048a1e6c12387990c12364c4fb83b70652100c42d8af719722a8a123c9bf13a627441db832904322db2122c783005e056c121c553197a054e78c8ead0cba387a093c02b1c82049a0a2c5931c62233205ac0770f0600bc121879b016a051404b85ed02a62fa465d836b050209f42a6860b17f1090e19e8d5c84371da419c83e906a20e647da41a1876e06d2065c2f3033e068424c40b5811e0c3c65d40a986461d5c201885b10ba21245698afd06f20dec5838ae917ae1dd41228697019615ec079826480bf0eec1dc83230f8202a4118405b80b62e42029c3b719fe2bfc6ed402b816a0824015835900be086c3cc87970f062b048108aa3134226e44a88a4f1506014c4ec421b8056056c39e80b50412017c5958799040b19cc676405f81b21cf467b83490aa614046238ead00961e3c3c988a503f61e643cb8783158240844dc89d91a0a017a0fdc33103f503ee21e82c880a703bc10585a900a63db407d8b5a84072f5c5858b0683f740f41a941f382ce2e9476e402b8f2e00aa07fd0610a7d03861908e7a80d31304371402b82b2081481081f3040601a42d482190f0600bc00781fb0f32341454b8951149e2a0c55a877b11f224144818b6910ca1f2c45c82ff05fa1d3472887bf195a154c2b288e11f123b745518a6909ba17443e6802b01fe03b407086f50ea6184c7a441fb816a003c1fd8799152e25445278a83043607ec4ec421b8f0600bc3a68b6f04360ec45d3867306ad086e3b483330e5e0d4c310867284071a3434786870cf627dc5278a83156a29a40158a7c83e702d40f9402b8c221ae42d4877b11fe) (q (ReplayFast.packedGroup 6 0x270c5168f550f323d6402c801f000623c47ad80191d661d2c2a980830a0a04340cb85f3125e04342828197060e0cf40638565143a08a42a98e0b13861cdc03c8a291a7a3474586852101d310f43918fae80f328944fe89670ea224b450f8a1901822bec5a68d39076a0dbc1b680d704ce053c5968cb500f216dc5158c511a8d0306191883111f22c1c1a28fa901e62822041c7371656238a03bc621161900665168eb30032007470589c3145a3d543cc8f5900b2007c4fe8323000623c47ad873712ce1d444968a1f14321d2c03b86b10d9e1dd451488f9120a240c4248b4d165e22e46d581b5068a03a451b407785562e5476f401f8e6e1e64001833905e60e6409381ef11c601dc045801f087e170436a8e8503a6074426380d70181007e4978d4712621dac36182d1062a23f200ec01d003e278200ec0831eaa28b43cc800312ce00744d58f5911e21e847ad8737028a05f4345898b0b5208340ca8a2917b6240c45c8b4102a31984512414581063d5451687990006259c00e88f11eb6288c0a28089072a262a00fc0831eaa28b43cc800312ce00744d58f591eb623c400f8a2902a2262c1ca8ba71b6a3024471415197b6240c45c83590006259c04485a9041a288c5a080dd944a1cd4121401f9eaa28b43cc800312ce0074041833311e23d6c33f801f080a262c1a980df01ba241478c87cb0365007e5168f550f32000c4b3801d01060ccc4788f5b144602244c58395003e302407acba711c503760908123021e262c47185a91a12308a041c9ab1eaa28b43cc800312ce3d647ad875111e224bc4e180590106278419081ad145219fc06e8a250aa6140407f898b01ea2b6447f8777043e30f207acae501be347407a40dd8cfe03742b282c5086e0664482852d165e3fba06ec1350a660c843a8892d143e286450e845301a628ac399861d0cbe199437482671c4a2cf41af40d3801a0f4c1ea81350bae0c843a8844f0a7e228459a8b2f108e24340f0835f1c4a192c60f40839eaa28b43cc8f591386016400188f10f423d6c4b3801d13561d444968a1f14320ce439b818d076605640418a250bae078c50e845301a628a433f81531456113c2ca81510e521884471810d03360374094853f1142226462d8b35165e1f2c57e88b1121a1ddc0ab8e1d01d234e417285a5039a2dd40798100810701642a98c01010506367aa8a2d0f323d6402c818d03c71594600418d9eaa28b43cc800312ce007419c8f5911e201644d58f5b0ea228740418a2508a6175c0698a2902a628ac22781510e4618840b2898b02b2238c0cd818d071105961068c7a82a319fc39b833902ca054431f41658e6e0ce422081650e5e2ccc2788505087a360c47186bf05421ba46a641538cfe1cdc19c81530c3a314414440d38e6e1ae45ed825f11f223fc5a688c31a723f4c1da809b80be28aa041c0590aa608fc28085530e6e0ce406981530c3a0594397401d803a026c51689fd13563d647ad88f11eaa020a074c2170d16287478c84e101d105167ac8a2d0f323d540a240838f32020c0a2c0590289020e0ad8083028b2eec4e140838e6e1a2c50e868d1e322cac3cc8a25045203fc4c5814511c60cf408681e3076a0dbc041812901ae28ac596844f0b2609347728d3083c70c8c3a88d391226242c597884f15fa0d141bc82af187900764fe801d135503162808fe1020d026e4fe89ab018a00764788f59019e259c0e48a250e6a27841e683291eb61d444968a1f1432090c7588a23143a168469888f911fe2bdc4248b4d0a1621bc04d8379036a1e2447d801d0c96193c14b8d7d08e1072670489e0818b28b43d083b1075e031434c8a22818b28b43d083af07623d647ad87510f3223c47aa850f0b4205040628a2511fe13544478a1d039228a47688c86839319fc676810b023a238c0dbc62117a5031651687a11eb603143bb81950b42288a0caca2d0cfe033c4978f1906c105963b581c8828305044784031806202ea0a0c0af1eb1033e0678f570005033e3d38a2c814b1d4c3598772811308342d680f1143e286412788990ff222cc3008b1503f22254447881111fe05040db8bd90f2202243bb81e3014a12a4387875310fa219c4048881114e06542f480cf02ca088c29e41f981e216b428d824f1b1204dc512820d11662c542e785ad0c021fe407882530252059423281f884a7289439a84f10c02151c2ad8a1d08ca05b2127cae115fa35ba126c5d70a7d063e39e818e84970ca4427884706b60de41338d98848f0f441bd81e30f1509163bd85a510ed08e65dc8d5884370e64110829907b9082619a835283df0bcc093811f11c5075e0008a9b001e26020dac3cf06f20b843c441b38f9a28920ccc4370e52140c69f85cd0d7e351a0c6c7230c3e0a9c15182ef0709058e2a98e9082bf1dac0fb4159945a05147ad41579c3a3bc20a9c67f0c3a2fcc0a8c6bf0d9a09e46a341458d1a33bc51486b917b6097c47c890511fe316c59788c316262b9c38a871713c20fb431d87371e321a2c5128a1d0bae117429c4127821a025207fca310d1a23c47aa85a90f22000c02c89051206259c59788b901de08345728b4113c228942a98bf881cb09dc28440e1806211f2062ca29145e26ac4fe86b915ad02ee5e28182816b07bc0ab40938126065c20c408189a23b1437940758d561cba02dc3c11bc1) (ReplayFast.packedGroup 6 0x17ec22784f909bd022e56086a10d4635641da8d3900e72a8c28087350e5d01a64a1822f047100ce24e815f0e5a250c296856116e5007e0118a2d0f4a007c1c080730066022c24881a300d21b8a045c023145a1e9400f838100e6047c00381a703ea022c0ac871b1805022e56086b105e101ce1c0809100e61cb44a189ad0b163482039c3830e4a0a7200fc00913b20ed415283db003e268408f8073045e022c2608d2080130024199867306a9007e4fb8ac10a1e2b0c358808301de007a041c08312f901a615e82ca804728b43d286a5145a01a401180b5098206e205ac11f158601a44fb86a501222b04358822f12860a947558d21098a074c115823312fa2ab429784f10a022a8c61e813507c501a6352809106720f6c14980688123110425e86de80d3001c04885310ad201a2048c007023201a61ed86a50e6e30fc60182ed02c602d4150402395821a9400480070d6228b44fb80230882024403486e30546124404b82ef034e0514178c2f102462762178c9f705832b0c6258fee828b03244a18384812311044fb8ac30ea21a9435882c10db62e3c69089d90a0630f447c890512062d3459788b91fde14bc29685930b66154c55680911545008e56086a515861ac437086df05320b041638a55171e276462584c11fde250c4d680230e4a0a9404e88f7081d0116022814481d3011407440cb808a032a11cc0450471086e022821a8027011400942eb808a408a102c045040907ee02281fa855301141544143808a050a174c0450c990b9e02287b485c301143fa426f808a09ba16fc045204d0b5e022902485ab011481e42d3808a1232168c0450edd0b3602283088593011477542c5808a3c6a110c04504410b0e0228dcc834b01140d242bf808a286a15ec04512010aee022841e8573011424c42b7808a126a15ac04508390ace02283048563011424742af808a0f82156c04517610a9e0228bfe854b01145dc409d808a0272150c2c1081d0a764d68d210dbe34dc5a94297808a2ea214ac9ad1a410a4e2608d371a410a463c18f58851706cc0f7864283bb176c0ee85fc84a71ea43a5825285133cac0608f29184e1ddc3bd834502fa1d547354189832a1cdc0fc81c681ef19240c440bf817e03da070c64901c1017e02f80f681a3034407b428798a203da13fc2f701ed09f674c80f684f33f3c07b4275881a03da035c06b01ed01ee324807a84e70bac07b426f89ee03da136c43b01ed09ae6b680f684cb40ac07b426194ea03da12ecbb701ed09662ab80f684af11d407b40d981b203da129c2f501ed093e6bd80f6847f361407b422397ba03da10fc62501ed07e613e80f683df19c407b41e38e6603da0f0c67b01ed073633c80f6838f199407b41b38c3a03da0ccc64908a9065e3248348832b19d407b4045808a254a024c001007e227a022c79912b60004497868d009201145c4418d842e110a0bec0f31c910516031814d028a2eb4813415987b60ce41c141578bae316c5a6853b193e34e20a9c5a117ad05461dd83b90a2e2f5a0a7c1b110ed05162ae8d22823b14042aa852a8217012c0ab41078666185207fc12306ad03de07b87a9157503de5158001157e1e6455d40e98732086c0e740cb8b6e067c1cc8b2d019503762d08268818b06c473240c181c603da018cf910a5a001c01840a19a72242c57e879081370a544dc408387f63cfc2b4879d14ea3d4c3d48f5b1eaa23c40418f51135e3c6428087351d6219745ac8543029602267df85f081070fec2b48f5914ea14cc69c84551216244457e887b018629a4227824d02523be43c889a0802b0cdc0878352802710e421990028017127c00a800b0026106420e8528804b00946f340799ffe2bbc38a8ce080eb014410b816a80b3226443685390bee11c200fcc4b15c9007633f8d3c803328b47ad8f5511e23d643cc800312ce007400c8a2300b2270c00f8079023a01d203cc00300f1007e7ad88f11eaa28b400e80191eb2007c3cc8003144601644e1807992ce0d5c1d38074803f3d6c4788f591eaa28b43cc8003003201644e1801d1446259c00f80758112262a00fc10b11c60cd466540199eaa28b43cc800312ce006400e8f5911e2007c4e18e4113fa072406e401f803227841908f55145a1e6400189671eb23d6c3a888f100ea159400f89fd03920f345128735018901d65168f5b1eaa23c47ac80190f32000c4b3807513fa007e00e82ab1eaa28b43cc80031eb62e5407f801f131501d64f083210ea224bc0e483cd144a154c2809047020d007e1798399024e07bc05088e2803328b43cc8f5b0032262c00f80ff1385007e7aa8a2d0f32000c4b38f5b11e23d6400c898b0112288c10685a90e6e1d443d081950d162d842eb8150803328b47ad8f5511e23d6400e82ab0f32000c4b38751125a287c50c8e0b1386016400f89fd003201d403c874b0aa615945128a1d0bae020c5ca8cef081a0a1c5148a2b04ce19b42278e1903d604bc06040799d6628b203ac7991c16270c02c8737125e141419e810d032e0c1c03c852b0b6e071c2e08d470d860b3c356807480f31e6400189671c16270c02c801f13fa14140868197067a031c3a8892d143e28643a585530aca08a451285f3143a01e447c80c117ae28a42c98d3d1a3a03a458640798e6e316c5a68d39076a0dbc094824d089e026a00cc01d1c16))))) (q (q (q (ReplayFast.packedGroup 6 0x20c456c8c5b10be23fc6428e1d1aca054436b80b710a9041e5858d6481d3260435886b9137a2b0c1798399024e0c4476f804881cf1cdc39a81c91449036e0a786bc81ab1ac411f40d3871e0acc16540c3861e0c0c04e40b585be09ec0b98bac8143039c0d8409995fa2b842d68f2e81233e54295408b846a1122044c4bb096e1202039c11b06ad019e478902100cd01a639b8ca280cf0004558403b88160a5c0a4836a8057052404e40158aa61cd412e8ead002a3c6432e803b1de625f403387830f2e00ac7ac40679e3219742a987351d5a2b0c32080011ea900ee2a987350a023c640338ead0cba387c623814b00762b0c0008f55011100ee39a85531e3219747568e1f09d2019c0a5825d156a18444ec8c47025219ac4fb85010f061e6c3cb878f0bd61e4c7ac8f6500d23a146ec8ec701be045400b825f079200ec03989b880d32ad44fb83210b2609a44dc806901be046462b83c9002e01ce509829b00120e2a034c9f7206214b47c8894b087e070c10085cb034207141758ec3142500560cb8c470e6a14042a9854903fa173c0278015145a00045618f6520421e3c3c980690486041c08d8a13023a40c43ab8593129608045b04069914a07ea027cc470f56019c3ce81fd0c8217c4162858502360472019c50f0252013c03385690aca15844be8a6908a61d2c019405580a233ca019c12900ce2a8c09a89f70e6e300c5098bad07f63d6c7ac80330132276403781f904ae09aa019caad0252019c55189a100660362027ca970252019c55183fb04ba013c017873713ee04d44be8ef913421eac7ad803311e1013e094806704ba2a8c1fd874d19ee19ac5348f5b1eb23d54478844f0bae00cc4d0804f00d207ac02a40678e6a154c78c865d16b100ce2998199006615940618c0100ab25f409a89f68067175c3a88a69089e01545a682e50f0e1bac019405591f21e42027c8f9116229a42278f5911e2175c7ad8751145a019c49c83f3049a2b5438b8d310eea16940948a97035601a44be8135009e0152034c5691df1019e7ac8f5b0ea223c42eb8b35121a1e1c3758a2d0f16019c47c8a69089e050454b87770bae1d4459a890d05ca22c443585930b2e16940348c6b12fa27fc2708569022a3b5c236406f889e23c47ac85d71eb61d445168165064605042ca8a9700de22c447c8bd70eea1694027824d11422cd4427890d048e06d43c386eb00d1013e4d0844f0bae2a0c5278129026a27dc0398913121e213c43881df076a0f3c1b5804f04ce1bac34a865880e7175c17287870dd6013a037cf5b02822a5c7ac88f10bae05944d0844f0ea2316c5a6824d0f163de409483b513ee0dac0f5873704ee19ac336836f156a0cf4677801680d31d442eb8b35121a1e2c62d88b111421f2c5418a4f0b2e16944338c6b10a2085c2ff84e114d201a42b28b35121a3de460089f680d30f5c09a818c80cf0f541e8805593ee284c39b8316809f293c5418867152e013c2ff84e118d604cc0f28082809f04a4541895104020764656821712fa15a477b40338b52175c63d80a10f2216540ed8211120631ac45c906a804b00fc4be40239eb63354478401f801e3d6c50788f08023045c5cb8016800f0a445098033145a001c560801f00122b0c358834f13b2004400b80231a421b7c371876d0c420a6c6ad815904aa0ed44fb82670d0224da011cac1000e00241a789d9145a004400b801f15862a0c4a88a4f098212f4011802502c615942b48561154629a4229897d01ae2ab42eb816513420bcc4dc86e10c42013c0f1873701a627da027cac3150625445278c0313ee034c1294025897a1304560800700120d3c4ec8a2d0022005c56186b10a523a4429887251546037c51688f1187a23e44828b4d165e34e457283b513ee0e0c1288c3e804712f426284c115822b0c3588163154630f447c890512062d3459788b9004615a42b0897d155a34e42eb83b51dba0e044d0829f0442073a011c5290a621c9406f8c5915ca27da008c009069e276400f8ac30022141401185051582143c01283b507b6020c4fb804f1a421b8c3b68389058e01542db85b313422ab407790650f21015651e80e90b9e26840778ae51caa20c2027c505098212f44d681630a52037c0868aa30ac22684027820d155900962828293070a1db43d58d21155a12f44d68163021a042455189a11e6a25f2011c017034a035414a401f8012143c24e86a30d421a946ac83b5004601bc02a808302b227dc00f89d906422c4c4188af70c4e01ca011c0091ab20ed403386a50d4605644fb86a1093a143c041801f13b2008c0cd80db13421cbc07787350649008e35286a302b2143c0048d59076a020c24e801f13b22b0411c809f13ee2b0c3588a8312a2293c00b824106421d4461e88f9120a2bdc5a68b2f127e24dc3c4834515ca04c41718024803f2d5c58b81f680130cfc1a08016800f28b4011801f093a1a8c0ac800907120e04390872d07be0ed44fb80070a1e28b4041815b02aa23c456185f50be200343ff8aa2801328b4011801f001200ce3b88f5a8013002422080350dc20c3416540098d621a8c0ac89f7158200244ec82c115861d443488007006601a42c985bd155a1dcc47c890318b62d3445c808b0e5a06fc5618ac10ea207744a88a4f0aa615942b48aa314d225f409a8fe30bae093471283d30a76) (ReplayFast.packedGroup 6 0x16455c802f0432295c4ac8a8b04be26f404a892b019a02a44fd83b500bd031e680816d19561c4419387f903622bf47d440b18032000c0eb855300aa0972038c0190006075c02a80710aa60972038c00300320004553805500d606540eb822900ce000c00c800113020154035819503ae02dc02380591572029c250802f0432071c0c4826713f60c8409a802906be03cc41f8ad315fa2c4c79580ca80d702dc3b887ae80b3029c0f781b301f62b0a023c067003202dc02a8001005e000c4c0821903ae011c0d98059154e01ac2c985b70b12269459980ef0052080c6ba89fa80d7019c00180190002260402c8aa703ae140c02a804704323d2c22980b101be14bc22081b3000200bc13c806b13f60124066807101c502c6014827913f50166001801903ae0004017850300aa011c0d981070aea019c05b87711302086452b89591516154c0588117068e1ebc7a5883915b229b457a88b910be23fc0858d29190a04040ae8b0d1379011e001801903ae140c2488067016e0154000802f1302086402c85530162031c10f81171d2237640238223088d045e28185930b6e3db44d287f9116607ca063c9810162154c281802f020e0d1c41c80c70b2638e2063c5530a0612447488dd9049e111a058c0df01de3a142db89a480b300640008ab90006075c28180b700aa00bc4c08067154e016408380b111f2241457b8865165e34a464282fb05ba031a058cf2b1cc202c2083c31f0646038e397876d1255031e0608a5712b20d140be825b0f66206c13a82711ace27ea058c575000200bc10c8a5712b22a2c43b80c5106220e456c8c5b1172217c47f8d29190a0b741da80b10b2616a44d280c715ae1dd4495874f0e1e37dc59985cf067233a429d40c78b26000428186b9137a2b0c0ca80c701c624ac15f8399033e047c26c40e385f6033413589fa818f0004017872f0eda24ac066827d13f5016600c8001157215d405b805514ae256400189811516075c03387230e56087c02c80e30d6e1acc43b80c510722b6445c885f190a34a40008aa70a0600bc10c8a5712b20ed416e80c7016318042fe80b11aed031606080c481c700042ba821914ae256454580e315b203040628107120a240c43288b9190a045c6d18d28822f00045458a570aea25640718ad901820314083890510ca32141da8aa70a0600bc10c80c78b2616a44d281430aca114c063892b019a017c4fd41079e560912071c00110be23fc6428ad70ef60ed449585a9134a031e0cf8e1480b3019c0018019000226045538ab9016e015410c8a5712b22a2c4de825f0d722b0c071805905fe29b406389fb026a08b4083812c81c708646948b6917a220cc62f885d0b4a038c3a98ad303d9031e22c845304b102de00c80011a2901c60008341067a24ac06689fa80ab0064000805514da000c0eb802f0d162b0a02cc0190002000c0eb8565180227ec52b895913022a2c033805915b2217c47f8c851aca1dec56b83b505fe164c2d4892b137a269417982e70285016600c800114ae256400189810182031411689bd00ce00640018001130208644ac81d715ca037c07789a500b204d455381bd1d0a217445985931b46321202cc0190002000c0eb856500ce260410c81a1025a24ac1da809505e60b9c7ee889e80ab00640008d1500320004001898103ae019c3b887af016e26f4093807100b22ae43368611024a015202cc019000600044c080c703ad015602c81270032000400181d70ee21ebc05b8459032e19b43088003003200044c080790c56019c22c821914ae256454581d7022e2694074892b0eae134c05483b7077638844fd823110da22cc3208b3900aa14d4553405980e2049c00c80010006075c4c087710f5e02dc4de8a5712b22a2c03380c7157219b4308825b04c6049402c88bd11662cbc57e82890b4a032a02cc21914ae2564545810b00b20c04118882b105227943db8867018204ac071819109fa1f6441c412585ba3aa44308c8480b308640858459032e295c4ac8a8b00a22ce47d885cf0b2e311c56f8aa7018213ec2278ad300b1045e10c85a901de3db409287f911660b740808fb10461031e033821914ae2564545867f003a347421e81170aea26942d480ef1eda04943fc88b305ba04040858fb116e901c609380190002000c0eb89810ee21ebc05b89bd00ce086452b895915161a44244875302622ae403b801d0882045c44f89a5018e16a40778c1d0eee080c7b6812503d224144598b2f102201c2098c753091208643368f2b0d66241447f890303522cbc43788b905ba0304062882b11520c0403e8b39092a015208bc01d203e045a093c0190002000c0eb89810ee21ebc05b89bd00ce08646948bd110ba218c5698afd1172042c06586911e561d4c55c87770b2616a44d28117961a01dc00e87230e521cac220843d0286227c2a98525033a16445c581fd0be5032e00180190002260406089bd03ae295c4ac8a8b00ce08f473289e5018a0d1c55c868d1a7a037c0778d1d088210f44d285750196036c7be410b89ba169430040b79302019c10c8a5712b22a2c05b8d2917a221745698afd0096387408587551e1a085205bc459032e295c4ac89811516019c34680b7154e154c5fc8f00816f0bfc17e8219089e165405b804b0f7204cc2ec853f1132316c57e88b11c3a2d7205bc2ff05fa)) (q (ReplayFast.packedGroup 6 0x1cdc06f83fb0f521a247a084f30046055c445404d829a40a4026402b85be022c0158180807700ec142805d055e00dc39b82a6815b02b4157840b00ba02d2056c0ad029205dc14b80b58e960a3a056c037181d01162c280f2806f02dc01b8285051e02d41b3874b030900de3ce8297044a02dc0a4817f01be3c9439082cd05020c6439580c70232044401b864315860cc418c89d906320ce418f80ad07f6284c5ca8a9713422ad43ae825f0c220d2c4188839163a2c242798aa3008a038c6448a68818f0c6419d818a816f1ea419e833b20b502b613782748153141415a404785fe0bf4023408995b2217c4188af7127e24dc09d840108060b6c0568088814f161c5a040798ea21d7403c409380c6159c0c34079945e315450a4061974e2d5c07f88ac809f1ae4027405f8b8216dc053404f84be01e2020c041194e013c4c0800f153633b4091810f009209dc0178cf7195e128a026c743055e2d0c1644041994e013c4c08061019602dc54d89fb14ae25640a18aa7026a32a450b8405066639044d289bd0126010402d840905f60bfc561805f00b21a3405885a9009a23fc45a877b15960472026c7fb1082059c0b580ed009a38b469a4093809e26044fd80b71536050c553813500c2217c3fd80f880c302dc54d804f130202a44d2812100c228c410c80c701260242054c04f1302082c10680a91461032e562804f130202dc54d8113146227ec06581710756285c4d283b706522c9c42d8af719722a9c0a1c02f0485044e1d180cb96ae2e9c07f889e816f013c4c0800f194d02a605b8ac2809f00bc09f804f137a2b0c113868d00ae1d3444f817b0411013e0278143063a044a027c11b06a61c845b1811b1f2a04fc1a98335113e115c11d8143009e2b141d481131379013e02781951585013e0a1811b06a61dc47ca813f066a227c22b805719da065c054868d025a013c08f40a9815214ac018818701963f020a1c02f1d5a30841fc411394da2ae4561802f02262a6c3468b62822705144d28113084e00bc1ab83ab158a1ae47ce88ff111e230c5798ac3016206542d08142828b2b0c213802f01621e842d18ac50d721dec6c688ff032a223c0a1c74d0a26157c640413187423022095cfb7138e0742093c3a306ad000e001823c81b7000c06d411d8006064a044c0030461021e0018372810b000c7d4407f800616ba038c0031ac901b60018b7480d7000c4334069800621f202fc0030f7d01660018cac80ab000c43b404780061ee2014c00319ad006e2dc800380b2000c5378127008e2a1c2d08487090a120c043808500fe133c26684cb00d600a44b7870f0ea23ad40178c8f003500a60018a6f008e2a1c26784d10996049c03585a112de2e0c02f4003800600bc0008054800704ac52d811d026200a4539896f099e1334023806d0a7e04d44f4800313962a1c0448069055219b453d4029899e1334093812b14b604745398047026225bc036853f150e01c4265847102c2372c0448029116104c6093812b14b6047453980031396133c26684cb0ad2046c5b182d30cd604b427887db1f4e3ad2096c11b0ad233b4018411d8aa614040958a5b0006272c09384cd099604b408d8b63023a14b43358593084222dc6f6412d8aa601645fc8242825704ac0238a870006272c096896f0236159426784d10e3e00bc29587511f3e164c602412d82ea29cc02384cf099a04b44f4813500da14fa096c73702571a2c5414127812a408450f8001151500a626784cd005104963ae8246823f17d43d741178bea172a083c5f50b8d04062fa84ee81f717d42f840f38bea17ba074c5f50b91019e11b806681c7156403340cd8ada019a065c60500cd031e2de8066816f1eb403340b18f4e019a054c56300cd02563d5806681271584033407185b2019c26784d110d621bc5a688b51f3e01c46e540898ee202240358a6e811307840f184cf099a08a478c8a7300da14fc094813513d207e41b8872b038d01b616c806718b62cd4458890d1b9601b4038c21915161e7450f406b85b2019c3b8800f0b42287c6f6879d11622a2c5a6806c80ab015450f405f80be00bc3a6400395061e9c3d487990005017e26784cd099615a42af856f14de29cc03385a109e63ad202cc68d150501563d48a828053316c57d85390e2600a2023c04715161e64541404780021e9450f4029899a134432840139b96368c2d28eee8007000c00c800103ae00bc02a801303c201ac11482868027019c00c80b700aa000c0eb80011302086452b89591516011c0538059157201c439480290aca07340098e2b0a52037c044804d018d00a60338003003200044c080b1154e01c43958055005e086404a804d03c2017c01489fb03f20a3417d83fe80bf00640008003130202c42298aa700aa01c410f872b0e52183c03381d7016e011c02c8ab9014e1dc4017821901be03bc02f89a50b8214bc210843f097e024c4fd80cd15ce24ac41b80e91b5d0256058845300ce000c00c800113022a9c02a8071043e1cac39481d7016e011c02c8ab9014e1dc4017821914ae256454580c701be03bc4d285c10a5e10fc25f805f012a024c4fd4095826a2b9c594816a8127024c0fc87af06e20b8406b80650172072a02fc07100aa087c001801903ae000402380a70e52037c4c080ef134a1704297843f057602c45538067016e) (ReplayFast.packedGroup 6 0x2428a851301be108400b8b7f13b1005e00380ed20422a8c534844f149e0034008800909e6168428a80df0a26009c2108423002e23e462d8ad512a22844014853d02520fcc2ec8a2d120622e47d88af7156a1a1c01f897d1442268483b86430e560fc44fb802106420efc00d4017956a1a1c006800701da40842d08d2d0ef50026527800d000e03b48108aa314d2004455a8687089e13cc2d0850f145a00fc4be8731111622544478c5b165e23fc29e81290eee1d3c3ab892b06a201ec004801713b204fc0db82c2802f003400380ed204216843bb8757125600241a889f70e9e1c44343850f0e623e144d0877b068e1ac406f8b5117a60b0c394903a8023113c27985a1084e19b4289888b1122223c62d8afb102e2bac47f83f3186e11ac57980a5094e010a006c007035e28b2003c3fb000e00344be80811342007c4ec801715820e8c1958011024d005e04a8007001a25f41fd80811342007c4ec80230a1e00ac00b8eb1063a0664031401780561dc4003800d12fa0fec04089a1003e2764610807914d2005c07c8ab48057001c006897d07f609742af81411545005e21385ad07f6007c4ec866d002e146c06f8e1b0135005e44788ff17b202da006c00702b600344ec809900562682006c09507f63d6c507800787f63cfc00a8aa300de24ac04189f718aa27641908f5b18420254019800d1e6a0ed44d08391000e022c15581ad156a1a1c5a88cef002e02a4086819b149204aa045c39107f602b45ca80d3081d00ce6108f3f002a2a8c04a85d707f6020c019897d010209844d0819901f6038c47c8f0914d1020e037892b1e7e1cdc18b808b134101be79f808313ee008c4be83fb0116268404c8c2113b21e0c00a873719ee114c5348aa300de07840fc827304d5022e011897d002a2a8c39b8cf714d200cc1fd81ab01b2113c7ad8c21012a16a4126820d014d020e79f801500660fec61083cd1852210448680831eb50056758801481072a8c69c8094810325f401189f701160e44495808101061e742a5408181160e4449583a5158225f401189f7013227640d583fb1842020404a408b87f602547ad879d15861d4404c89d9012603f44be802313ee0c8411581ab07f61684040892b014602bc3bb8aa3120a157c4d78b2f156a3e5c06f809701160a5c152840e81470fec0568b9505e6281c00b82a50222040c3a5808a810316843a8832112fa293c4a883cd02a602bc47c88ff15462bdc4248b4d111e26bc1bd8081024a070455a8bf506c6092407580a3190e0402075c0eb07e9028e78f80af01462ad2049c97d004608ac79f8083022a15a404983b5011606040c3801514b22f0402b84c281fb1e7456183fb1eb602540578aa301fa283c4be40fd845604142af8147030102661d08476805725f40078f5b145a0254610802b13b2026444788ff0f2103c672080ac813325f4078800f145a02547ad85a1026e362428d8aa30e2610847588a6919122ad4343821d0c8e0a2c13386b101323e24466846308b61952015c97d001e28b47ad90431841007e51680fd012a00ac4fb832101f6241447f8b2f111e007c55a8c8d1f2e04065348b951cd103ee7ad8791184100ae0118a2c803f00ac7ad802b01f2007c4be40f98282028e4d78aa280570fec00080ed1eca003c4be85ad01fa293c4a890211442084c01589f706423e14807883915b239e43e388ff014601c204bc097044a0b5a050c3a9015901fe5f280ac800716a410986450c021adc35988bd11662cbc57e8f6d00fe028400140f38b52084c07940f78d9e02b2079cc1d0bfa1c3c33488b081a7088410d82990376034a076cac300020062074cab9000228a206dc0db0159018e347857119b6018c21a847f020208d476d88930115038e2b2868f19b6018c219847f020208d476d81090115036e0718001005e002c01f80db019a33dc2b482d304c2046c67381971f2a12ec09681170bd6311a071c00b0031036e0908f38819b02d400089810f3225f205ac0cf12cd02ae0398b5711d20124471400b873e2e9c04a80ab16ae143c1ab85e1001502ae1cf8ba701d204c46da80aa8017048c291800a81570ac415c810681030ca41e68c32807700ec4ec406d815600ec3b883fb016900ee3d487990076270a035c44f127214fc27c813300d9010e30880431af219441718bab0de6020446d85d500d501667ad80011eca1e6468a40218bb235dc02c87530041032e3a9875500a9031e39b81f904da0db205bcc55125502d601f811e815b26e43cc87a9137a00044d5409d8d66019e35b80da809b38140a9403b80022772015c03b0abe00ec04e806717e205e402682ad051e00ac32e8d4480570134033803b0e8607c401580ad159a141c75d80fa815b013403382ad007602745f881790cba0a3a04ec04d007605341b285810279019e026803b029a06146a9806300ba04f4634827b03f202d404e402b809a00ec3a1814d01c602b409e8c6904f607e40338baf013a00ac05ac1ff032e3512033c05d00ce0612056c03b01c601343a1814d1aa616040338365175d013601d855f1d62053438082650e5a065c566403b80761e64551403b804628940008aa6806f03dc39e87951ad21d94639400b856e0ae41588117001500ae03180cd0309008e3ce83fb194e02541fd8f5b015a00ec13b827b005600dc16f804d1e9e))) (q (q (ReplayFast.packedGroup 5 0x17845ab807306ae018439681230c460834174889f11d605a42a9875d0b520f345c085d711a1004600d8005004e02d44958a3101ce033c008833113c238241218a24802302d44958a3101ce00441a9401b800a0cd400c8015800e0d3a002c001000a0102008c123021e0b42002c79700220cd419b872d003600540918331000a009c06d8e5712861d2c070401b804e046c0398569014200aa008c61507f600fc0664005800a1a6406c400580521dc401380db00220004017801b00620014395872d05d2154c2b4845301a2009200ac04911d1001630a8029004e0054002401b800a00a401383350c2a0056019805312c50016014877100360cd400a8615000a257200dc0350036046c311401b806a0d4c72b85690036257201ac02900671dc400240318aca0ba4396872501520b547fa402b81b614aa014c0290f2e00fc4bf4029804e046c03985690142036c0484027a04202c404a80ec80470004020402183ae288a005c00b0159007e03b80ac803b0074056401b9e7202b200bcb0d0159005610780ac801b0aac17640099ae202b2003c39f0159000e0068007145a03b401f897d0e62293c4a88c9914d2002454b801516c62a8c810866b0d0e2ad400b89d90036037c34481151342084c2d4801f13ee0c8402780031eda0d1c270885d15b2022420488ff00e1007e06f827717860cec7d0818f02de24ac07287790159006e0038a2d001a03b401f897d0e6232640048a97002a2d8c3438261156a184433590210ad2006c4628f91006214b4818852b0d62341474580351e22011405680c3059e33ac1b480368037001c51680ed007e25f43988c9900122a5c00a8b630d0e005c4ec8261156a18440068aa314d24084227866b0ad2293c39684f1003627dc1f783f1013e01740c3818304020bac09489a10a7a16a40798899113a316c57e887111620294085804280371414278872d0e5219ac1ac83210176013c02b8283015a02a401c892b076e1d5c12587e6802f046c7ca812c8013002400380ed0e6228b401f897d193229a4810827f13ee09742af8aa309e6005c0d981e1001a168400d8fb90a25006e006888f11fe03543bd4017801a16845278951156a109c2898895111e2cbc47f80a5002e2764573822d065a1dec09c8066802f1684289888f11fe1dec0268d05002303c44954009800e03b48108731145a00fc4be8c9914d200342d08a4f12a2065c0048ebb0abe26bc4fb874d156a19ac213801113b2363468d8d05116602b42da8e41169e24ac2e7902d0099004630884270b420c841038d8d065a023406e809c8013001c0769021154613cc00685a1149e29a40088ab50d0e) (ReplayFast.packedGroup 4 0xbec16e8069105e215c006830100e2079c008c0bf13f5003616e821902162dc403e8075167204d4097853707b206c404384d28013217456980078f320fec00280e90002002c4c08a5712b2010405880c500d90016000802f0f32002c0eb868b130219fc3a687a101622b14006800501ee007c01d803d0022217400389a519de08140048017003a397c03287230e5614847b180b9016606740e5401180021e64017867f001a002c4c080f703ae02c43458d2905f6002400b801d0882019404780bd0dfe1c2a006c799001600044c0802f0162086433f87a1158a075c78c8aa70d1629b452b8959004600ec0088d29190a0ed400a804b008e075402d85d91b8e27ec49580c7067203cc1b78d1f06da269406b8d95001a017c064838a802b0ed416e82ff0432295c4ac883110722b6462d88b911fe042c70e80711aee27ec03580c68023217442f886315a62bf43fd88b901823bd470e8b71021600b402a400b80160004007c7a90031002e7ac8799005e1a341fd83f90e99001e0778c0a800b001400580b5000e008a002c00f000a3cfc0ad8a23007e0082007c00f0032002e3d48002800f1e640014005800a002c003801880170d5c0878123000a03d43ce80110016028403f80ff015500463d2800b81e2143c013892b00360044003800b002a)) (q (ReplayFast.packedGroup 2 0x4d403a87f90ff62bf445a8f2b002500364298a5713f60f6405f87570cda113c0428e0708e1002617d8959009e011c336805b0021001e3cc8001005e002c0eb868b14da2604058821907f600140748a5712b200243468041000e3c6402c803b107220dc56c8aa715ea22e457588ff1a5232140858ef51e56) (q (ReplayFast.packedGroup 1 0x75c3458a6d1302295c34680411e32016401d8aa70012217457e80851cc2032a004c82b0432295c4ac8d29190a0bec16e8009060201f402884e1001a) (ReplayFast.packedGroup 0 0x1800f000e02c43cc83fb000a03a4000802f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1795488 : (runProg 6 (evenMask 217) (s1795488,get4 s1795488 0) p1795488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h82 h84 h92 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1795488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z4052,Z758,Z758⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z311 7),Z3690,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1003 84),Z4123,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1870,Z2685⟩,⟨⟨Z461,Z3877,Z461,Z461⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2093 121),(R u128 Z2887 128)⟩,⟨⟨(R Z595 u92 92),Z3959,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1494,(R u37 Z2294 37),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z787,Z4069,Z787,Z787⟩,Z1712,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z335 7),Z3724,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,Z4142,Z1067,Z1067⟩,Z1905,(R u101 Z2732 101)⟩,⟨⟨Z485,Z3903,Z485,Z485⟩,(R u57 Z1239 57),Z2154,(R u121 Z2938 121)⟩,⟨⟨Z637,(R Z3976 u56 56),Z637,Z637⟩,Z1538,Z2341,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,Z4088,Z811,Z811⟩,Z1758,(R (R Z2589 u82 82) u122 122)⟩,⟨⟨(R u71 Z369 71),Z3776,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1106,(R Z4163 u56 56),Z1106,Z1106⟩,(R u101 Z1939 101),Z2781⟩,⟨⟨Z519,Z3923,Z519,Z519⟩,(R u121 Z1280 121),Z2205,(R u121 Z3040 121)⟩,⟨⟨Z690,Z4018,Z690,Z690⟩,Z1559,Z2373,Z3331⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3617,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z883,Z4106,Z883,Z883⟩,Z1825,Z2642⟩,⟨⟨Z441,Z3825,Z441,Z441⟩,(R u7 Z1145 7),Z2029,Z2801⟩,⟨⟨Z551,Z3942,Z551,Z551⟩,(R (R Z1366 u28 28) u59 59),(R u124 Z2261 124),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z719 7),Z4035,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1584,Z2401,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,Z4056,Z768,Z768⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u128 Z2477 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3703,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u84 (R Z1019 u82 82) 84),Z4129,(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,(R u37 Z1885 37),(R u84 Z2689 84)⟩,⟨⟨Z470,Z3881,Z470,Z470⟩,(R u84 Z1213 84),(R u121 Z2106 121),(R u128 Z2905 128)⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,Z1498,(R u101 Z2310 101),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z795,Z4073,Z795,Z795⟩,Z1728,Z2537⟩,⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1075 u69 69),Z4147,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1909 37),(R u101 Z2742 101)⟩,⟨⟨Z493,Z3907,Z493,Z493⟩,(R u57 Z1248 57),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R Z651 u69 69),Z4000,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1544,Z2345,(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),Z4092,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1762,Z2594⟩,⟨⟨(R u1 Z389 1),Z3783,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1117,Z1958,Z2788⟩,⟨⟨Z525,Z3927,Z525,Z525⟩,(R (R Z1312 u28 28) u58 58),Z2220,(R u124 Z3086 124)⟩,⟨⟨Z699,Z4022,Z699,Z699⟩,Z1564,Z2378,Z3338⟩⟩,⟨⟨⟨Z259,Z3635,Z259,Z259⟩,⟨Z928,(R Z4110 u56 56),Z928,Z928⟩,Z1837,Z2646⟩,⟨⟨Z447,Z3837,Z447,Z447⟩,(R u71 Z1163 71),Z2055,Z2806⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3946,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1384,(R u124 Z2265 124),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4039,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1592,Z2408,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,Z4060,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z322 71),Z3712,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,Z4133,Z1023,Z1023⟩,(R u101 Z1891 101),Z2700⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,(R u84 Z1221 84),Z2124,(R u57 Z2925 57)⟩,⟨⟨Z612,Z3968,Z612,Z612⟩,Z1529,Z2325,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z799,Z4078,Z799,Z799⟩,Z1737,Z2557⟩,⟨⟨(R u7 Z344 7),Z3758,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z4152,Z1088,Z1088⟩,(R u37 Z1913 37),Z2753⟩,⟨⟨Z499,Z3912,Z499,Z499⟩,(R u121 Z1265 121),(R Z2169 u122 122),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R Z673 u30 30),Z4008,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1550,Z2351,Z3317⟩⟩,⟨⟨⟨Z159,Z3608,Z159,Z159⟩,⟨(R u65 Z849 65),(R Z4096 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,(R Z2615 u59 59)⟩,⟨⟨Z410,Z3789,Z410,Z410⟩,Z1126,(R u37 (R u7 Z1974 7) 37),Z2793⟩,⟨⟨Z535,(R Z3931 u56 56),Z535,Z535⟩,(R (R Z1337 u92 92) u122 122),Z2251,(R u57 Z3106 57)⟩,⟨⟨Z703,Z4026,Z703,Z703⟩,Z1569,Z2383,Z3353⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3656,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z940 u20 20),Z4115,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1843 u44 44),(R u124 Z2675 124)⟩,⟨⟨Z453,Z3854,Z453,Z453⟩,(R u71 Z1171 71),Z2064,(R Z2829 u56 56)⟩,⟨⟨Z576,Z3950,Z576,Z576⟩,(R Z1391 u92 92),(R u124 Z2269 124),Z3158⟩,⟨⟨(R u71 Z739 71),Z4043,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1598,Z2432,Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z777,Z4065,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z331 71),Z3718,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,Z4138,Z1051,Z1051⟩,(R u101 Z1898 101),(R u37 Z2716 37)⟩,⟨⟨Z481,Z3897,Z481,Z481⟩,(R u84 Z1226 84),(R Z2142 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z628,Z3972,Z628,Z628⟩,Z1534,Z2333,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3569,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z807,Z4084,Z807,Z807⟩,Z1753,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3762,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1098 u30 30),Z4157,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 Z1934 101),Z2771⟩,⟨⟨Z509,Z3918,Z509,Z509⟩,(R u121 Z1274 121),(R (R Z2191 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z679,(R Z4013 u56 56),Z679,Z679⟩,Z1555,Z2365,Z3323⟩⟩,⟨⟨⟨Z182,Z3613,Z182,Z182⟩,⟨Z871,Z4102,Z871,Z871⟩,Z1818,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z428 65),Z3816,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1132 7),(R u101 (R u71 Z2000 71) 101),Z2797⟩,⟨⟨Z545,Z3937,Z545,Z545⟩,Z1341,Z2256,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z710 7),(R Z4030 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1579,Z2389,Z3382⟩⟩,⟨⟨⟨Z293,Z3666,Z293,Z293⟩,⟨(R u84 Z947 84),Z4119,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1865,(R u124 Z2681 124)⟩,⟨⟨Z457,Z3873,Z457,Z457⟩,Z1177,(R u57 Z2076 57),Z2837⟩,⟨⟨Z583,Z3954,Z583,Z583⟩,(R Z1469 u30 30),(R u37 Z2281 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z746 71),Z4048,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1604,Z2439,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z761,Z4053,Z761,Z761⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u128 Z2464 128)⟩,⟨⟨(R u7 Z314 7),Z3691,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1006 84),(R Z4124 u56 56),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u37 Z1873 37),(R u84 Z2686 84)⟩,⟨⟨Z462,Z3878,Z462,Z462⟩,(R u84 Z1209 84),(R u121 Z2096 121),(R u128 Z2894 128)⟩,⟨⟨(R Z596 u92 92),Z3961,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1495,Z2299,Z3211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z788,Z4070,Z788,Z788⟩,Z1723,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z337 7),Z3739,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1072 u69 69),(R Z4143 u56 56),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 Z1906 37),(R u101 Z2734 101)⟩,⟨⟨Z486,Z3904,Z486,Z486⟩,(R u57 Z1242 57),Z2156,(R u121 Z2939 121)⟩,⟨⟨Z641,Z3978,Z641,Z641⟩,Z1539,Z2342,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),Z4089,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1759,(R (R Z2591 u82 82) u122 122)⟩,⟨⟨(R u71 Z370 71),Z3778,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1110,(R Z4164 u56 56),Z1110,Z1110⟩,(R u101 Z1940 101),Z2783⟩,⟨⟨Z520,Z3924,Z520,Z520⟩,Z1288,Z2217,(R u121 Z3041 121)⟩,⟨⟨Z693,Z4019,Z693,Z693⟩,Z1560,Z2374,Z3333⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3618,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z884,Z4107,Z884,Z884⟩,Z1830,Z2643⟩,⟨⟨Z443,Z3830,Z443,Z443⟩,(R u7 Z1148 7),(R Z2034 u56 56),Z2803⟩,⟨⟨(R Z567 u28 28),Z3943,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1367 u59 59),Z2262,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z720 7),Z4036,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1585,Z2404,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z770,Z4057,Z770,Z770⟩,(R u128 Z1641 128),(R u128 Z2481 128)⟩,⟨⟨(R u71 Z319 71),Z3707,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4130,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,(R u37 (R Z1888 u5 5) 37),(R u124 Z2690 124)⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,(R u84 Z1215 84),(R u121 Z2109 121),Z2908⟩,⟨⟨Z600,Z3965,Z600,Z600⟩,Z1499,(R u101 Z2311 101),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z61,Z3547,Z61,Z61⟩,⟨Z796,Z4074,Z796,Z796⟩,Z1729,Z2541⟩,⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z4148,Z1076,Z1076⟩,(R u37 Z1910 37),(R u101 Z2745 101)⟩,⟨⟨Z494,Z3908,Z494,Z494⟩,(R u57 Z1250 57),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z652,Z4002,Z652,Z652⟩,Z1545,Z2346,(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),Z4093,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1763,Z2601⟩,⟨⟨(R u1 Z392 1),Z3784,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1123 u82 82),(R u37 (R u7 Z1962 7) 37),Z2790⟩,⟨⟨Z526,Z3928,Z526,Z526⟩,(R (R Z1313 u30 30) u58 58),Z2221,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z700,Z4023,Z700,Z700⟩,Z1565,Z2379,Z3339⟩⟩,⟨⟨⟨Z261,Z3652,Z261,Z261⟩,⟨Z932,Z4112,Z932,Z932⟩,(R Z1839 u44 44),Z2647⟩,⟨⟨Z450,Z3839,Z450,Z450⟩,(R u71 Z1165 71),Z2058,Z2817⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3947,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1388 u92 92),(R u124 Z2266 124),(R u121 Z3149 121)⟩,⟨⟨Z728,Z4040,Z728,Z728⟩,Z1594,Z2420,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R Z4061 u56 56),Z774,Z774⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z327 71),Z3713,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1028,Z4134,Z1028,Z1028⟩,(R u101 Z1892 101),(R u37 Z2703 37)⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,Z1222,(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R Z621 u5 5),Z3969,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1531,Z2329,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z800,Z4079,Z800,Z800⟩,Z1749,Z2560⟩,⟨⟨(R u71 Z361 71),Z3759,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1089,Z4153,Z1089,Z1089⟩,(R u37 Z1915 37),Z2758⟩,⟨⟨Z500,Z3914,Z500,Z500⟩,(R u121 Z1268 121),Z2170,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z675 u30 30),Z4009,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1552,Z2356,Z3319⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3609,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z856 65),Z4099,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1813,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z415 65),Z3791,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1127 u82 82),(R u101 (R u71 Z1988 71) 101),Z2794⟩,⟨⟨Z538,(R Z3932 u56 56),Z538,Z538⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),(R u124 Z2252 124),(R u57 Z3110 57)⟩,⟨⟨Z704,Z4027,Z704,Z704⟩,Z1571,Z2385,Z3359⟩⟩,⟨⟨⟨Z284,Z3658,Z284,Z284⟩,⟨(R Z942 u20 20),Z4116,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z1844 u44 44),(R u84 Z2677 84)⟩,⟨⟨Z454,Z3861,Z454,Z454⟩,(R u71 Z1172 71),(R u57 Z2067 57),(R Z2830 u56 56)⟩,⟨⟨Z577,Z3951,Z577,Z577⟩,(R Z1392 u92 92),Z2271,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4044,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1601,Z2433,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z778,Z4066,Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z332 71),Z3719,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,Z4139,Z1054,Z1054⟩,(R u101 Z1899 101),(R u37 Z2719 37)⟩,⟨⟨Z482,Z3898,Z482,Z482⟩,(R u84 Z1227 84),(R (R Z2143 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨Z631,Z3973,Z631,Z631⟩,Z1535,Z2335,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨Z808,Z4085,Z808,Z808⟩,Z1754,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z366 71),Z3763,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1100 u30 30),(R Z4158 u56 56),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u101 Z1936 101),Z2773⟩,⟨⟨Z512,Z3920,Z512,Z512⟩,(R u121 Z1276 121),(R (R Z2193 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z680,Z4015,Z680,Z680⟩,Z1556,Z2366,Z3324⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3614,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z873,Z4103,Z873,Z873⟩,Z1819,Z2630⟩,⟨⟨(R u65 Z431 65),Z3820,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1135 7),Z2011,Z2798⟩,⟨⟨Z546,Z3938,Z546,Z546⟩,(R (R Z1363 u28 28) u59 59),(R u124 Z2257 124),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z713 7),Z4032,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1580,Z2392,Z3384⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3668,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z948 84),Z4120,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1867,(R u124 (R u84 Z2682 84) 124)⟩,⟨⟨Z458,Z3874,Z458,Z458⟩,Z1182,(R u57 Z2080 57),Z2855⟩,⟨⟨Z587,Z3955,Z587,Z587⟩,(R Z1470 u30 30),(R u37 Z2285 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4049,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1606,(R (R Z2456 u44 44) u64 64),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,Z4054,Z764,Z764⟩,(R (R Z1630 u30 30) u64 64),Z2465⟩,⟨⟨(R u7 Z315 7),Z3696,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),(R Z4125 u56 56),(R (R u84 (R Z1017 u82 82) 84) u92 92),(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩,(R u37 Z1879 37),(R u124 Z2687 124)⟩,⟨⟨Z467,Z3879,Z467,Z467⟩,Z1210,(R u121 Z2100 121),(R u128 Z2899 128)⟩,⟨⟨(R Z597 u92 92),Z3962,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1496,(R u101 Z2304 101),Z3231⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z790,Z4071,Z790,Z790⟩,Z1724,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z338 7),Z3746,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1073 u69 69),Z4145,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u37 Z1907 37),(R u101 Z2736 101)⟩,⟨⟨Z488,Z3905,Z488,Z488⟩,(R u57 Z1244 57),Z2158,(R u121 Z2940 121)⟩,⟨⟨Z644,Z3979,Z644,Z644⟩,Z1542,Z2343,(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),Z4090,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1760,(R (R Z2592 u82 82) u122 122)⟩,⟨⟨Z386,Z3780,Z386,Z386⟩,⟨Z1111,Z4167,Z1111,Z1111⟩,(R u101 Z1941 101),Z2784⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2218,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z694,Z4020,Z694,Z694⟩,Z1562,Z2375,Z3335⟩⟩,⟨⟨⟨Z189,Z3619,Z189,Z189⟩,⟨(R Z887 u20 20),Z4108,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1831,Z2644⟩,⟨⟨Z444,Z3833,Z444,Z444⟩,(R u7 Z1149 7),(R Z2035 u56 56),Z2804⟩,⟨⟨(R Z568 u44 44),Z3944,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1378,(R u124 Z2263 124),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),Z4037,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1590,Z2406,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,Z4058,Z771,Z771⟩,(R u128 Z1648 128),Z2483⟩,⟨⟨(R u71 Z320 71),Z3708,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4131,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 Z1889 101),(R u124 (R u84 Z2691 84) 124)⟩,⟨⟨Z473,Z3883,Z473,Z473⟩,(R u84 Z1219 84),Z2112,(R u57 Z2923 57)⟩,⟨⟨Z602,Z3966,Z602,Z602⟩,Z1527,(R u101 Z2313 101),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z797,(R Z4075 u56 56),Z797,Z797⟩,Z1730,Z2553⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1080,(R Z4149 u56 56),Z1080,Z1080⟩,(R u37 Z1911 37),(R u101 Z2746 101)⟩,⟨⟨Z496,Z3909,Z496,Z496⟩,(R u57 Z1251 57),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z659,Z4004,Z659,Z659⟩,Z1546,Z2348,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z141,Z3593,Z141,Z141⟩,⟨(R u1 Z830 1),Z4094,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1765,Z2607⟩,⟨⟨(R u1 Z395 1),Z3786,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1124 u82 82),(R u37 (R u7 Z1971 7) 37),Z2791⟩,⟨⟨Z529,Z3929,Z529,Z529⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2222,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z701,Z4024,Z701,Z701⟩,Z1566,Z2381,Z3341⟩⟩,⟨⟨⟨Z264,Z3653,Z264,Z264⟩,⟨Z935,Z4113,Z935,Z935⟩,(R Z1840 u44 44),Z2650⟩,⟨⟨Z451,Z3840,Z451,Z451⟩,(R u71 Z1167 71),Z2059,Z2821⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3948,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1389 u92 92),Z2267,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z733 71),Z4041,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,Z2427,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z775,Z4063,Z775,Z775⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z328 71),Z3715,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1030,Z4135,Z1030,Z1030⟩,(R u101 Z1895 101),(R u37 Z2706 37)⟩,⟨⟨Z479,Z3895,Z479,Z479⟩,Z1224,(R (R Z2140 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R Z625 u5 5),Z3970,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1532,Z2330,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z801,Z4080,Z801,Z801⟩,Z1750,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3760,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1092,(R Z4154 u56 56),Z1092,Z1092⟩,(R u101 Z1932 101),Z2762⟩,⟨⟨Z503,Z3915,Z503,Z503⟩,(R u121 Z1270 121),Z2181,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z676 u30 30),Z4010,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1553,Z2361,Z3321⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3610,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z859 u82 82),Z4100,(R Z859 u82 82),(R Z859 u82 82)⟩,Z1814,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z418 65),Z3792,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1128 u82 82),(R u101 (R u71 Z1997 71) 101),Z2795⟩,⟨⟨Z540,Z3935,Z540,Z540⟩,(R (R Z1339 u82 82) u122 122),Z2253,(R u57 Z3111 57)⟩,⟨⟨Z705,Z4028,Z705,Z705⟩,Z1572,Z2386,Z3372⟩⟩,⟨⟨⟨Z287,Z3663,Z287,Z287⟩,⟨(R u84 Z944 84),Z4117,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1853,(R u124 Z2678 124)⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,(R u71 Z1174 71),(R u57 Z2070 57),(R Z2831 u56 56)⟩,⟨⟨Z579,Z3952,Z579,Z579⟩,Z1393,Z2276,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4045,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1602,Z2435,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,Z4067,Z780,Z780⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3721,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1058,Z4140,Z1058,Z1058⟩,(R u101 Z1901 101),Z2722⟩,⟨⟨Z483,Z3901,Z483,Z483⟩,Z1232,Z2144,(R u121 Z2936 121)⟩,⟨⟨Z632,Z3974,Z632,Z632⟩,Z1536,Z2339,(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z809,Z4086,Z809,Z809⟩,Z1755,Z2573⟩,⟨⟨(R u71 Z367 71),Z3764,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1101 u30 30),Z4160,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u101 Z1937 101),(R Z2776 u56 56)⟩,⟨⟨Z514,Z3921,Z514,Z514⟩,(R u121 Z1277 121),(R (R Z2194 u44 44) u59 59),(R u121 Z3038 121)⟩,⟨⟨Z683,Z4016,Z683,Z683⟩,Z1557,Z2368,Z3327⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3615,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z881,Z4104,Z881,Z881⟩,Z1821,Z2632⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,(R u7 Z1137 7),Z2022,Z2799⟩,⟨⟨Z547,Z3939,Z547,Z547⟩,(R (R Z1364 u28 28) u59 59),Z2258,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z714 7),Z4033,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,Z2394,Z3385⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3670,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),Z4121,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1868,(R u84 Z2683 84)⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,Z1184,(R u57 Z2083 57),Z2856⟩,⟨⟨Z590,(R Z3956 u56 56),Z590,Z590⟩,Z1473,(R u37 Z2287 37),(R u128 Z3199 128)⟩,⟨⟨(R u71 Z749 71),Z4050,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1614,(R (R Z2458 u44 44) u64 64),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z765,Z4055,Z765,Z765⟩,(R (R Z1631 u28 28) u64 64),(R u128 Z2471 128)⟩,⟨⟨(R u7 Z316 7),Z3699,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z4128,(R (R u84 (R Z1018 u82 82) 84) u92 92),(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩,(R u37 Z1880 37),(R u124 (R u84 Z2688 84) 124)⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,Z1212,(R u121 Z2102 121),(R u128 Z2900 128)⟩,⟨⟨(R Z598 u92 92),Z3963,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1497,(R u101 Z2307 101),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z791,Z4072,Z791,Z791⟩,Z1726,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z339 7),Z3752,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1074 u69 69),Z4146,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u37 Z1908 37),(R u101 Z2740 101)⟩,⟨⟨Z490,Z3906,Z490,Z490⟩,(R u57 Z1245 57),Z2161,(R u121 Z2941 121)⟩,⟨⟨(R Z647 u69 69),Z3999,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1543,Z2344,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z821 1),Z4091,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1761,(R (R Z2593 u82 82) u122 122)⟩,⟨⟨Z387,Z3782,Z387,Z387⟩,Z1112,Z1957,Z2786⟩,⟨⟨Z523,Z3926,Z523,Z523⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2219,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z698,Z4021,Z698,Z698⟩,Z1563,Z2376,Z3337⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z917,Z4109,Z917,Z917⟩,Z1834,Z2645⟩,⟨⟨Z446,Z3835,Z446,Z446⟩,(R u71 Z1161 71),Z2052,Z2805⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3945,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1381,Z2264,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4038,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1591,Z2407,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z772,Z4059,Z772,Z772⟩,(R Z1653 u92 92),Z2488⟩,⟨⟨(R u71 Z321 71),Z3710,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z4132,(R (R u84 (R Z1022 u82 82) 84) u92 92),(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩,(R u101 Z1890 101),(R u124 (R u84 Z2693 84) 124)⟩,⟨⟨Z476,Z3884,Z476,Z476⟩,(R u84 Z1220 84),Z2117,(R u57 Z2924 57)⟩,⟨⟨Z605,Z3967,Z605,Z605⟩,Z1528,(R u101 Z2317 101),(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z798,Z4077,Z798,Z798⟩,Z1732,Z2554⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1083,Z4151,Z1083,Z1083⟩,(R u37 Z1912 37),Z2748⟩,⟨⟨Z497,Z3910,Z497,Z497⟩,(R u57 Z1253 57),(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z665,Z4007,Z665,Z665⟩,Z1548,Z2349,(R u128 Z3314 128)⟩⟩,⟨⟨⟨Z156,Z3596,Z156,Z156⟩,⟨Z833,(R Z4095 u56 56),Z833,Z833⟩,Z1773,Z2613⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1125 u82 82),(R u37 (R u7 Z1973 7) 37),Z2792⟩,⟨⟨Z531,Z3930,Z531,Z531⟩,(R (R (R Z1336 u82 82) u92 92) u122 122),Z2250,Z3105⟩,⟨⟨Z702,Z4025,Z702,Z702⟩,Z1568,Z2382,Z3351⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3654,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z938 u20 20),Z4114,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z1842 u44 44),Z2674⟩,⟨⟨Z452,Z3841,Z452,Z452⟩,(R u71 Z1169 71),Z2061,Z2824⟩,⟨⟨Z574,Z3949,Z574,Z574⟩,(R Z1390 u92 92),(R u124 Z2268 124),Z3155⟩,⟨⟨(R u71 Z736 71),Z4042,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1597,Z2430,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3477,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z776,Z4064,Z776,Z776⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z330 71),Z3716,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,(R Z4136 u56 56),Z1032,Z1032⟩,(R u101 Z1896 101),(R u37 Z2710 37)⟩,⟨⟨Z480,Z3896,Z480,Z480⟩,(R u84 Z1225 84),(R (R Z2141 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z626,Z3971,Z626,Z626⟩,Z1533,Z2332,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z802,Z4082,Z802,Z802⟩,Z1752,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3761,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1097 u30 30),Z4156,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u101 Z1933 101),Z2770⟩,⟨⟨Z506,Z3916,Z506,Z506⟩,(R u121 Z1271 121),Z2183,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R Z678 u30 30),Z4012,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1554,Z2362,Z3322⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3612,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z869,Z4101,Z869,Z869⟩,Z1817,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z424 65),Z3801,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),Z2796⟩,⟨⟨Z541,Z3936,Z541,Z541⟩,(R (R (R Z1340 u82 82) u92 92) u122 122),(R u124 Z2255 124),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z707 7),Z4029,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1574,Z2388,Z3373⟩⟩,⟨⟨⟨Z290,Z3665,Z290,Z290⟩,⟨(R u84 Z945 84),Z4118,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1859,(R u84 Z2680 84)⟩,⟨⟨Z456,Z3868,Z456,Z456⟩,(R u71 Z1175 71),(R u57 Z2074 57),Z2833⟩,⟨⟨Z581,Z3953,Z581,Z581⟩,Z1447,(R u37 Z2278 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4046 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1603,Z2437,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,Z4068,Z785,Z785⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121)⟩,⟨⟨Z334,Z3722,Z334,Z334⟩,⟨Z1060,Z4141,Z1060,Z1060⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101)⟩,⟨⟨Z484,Z3902,Z484,Z484⟩,Z1235,Z2145,(R u121 Z2937 121)⟩,⟨⟨Z635,Z3975,Z635,Z635⟩,Z1537,Z2340,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z810,Z4087,Z810,Z810⟩,Z1756,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3775,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1104,Z4161,Z1104,Z1104⟩,(R u101 Z1938 101),Z2780⟩,⟨⟨Z515,Z3922,Z515,Z515⟩,(R u121 Z1279 121),(R (R Z2195 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨Z685,Z4017,Z685,Z685⟩,Z1558,Z2372,Z3328⟩⟩,⟨⟨⟨Z185,Z3616,Z185,Z185⟩,⟨Z882,Z4105,Z882,Z882⟩,Z1822,Z2641⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,(R u7 Z1139 7),Z2026,Z2800⟩,⟨⟨Z548,Z3941,Z548,Z548⟩,(R (R Z1365 u28 28) u59 59),(R u124 Z2259 124),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z716 7),Z4034,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1582,Z2395,Z3386⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3689,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,Z4122,Z969,Z969⟩,Z1869,(R u124 Z2684 124)⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,Z1196,Z2086,Z2858⟩,⟨⟨(R Z593 u92 92),Z3958,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1475,(R u37 Z2291 37),(R u128 Z3200 128)⟩,⟨⟨(R u71 Z751 71),Z4051,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1627 u28 28) u30 30),(R (R Z2460 u44 44) u64 64),Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1795488 ok1795488)
