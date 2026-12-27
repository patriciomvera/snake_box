import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2475731 : Store4 := (node (node (node (node (node (lf 286725) (lf 16040583343) (lf 16980353237) (lf 3195157)) (node (lf 10403111059) (lf 69823350956091) (lf 9003074085041038983332) (lf 1523770)) (node (lf 1269909) (lf 1646665) (lf 69826438324327) (lf 1269909)) (node (lf 11611185315) (lf 9003002017000365523092) (lf 8523833403) (lf 11611185315))) (node (node (lf 13221601413) (lf 1581233) (lf 123710025195679) (lf 3350935)) (node (lf 1237015) (lf 140200686117023) (lf 7047274597) (lf 105565599039546)) (node (lf 10805829783) (lf 1925325) (lf 15906513073) (lf 10805829783)) (node (lf 15503581351) (lf 123709622509781) (lf 8389492828) (lf 15503581351))) (node (node (lf 900803498022609028) (lf 34638307581975) (lf 141302345490641) (lf 3318163)) (node (lf 118209782145171) (lf 35738289045536) (lf 7315742763) (lf 116561655005256)) (node (lf 10625756950164884619280) (lf 53331750395977) (lf 2056437) (lf 10625756950164884619280)) (node (lf 127555161342088) (lf 8255152219) (lf 140203773386943) (lf 127555161342088))) (node (node (lf 5436219409) (lf 1107989974220062870) (lf 15772459235) (lf 117657945423896)) (node (lf 720660063086346376) (lf 117111747322053) (lf 68726792233005) (lf 138553766936676)) (node (lf 123708011454617) (lf 12470404365078758055954) (lf 16980549845) (lf 123708011454617)) (node (lf 8707655931444491223180) (lf 68725718556749) (lf 3195139) (lf 8707655931444491223180)))) (node (node (node (lf 1335429) (lf 35737416605713) (lf 69825498701915) (lf 3277079)) (node (lf 1220629) (lf 69823350956079) (lf 495453140528414758) (lf 1753174)) (node (lf 14832279693) (lf 468414498119122952) (lf 16040943847) (lf 14832279693)) (node (lf 15369347237) (lf 51682885648406) (lf 16980599019) (lf 15369347237))) (node (node (lf 1122313) (lf 3959873587) (lf 140202699612375) (lf 3162443)) (node (lf 47832447000599) (lf 140200551866543) (lf 15638257893) (lf 125356808634426)) (node (lf 12819095707) (lf 6241787981) (lf 1071986469257216176) (lf 12819095707)) (node (lf 11879637157) (lf 123709622509721) (lf 2089087) (lf 11879637157))) (node (node (lf 148437157003280) (lf 34088551759894) (lf 9445746397716005191888) (lf 3244399)) (node (lf 963870386419851410) (lf 141300197744817) (lf 4501501009324950700074) (lf 139651399532616)) (node (lf 15100813471) (lf 15101206733) (lf 2056439) (lf 15100813471)) (node (lf 96218878664867) (lf 14832853203) (lf 9445881521099197104318) (lf 96218878664867))) (node (node (lf 11879456905) (lf 549473243359494170) (lf 15772442787) (lf 1409068)) (node (lf 972865490711117960) (lf 125908377247941) (lf 15906726061) (lf 972865490711117960)) (node (lf 2886000675) (lf 14698602707) (lf 17114783959) (lf 2886000675)) (node (lf 4228259887) (lf 123709890978005) (lf 3350935) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 12953460911) (lf 69825498701855) (lf 3211559)) (node (lf 1243039678052057092) (lf 69823216705591) (lf 131407143297191) (lf 2064508)) (node (lf 2214846491) (lf 119310502125765) (lf 16040911023) (lf 2214846491)) (node (lf 56628540137507) (lf 122609976631495) (lf 17114816731) (lf 56628540137507))) (node (node (lf 9731907717) (lf 12550856883) (lf 1144036915530088606) (lf 3342667)) (node (lf 10256777044239291965458) (lf 7084410014100092207262) (lf 15638257865) (lf 109964048269376)) (node (lf 14966841503) (lf 7315628109) (lf 1007715) (lf 14966841503)) (node (lf 15637815463) (lf 119311307448473) (lf 69827176546366) (lf 15637815463))) (node (node (lf 1187857) (lf 105015642742935) (lf 9445746397715736690848) (lf 3252619)) (node (lf 13745371906056) (lf 46734412161093) (lf 9224444023324234498218) (lf 138552693194836)) (node (lf 10805780625) (lf 1008921229187940496) (lf 2056419) (lf 10805780625)) (node (lf 129205167022243) (lf 9224371956933029675162) (lf 141304359002337) (lf 129205167022243))) (node (node (lf 14027202705) (lf 2072763) (lf 486445941139456036) (lf 116559775957036)) (node (lf 12550627475) (lf 1026937276964839556) (lf 15906676909) (lf 12550627475)) (node (lf 11476967587) (lf 50583239802948) (lf 16577650871) (lf 11476967587)) (node (lf 7449600047) (lf 14832853205) (lf 3178765) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 1450157) (lf 12913288357932669026334) (lf 3178801)) (node (lf 10268876933) (lf 106115691372719) (lf 9076843046387410583718) (lf 116560447045686)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 16040960209) (lf 2080595991)) (node (lf 11745419427) (lf 9076798002144061571222) (lf 2072701) (lf 11745419427))) (node (node (lf 10268844169) (lf 12550824083) (lf 53332622934048) (lf 3195229)) (node (lf 100615985504407) (lf 35738289045536) (lf 1908937) (lf 125357211287616)) (node (lf 35736342700049) (lf 15906480325) (lf 811059) (lf 35736342700049)) (node (lf 96768164659336) (lf 1008925627905540248) (lf 140204578824383) (lf 96768164659336))) (node (node (lf 3288473609) (lf 855784546461073558) (lf 7181475939) (lf 1245208)) (node (lf 119307280507029) (lf 55530236715013) (lf 68726792478765) (lf 126458199326806)) (node (lf 15100813457) (lf 5704933395) (lf 1859763) (lf 15100813457)) (node (lf 59926672416811) (lf 68725718605909) (lf 17249050849) (lf 59926672416811))) (node (node (lf 1812127763) (lf 1564735) (lf 9003074085041039229092) (lf 126455380754476)) (node (lf 120407194820755) (lf 127008023060679) (lf 139104127590605) (lf 120407194820755)) (node (lf 8338730055520019054755) (lf 9003002018649834406084) (lf 8389615707) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 139103322218701) (lf 3244303) (lf 11745452199))))) (node (node (node (node (lf 286739) (lf 8781505959783715651750) (lf 16980353229) (lf 3227925)) (node (lf 12013723795) (lf 35738356211759) (lf 1892455) (lf 1572928)) (node (lf 1319061) (lf 44535120453701) (lf 69826438291503) (lf 1319061)) (node (lf 15369281699) (lf 9003002018649834291348) (lf 8255266875) (lf 15369281699))) (node (node (lf 11074183301) (lf 1450129) (lf 140202833862871) (lf 3227973)) (node (lf 47830433718291) (lf 105015911309487) (lf 57731273498697) (lf 109963645616186)) (node (lf 12819112095) (lf 15705260236) (lf 17248886993) (lf 12819112095)) (node (lf 15503646887) (lf 119311441764553) (lf 17249050875) (lf 15503646887))) (node (node (lf 1207006482650996740) (lf 34088551858214) (lf 123709890961617) (lf 3342687)) (node (lf 118209782210711) (lf 4362469408) (lf 7449960547) (lf 117661166649416)) (node (lf 10625756967207516225552) (lf 53331750395921) (lf 2007267) (lf 10625756967207516225552)) (node (lf 127555161325704) (lf 6376087635) (lf 9445881521099734106334) (lf 127555161325704))) (node (node (lf 2951695242168969035784) (lf 9076653868811560468630) (lf 15369789603) (lf 125354526933016)) (node (lf 972865490711134356) (lf 125908377215173) (lf 13429720636300764741676) (lf 138553901154406)) (node (lf 123708011454609) (lf 14430150867) (lf 16443547861) (lf 123708011454609)) (node (lf 1433647) (lf 12839366271999406669900) (lf 3227907) (lf 1433647)))) (node (node (node (lf 10872832132) (lf 1369121227842879504) (lf 53332690034719) (lf 3326235)) (node (lf 46730922074131) (lf 69823350956063) (lf 468430992672604198) (lf 1835104)) (node (lf 1810573) (lf 468418346611163144) (lf 17114718443) (lf 1810573)) (node (lf 15369281669) (lf 47834259308566) (lf 16980599003) (lf 15369281669))) (node (node (lf 40133852274697) (lf 3691405347) (lf 140202699579551) (lf 3195211)) (node (lf 47832446984211) (lf 140200551866527) (lf 15638257893) (lf 126456320278586)) (node (lf 14966579355) (lf 7315529805) (lf 1153052362329948336) (lf 14966579355)) (node (lf 11208532105) (lf 119311441666201) (lf 69827243663423) (lf 11208532105))) (node (node (lf 1302673) (lf 105015642841255) (lf 8302034753247350751392) (lf 3285391)) (node (lf 1253401) (lf 17248559281) (lf 16040960235) (lf 117661971955796)) (node (lf 106113677910169) (lf 15101206729) (lf 2023651) (lf 106113677910169)) (node (lf 102815948431523) (lf 14967070931) (lf 9445881518900173848766) (lf 102815948431523))) (node (node (lf 14026940553) (lf 549473243359428634) (lf 1876069) (lf 100067101294636)) (node (lf 1269787) (lf 125908377182341) (lf 130307900350637) (lf 1269787)) (node (lf 3422871587) (lf 14430134419) (lf 17114783927) (lf 3422871587)) (node (lf 7449485359) (lf 139103322218715) (lf 3178761) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 1450159) (lf 69825364451415) (lf 3227943)) (node (lf 10268876947) (lf 69823216672815) (lf 9076870068535266394310) (lf 2080894)) (node (lf 2214846487) (lf 128107668971721) (lf 17114718383) (lf 2214846487)) (node (lf 56628540203047) (lf 122609976533143) (lf 17114816699) (lf 56628540203047))) (node (node (lf 10268778629) (lf 12282388643) (lf 1843297) (lf 3342673)) (node (lf 87421443301523) (lf 9371810785588751483038) (lf 15638241481) (lf 116561118134336)) (node (lf 1318945) (lf 14027432133) (lf 1007699) (lf 1318945)) (node (lf 11879620745) (lf 123709622395033) (lf 69827176415294) (lf 11879620745))) (node (node (lf 2214731789) (lf 135802505322663) (lf 9445746396616225063072) (lf 3187075)) (node (lf 17593863946248) (lf 55530505183301) (lf 1941613) (lf 139652204838996)) (node (lf 12953329817) (lf 1728595) (lf 2056403) (lf 12953329817)) (node (lf 1053944579064430763) (lf 1810525) (lf 17249067233) (lf 1053944579064430763))) (node (node (lf 7674638256168252833928) (lf 1581229) (lf 468429893160960036) (lf 117659287601196)) (node (lf 14698111123) (lf 1630279) (lf 16980484301) (lf 14698111123)) (node (lf 12013838499) (lf 50583239802900) (lf 2056315) (lf 12013838499)) (node (lf 11879702699) (lf 123709890928845) (lf 3195149) (lf 11879702699)))) (node (node (node (lf 13221568645) (lf 12953460909) (lf 12913288357382577635358) (lf 3260721)) (node (lf 14295441557) (lf 106115691372703) (lf 9076870068535266164902) (lf 125356540198966)) (node (lf 4228112407) (lf 876635) (lf 16040960177) (lf 4228112407)) (node (lf 12282290339) (lf 9076770979996205891734) (lf 68727664902236) (lf 12282290339))) (node (node (lf 110511187435657) (lf 837769598262853778) (lf 53332622835744) (lf 3277149)) (node (lf 118208171548823) (lf 4362584112) (lf 1925227) (lf 126456722931776)) (node (lf 53328528744465) (lf 13758931085) (lf 679987) (lf 53328528744465)) (node (lf 127555161342116) (lf 1794139) (lf 140204578693311) (lf 127555161342116))) (node (node (lf 5435957257) (lf 1107989974220161190) (lf 6778806307) (lf 100065759117336)) (node (lf 88520954929289) (lf 55531042086981) (lf 68726792429645) (lf 138552827412566)) (node (lf 15101075617) (lf 6107619411) (lf 1728691) (lf 15101075617)) (node (lf 59926672416805) (lf 53332555767885) (lf 17249050817) (lf 59926672416805))) (node (node (lf 3422740499) (lf 35738356244535) (lf 8707908163813707907236) (lf 138550008840236)) (node (lf 120409073868947) (lf 14362935495) (lf 130307497500845) (lf 120409073868947)) (node (lf 1351717) (lf 8117540287063797563540) (lf 8389615675) (lf 1351717)) (node (lf 12819226795) (lf 15101305037) (lf 3260687) (lf 12819226795))))) (node (node (node (node (lf 141839281831940) (lf 1450033) (lf 1826911) (lf 3211543)) (node (lf 14161207443) (lf 35738356211743) (lf 61029808136231) (lf 1638472)) (node (lf 1810593) (lf 40136939708425) (lf 1648378493627318318) (lf 1810593)) (node (lf 125905692565667) (lf 1761367) (lf 8255135803) (lf 125905692565667))) (node (node (lf 13221666949) (lf 12953460881) (lf 123710025162911) (lf 3211591)) (node (lf 30238650343447) (lf 105015911309471) (lf 7047274569) (lf 116560715481146)) (node (lf 14966595743) (lf 1679437) (lf 1153052362330144976) (lf 14966595743)) (node (lf 127005875298467) (lf 119311441764505) (lf 16980484317) (lf 127005875298467))) (node (node (lf 9731940485) (lf 34088551858198) (lf 141302345441489) (lf 3178861)) (node (lf 819742003801809042) (lf 12953575601) (lf 8255299691) (lf 125357748158536)) (node (lf 10805829785) (lf 53331750363153) (lf 2007251) (lf 10805829785)) (node (lf 32438613270563) (lf 8255168603) (lf 9445881521099734106302) (lf 32438613270563))) (node (node (lf 9731940489) (lf 279255615845777434) (lf 15772475619) (lf 138548666662936)) (node (lf 972861642219094152) (lf 117111478853765) (lf 15906726117) (lf 139654889193596)) (node (lf 1335331) (lf 14698586323) (lf 138554908639444) (lf 1335331)) (node (lf 3288719403) (lf 12839492374438441861196) (lf 3252619) (lf 3288719403)))) (node (node (node (lf 1409359877) (lf 11879702701) (lf 69825498701911) (lf 3178785)) (node (lf 46730922074117) (lf 34638576148527) (lf 495453140528185382) (lf 1867876)) (node (lf 990879889287708812) (lf 468418346611146760) (lf 16040943791) (lf 990879889287708812)) (node (lf 1026915284114751620) (lf 51682885550102) (lf 16980598971) (lf 1026915284114751620))) (node (node (lf 1188963496839159812) (lf 3691405331) (lf 1008928926708973726) (lf 3244363)) (node (lf 47832447049751) (lf 140200551833775) (lf 15638257865) (lf 138550948364346)) (node (lf 12819095703) (lf 6241755205) (lf 1153052362061512880) (lf 12819095703)) (node (lf 15637733541) (lf 123709622493385) (lf 69826438225983) (lf 15637733541))) (node (node (lf 1433745) (lf 105015642841239) (lf 9445746397716005191840) (lf 3309935)) (node (lf 18143619768341) (lf 1153027620231053472) (lf 15906726115) (lf 125358553464916)) (node (lf 123705863954585) (lf 14027399313) (lf 2023635) (lf 123705863954585)) (node (lf 129204227498147) (lf 16846151899) (lf 9408965512754617893054) (lf 129204227498147))) (node (node (lf 11879587985) (lf 1581243) (lf 59930162520101) (lf 102266124582956)) (node (lf 1270064574955216914) (lf 954875284611965060) (lf 16980484325) (lf 1270064574955216914)) (node (lf 6644097059) (lf 14698569875) (lf 16577781975) (lf 6644097059)) (node (lf 4228243495) (lf 15101305051) (lf 3211529) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 12953460911) (lf 69825364418591) (lf 3309863)) (node (lf 117108257235091) (lf 96114251522628260181950494) (lf 9076870068535266394278) (lf 102266795671606)) (node (lf 4228128799) (lf 8560226109437932765320) (lf 140203773452463) (lf 4228128799)) (node (lf 1324087980348203042) (lf 9076798002144061571270) (lf 16846250171) (lf 1324087980348203042))) (node (node (lf 110511187370117) (lf 12282388627) (lf 53332690051105) (lf 3293523)) (node (lf 100615582834835) (lf 1581121) (lf 1908965) (lf 117660629778496)) (node (lf 35736342749209) (lf 15906513101) (lf 1007667) (lf 35736342749209)) (node (lf 15637815461) (lf 1008925627905638600) (lf 69826371108926) (lf 15637815461))) (node (node (lf 5435957261) (lf 135802505322647) (lf 1859683) (lf 3219847)) (node (lf 17593863929864) (lf 55531042054213) (lf 68726792478821) (lf 123159664394326)) (node (lf 15100813465) (lf 5839167571) (lf 2056371) (lf 15100813465)) (node (lf 1417261) (lf 53332555817045) (lf 17249067201) (lf 1417261))) (node (node (lf 1204243) (lf 2072769) (lf 486445941139210276) (lf 123156845821996)) (node (lf 14698373275) (lf 56630687899719) (lf 16980484269) (lf 14698373275)) (node (lf 15235063971) (lf 46734747664404) (lf 8523849851) (lf 15235063971)) (node (lf 12819243183) (lf 139103322218709) (lf 3162383) (lf 12819243183)))) (node (node (node (lf 10000375941) (lf 11879686289) (lf 123710025195735) (lf 3309873)) (node (lf 117108257235077) (lf 140200686117047) (lf 9076870067985174806694) (lf 138550679928886)) (node (lf 6375596055) (lf 181426532859980) (lf 16040927441) (lf 6375596055)) (node (lf 15503515811) (lf 9076798002144061472918) (lf 8389607532) (lf 15503515811))) (node (node (lf 13490069641) (lf 1499191) (lf 53332488618016) (lf 3211615)) (node (lf 118209782161559) (lf 4362584096) (lf 7449976939) (lf 138551351017536)) (node (lf 53330676293657) (lf 15906611405) (lf 67076786634802) (lf 53330676293657)) (node (lf 1044931881714614408) (lf 6376104027) (lf 140204310388927) (lf 1044931881714614408))) (node (node (lf 3288604689) (lf 1107989974220161174) (lf 7181492323) (lf 109961363914776)) (node (lf 119307817394327) (lf 55531042021381) (lf 68726792429613) (lf 139652339056726)) (node (lf 106113677861009) (lf 5839151123) (lf 9224480056518695862450) (lf 106113677861009)) (node (lf 486415151055323172) (lf 68725987057749) (lf 17248821441) (lf 486415151055323172))) (node (node (lf 5570224147) (lf 35738356244527) (lf 9003056068993060733092) (lf 139649520484396)) (node (lf 981886983952621714) (lf 15436677319) (lf 9298226494919463764140) (lf 981886983952621714)) (node (lf 55528357404707) (lf 9003002018649834406036) (lf 8523833451) (lf 55528357404707)) (node (lf 12819226791) (lf 16980386013) (lf 3293455) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 35737416622125) (lf 53332690034775) (lf 3227927)) (node (lf 7748434236364146507923) (lf 69823350956087) (lf 495453140528414790) (lf 1736788)) (node (lf 1220749) (lf 468418346611163204) (lf 1648386740300103726) (lf 1220749)) (node (lf 11611185285) (lf 51682885648454) (lf 17114833147) (lf 11611185285))) (node (node (lf 13221798021) (lf 1466419) (lf 140202833862815) (lf 3227975)) (node (lf 47830836387863) (lf 140200551866551) (lf 7047258185) (lf 117660227125306)) (node (lf 10671579287) (lf 5436448837) (lf 1153052362330144944) (lf 10671579287)) (node (lf 1035927981531652258) (lf 123709622509769) (lf 9445872513900345131228) (lf 1035927981531652258))) (node (node (lf 13758505101) (lf 30239925518358) (lf 123709622460577) (lf 3211631)) (node (lf 963857191877664914) (lf 17248559295) (lf 7449960491) (lf 138551887888456)) (node (lf 12953329823) (lf 1513254010118275088) (lf 2007219) (lf 12953329823)) (node (lf 58827831877675) (lf 14967087323) (lf 9445881521099733975230) (lf 58827831877675))) (node (node (lf 10805715081) (lf 549473243359494186) (lf 15504007331) (lf 139648178307096)) (node (lf 972865490711134344) (lf 125907571875973) (lf 16980484331) (lf 972865490711134344)) (node (lf 2617548835) (lf 14295916691) (lf 17114783975) (lf 2617548835)) (node (lf 3288719399) (lf 12839492372788973043788) (lf 3285391) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 11879702701) (lf 53332690001951) (lf 3277089)) (node (lf 1243006692703223812) (lf 34638576148511) (lf 495452590436827174) (lf 1884262)) (node (lf 1302559) (lf 114912455614661) (lf 17114718439) (lf 1302559)) (node (lf 1368103) (lf 122610110881991) (lf 17114816747) (lf 1368103))) (node (node (lf 1188989885118226436) (lf 3959840803) (lf 1144037465621479582) (lf 3260747)) (node (lf 10256777031044749778962) (lf 140200551833759) (lf 1908967) (lf 139650460008506)) (node (lf 14966579351) (lf 7315497029) (lf 1153051262549885104) (lf 14966579351)) (node (lf 11879637129) (lf 123709622493337) (lf 69827176546398) (lf 11879637129))) (node (node (lf 11678236816) (lf 100617327796375) (lf 9445746397716005126304) (lf 3342703)) (node (lf 17593863946260) (lf 1613893) (lf 16846266603) (lf 126458065109076)) (node (lf 123708011454623) (lf 15101206673) (lf 2023603) (lf 123708011454623)) (node (lf 102816082649251) (lf 14967070875) (lf 17249067261) (lf 102816082649251))) (node (node (lf 14027071633) (lf 1532077) (lf 486445941139456068) (lf 109962706092076)) (node (lf 10671579283) (lf 1026932878649892996) (lf 15906676941) (lf 10671579283)) (node (lf 11208532131) (lf 1744981) (lf 16577781943) (lf 11208532131)) (node (lf 7449468967) (lf 139103053766869) (lf 3227913) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 11879686289) (lf 12913153249393756520478) (lf 3326247)) (node (lf 14295408787) (lf 140200686117051) (lf 8781695141208057757862) (lf 105565330604086)) (node (lf 6375612447) (lf 8560262138234951729288) (lf 1144045712696983726) (lf 6375612447)) (node (lf 1324114368627269666) (lf 8191327264458147414166) (lf 16846119099) (lf 1324114368627269666))) (node (node (lf 13490004101) (lf 12550824099) (lf 53332622934096) (lf 3178845)) (node (lf 118207768879251) (lf 35738356162593) (lf 15638241481) (lf 123158187999296)) (node (lf 53330676293663) (lf 14832738501) (lf 811091) (lf 53330676293663)) (node (lf 15637717129) (lf 977398781112287384) (lf 141304358756543) (lf 15637717129))) (node (node (lf 2214731785) (lf 135801968320663) (lf 6913040483) (lf 94568200896536)) (node (lf 84122774184073) (lf 46734143692805) (lf 59930565189677) (lf 125358687682646)) (node (lf 12953329809) (lf 6107603027) (lf 1859795) (lf 12953329809)) (node (lf 26941055131685) (lf 68725987057755) (lf 141304358772929) (lf 26941055131685))) (node (node (lf 1543675923) (lf 2072749) (lf 9003074085041039229124) (lf 125355869110316)) (node (lf 102815008776339) (lf 179227241021511) (lf 15906480301) (lf 102815008776339)) (node (lf 11476983971) (lf 119311307530437) (lf 8389615723) (lf 11476983971)) (node (lf 16040468655) (lf 15101305045) (lf 3211535) (lf 16040468655)))) (node (node (node (lf 11074117765) (lf 12953460881) (lf 140202833862875) (lf 3277119)) (node (lf 14295408773) (lf 140200686117039) (lf 1908841) (lf 139650191573046)) (node (lf 6375858207) (lf 1794253) (lf 15906709713) (lf 6375858207)) (node (lf 12282355879) (lf 9076798001593970114710) (lf 8389607516) (lf 12282355879))) (node (node (lf 13490135177) (lf 30239992635415) (lf 123710025212113) (lf 3277151)) (node (lf 100615985488019) (lf 35738289045536) (lf 7315742819) (lf 139650862661696)) (node (lf 53330676293649) (lf 1712209) (lf 2023669) (lf 53330676293649)) (node (lf 127554490237064) (lf 6241869907) (lf 140204310257855) (lf 127554490237064))) (node (node (lf 5436088337) (lf 1107986125593821334) (lf 15504023779) (lf 116558433779736)) (node (lf 119307280507017) (lf 11953868503918762827780) (lf 59930162339885) (lf 138553498501216)) (node (lf 123705863905425) (lf 6107586579) (lf 16980549861) (lf 123705863905425)) (node (lf 486415151055323148) (lf 68725987057741) (lf 1157564759124213952) (lf 486415151055323148))) (node (node (lf 10134659219) (lf 35738356244511) (lf 9003074083391570215076) (lf 1490998)) (node (lf 1319067) (lf 15436792007) (lf 1957999) (lf 1319067)) (node (lf 55528357404677) (lf 9002984002601856041108) (lf 8523833435) (lf 55528357404677)) (node (lf 16040452263) (lf 14832804045) (lf 3326223) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x912373c2e306f1 0xa14374c3890a76 0x702375c0ad081e 0x13a376c4af0346) (w 0x1862377c1590292 0x12410585f50ca6 0x149a379c05d0de3 0x15ec2ce46f58432)) (q (w 0xd3c111852c8def 0x1bee10282ba8df3 0x18b237ec4d30b39 0x1418e85e30ca2) (w 0xfac1fc83228dff 0x142f285e28e03 0x178432a85f68bc7 0x15722f2c0050092))) (q (q (w 0xd3c227436d86da 0x1c1609e82bc8e07 0x69a383c4f108f1 0x17a42ff417782ee) (w 0xf4c2d045e98092 0x194c2f545ff89a6 0x1c26024802f0bea 0xc8a385c3630729)) (q (w 0x1c3e1fd870d87da 0x312388c4050b5d 0x1252389c1270102 0xe6a38ac45f0956) (w 0xa1c15d471786c6 0x155c1bb847c8e33 0x17dc32a862a86ef 0x16ca38dc049063a)))) (q (q (q (w 0x884296471d8522 0x1c8625a86c48e3f 0x149a391c4b30d19 0xd9c04347258442) (w 0x1ca604a800a8e4f 0xb8c23b855706f1 0x1284239472b8ac6 0xd2c18c472d88ae)) (q (w 0xec404a80e48e5f 0x1cce2b483988e63 0xdfa39ac35506e9 0x158c2ab84630e52) (w 0x1ce61b2837c8e6f 0x70c0e0816f0319 0x1cee108804e831b 0x1cf6108819f0381))) (q (q (w 0x13a39fc29904b1 0x1d0e0fa87418246 0x1d160cd823304b1 0xa643a3c54f04c1) (w 0x97a39fc19f0e7e 0x11f23a4c19b0466 0x167a3a5c56305c6 0x15ec2cf474d8a66)) (q (w 0x1d4626e859c8e9f 0x15b41cd47538aea 0x12e4342475585f2 0x1d6628785c48eaf) (w 0x6fa3adc5870b4d 0xcdc2d3475d8346 0xa1c2d8475f8672 0x1d8e22f84768ec3))))) (q (q (q (q (w 0x70a3b2c183037d 0x13a3b3c2190312 0x5bc0e14769833e 0xa84027476b8382) (w 0xecc229476d853e 0x1dbe1fe81550696 0x9623b8c55706f9 0x9723b9c19f0546)) (q (w 0x10342d94775854e 0x15841b1837c8eef 0x171a3bcc09b0802 0x17443bdc4230ad2) (w 0xaa4155804e8efb 0x1dfe2b5825c8557 0x1c9a3c0c62b0639 0xbe41cf40f181e2))) (q (q (w 0x1e1629a859e8f07 0x7023c3c2910489 0x14b20ffc1ff03ee 0x16ca3c4c5130426) (w 0x1604133478b8a6a 0xc2402d83068f1b 0x1e461aa83888f1f 0x4ae09583cf085d)) (q (w 0xf3e25e84c308dd 0xbea3c9c5750b39 0x11c2258c2ff0962 0x89439d479588ae) (w 0x1d662c387588e77 0xc5a3cbc5510b89 0xdfa18bc03505ca 0x118423b4799813a)))) (q (q (q (w 0x13a3cec4e50f37 0x60c23c479f8426 0x1e8e27385248f43 0xbac23e47a58a16) (w 0xe023d3c5630316 0xba41bc47a986ca 0x494036804e8f57 0x1ebe0c581be8f5b)) (q (w 0xa542fd864b0c3d 0x87c16647b18092 0xfbc3d447b382ba 0x11c4298859c8f53) (w 0x1ede05e825e8f6b 0x11f419c801b05d9 0x1e9c0c581bf08f2 0x117c25587a08673))) (q (q (w 0x118438085a68f43 0x3f2380c55f0aa2 0x179c31740fd824e 0x18be31d85e7863a) (w 0x6e23dcc19b04b5 0x2f412e47bb81b6 0x1efe25584788f7b 0x1cd23e0c5870d25)) (q (w 0x20407e47c385aa 0x1f1622b846e81fb 0xc723e3c35506e1 0x30412f462d8c5a) (w 0x1f2e1aa83728f93 0x121a3e6c1a304b5 0xccc29747cf88ae 0x17de2fb80488fa3)))))) (q (q (q (q (q (w 0x9123e9c2f50915 0xb543e247d58152 0x1f5e29983728f8b 0x96a3ecc3dd06e5) (w 0x15141c147db8a92 0x15ec3a8437b86f6 0x9740fe87408707 0xd14185474184be)) (q (w 0x1f761f783d08ea3 0xde23efc40106f9 0x18c418e47e18a9a 0xe741b4842e8c63) (w 0x13cc2d347e38736 0x15723f2c5490a7e 0x124a3f3c56708ce 0x17ba3f4c5670a1e))) (q (q (w 0x2841c545ef8ca2 0x1fb601f81c08fd7 0x188a3f7c1e70485 0x15d42d946238ca2) (w 0xd6c20383868fe3 0x1fd601e81c08fe7 0x72c0bc47f78446 0x157c0c584788397)) (q (w 0x1fee11082cc8ff3 0x167a3fec45f0fd1 0xdc3d747ff8aea 0x20061aa838a8f5f) (w 0x11ee240854308f5 0x167c240c53306e1 0x172c2a485c89007 0x172e01c80728b93)))) (q (q (q (w 0x20161aa82f50715 0x201e15682af009d 0x202614d8299009d 0xf261e483c70729) (w 0x38a405c19f04b5 0x2e43b4480d817a 0x1ffa407c25d04b6 0xf4039481187a6)) (q (w 0x12b4287852c9027 0x143c3cb87e8902b 0x906120838a8f2f 0xe722fdc64b0bf5) (w 0x11ea1cbc3970a9a 0x18321cec4f10312 0x183602485f50ca6 0x205e20a84130e35))) (q (q (w 0x38240cc4b50a5d 0x13c423d481b8072 0x207e05e8396903b 0x972410c5130a55) (w 0x183a411c5710186 0x191a307c61b0c96 0xc74282862b0caa 0x18ae1ee874e8c37)) (q (w 0x83e10e820f009d 0x108c1a583a70891 0x194c32284e2843b 0x97218ec31d0c52) (w 0x15d42cd44e38182 0x11c629c84708c53 0x5e2322c5510929 0x1b43a1464b88c6))))) (q (q (q (q (w 0x1d0e01881b880db 0x12412c4b50a4d 0x17ec02440058bc2 0xd5405483888bc3) (w 0x209e211844c8bf7 0x20a635584a50d45 0x20ae14e85d50599 0x1ea20bbc1f902ed)) (q (w 0x12d43b341f98ac2 0x1e1e11487868ecf 0x1e523b9c2310ee5 0x173c3d247958942) (w 0xc5e1d883168f4b 0x1fda3d4c3650fb9 0x17e402447dd8972 0x17d62fa80488bf3))) (q (q (w 0xd82024c5fd0091 0x194c2fa43618c6a 0x17ce32a85f28beb 0x18e22fec6550c01) (w 0x195400246018caa 0x18d632a8780800b 0x180a313c6510c4d 0x194430346038ca2)) (q (w 0x184e32886128c0f 0xd82024c6410091 0x188430543618c82 0x185e31086168c17) (w 0x2a310c58b0f51 0x152c24d40fb81f6 0x156c1c04497892e 0x154c1bf449b8a8e)))) (q (q (q (w 0x3dc04346398a82 0x2ce11c83670166 0x14f207bc45b0a79 0xc4039445b88b2) (w 0x19462b186e68c83 0x194e01d834d00e5 0x19562b184610ab9 0xe5c1cc856d05f9)) (q (w 0x1e062cb83d08dcf 0x3843b98039009d 0x2ce04a80b50166 0x190a3b8c5430ee1) (w 0x105c02e87a98bd2 0xaec2cf8117077a 0x1fde2ba87f1057a 0x20b61a785d30a5d))) (q (q (w 0x20be1a785d308a5 0x20c62a0855306f9 0x1412419c4050b8d 0xc8a41ac0490c9a) (w 0x104438d483789e6 0x115c24548398812 0x20f631382f69077 0x16043bb483f8bf2)) (q (w 0x216042855c9083 0x1dda421c07f018d 0x17e2422c5810502 0x98a423c2890516) (w 0xe22424c18f0142 0x10141e8484b880a 0xcfc21d484d81d6 0x214614085b2909f))))))) (q (q (q (q (q (q (w 0x50a429c4ff0929 0x45c2d941438c1a 0xef41b94855822a 0x173c35f435786ae) (w 0x9fc15e48578bb6 0xcb41f24859826a 0x105c1aa873506e6 0x17d42f086370c7e)) (q (w 0x18ec1f2435786ae 0xcb41ba43e58bce 0xf961f2837586e6 0xb0a20bc11b019d) (w 0x28412e4637827a 0x16242c5832290b7 0x217e1a5844e90bb 0x113a430c4ed0d19))) (q (q (w 0x13b42d348638692 0x10142d948658abe 0xa3e147824490cf 0x18c2434c1350579) (w 0x14cc2c1858506ea 0x11fe231847e90d7 0x9a23c1c56d0f05 0xa743bf41198232)) (q (w 0x18be31783e28eff 0x170a436c2910b61 0x122a437c50b0b1e 0x29414748718a6e) (w 0x7ac30d40a58452 0x4460888268851f 0xaf207bc22f01ed 0x10e2088c27f0222)))) (q (q (q (w 0x16ba439c113023a 0xc3c292487589fe 0x130e261853c861f 0x167a139c2730cd1) (w 0x182c318487787b2 0x99c13484c101da 0xdc203cc26900f2 0x16ba076c46f0a6e)) (q (w 0xa1c2d944c1881a 0x150c2ab837e8c17 0x21ee211870a90f3 0x158c171887908f9) (w 0x8ac116800490fb 0x29c05185e48457 0x179611a800a8147 0x7440bc487f8466))) (q (q (w 0x220629a85b083a3 0x18e631c83371061 0xbba041c0830191 0x189c3164883804a) (w 0x1e7e111879e910b 0xa14443c1370579 0x222e3e088649113 0x1b9e05084050dcd)) (q (w 0x170a446c45f0931 0xbd4243488f89fe 0x224e01382ec9123 0x14bc29281f70a2d) (w 0x1f5429d838883ef 0x15fc2d748958152 0x226629b8486912f 0xde244dc57f0e35))))) (q (q (q (q (w 0x1e2c121489d86c6 0x22861aa8386913f 0x10a44dc57d1135 0x11da2f8c5f50be2) (w 0x4c441148939126 0xe5c1cd87e30ab6 0x4bc03f80c48fc7 0x166a03fc39b072a)) (q (w 0x9c0df40c58a62 0x8c0df48a38036 0xa2c38d48a5802e 0x63c24748a78512) (w 0x316062846e891f 0x1c6a454c53108dd 0x1c6a203c40f080e 0xb0c4448283027e))) (q (q (w 0xf5c31648ab8576 0x167c2ce8331115b 0xf5c2bc859e915f 0x22ce04d837a9163) (w 0x1245ac3270e35 0x2012045c08b011a 0x14ec1c548b78152 0x22e61ee84388a77)) (q (w 0xe3245dc63d0831 0x1d343ec48bd85ea 0x1384105474d87ba 0x16842bb85790e36) (w 0x1f662fa86190b3e 0x22fe2bb84d90b39 0xf7c31888c18416 0x17d430c87d907ae)))) (q (q (q (w 0x186614182850bd2 0x14b23ecc03d0629 0x21c41c348c38972 0x16c02b843a918b) (w 0x108c2e985c280b7 0x22a6454859c918f 0x33a3fec4a90ff9 0x15d43b048c98266)) (q (w 0x142423284948ec3 0x232e2af847688cb 0x233e25488cd88be 0x1d662e785670eb1) (w 0x23460f581e70911 0x17e2469c6130bf1 0x10f421c8061023e 0x48407248d583d2))) (q (q (w 0x2e407348d781d2 0x15c41d2871691b3 0x2e413048db817a 0x87c1088809009e) (w 0x15dc26a859c84c3 0x237e2cb832291bb 0x2a12cc74704b1 0x1f223a3c18b0306)) (q (w 0x1a40df47c9846a 0x8cc00540698376 0x38c00b80e691c3 0x8cc0d2825e91c7) (w 0x107c2c885c691cb 0x49e09380c691cf 0x70a474c03d0385 0x144c2e248eb807e)))))) (q (q (q (q (q (w 0x62c0e148ed853e 0x16c2478c03711df 0x49a479c2890a06 0x68c12f40818102) (w 0xdc1738314824f 0xb9e438838a806f 0x70a18ac2330f71 0x640e047b9830e)) (q (w 0xab412d48718376 0xcdc17748f5833e 0x171247bc37f06fa 0x16ba47cc593054e) (w 0x4b412d48fb8aea 0x14cc1c348fd84be 0x1bfa47fc40d0eee 0xc32480c2d305b2))) (q (q (w 0x23744574903868a 0x128c22b87d2915f 0xd1409f843c8fa7 0xdac060839e920b) (w 0x24261778380920f 0x125241dc4a31075 0x70a485c467033a 0x96a018c21f0062)) (q (w 0x2436118819f0546 0x243e0348041037d 0x208e4048823009d 0x10602680410e79) (w 0x84402080190375 0x2232020c73d033e 0x25c005488d8956 0x1e6a488c09f012f)))) (q (q (q (w 0x1eba3cdc2e3096e 0x61c3a147af896e 0x68c2b7888c8e87 0x152c29f8478911b) (w 0x226644c838a9227 0x24561f483f30645 0x115c25182d508e5 0x24662ca88de922f)) (q (w 0x241a467c4ed119d 0x15c43e449078ae2 0x74611b81d08f93 0x231a3dfc45f0f7d) (w 0x15ac47a48c78ad2 0x23b62ea88ec91eb 0xda478c4b711e1 0x128c3e24037896e))) (q (q (w 0x1e6e2b1879a8f8b 0x21da10bc2170e85 0x159c3cb47438af2 0xce63d783388f2f) (w 0x7423d7c3dd0ffd 0x21e423b41d188d2 0x3d43c048778ac6 0x13dc274832281eb)) (q (w 0x13de0c7885289d3 0x72a31cc6391231 0x72e11b84670302 0xc8a306c60d0281) (w 0xaca429c4ef09ca 0x23f412d817903f6 0x136c1eb871a90f3 0x15d446e87930b3e))))) (q (q (q (q (w 0x136c1ef85a09233 0x35403b80b09237 0x1dc06940b181a6 0x247e2728478923b) (w 0x1fc2326c0490c99 0x149a490c40504f2 0x126a19ac52d066a 0x1554476492385d6)) (q (w 0x249e1488242924b 0x24a627584fb0645 0x72a495c5750eed 0x2434027419d833a) (w 0x8a449341cb91fa 0x24b60bd8794924f 0x81c497c2090bed 0x9ec15d49318c6a))) (q (q (w 0x24d626987929267 0x1c2a49bc2090e35 0x4fc2f449398ae2 0x24f62b887bc9277) (w 0x17da49fc0b504bd 0x2841c649418116 0x251620687909287 0x9624a3c2f5070d)) (q (w 0x1ef24a4c18f0142 0x97a3dec5710462 0x2536050894b8462 0xc8a4a7c2810579) (w 0x1b444a8c3ff07e2 0x10e4194843a92a7 0xfb41b480f492ab 0x25661d1865092af)))) (q (q (q (w 0x7021e6c3cd0ab9 0x243a4adc06b00e2 0x243e22f87470672 0xde41be875f1105) (w 0xde4012837c9107 0x243e255890e92bb 0x6f400d801706f5 0x8dc3f34017830e)) (q (w 0xd8c4ac401b8b26 0x62422f87068fcf 0x10f41de841a8e0f 0x257e321841a92b3) (w 0x12524b0c13d01a5 0x9e412c49638a1e 0x2240674965831e 0x25a608d80d292cf))) (q (q (w 0x10ac4b5c513009d 0x10ae40385c70b8a 0x20da4b6c5cf10c9 0x12b43f4496f89ce) (w 0x1dd611887748fd3 0x11ea4b8c50f118d 0xc8a4b9c2e909f6 0xda41e8497585d2)) (q (w 0x11f64ba847c92ef 0x254e1b7840112a5 0x15724bcc32d060d 0x12ac22f87a710fe) (w 0xdf4188838092f7 0x68c438887e8623 0x191632288c692fb 0x25fe257850f092d)))))))) (q (q (q (q (q (q (q (w 0x12c624e84b10929 0x191628784af0c89 0x26062c385d10b85 0xa3a4c1c0930015) (w 0x8c0dc428f897a 0xcc47180e500da 0xce62558338930b 0x25f4452806d01c1)) (q (w 0xcc0d1825904be 0x261e0a880e8914b 0x10142e4403b8076 0x262e13c84ff1313) (w 0x203a3b2c19b0ec9 0x69424c498d900e 0x263e0388526834b 0x100445949918a4a))) (q (q (w 0x145628a84b09167 0xac24c9c79f0dd9 0x54402740bb8176 0x265e1d28778932b) (w 0x13a4ccc2790579 0x10a42e1499b8342 0x12bc37a499d8b22 0x5740a5804e8deb)) (q (w 0x267e0d182608297 0x9623ccc2eb0f31 0x21fc12f49a18346 0x1e624d1c1a3114a) (w 0xcfc18347998ac6 0x21fa4d2c2cf0a52 0x151c2ac81a30672 0x2c25788a48673)))) (q (q (q (w 0x69623381a4914b 0x241a03cc11900f1 0xdac06080870256 0x4ae0a887408233) (w 0x3c611880b501e1 0x24c4d3c0990015 0x26ae06e812a9353 0x13b417680270f7d)) (q (w 0x4dc21c49ad919e 0x23962b788e4935f 0x26c633988450cd9 0x26ce36d88450d59) (w 0x221219bc3371359 0x15f42bf82f7064e 0x1ddc47f87c7086e 0x10344504327881a))) (q (q (w 0x26b61458886910b 0x10e44aa83d50c69 0x96c2ac84b0936b 0x1ddc2d7827909fe) (w 0x26de20681a30ade 0x2114050894b0d01 0x1a1c4dcc40d0f22 0x1f2447288a49377)) (q (w 0x22960d1856f017a 0x252c47e80df1325 0x252e0d1856f0462 0x22944dec8450d11) (w 0x1a2c349894b0d02 0x1a842c089b6937f 0x1afc45286b51296 0x1a8235bc9bf0d6e))))) (q (q (q (q (w 0x14cc2c08389129a 0x10340d1856f136e 0x211435446bf8d6a 0x26cc4d887530dae) (w 0x1b6c4a286d0914b 0x253610482c29297 0x2a4d8c4350579 0x66c4d9c0e10066)) (q (w 0x15c412f89ab0232 0x16044284119817a 0x962355c6ab10a3 0x514027819f1332) (w 0xcc070813302a2 0x46411a82330016 0xdbc1da80bd05fa 0x97c0cd800a9333))) (q (q (w 0x24c04c88e10ae2 0xdbc1da80bd1332 0x26a407048e18d6e 0x97c0cd89ab1333) (w 0x7024dfc03f1357 0x92c4e0c2b303ea 0x1da412c49c38462 0x271425c89c2938b)) (q (w 0x270e01f8151028a 0xfc4e189a701c1 0x26fc4e1c233046a 0x12e44e049bf91c2) (w 0x5144e2825304e2 0x26fc470803f02a2 0x2c37d876a937f 0x38404980990972)))) (q (q (q (w 0x26fe470803f137e 0x1a024e0c2710d55 0x272614089c784e2 0x214435349bf937e) (w 0x273620686889397 0x27343c882711395 0x23844df83ab0142 0x272e04c8118937f)) (q (w 0x3844cac1451329 0x7024e8c9a9139f 0x1d1413c84b90df6 0x274e01f89a90336) (w 0x94c03684b90381 0x3840a28151138a 0x270c01f89ab13a6 0x26ae3d786da84a7))) (q (q (w 0x94c4e1c0a10f21 0x23841d589ab081a 0x21443524253937e 0x1d244d481190462) (w 0x382470c571074a 0xc224dfc03902a2 0x1a9c414830985ea 0xe042c082cf0d46)) (q (w 0x1d2413c854d0b66 0xa4019800b0e8a 0x23fe17a88fe9053 0x271435186a704f2) (w 0x3840998145129e 0x20a604d89bf1052 0x1a9a4dec9bd0d01 0x16cc2c086a311fe)))))) (q (q (q (q (q (w 0x1c9c07789c504f2 0x26fc1388829046a 0xed42b0809b0802 0x1adc17e825311c2) (w 0x462414c6b71382 0xe7c3a4855b1352 0xbf434481198ae2 0x20a420684050d6e)) (q (w 0x211413886a49053 0x20a41d583b10d96 0xe24353482984a6 0x1a9a47fc5330b02) (w 0x16cc14086a3117a 0x1a9e4e686ab11fe 0x7c32946ab84e2 0x1dac12b800b101e))) (q (q (w 0x12e43cf81c30382 0x1a942d9823104f2 0x10341c488450a66 0x37c35583b10d96) (w 0x2f405a80b901ba 0x94c35b88290142 0x46420288e08ca7 0x27140a289b28233)) (q (w 0x13a355c9bf0e8a 0x1dcc07886ab054a 0x26f4078c09b137e 0xbf408c83b50d57) (w 0x149208cc2530d6e 0x1c6c25c813f109e 0x1e4c27f850109a6 0xf5c47d88f3135a)))) (q (q (q (w 0x10342ba87ff07be 0xec436586cf0da2 0x22f434448298756 0x2302427c68f0d0a) (w 0x104402488390c3a 0x82413786728c3b 0x10d416188f30c3a 0x15d42ce87ff0662)) (q (w 0x213c20686db0db2 0x46405080bd0d4e 0x1adc32985df1052 0x272c4c1411984a6) (w 0xa940278749137e 0x15c411887730f7a 0xbf42d985810d42 0x273a129c6b70756))) (q (q (w 0x2c30ec0330132 0x9740cf82350ca7 0x1d24129827904b2 0x9c435e42538ae2) (w 0x1b6642087f10d42 0x1d1412c819f13a1 0xed401f86d904f2 0x4641b782530d6a)) (q (w 0x9640c788c484a7 0x129417a884104f2 0x3c435a86b10d42 0x94c35983a50762) (w 0x3c608c86b70d76 0x14dc2d989650915 0x1ad2129c3870a66 0x22f435848298f22))))) (q (q (q (q (w 0x1ad441486b30762 0x1aec07880a1017a 0x2a078c1190d6e 0xe7c483855b1396) (w 0x2f41d5874905fa 0x101420686b50ae2 0x3c635b811901e2 0x46600286110329)) (q (w 0x18321d5c79f11e1 0xaf415d805d040e 0x3c6078868a8d6f 0x83e0c0820f0371) (w 0x20a61ae80770715 0x1a4a41cc6470a0d 0x1ebc34840f181e2 0x2306030843a917b))) (q (q (w 0x140438d813f0586 0xf5c47988fb135a 0x15d420687ff07be 0x16342b0855c918b) (w 0x38c033874091c3 0x23fe2b880bd01ca 0x39417e803510fd 0x15c405e87e311fe)) (q (w 0x1b3c3d786e2806b 0x1f8e05e87e28d9f 0x94a47fc34d0631 0x9c44de42539286) (w 0x3c417e87e312cb 0x129417a82528fc7 0x3924e5c40d1367 0xeaa4e6c0b50126)))) (q (q (q (w 0x1d94005809911ae 0x26601f89cd096e 0x2f401a8749134d 0x1f8c04c868c8757) (w 0x28432949cf81e2 0x26e43c8819b033e 0x27343448687081a 0xb3c23a49b9807e)) (q (w 0x134424f84d31166 0x7ec100817b031a 0x203c191887900da 0xd94005819f121a) (w 0xb94170804f0ab6 0x3a41be88310ee2 0x22cc13b803b11ae 0xeac4dc809b0802))) (q (q (w 0x273c23580f1139a 0x2a01dc7e3007e 0x12e447f418d8ed6 0x39408180e688eb) (w 0x1f7e04d87de8fc7 0x20c63fc82ed08ed 0x94c17a82710d45 0xec2b8896484a7)) (q (w 0x1e7c18b818c8077 0xeaa0c6c03f0972 0x1a3201ac0350126 0x128412943ab8abe) (w 0x21141d5840d1382 0x151c09580e684a7 0x11d4027412b8a7e 0x2e43c886a5121a))))))) (q (q (q (q (q (q (w 0x94c01f812b0142 0xbfc2b0853f108a 0x3c401a8689081a 0x2a01dc03b0a7e) (w 0x1f244d08749130a 0x4ae0d1856f017a 0x68c2b789bb0d11 0x13c01c898684a7)) (q (w 0x12c447e825b0402 0x10043ef87710ab6 0x68c2b782530136 0x80413882b284a7) (w 0x151c25888fd04b6 0x15bc09581a30a86 0x3c401d812b04a6 0x12ac3a3875c8077))) (q (q (w 0xe2429989b684a7 0x15c401a44b1881a 0x392351c0f1006b 0x1a964e68749134e) (w 0x1acc1a985610fbd 0x1a9405087910712 0x9e436c4353807e 0x39c0a88145138a)) (q (w 0x10344d986b1007e 0x1f7c35989c30db3 0x1ac41a9853f0a9a 0x1a8c35a840d1366) (w 0x1afa1a9c0f10d76 0xec1a986bf8256 0x274005403b81e2 0x26ac36543538e62)))) (q (q (q (w 0x1b1c3d786c08e63 0x1dc6462894a8ebb 0x1d7401f86a50142 0x1cc420686cf1366) (w 0xcc43f87408d4b 0x26c07280e3137e 0x6e40c3800a8ebb 0x264452820f041a)) (q (w 0x13c0cf890d0d4e 0x28404d80e902a2 0x2663ae80b9016a 0xfc027890d0d4d) (w 0x28405c80990072 0x1a8c07886a50eba 0x3c43f140998076 0x1cc4206884e82a3))) (q (q (w 0x2843b886ce841b 0xec351873102a2 0x38c3a289a882a3 0x1dcc0278145054a) (w 0xfc4de820d0142 0x1a8c07881510072 0x41407441458076 0x153429f809b06fa)) (q (w 0x2c0c181d0820b 0x28405a82570d4e 0xfc47b89750d56 0xdfc1f881050066) (w 0x15340a2809b06fa 0x1a8c07880990a7e 0x97c4c285e48133 0x68c2b789a111ca))))) (q (q (q (q (w 0x41405084b0820b 0x12c434441058e62 0x4142b7875d0142 0xec07880990256) (w 0x1ebc0c686b28133 0x26cc05a80b90d62 0xbfc35a840d0db2 0x1af435d80f1006a)) (q (w 0x3c401d80990d7e 0xdfa01ac6930d16 0x1a5201dc8f7004e 0x182a04cc2870502) (w 0x15f441a40f18b02 0x18d2082c60b0b6a 0x15fc193862507b6 0x22143bb82f70afa))) (q (q (w 0x13fc0c784968257 0x54602e88c0828b 0x16c20c6c02105dd 0x4dc49d41d18902) (w 0x83e13b8668841b 0x2ba12bc23906d9 0x182a193c35506b2 0x15d414387ff1362)) (q (w 0xdb61f7897486b3 0x186c32783430bd1 0x7bc24283438a0a 0x1bac1c385b50876) (w 0x14cc2be857f0486 0x1034143860b0a6a 0x119c11b88e08903 0x12c637385b288cf)))) (q (q (q (w 0x19fa2f2c607015d 0x62448946a3806a 0x1a8613886a08d4b 0x23c0f7801303a1) (w 0x181430485fd0bc2 0x1782057c077015e 0xc9c2d8860903de 0x2be05783730a66)) (q (w 0x16d43c584850485 0xa1c206812b110a 0x746030843c8257 0x412160c13f0582) (w 0x16d409f82f503de 0x120409586eb110a 0x26ba082c287081a 0x2bc122412b8822))) (q (q (w 0x41444f40af8486 0x2ba082c287081a 0x1604114860b086a 0x4dc09f82710d02) (w 0xa1c06582bd020a 0x12843e740af8d46 0x1a1c0578682820b 0x10463d786bc815f)) (q (w 0x1b4221ac0af1179 0x10d434c86b306b2 0x2592057c035015e 0x1a0221ac0af074a) (w 0x1a24138840d01e2 0x19fc05784350ef2 0xd6433f40af806a 0x1a0c01a80af0d22)))))) (q (q (q (q (q (w 0x2be3fc82ec806b 0x219427684031061 0xd601a868a81e3 0xbda1acc8550c19) (w 0x1a4a21ac8010c4a 0x24dc4554035806a 0x22aa240c889117e 0x16ca2fec8891262)) (q (w 0x11e2302c57f0812 0xcdc467460988c2 0xa40de433790ca 0x22fc49b46a3831e) (w 0x1aae27f85288d4f 0x196235dc1ed0911 0x272415e46bf806a 0x1afc34586cf827a))) (q (q (w 0x13b425a85288d7f 0xf961f287d68db3 0x22f2373c4d50b35 0x3041cc46bf8d7e) (w 0x13c4297473186d6 0x16a415a86be8ebb 0x249c27b85b08d7f 0x1dc609c85f689ef)) (q (w 0x1a9a3b9c1eb0de1 0x1afc3454779840e 0x1f362b787cc8d7f 0x129417a85ad0919) (w 0x16b444c448d9366 0x1f3e4d984a505ea 0x1cba3ebc355128d 0x1c0423b472f8972)))) (q (q (q (w 0x157c2ec84b509da 0x1f8e01c80e88fbf 0x13a397c2ff0e5d 0x20c625c879f11d2) (w 0x21e05f80ef010d 0x1dc205fc169032d 0x134c3e240ef826a 0x1dc62b887b682d3)) (q (w 0x15f42bf853307c9 0x1ede09c88a687cb 0x195e32b87bd0ce5 0x10540f586a70de5) (w 0x1fc42d882bb057a 0x1ffc1ec83e10aea 0xaec0f587f68d4f 0x16c435f84330d4e))) (q (q (w 0x252424646a78aea 0x8ac12246f38f9e 0x30e061804e8f9f 0x6920c6c33b0319) (w 0x15ac3ba41a58ade 0x1fde2b4899c8eeb 0x206a398c5710e61 0x12a4383481b82ba)) (q (w 0xdde2b183768e0f 0x21a01ec03d08e9 0x15a43224087846a 0x19162b7899e88eb) (w 0x10aa255c4ab1345 0x15bc4bd442b8ad6 0x213e2b08882906b 0x26321f2c57507c9))))) (q (q (q (q (w 0x8c40e548798ad6 0x12ae2b784aa8397 0x203241ac5631069 0x912406c0890752) (w 0x220e08988550a6a 0x1f52442c3a705f9 0x15bc09348819102 0x15bc0d18262824f)) (q (w 0x1b6c05e8664913f 0x22ce48b86c6914b 0x230625284a10d89 0x23da0e5c0390395) (w 0xde2462c03f0066 0x154c2ca859712ea 0x16b4247825891af 0xbd440087d70142))) (q (q (w 0x1f34397448f84f2 0x1cbe1d9803f0f7a 0x2192474c0270015 0x118448f48f78bb2) (w 0x22040a2824891ff 0xd6c1c341458152 0x257404b491f877a 0x14ee29d87d4812f)) (q (w 0x12c62c084b10f0d 0x14ea04bc09706f9 0x165c2ae453b8152 0x24ee27784769263) (w 0x18c22cac5950ca9 0x18ba32ac4e109b2 0x1e4c3ff88bf0662 0x252e1eb86549293)))) (q (q (q (w 0x1ffc19883bd051d 0x1c4c1e8428f8f26 0x8e40054713873e 0x1f52470c8e112f7) (w 0x119c47049878452 0x2386137866888cf 0x2252170c2e10645 0x1e141224895881a)) (q (w 0x26361f0831c8f0b 0x1a024cec7530d21 0x2674140899f91c2 0x19ae137866a933b) (w 0x1cba4cec99d0d19 0x1afc32f472f8462 0x26862d482b5006a 0x26723b7c5d90edd))) (q (q (w 0x2676140868104e2 0x1a9e4ce86a70d21 0x506105860f0281 0xaf40f5805d10aa) (w 0x245a105c5b10576 0x49a307c7c503b6 0x72c34041278142 0x16042b781a31326)) (q (w 0x183c08788550d1e 0x19a415d82bd0d6e 0x10cc3b782770d0a 0x1964353899d1342) (w 0xf9440686d6821f 0x45c08988550f22 0x9dc33b86b7057a 0x1a9c32c810f02aa))))))))) (q (q (q (q (q (q (q (q (w 0x43e4ce89a10866 0x19fa07ac3d301e9 0x7ac0a0410f821e 0x50602e85b110aa) (w 0x10cc15e88830d6d 0x72e087899d1342 0x220c29a87ef0c19 0xaec15e805d0282)) (q (w 0x26744d084330396 0x652087c687021e 0x123c246861702da 0x1a24342868f0caa) (w 0xa1c3ff83d90f26 0x1ef439787cd0512 0x268433f82790462 0xa0434082870cb2))) (q (q (w 0x1b1c37986e28283 0x1ef439787cd0db6 0x9e434e86ad0462 0xc7425f848e8397) (w 0x203a18ec66f0cf2 0x6243b389130072 0xc7432b448d896a 0xf843c984d3091a)) (q (w 0x1f3423587ff07b2 0x9e4397823104f2 0x72c0a0810f0cd6 0x268432c8281050e) (w 0x123e019887e863b 0x19b42788767091a 0x72c0a0831d0d2a 0x268413c8281050e)))) (q (q (q (w 0xd620a0c10f0cb2 0xaec15e8209040e 0x5044d084330aea 0x15d410541cb8d22) (w 0x72c0a089a10866 0x16c442a87728417 0x17413786ad0b02 0x82c33d82bb057a)) (q (w 0x26820a0c1410396 0x72e0a086590ede 0xfe43ef84b5015d 0x13b4380858d10ca) (w 0x1f340fb40af8bb2 0xbb42aa85890692 0x1f7c25a87f901e2 0x157c27685d90e02))) (q (q (w 0x3c4057809881e3 0x2092057c5a904f2 0x23dc2b985b109fe 0x268427685d907fa) (w 0x2bc15d8205021e 0x50408789a10396 0x3c64498478815f 0x16ca0a0c19902f1)) (q (w 0x1e320ccc3e506ae 0x6644a0822f038a 0x16c4107805d03d6 0x160442c82bb057a) (w 0x166413886810502 0xb0a0ccc6bf0866 0x1ffc1f083d90ef2 0xf8447088bf0f6e))))) (q (q (q (q (w 0x71614587ff07b2 0x7140e5c1990d21 0xf843bc88e0838b 0x4d415d87ff07b2) (w 0x66434881c5057a 0x71614086808333 0x7ac38d41998332 0x16c41ec83e1097a)) (q (w 0x72c2ba87ff0f26 0xaec15e805d026a 0xb6c40141998332 0xcbc2f341cb87c2) (w 0x167c2d088030aee 0x10142fd41eb8e86 0x23740e5871a8417 0x7ac30f41cb8e86))) (q (q (w 0x5b4123422f852a 0x91e27085a082db 0x77c0ee80110085 0x10e1f082468023) (w 0x22d20eec79f1025 0x167c40180610aee 0xf7421e86370e86 0x109c4b54061827a)) (q (w 0x9be2e985c70b8a 0x8be1ee8199045d 0x7a4117811f1171 0x772117c13d0c6e) (w 0x216c3c841dd808e 0x1bbc1fd87028517 0x113c28986ee852b 0xc761a483fb0b92)))) (q (q (q (w 0xc8c1abc5d30846 0x1a321acc58f0b22 0x5b429e41cb8396 0x3d4191416d8456) (w 0xc742a6850b03d6 0x10642e385c90c7e 0x1a240548791080a 0x1a042c985d30ef6)) (q (w 0x66413d82850e86 0x3d633f843304f2 0xa0c14280610d15 0x20b2030c0f50cfe) (w 0x72c33484f10966 0x14410281e90ef2 0x4cc0ee40f58e86 0xc9434280f50586))) (q (q (w 0x1a3c191811b05ea 0x143c28588a10f22 0x12c1a78689080a 0x239c3bd85c70b8a) (w 0x15ac13c85d304de 0x47c3c840f580c2 0x1014145411b8236 0xd5c18e868903bb)) (q (w 0xc8c2aa856b0ba6 0x9e407a85910b1e 0x45420b40f580c2 0x18411e822e8517) (w 0x1732030c0f50d16 0x18ac030422f8a1e 0x1a02030c0f50d16 0x18434940f58c56)))))) (q (q (q (q (q (w 0x9c434840618332 0xd5e3408061063b 0x1a421ecc3fb0dbd 0x183c346406180c2) (w 0xf4c13b888b0cd2 0xb0c21d8439068e 0x17a41918633064a 0x14420284290a16)) (q (w 0x10ac2e385c50d1e 0x9fc13e85cf0eb2 0x4f413d867f0ad2 0x6643e0877d0d16) (w 0x9de030835704f2 0xc9627983f90eb5 0x171a13bc2770d11 0x10143c8420b8416))) (q (q (w 0x1f042e8820a868f 0x173c2e343578332 0x18413d89c687cb 0x13cc201875a882f) (w 0x142c19283228807 0x151c12e43258ba2 0xe2405083250857 0x239c2e385c5080a)) (q (w 0x1f041aa82790ba2 0x105c33f856b0332 0x1322192c27700c2 0x134c0e3886108b2) (w 0x11662c185a7041e 0x1162246c7d70d09 0x17dc1e989b50856 0x54421c80a10f62)))) (q (q (q (w 0x171420284ff0f22 0x15ac3e082790b8e 0x173c0f4811b0cfe 0xc94345813d0586) (w 0x66413b8061082e 0x1d7c27c88cc80c3 0x1840cc86928237 0x10c3a1877880c3)) (q (w 0xc96285832284ef 0x1c1220bc3fb10c5 0x25dc191442b80c2 0x14aa22cc4170e1e) (w 0x12fe20b834900da 0x92420c81e70f51 0x11322e8c0a90bf6 0x1be2306c85f076e))) (q (q (w 0xd643bd461f8972 0x1bbc094845886b3 0x231c28585130562 0x11661ac8423056a) (w 0x16e419186fd097d 0x11642b985910b1e 0xd662e9842306b2 0x4d409c82770de1)) (q (w 0x116603082bd0576 0xba0b4c1690dad 0x18415e44bf80a2 0x255c19288c68b73) (w 0x105c1ac84230b26 0x174c21185b90266 0x4e42e8867e864b 0xaf415d8743026a))))) (q (q (q (q (w 0x1840cc83250d12 0x10ac34543258866 0x1672192c32506b3 0x115c22e859f131a) (w 0x116222ec7430a62 0x9dc22e85d191a2 0x129415e82bb026a 0x18ce03086850d1e)) (q (w 0x72a32bc57b133d 0x14bc24f84b311a2 0x117432b859d09a6 0x4d409c820504ee) (w 0x18434782bd0576 0x8762e9821c8397 0x18cc1a585d30395 0x105c2c783228397))) (q (q (w 0x174c21189710fee 0x3341a344178a1e 0x1f1c1e98735089a 0x1a243fe868d05aa) (w 0x4cc20b83b705f6 0x1a142e9836f0196 0x20521a3c061057a 0x1841a3834b0df6)) (q (w 0x1a441ac81cb0ba6 0xd1e09182b08397 0x144c28c86ef089d 0x1fdc3ea8688882f) (w 0x139c191841f082e 0x8a41fe875b0806 0x18433f82710d02 0x105c4c046338396)))) (q (q (q (w 0x100c2738323083e 0x18cc2b583fd0eb6 0x10a438944038396 0x100c1ac441786d2) (w 0xe620e5c1cb0b9e 0x12e43d24403910a 0x100e201839e8c67 0x9be2b5880704dd)) (q (w 0x19e03680670381 0x115c25085d10575 0x4cc38787028ba3 0x108c43780c30b72) (w 0x174c46385130a7e 0x25c420181cb0a82 0x15142a0853f0846 0x1842e846578396))) (q (q (w 0x151429f84028ba3 0xc9432b83588807 0x1bbc1fe87028caf 0x144c096804f0d22) (w 0x25c446385c70806 0x150429f84230ba6 0x4b61ac86570396 0x151c1c488490911)) (q (w 0x171420284ff0a7e 0x100e2a0853f0b8e 0x18321d5c3ab0d21 0x10143e583d31192) (w 0x174c1b780cb0bf6 0x12fc06946578152 0x17b435680ef0556 0x1f3c45b82290326))))))) (q (q (q (q (q (q (w 0x2a403087d50492 0x143c42585c2897f 0x195c04684bf0dc6 0xd5434e80a90416) (w 0x1f74155420b8ba6 0x8a40c786850d02 0x2a43ea8249116e 0x143c4258980897f)) (q (w 0x2a41ab84bf0d1e 0x14fc030820b0cfe 0xc9434483550a82 0x82e1ac812d0396) (w 0x171a192c12d0d11 0x150429f854703ba 0x174c0e583250416 0x14b41a7826e83bb))) (q (q (w 0x170422c88d1093e 0x9dc1e9845d0c1a 0x15041b780cb0f96 0x4b42dc81350266) (w 0x1840e582bb040a 0x7aa13bc20b0ba6 0x1064306863f07a6 0x7ae3a1836f080a)) (q (w 0x1e44066827703b9 0x4cc09a85d303d6 0x32c0cc812d0856 0xc940e583ab0b72) (w 0xedc417826e83bb 0xf4c0ee868f0fd2 0x228406682f30f96 0x32c2e981eb0f22)))) (q (q (q (w 0x15042a1819906de 0x4d4099842b0416 0xc940e583ab0b72 0x18b20eec359025a) (w 0xdd43e185d1107a 0x7ac3c888a1019a 0x4cc09a874311ba 0xd540cc80cb0b72)) (q (w 0x170430f41eb8856 0x21ac07b42778c1a 0x29c46885e90146 0xd5403080cf0572) (w 0x4cc13b435788ae 0x1a04137805106ae 0x1f0c1e982dd0d0a 0xdbc06587cb0e6a))) (q (q (w 0x100c153812d0a82 0xd540ee84a108ae 0x82c0e583250ba6 0x12240b3872c84ef) (w 0x161431a850705b6 0x17dc07b864f0b06 0xd5405380a30bd2 0x1c32051c4570942)) (q (w 0x174c437860d052a 0x234415c40f78dde 0x212c051c0cd0146 0x1ab4137805101ee) (w 0x1840cc836f0196 0x4b40f585410a7e 0x115c20182a7055a 0x72c2e983550942))))) (q (q (q (q (w 0x1e42066c08d0416 0x14430684050146 0x1a0413783fd0dde 0xa9c13b808d019a) (w 0x128422b8403055a 0x1840cc836f0196 0x82c09681cb0a82 0x174c0ee832506aa)) (q (w 0x151c093884a80c3 0x14fc2a0850f0b86 0x72c030868f0ba6 0x1a2c19283550416) (w 0x1860cc86930856 0x25b2051c3a110f5 0x60c0dd40cd8b0e 0x49e0d1897e81ef))) (q (q (w 0x2072096c9751275 0x66625c818905c6 0x138a0e5c3a1104d 0x15542e641dd846a) (w 0x82e275860883d7 0xb0c10486190e09 0x13bc297426f827a 0xa56030868684ef)) (q (w 0xbf41a7899b08e9 0x72c10e84490242 0x15a4051886f122a 0xe8421183630e66) (w 0xa0c10382ba8147 0x15e420c83888243 0xef41c441cb8a66 0x167c2ce865506b6)))) (q (q (q (w 0x17842f4863f0396 0xa0c14286f08397 0x34c16182bd00b2 0xaf414281ca843b) (w 0x2a41618209040e 0xae621985a90d12 0x1a2405481210395 0x16a415c81350272)) (q (w 0x28c334867f0866 0x20ca051c691052a 0x186433681510b26 0x1c1431b827904f6) (w 0x186434541358cea 0x1a2a15cc2c30412 0x1a2a15cc2b9027a 0x4d415cc2b90e0a))) (q (q (w 0x253209ac0a30ad2 0x2a40e541398272 0xa1443441cb8daa 0x4e413781ca85b7) (w 0x87209cc2db0242 0x19cc33a80a9027a 0x16a409a81398272 0x28e348867f0146)) (q (w 0xbf209ac64d0a0d 0x72e2b4838f045e 0x8be05185d30571 0x72a137c32d08dd) (w 0x1014399839f0746 0x28433681510b26 0x87413c827b0c32 0x19d409e82c30e0a)))))) (q (q (q (q (q (w 0x15a4051822f0ba6 0x4e210ec29506c6 0x28c10e85a90ba6 0x2844b340a38cfe) (w 0x45608a89688273 0x87617a84a50915 0xd60af814b0069 0xaec0f281d90de1)) (q (w 0x15ec2ce82670222 0x7962c883d083b3 0x1aa4117c4dd0b41 0xae62cf857b0cda) (w 0xb6e46e88bf0ced 0x1c6a0d0c1a10a29 0x16842cf832b0aee 0x4f421c811f087a))) (q (q (w 0x15544a1826285bb 0x1d72131c56b0b8a 0x7a444d4325896a 0x20fa195c5af0b6a) (w 0xd5e1c48387015a 0x12bc1acc56712c5 0x96c3ee880686eb 0xf7c316438f8ad6)) (q (w 0xa3c15d439f8b42 0xa3e2ba87f10b62 0xd3429643ab8502 0x10662bb86e68807) (w 0x14ec44c898b0719 0x4ec069442b8152 0x7ec26840d38056 0x160443644598b8a)))) (q (q (q (w 0x11d614884b088bb 0xe6a258c53f0fc1 0x1f3205bc36b016e 0xc21cdc4af12fa) (w 0xcec17840318316 0xd4c07242f18042 0xe942b880bd0e92 0xefc29e40e5807e)) (q (w 0x129417a842a8677 0x167c4a5859c86a7 0x11fe494847e8857 0x79c02e88d3017d) (w 0xaf412182670222 0x15ec13d82291266 0x8d44df8878817f 0x1840574111816a))) (q (q (w 0x99e26e88a8815f 0x1c7225fc4d30c51 0xf5c2cd44e38b02 0x173c3ad45158af2) (w 0x16e61ee85a08b0b 0x17461b183a506f9 0x23ba07bc19b01ed 0x249443c45e18066)) (q (w 0x20ac2b587b30296 0x1cfa2f6c2210baa 0xc2a06ec14b01ba 0x54237430b80ae) (w 0x15a420b40158f2a 0x18261108818882f 0x1a3a254c4a90d1d 0x120c17e460d8dda))))) (q (q (q (q (w 0x145e241851685fb 0x1a3a17fc48305fd 0x143c347445f88be 0x124e249868e8a1f) (w 0x1a3a24cc4990d1d 0x125c3474495892a 0x127624e868e892f 0x5da0d3c483034d)) (q (w 0x12b434741778906 0x15be2b7868e895b 0x1a3a257c4af0d1d 0x159c347456d8ada) (w 0x68e0d1868e8acf 0x1a3a284c5090d1d 0xbe434745118a22 0x1246248868e85f3))) (q (q (w 0x1a3a30cc7550d1d 0x1ff4347461f8f42 0x18fe467868e8c53 0x1a3a326c7bf0d1d) (w 0x1e5c347446588ca 0x7de24181f68c9f 0x1a3a0cec19d0d1d 0x243c34744838f06)) (q (w 0x6e00d868e8caf 0x1a3a255c4ab0d1d 0x20d434741a5834a 0x19b63b1868e8cd7) (w 0x1a3a33ac9930d1d 0x1bd434746778e0e 0xce619c868e8cf3 0x1a3a33dc7150d1d)))) (q (q (q (w 0x239434746458c8a 0x94e129868e8d4f 0x1a3a19bc3370d1d 0x1f3434746bf911a) (w 0x1b7e485868e8dab 0x1a3a371c89f0d1d 0x13dc3474145828a 0x119e233868e89ef)) (q (w 0x1a3a08dc11b0d1d 0xd643474127824e 0xdd61ba868e86b3 0x1a3a1cdc39b0d1d) (w 0xa7c2e441a18342 0x2624131468f8a26 0x15bc0d1849884c7 0xd343ec4499895e))) (q (q (w 0xe8c1ca434d8972 0xd8c2b6855c8dcf 0x8dc0e781408ddb 0x1bbe01587508283) (w 0x962378c0b9009d 0xb2439d86f38172 0x17b614e85ec8593 0x202237ac8090599)) (q (w 0xac237cc39b0072 0x4c415581f5100e 0x17142e185271322 0x161c2b3850f095e) (w 0x15ac47c42b18b9e 0x39417e88da8df7 0x1bf60a580e681cb 0x52c032806b0b95)))))))) (q (q (q (q (q (q (q (w 0x98414c88090ed6 0x18fa032c19b062a 0xe8c30c426185c6 0x186625784968747) (w 0xbcc27f818f090a 0xa1c29d88810492 0x143c2e147018152 0x159c28785c48e07)) (q (w 0x21f41bb83808e0f 0x13a1bbc56305c6 0x118c005470d91da 0x1c4e0f885068e1f) (w 0x11dc1b3818311d1 0x1394230859511fe 0xe6a38ac563096a 0x68c11087dd1012))) (q (q (w 0x19d401f82fa8737 0x10c03c4127824e 0xa443c387930e86 0x1f8a38ec5750452) (w 0x13fc24e415d82ba 0x172417e850e893b 0xa1c147472f872a 0x1cd611a893e8e67)) (q (w 0x18323a8c4b911d5 0x1eec39f460d8df2 0x1de237cc14b033e 0x1ffc1eb83df135a) (w 0x13de14884f68eab 0xd061a083df0879 0x22b21cfc8dd073d 0x1fb23acc8d507be)))) (q (q (q (w 0x624326475d8442 0x14243d1475f8ac6 0xeb61d6868a8ec7 0x1a2a0adc15b0d15) (w 0x176434545d78bae 0xfd61fa868a8bb3 0x1a2a1d7c3af0d15 0xff434545dd8bba)) (q (w 0x5660ac868a87fb 0x1a2a0aac1550d15 0x174c34543f787ee 0xfe61fc868a8ba7) (w 0x1a2a1fdc3fb0d15 0xd2434543f387e6 0x108e211868a8693 0x1a2a20fc41f0d15))) (q (q (w 0x109c34544218842 0x1106220868a884f 0x1a2a212c4250d15 0xd2c345443f887e) (w 0x1116222868a8697 0x1a2a1a7c34f0d15 0x110c3454447888e 0xece1d9868a8887)) (q (w 0x1a2a1d3c3a70d15 0xe8434543a98752 0x5860b0868a8743 0x1a2a1f4c3e90d15) (w 0xfb434543eb87d6 0x107620e868a87db 0x1a2a0a7c14f0d15 0x524345414d829a))))) (q (q (q (q (w 0x58e0b1868a8293 0x1a2a0afc15f0d15 0x1124345445388a6 0x1136226868a8893) (w 0x1a2a227c44f0d15 0x1144345444b8896 0x10b6219842c88a3 0xd42217c433085d)) (q (w 0x10cc1dc43518866 0xed621983b48773 0xe72219c4330bbd 0x13401a439d896a) (w 0x177e2ea868e806b 0x4b2345c4b90eb9 0x15ec134412d863e 0x1d7621185c28d1f))) (q (q (w 0x170a3b7c34b0a5d 0x13b428c884f0a9a 0x1dce1fa84490696 0x1be226806f0891) (w 0x1db2373c2f90dcd 0x109c2e4477b869e 0xf2e1e583cc8efb 0x8721e6c51b0ef9)) (q (w 0x11da11fc539047e 0x25d42a88837096a 0x146e2af85890b16 0x14e620289070cfd) (w 0xbea2c4c1a30cf5 0x19ee35f81a30f92 0x12d411087d11195 0x21742d184ed0aa2)))) (q (q (q (w 0x168e1a484528aa3 0x146c3bec0af0d0d 0x146e2a886830f82 0x18b202bc0570285) (w 0x1b9a0a1c2df0c46 0x1c0a2a8c56d06c6 0xfa432846e78ace 0x23fc23e465186ca)) (q (w 0xfe4191447d8ac6 0x14123c1c3eb0e07 0x15bc2c445058c92 0x1e363cf852c8b13) (w 0x1e5e2b484230b8d 0x7623b7c4b90edd 0x9ec49982bd00ba 0xd3c295405d8452))) (q (q (w 0xd3c22386f483b3 0x1e8e1a784508f43 0x1e523d2c34b0631 0x146c43247a989ba) (w 0x53c0b1804e8f6f 0x15b417c83c88f77 0x1ef621183948793 0xaca3dfc27f110d)) (q (w 0xe2a3e1c5110a1e 0x15e448087cd8156 0x11bc2ce88dd0a66 0xbd4250845709ba) (w 0x5fc16c84728fa3 0x1e2625c87888fb3 0x18a4254830f0cd9 0x107c373430f8a1e)))))) (q (q (q (q (q (w 0xf7c1eb84808fbf 0x11dc19985248fc3 0x1fa613e871a8fc7 0x22423f6c159009d) (w 0x1e7c29547ef894a 0x12ac05a82528fef 0x15841fa85a684a7 0x26fc043804e8ff3)) (q (w 0x20e23fec0b50126 0x7bc09a480d8c6a 0x12bc0d184649027 0x205601a804e88cb) (w 0x4740f783cf0269 0x20043e984870f1e 0xbd422b82d50fae 0x1b9642b86e4879f))) (q (q (w 0x208a3d0c5dd0f41 0x202e2b888091016 0x14a23a5c4b70e95 0xecc22944918922) (w 0xbb240cc34b02aa 0x177439242ed8692 0x33c02b80d08e4b 0x33e206815080af)) (q (w 0x3462ee81610599 0xe1c17b86270a09 0x1ddc2da85330afa 0x15421d4151881a) (w 0xcb430d405380a6 0x127c0a8805b061a 0x63c27f82f3092e 0xe1c2428343086e)))) (q (q (q (w 0x1e2c12181ef0a66 0x16d42be86e9015a 0x15620687770afe 0xc340168001032d) (w 0x226c2f58615065a 0x1542fa804906ae 0x125c1a1849f086e 0x63c0f782f3090a)) (q (w 0x15f427f8243070e 0x1e2c05685330afe 0x103437487770b6a 0xf9c21c402d912a) (w 0x5461e984be80ab 0x1a020cbc2110295 0x1a0c148821184da 0x1492016c02d050e))) (q (q (w 0x4c4218430d8696 0xd0e18f8349089e 0xd5e1d6834b08a5 0x113c226834b076d) (w 0x82410385f8870f 0x12fe1558796890b 0x201c1558201068d 0x14162e185c7068f)) (q (w 0xd1c226457f8a7e 0xea43cb85c300de 0xd9c00543478ad2 0x57c0a6804e8b6b) (w 0xdde25b83768bd7 0xe841b185690f79 0xe410080c28beb 0x12ac19c86d505f6))))) (q (q (q (q (w 0x30e35f82530b12 0x6e437c80390de9 0x1836322860c8957 0x93c07082331351) (w 0x123c11081b90df2 0x87429b838a849f 0xf1c216448f85ea 0xcc3fe800a885b)) (q (w 0x1d1439f80dd01c2 0xb1c127825d0a9a 0x97404e872884bb 0x34212ec2c70e8a) (w 0x24f4165825d076a 0x2a12ec24f058e 0x13c29185cb008a 0x6e40e1819f0336))) (q (q (w 0x97405a80b901be 0xb2c3a882cb01ba 0x70e4e585dc808b 0x9760e185db0d8d) (w 0x1b9412e82751149 0x185c32a42cb856a 0xe340ca86f7077a 0x15ec33e82e70b3e)) (q (w 0x5040bc86af0392 0x1b2400582f502ca 0x18320a0c1e30dba 0x1d4c39041658386) (w 0x2c0bc81c90cde 0x32c165814102ca 0x28405a80b9009e 0x2024407854b04b2)))) (q (q (q (w 0xfc019803910f2 0xb240dd849f0372 0x8f4306824f0ee2 0x1d4c25a86d682cb) (w 0x2c0bc81c90ce6 0x13c165814102ca 0x152c05080b50172 0x21e4404880f04b2)) (q (w 0x127c01f80330072 0xb240dd87710372 0x93c30680cb047a 0x57437880e28283) (w 0x202c361415d8296 0x260a0b2c03f0072 0x5740a5819b11c6 0x6ee0228141033e))) (q (q (w 0x6ec0cd80b5134d 0x1140a0819f02ba 0x5060cb86f8808b 0x2e412887b3009d) (w 0x1cec16286f2832f 0x70e02284ab0377 0x70c0cf8045032d 0xfc1d980e6832f)) (q (w 0xe40d786f48393 0x1160e18141008a 0x26620d7c4b50d19 0x70c0cd8197008a) (w 0x202412c40458282 0x50602281ab0072 0x3843d081070b95 0x87c39f814b0282))))))) (q (q (q (q (q (q (w 0x52c07041979012 0x1cfc37e41c38e7e 0x87e42083ae83c7 0x93e05a80950385) (w 0xb260b083af01d1 0xb2e17388131131 0xb2434489cb0d25 0x1a1402280230bda)) (q (w 0xb9e30682fd11b6 0x2022255c9cb0c19 0x58406885dd0f46 0x12ac04d82c88a47) (w 0x1d4c13a86da8593 0x6040c186730dae 0x1a1402282c90016 0x93c30682fd11b6))) (q (q (w 0x17b434942c985ce 0x272c0cb42c98592 0x1b2c0a586d301ce 0x1f2439f82590efe) (w 0xb9e3068235016a 0x1b4c3a982750da1 0x60c33886cd0bda 0x12ae022800b0302)) (q (w 0x3a440487a10b95 0x1b2c4e5816101a2 0x70c2f680bd0da6 0xb9c2558023003e) (w 0x6d430686850592 0x6b625c8045035a 0x2364005873b0ed5 0x1cf40a583b1062e)))) (q (q (q (w 0x183407282ff049e 0x93e127800a836b 0x1daa164c29b0de5 0x5be022816f0376) (w 0x1b240ddc75304b9 0x123c12ec66f0d8a 0x1d4c2ed86da85cf 0xb9c36e86d70ce6)) (q (w 0x63c12887b30bda 0x2e439d804f0382 0x8c0c381c30142 0x3940da824f0316) (w 0x5bc39e80450c1a 0x61e1a683b481cb 0x190412887b3088a 0x1cec02782ff0382))) (q (q (w 0x70c0ae80b9017a 0x18340138023003e 0x39439e814b008a 0x24c0e140e5835a) (w 0x5bc072800b016a 0x66c4d44093835a 0x61c06840e58386 0x7e00f864082df)) (q (w 0x5740c3c0230015 0x67c072819b016a 0x13c17f816f008a 0x2e405e825111d2) (w 0x66c0d480e5016a 0xdbc022860d033e 0xed41a740e58126 0xed200fc01f0626))))) (q (q (q (q (w 0x7c40480d10972 0x24c1b780450016 0x394164873b0382 0xf2c218401f81ba) (w 0x9d40858565089e 0x177440482550b96 0xed406887a1032e 0x60c0ba868b0bda)) (q (w 0x24c1b7804502e6 0x37407282c90e76 0x1a2c1da819681bb 0x39412c809306de) (w 0x7e06e801f016a 0xf1c404834f08a5 0x148c06885dd0862 0xb2439d81610bda))) (q (q (w 0x1b8206ec01f01ca 0x2243a682751166 0x3a2085c18302f6 0x7c085815382a6) (w 0x114306809301ba 0xb2439d81c10972 0x7c0a9409381ca 0x78c05a8093030e)) (q (w 0x61a00fc045003e 0x15c43e481c30e92 0x114072801f017a 0x2d400c800a803f) (w 0x66022801f0282 0x1b3436981bb0ce1 0xbd412e40938d96 0x245c36b40dd9132)))) (q (q (q (w 0x13fc0bd80dd02ca 0xec04981710406 0x1942a680df0a7e 0xb2402788f5036e) (w 0x5cc0c081830356 0xe440482cd0032 0x35c02281b301b6 0xfc0a080a1017a)) (q (w 0x60c460860d003e 0x11400f803f0032 0x23fc0e940198c1a 0x23f412c853f054a) (w 0x7cc3cf82190172 0x66c0c1864b01ee 0xcc3dc401f8466 0xdac0cf87fc8077))) (q (q (w 0x2312022c2350ee2 0x14fc2a681790306 0x8cc48681cf0a96 0x1c401b40658336) (w 0x26a4088403791e2 0x24e4d489be80e3 0x194a06bc0190d05 0x67c2b881dd0e92)) (q (w 0x36e34480bd04b2 0x26140af824b0e81 0x36c2b880bd11c6 0x39a06ec6890752) (w 0x207a06fc03902be 0x724072c13105fa 0x68c06f8741009e 0x37443f8771033e)))))) (q (q (q (q (q (w 0x1a242b880bd0752 0x39402740dd81b6 0x21fc3b8819f0346 0x39c471803f0072) (w 0x37e06d8689017a 0x4cc13c82bd01ad 0x1a4a06fc0df01b6 0x7d40dc818b021e)) (q (w 0x35c065819f055a 0xcc06f83a501b6 0x1a2405e861d0d12 0x36e049880681af) (w 0x15c43a480d70015 0x1a2205ec689017a 0x1a4a022c0bd008a 0x1a0205ec687015e))) (q (q (w 0xd402782a3043e 0x1a4c04e80e10246 0xcc13c8045017a 0x173c44740d7930a) (w 0x1a4417a8457090e 0xf4c21682b906ea 0x62c474868d0702 0x1b403381b9093e)) (q (w 0xec404e868501c2 0x26140198007070a 0xed2033c009042e 0x26141c280670fba) (w 0x15642a385550ab6 0x1dd440382af04be 0x19e02280d70ad6 0x35e34988450d01)))) (q (q (q (w 0x272c34240df808a 0xe401a80e70762 0x1a4c06f82a5009e 0x1d24353856b017a) (w 0xd405940e5808a 0x1c9c094804f0566 0x15ac05e8035812a 0x39400582350e6a)) (q (w 0x35a033c0670032 0x11403382a3055a 0xa9440a80e080cf 0x2c06f8033013a) (w 0xd4033819b033e 0x92c0cf8019017a 0x14d4135403580ce 0x36c01a40b384ca))) (q (q (w 0xed201ac0670336 0x19e07180e1007e 0x13c0058367010d 0x21e049861d1222) (w 0x26a4022838500cd 0x9640cf8087132a 0x1a4201ac0350e8a 0x1e442bd840507ca)) (q (w 0x1a040d084570a7a 0x24342ac82270aaa 0x1a34349856b11ea 0x2841c280cb021e) (w 0x1143438355006a 0x15ac4a2869280cf 0x201435f40878d0e 0x24e1c282fb0d0a))))) (q (q (q (q (w 0x62c01b8769037d 0x94c3b282ff0016 0xe14049803f096e 0x2e405a80a1008a) (w 0x13c4038066806f 0xdc08786930172 0x19e06580350d0e 0x49c34284a3079d)) (q (w 0x2e41c2824d071e 0xd402280370d1a 0x9c41840938d26 0x12841e78685069a) (w 0x2e41c2812705fe 0xdc08786930d1a 0x32c01a8687008a 0xc540058067009a))) (q (q (w 0x1140508087016a 0x9440494067806a 0x32c01b810f00ce 0x21e201bc687006a) (w 0x19e2b5880703d6 0xb2c0dc84bd1259 0x103c03380510072 0x22641c684ff080a)) (q (w 0x1e7c3e982f5031e 0x2841c28685024e 0x16a434680350172 0x21e25c8045093e) (w 0xc64005819b12b5 0x24e01c83b1062e 0x1f4c0c782230381 0xe1417f80930d0a)))) (q (q (q (w 0x11401b8035016a 0x49c049c0390d1a 0x11401a80b9070a 0x10b403340d7810e) (w 0x27445181ff0702 0x151c2ad800b0066 0x201c43c819f062a 0x15ac04380d7009e)) (q (w 0x2e405a8045070a 0x70201bc037006a 0x692033c19f0f3e 0xbec342800b1396) (w 0xe14033803f0066 0x272c3ab4067808a 0x8c415180878daa 0x2d403388450d02))) (q (q (w 0xdc34980350172 0x9e40434067808a 0x14cc34085b30462 0xd40508389108a) (w 0x11401b8693081a 0xdc0498674806f 0x2e4033804f0072 0x17840054037806a)) (q (w 0x21e3cf8067803e 0x8cc0c1806910f1 0xdc25a80868127 0xd601a80b50172) (w 0x1cd400581af0125 0xde349856b08d6 0xdc0cd80710015 0xecc3d240378d26)))))))))) (q (q (w 0x5540714071807e 0x2c3be83af012a 0x11ac01a81af003e 0x6bc0434037806e) (w 0x11ac01b80b50172 0x174c15783cc806f 0xebc01280bd08f6 0x2e40a688e301c2)) (w 0xd40d78067010e 0x62c019800708d6 0x25806e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216056316706820),(8,81002014753200038947930128),(10,3984965150914137309189),(11,574470677118448055489593131141),(12,12953510041),(13,9408938471362221334630),(15,1044961019913592985),(18,125906363555905),(22,69825498636343),(24,1044961020584534149),(26,100615582392385),(29,1044931882184286341),(30,118760746303633),(32,8560190076241860485272),(33,68725181620269),(34,12282175574),(36,222654191878160),(41,53332622319629),(42,861643747622124462982493208608),(43,29016581061174612226916372),(45,53332622319625),(46,68723839295543),(48,5704785945),(50,4381527893369530747104160174473353),(52,127554490237073),(54,12819243169),(55,9445732885817342435424),(56,1044945627757355104),(60,302090316134973526648616796183),(63,609131789255712101706524459157),(64,117658147291287),(65,963870387829194903),(66,75566940623001154357485715),(69,1769961385082691605),(75,9003002018649834406050),(76,837769594772398143),(81,77078318979195458072092697),(82,32439284260889),(87,116556756066369),(88,84023517546409379762479112),(89,34088820228122),(91,9076770979995400216723),(93,532372252379549026161985265815),(94,17047388225),(95,563006032876888119),(97,1031434278112796774),(98,4612172464368527310916),(102,140204712960220),(103,572010484828872721),(104,869299193499557984),(105,436889297707253777),(110,100615582384214),(118,3984965149814021595204),(119,1765446791144415257),(120,604186074354943536047022768328),(122,102262970785877),(123,1044961019913699491),(125,986391133604241540),(126,119859250946199),(130,60480052568134),(135,1026937271796375576),(138,34636696854536),(140,1992455546986249207812),(141,633901773896676368766224408678),(144,35737819275309),(147,9408803348528047005798),(149,572010485164548127),(150,73753109117679898526916813),(154,4649079464410648657936),(156,83023127379993),(161,32039855012065095822385156),(162,574464024742419781414476505113),(164,10805829728),(165,106114550341785),(166,88521357598816),(167,106113677910112),(168,130306959990909),(170,10805780576),(172,10805715040),(173,12953329760),(175,88520954880096),(176,106113677860960),(177,106113677795424),(180,71637267491291341035053129),(182,118781463152016709908611076),(187,100067035111527),(198,125357748953229),(204,125908377215149),(206,102815948365926),(209,12282290278),(211,819750800901554279),(215,1908836),(226,102263104741439),(229,77078245349868794726113470),(232,436899744678412305),(236,9445804952204789031008),(238,1108003718585311379),(242,9408839397670125191322),(251,77380624464303882124263527),(252,1139531116543770772),(261,9003069581441411424420),(262,1842025578270933025),(263,2072620),(264,1581114),(270,463924643527991334),(277,216057726263300),(279,68726255484973),(287,3800421132487614685207),(288,3210102802482041643047),(291,68725651382317),(297,1031424930250555494),(299,75566940623001157109244051),(304,1139536614101950566),(305,633902377916621096989640810566),(307,563007134804508717),(311,3984965149814424313933),(313,1581100),(315,9445777926760882086064),(325,34636696854548),(327,572025878998425662),(330,14227611673),(341,140200551866512),(344,1148557009039655014),(352,436899745752399889),(365,125355869315179),(366,2535541388632694724605089060954128),(368,1053962173867958469),(374,7822360849539354624096),(376,125358554259597),(380,118210990497894),(382,13423403111),(383,14362927207),(388,3837386685926861209608),(389,3837283095438648680465),(390,9445804952208547586144),(391,77380661393821925872574566),(392,73752592523266994701131924),(398,1532028),(402,1153047412648313005),(403,10256772556582583205911),(405,38387453479840842101538832),(410,1153052362061488304),(411,633901773896676367115816075366),(412,125906363768934),(413,549493036850831410),(416,563003284903239712),(417,633902075021191505166166392928),(419,5192928283520918243663873750278240),(420,14027432032),(421,14027399264),(422,110514207752337),(423,14026940512),(424,941364485729419361),(425,77380660758732454326886425),(427,9445723874768790487136),(428,1148545463496261734),(432,14942268070955837972498),(438,9335106469518751998149),(443,8449599694788474732692),(445,990910679573102740),(449,68726255214637),(451,633892403614634591978979000416),(459,999917878962077846),(461,110513872101478),(462,15369535661),(463,14610384315711792881754),(464,119311441764448),(465,7933059333877948137574),(467,119311441666144),(468,119311441272928),(469,572025878998425659),(470,119311307448416),(471,119311307055200),(473,119310501748832),(476,977398780306587745),(484,8154447287659701805158),(487,38085000704554443385512009),(492,1135028615890567264),(500,121510733455456),(501,139103053766752),(502,14832853088),(505,121510330736736),(506,139103053717600),(507,14832803936),(508,139103053652064),(509,14832738400),(510,16980353120),(513,9445804950007443751057),(515,32040113316027771239383056),(520,9298023774103567769664),(523,631424986016823653483358371992),(524,68726658211932),(526,122610245099616),(527,140202699612256),(528,122610244640864),(529,140202699579488),(530,122609976205408),(531,140202699120736),(533,1837537375631974445),(535,1144036915529629793),(537,1157564759123951713),(538,14462706768784740909078),(543,122610379268192),(544,141302211158112),(545,121510599204960),(547,119311038685280),(548,9445732885817342951520),(549,8191345279406278180960),(550,9445732885817342558304),(551,9445732885816805687392),(552,9445732883617782431840),(553,9445723876418527690848),(556,5192928283521803768455752859795631),(557,549497985189953586),(558,69826370822199),(559,15369789542),(562,135255702298726),(563,626472017155196422291819888742),(568,486445941139071012),(570,65289927305007551975219255),(574,8560320698775345209508),(575,73752924587170621149184163),(576,309514329593226966059486396461),(577,8191322758109136601190),(578,1783461189855322142),(582,900776556631875669),(584,71335183583371458252169318),(585,9076870068534930620518),(586,9076870068534930358374),(587,1071984267951915110),(588,124258102992998),(589,990909029164671124),(590,9076816006643677257830),(596,15638241382),(598,15638012006),(599,1908838),(600,1112510068736827588),(607,77380661420831975945666656),(608,572024230268117079),(609,549500184615862322),(625,69825297080375),(628,15906586797),(635,609136625364445089288950341687),(642,633902378359595177780024975504),(644,16040943718),(647,17114718310),(648,16040452198),(650,68726725288027),(651,1144045712696524903),(653,16980599013),(668,968382781401587766),(669,391851654649405465),(680,999917329072070758),(691,17114783846),(694,16577650790),(695,16577388646),(703,633902378359590674180397605008),(706,1148557009576886492),(708,130857253134438),(714,74357608907455764484284594),(721,9445723876418326364256),(730,117112149655684),(732,68726725288021),(740,1153061708313116862),(741,7674638256168789745804),(744,9003002018100078125204),(745,17249067104),(747,141304358510688),(748,17249050720),(750,17248559200),(751,140202632290479),(753,218255339962372),(754,14647102120587623063570),(755,220459195646028),(756,224853215133712),(757,95668317397088),(759,3252489),(760,2804112281280459153412),(761,3219725),(762,1148536116775272544),(763,215507366297616),(764,217706389553168),(765,423386199433338905),(766,32040113293503725050454061),(767,15906611325),(768,3219805),(769,3252501),(770,69825498669118),(771,3252503),(772,1153051262348558529),(773,572024229194113079),(775,3800484189480675581997),(777,3252519),(779,3350823),(780,130855172620390),(783,1099008066819743846),(784,1139532766214004890),(785,3252549),(788,140203102093414),(789,68725986992187),(790,217710416576588),(791,3911142140323983687756),(792,224307486343244),(793,1148557008972677321),(794,216061149134924),(795,53330676416537),(796,1130522268021514388),(799,139103590449254),(806,1099008066819752038),(807,9445881511200907837542),(808,8449595192838920413280),(811,73752924506089333772664934),(821,9224403478281526370406),(822,9003074085041038983270),(827,134155787935846),(828,1153052362329661542),(829,1031434278112747622),(839,562984042241605658),(848,139101106339898),(849,1044931881579372553),(850,1112518865903722669),(853,1062977069368344687),(859,3542067630215893598232),(861,4058752127208773902383),(863,125907370434662),(871,1139480531223191577),(874,104465887019110),(876,1139541562978074800),(879,1108016365787439206),(881,855784546460942438),(883,1153061709118423142),(884,423386197889835030),(885,436896996973273119),(886,75566866754954021261688934),(887,3837359656632313913361),(891,8389492795),(893,1153061708312830135),(895,3911115109376611991556),(896,572004985794387993),(897,1139539363418030176),(898,53330676531225),(899,1153061709118160998),(900,2656538328690782707716),(901,9076798002144061595846),(902,9408965512751597469840),(903,125909316288644),(904,122604070322286),(905,1648386740300103743),(906,9076856556085908562098),(907,9076770979996407218326),(908,69823350890544),(909,3911115109377417396240),(910,4686035991408851476525),(911,1153052362061512897),(913,15638012004),(914,1071986469257093216),(917,71335183677958597983772873),(918,56631627382820),(919,5192928282311992406034847274434750),(920,999917878961954963),(921,572025878998425655),(922,1107986124788408467),(923,69219378967641615043338372),(924,9003002020299303198868),(925,12953460894),(927,106115154436246),(929,8389353557),(931,15369281682),(932,135252212474006),(933,1031448573777617060),(935,8389361723),(937,69827377799213),(938,4686035998006323847213),(940,119688268305301606727295008),(941,9445881522748867313884),(942,77380661420849021799030880),(943,1062975420436422758),(944,572025879535296567),(945,9445872505653202387046),(947,15369347208),(949,127555161317512),(950,140200686117008),(951,1153051260469248096),(953,5192928284428645702608016933298272),(955,572024229395619902),(956,37782252619199738525622302),(957,1148532816898154592),(958,14228119617),(960,8191345281055680061594),(961,139103926198368),(962,563000535117389846),(963,69822948237334),(964,1153061706299678895),(966,1153052362061512862),(967,468414498119122961),(968,51682885672982),(969,8523849836),(970,59380540940324),(971,9445881521097653338208),(972,8449581680390569140357),(973,1062978720045375689),(974,1099007517265797316),(975,1450142),(977,9445732883614561083488),(979,1044961022799683717),(980,563006585048506404),(981,73752924596188818204934349),(982,122607426191521),(983,69827377766485),(984,38083487868852574695440400),(985,1153027620230865041),(986,563009334029361188),(987,140754468774108),(989,106114550341728),(991,53330676506655),(992,16980598910),(993,8818408463377464803430),(994,486445391383535689),(995,50583374045252),(997,50583374045204),(998,391858252256043027),(999,1769948742108233732),(1000,309516143387834301618806169634),(1001,463926292795432998),(1002,391847256133091353),(1003,463922444504834121),(1004,3837377684774920232965),(1005,1130507972357013670),(1007,9445881521097921052768),(1008,37782510950177964527304749),(1009,633899053370824349284533289165),(1010,1153060609405452493),(1011,1031445275377049801),(1012,262470491963639815253252096016),(1013,83018967040070),(1014,95668317438048),(1015,495452590436966473),(1016,69827377741886),(1017,53332421566534),(1018,1044945626281066641),(1019,1153052362329948318),(1020,9445872513899808071776),(1021,140750441922720),(1023,8523849820),(1024,47834460635158),(1025,68725651447876),(1027,140200551833744),(1028,106115691372688),(1029,968380035039117456),(1030,4649079464413601824814),(1032,14832099453),(1035,38387305910397901178519568),(1036,1153042464376037472),(1037,869278850789572753),(1038,1044961020786090148),(1040,9445881513400602067119),(1041,7932969247040450445456),(1044,47833453600787),(1053,463926291855884326),(1057,963857191877664917),(1059,1783495275789672464),(1062,9224362949183414198299),(1063,5192923331760982463072209833967816),(1064,69825297129531),(1065,15906676954),(1066,69827175915551),(1068,35738087579673),(1070,16980598988),(1074,1153060609606852828),(1075,122604070322238),(1080,127555161342085),(1081,53332488216599),(1082,131400163344478),(1083,71335183677956398759051412),(1084,1148518522240049296),(1087,12282388612),(1092,53330676473887),(1099,69826371108955),(1100,4058752127208035762198),(1102,9003002018649968648388),(1107,38387305887873854989656080),(1109,32040113293503725050454064),(1111,1783494180103561313),(1112,8389402715),(1117,14462814860124271362078),(1118,138546988720213),(1119,8389484589),(1120,125357748199527),(1121,1153052360450842800),(1128,468430992672432175),(1131,75869098223371226418159803),(1134,8389484645),(1135,138004414431419),(1136,1531948),(1140,108312969625746),(1141,1044945626281050265),(1145,572024229798092847),(1149,69827377872990),(1151,1099007517265797284),(1153,3837359656632179630088),(1154,436899746289295377),(1155,999917328065290387),(1156,4949472510447701054496573549084804),(1160,14295515285),(1164,38388006913699795450445840),(1165,68726255525965),(1166,144128933380644872),(1167,51133398310982),(1168,122608365330557),(1169,8449599694786998206597),(1171,69822948237350),(1173,572025878663061566),(1175,14462540114705189806110),(1176,74357940935341590908985522),(1177,35738087776304),(1178,15905841277),(1179,262470491963639807555798409246),(1180,8191327264458348740791),(1187,463922444504809545),(1188,4686035997458246041645),(1191,69823350923296),(1192,15705284821),(1193,128657693253756),(1194,53332622811168),(1196,866596112242180292797012377630),(1197,127557375934609),(1198,9003002018649834406021),(1199,15053110669932885622814),(1200,436884899660742664),(1202,1139528361992527937),(1205,140203772854416),(1207,16980484314),(1209,8560320691627646886052),(1210,1053968221517553861),(1212,3837341646082565283910),(1213,102816351010948),(1219,391847256401567769),(1223,9445804952208547651729),(1224,1153052362330144913),(1227,139102651064473),(1231,475180),(1234,589330793883374830065117896774),(1238,69825498456095),(1251,2072634),(1253,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475731,get4 s2475731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a201bc6351175 0x19e01a83af02aa 0x434032831f01f9 0x2d40c6800b05de) (w 0x5541fb80e306f6 0x94019803f075e 0x38a032c067006a 0x19402780b9029a)) (q (w 0xd41d780670072 0xd42e940658136 0x32c032810f0d26 0x109c4b54067804a) (w 0x201c2aa85c50b8e 0x1a4c2b5803510f2 0x940658065021e 0x424229408780ce))) (q (q (w 0x57c01c807301d2 0x2c0c787348127 0x36400e87d30e92 0x1fac070401d808a) (w 0x1a1417a8093003a 0xbfc03982f1069a 0xe14093879f069e 0x11434383550d1a)) (q (w 0x19408786930ad6 0x12c03380250196 0xd4043815f0072 0x107c1f5844e803b) (w 0xd625c8070804b 0xa6c404873b0fe9 0x12e210844e808b 0x1c5a032c15b0599)))) (q (q (q (w 0xb32033c0c10742 0x213a038c5dd0f76 0xd94427407387ea 0x1e5a043c3ef0b16) (w 0x118c3a540938ba6 0x2e61a58448816b 0x121c24581ef0329 0x3661d0889c81af)) (q (w 0x17542ef87bb089d 0x37e2ee876e81b7 0x1160d184ad0089 0x18b2070c4050895) (w 0xbea071c5770af2 0x12bc2e4864f0846 0x1732072c5d30a1e 0x8dc2ae40e78a1e))) (q (q (w 0x136c31840e988c6 0x43a07ec4190b36 0x1dc047410980c2 0xc9c1b883730026) (w 0x21cc2fc86030c0e 0x35203bc0610582 0x3e16f8013001e 0x1942047c4c50985)) (q (w 0xe841be410b875a 0x16dc225410f86c6 0x174c40c411188a6 0x9a442684e28247) (w 0x49e11482910b02 0xee203cc0790f0d 0x160427b414186c6 0xe040a0837a829b))))) (q (q (q (q (w 0x54e13a86828283 0x57633f802d0d11 0x57e365802d0d31 0xd420b2c1830169) (w 0xd2c176416f931e 0x5260a487ec82e3 0x6520b9c73b0a4d 0x76c161417583da)) (q (w 0x115c253846f08e6 0xaec0f886ba82f3 0x4fc09b85f702f7 0x1a444cb8688830f) (w 0xdc20cbc6590d0e 0xbd43f9419b87aa 0x141af819b032e 0x5e409e81870c6a))) (q (q (w 0x76c26e84d709be 0x11cc237817f02fa 0x229a0bcc457094e 0x141c1f382bf120a) (w 0x18c4323863b041a 0x17c20c3c6350bce 0x66e37582c3027e 0xd74047807b0715)) (q (w 0x77c0be819b0232 0x61c26b84c70f2a 0x5e416c82d305aa 0xbd424381ef0fe6) (w 0x66e25387d308ae 0x1241c5811d128d 0x35c08c861506ba 0x12617a848703de)))) (q (q (q (w 0x14115835d011d 0x12437585fd0bee 0xbd424381ef0fe6 0x18ec10680548233) (w 0x135c2f38631080e 0x82408c81670f2a 0xb6416982d50336 0x121c0f787f302f2)) (q (w 0x129c3e9845705ea 0x5f430980d680ab 0x13742408795073e 0x121c3f981ef00aa) (w 0x115c25382f50fa6 0x203202ac17905a6 0x13743a9851505b6 0x1c6a08cc1d508d6))) (q (q (w 0x82428383e70256 0x179c0c386470c76 0x47c15e412b8c6a 0x35c181843b030f) (w 0x18a0cdc1371112 0x82409f834500b6 0x66c20d85f700a6 0x23a029c6110c7a)) (q (w 0x35c11587cf00fa 0x10e421b82b70606 0x17e432186130836 0x241400285010bd2) (w 0x4dc0c3843880b7 0xf9c482801100b6 0x5f402985f30c02 0x140402a82d90f2a)))))) (q (q (q (q (q (w 0xb4c08c812b098e 0x129c22b817905aa 0x46416a812b09ae 0x17da008c17905a6) (w 0x35a029c137027e 0x47c142843b0606 0x18e1de843a80b7 0x141a047c905068a)) (q (w 0x20ea095c649108e 0xefc181853d02d6 0x16c21c843b0782 0x16e25384570816) (w 0x14f441d816b01ad 0x10e421d83bf0606 0x4d42d685ab050e 0x115c095861300b6))) (q (q (w 0xaf4253808f0636 0x4f40cb405b82f2 0x15416a801100b6 0x460bc82d30232) (w 0x10da02dc409112d 0x652047c3c50782 0x10da06bc16b0456 0x257a08cc3c3077e)) (q (w 0x10f421b8137041a 0x18d42bb857d07ce 0x65a047c601011e 0x1e540eb88bf0c6e) (w 0x46431a84d70992 0x122416c80d70a7a 0x442438303011e 0x5e416a82d300aa)))) (q (q (q (w 0x65a06bc4a708ae 0x1f4095c8bf12c2 0x1f608c83610c6a 0x17e2031c0630879) (w 0x18c40318137027e 0x5ac002807b0256 0x184c30b807d0a7a 0xb5404780d70c2a)) (q (w 0x122402a82d905a6 0x4424383050606 0x16253817908ae 0x1ed4240817d0329) (w 0x2224497405589ba 0x5f40ca80530586 0x18ec2f384d70f2a 0x10f4031805507ce))) (q (q (w 0xc0c002861100a6 0x129c00884870912 0x5e416982d508ae 0x81c22b817a800b) (w 0x1a52002c4a7000a 0x7432c401184e2 0x46008869c80ab 0x1982031c4a70fb1)) (q (w 0x196203dc65f0742 0x174c397407d81ba 0xd8c33385690846 0x197c330807b050e) (w 0x1a4a03dc2790cb6 0xa04008408f850e 0x46047869f0ea6 0x108c1ca85530125))))) (q (q (q (q (w 0x4434483a90ad2 0xbf403e807b04f2 0x11ac03986908023 0x1c5a039c3630742) (w 0x1ee2a486390272 0x1ec03985d90d21 0x43a039c2fd0742 0xfd42b087170272)) (q (w 0x1cc34a86ad0ae2 0xa0434382fd0742 0x1a4c00283010ea6 0xe843854073811e) (w 0x15a4211829500f7 0x1418082fd00e6 0xc0415e80110d12 0x183c1614011800a))) (q (q (w 0x2bc1e740118022 0x1f4433f407386de 0x1bdc340817d0df6 0x121c27f84dd0f6a) (w 0x1f617a84a708ae 0x1241318051100d 0x121c27f818f0cfe 0x12c42e2405185ea)) (q (w 0xaf432c8279075e 0x5f4167805106a6 0x1d6c269879508de 0x1a441fa85610b0e) (w 0x18c3e9800500fa 0xbd422b848709fe 0x4425380730d0e 0x1415e808f0ba6)))) (q (q (q (w 0x14ac1a4885c80a3 0xfd42b085d90b4e 0x1e543d484d30d22 0x814104804902fa) (w 0x1f4c00280510586 0x115c24384ff00c6 0x129c039868705ea 0x21743fc40058022)) (q (w 0xd6c053871a8023 0x12617a8947071a 0x1e8a028c1f50b89 0x171c15482ab0bd6) (w 0x171a031c5410a7e 0x86c334407d900e 0x1a1c0308658811f 0x6c4bd86ec8127))) (q (q (w 0x195a00dc3630b26 0xcda053c67b0346 0x207433440af8a36 0x3762cf869081af) (w 0x15e408cc3df0901 0x1684349859d0846 0x19a43a984dd0242 0x1fbc29b89468257)) (q (w 0x28c32c80350d0a 0x1c1c2e282ff09fe 0x166421185d30d12 0x14fc202823d03aa) (w 0xf7c12341358a82 0x22c409081378902 0x136445885fc8273 0x168209fc5b909c2))))))) (q (q (q (q (q (q (w 0x137409085150232 0x4fc34385630d1a 0x174c03784be8233 0x1a4c1d0868107a6) (w 0x1d4c2b286f70b42 0x166423584dd0256 0x4ae08c854103aa 0x144c1cc80630175)) (q (w 0x19643cb85c30752 0x2f403084230ba6 0x4ac34685630d0e 0x15142a0853f047a) (w 0x251a031c6830232 0xd43bc8685022e 0xbfc13c82bb057a 0x150429f86e70b8e))) (q (q (w 0x10c3a1868906aa 0x196408c80bd0ba6 0xaea05dc68700c2 0x1e4413c80ad0ef2) (w 0x10c05d8405026a 0x46434380bd0e86 0xebc08840438d12 0x1f541a781330cb2)) (q (w 0x2b613c82ab057a 0x174c05681350b8d 0x1a4c34083d30a6a 0x1d4c37b85a10b3a) (w 0x10c2b1868d09ba 0x150429f80630d12 0x1a12021c6830232 0x1212031c68d094e)))) (q (q (q (w 0x90c089822d0bca 0x6bc1ac818f0492 0x117c23582bb057a 0x1a1c3cc801a815b) (w 0x3940e58391027e 0x10c341862901ce 0x9e422f85930ada 0x1ccc3498689015a)) (q (w 0x32c34180bf0d02 0x17f406c86868037 0x11bc16782d305aa 0x1684298857907a6) (w 0x10c26e84a70b3a 0x2b634188bf0d12 0x1a4c00d80a30cb1 0x8f40ea85990e66))) (q (q (w 0x1a14056868d0d06 0x13841de87788037 0x1c643ff82bd10aa 0xa1c2ba87930fe2) (w 0x9e41e98784815b 0xe5c2e383470142 0x18432c83a90ba6 0xbf421185f50d0e)) (q (w 0x1a4c2c986890ad2 0x6c02e8681015a 0x22c409b401b8d06 0x6e34181210036) (w 0x171c228806d0a5d 0x174c1a583a70846 0x15e42b487230902 0x134c26e84e10ae6))))) (q (q (q (q (w 0x1ffc2d080dd0d26 0x1122056c1210b32 0x2f421180bb8ba6 0x137434687e70696) (w 0xd2c05d40d9874e 0x1e4c34984230177 0x2b41e983a701b2 0x48400d80ad0fc2)) (q (w 0x24a00dc6830d12 0x1de2056c3b3075a 0x36615e82c3050a 0x45c089879107c5) (w 0x1c64091869281cb 0x3bc32c80e50ef2 0x18d42f3863b01b2 0x48445f801b0272))) (q (q (w 0x1caa072c3d30d06 0x134c26e868d0e46 0x1d0c1e086870b3a 0x1e240a440e787a6) (w 0x2b41a585d308a6 0x252434986830272 0xf4c07380e507c2 0x3963418139015a)) (q (w 0xc3c32c82ff0069 0x18d406c85d301de 0x137427085790d1a 0x168406e869309a6) (w 0x166409080e50ffe 0x6c09c83850086 0x382021c683117e 0x90410e40dd8266)))) (q (q (q (w 0x38617a85310a66 0x36402fc05f0615 0x167448f84e10e36 0x129417a80e10b3e) (w 0x1a4c2c985d30e0e 0x9ec14382850d02 0x1a1445f812104f2 0x1a0c00d81390086)) (q (w 0x45c08986e88087 0x28c380869281b3 0x10c15e80d90d6e 0x1664341801b0272) (w 0x1b5200dc23d03aa 0xfe41ec40438672 0x1dac0d340a38646 0x256c026806b01b3))) (q (q (w 0x14b419a806b86a2 0x3960c4866881c3 0x39e33080610d95 0x19a2077c0610cc5) (w 0xdb40574111830a 0x2be31f855f0f6e 0x22e054808b0869 0x15ec37b88b100f1)) (q (w 0x1ffa03cc2910452 0x23aa03cc07907be 0x1a92089c4b70312 0x7433f4117896a) (w 0x1a1c03080548233 0x48e1f483228243 0x15841d683f51211 0x4d627886688257)))))) (q (q (q (q (q (w 0x16d417d87470169 0x1ea05ac36306ce 0xa2414741378ae2 0xb0a09cc57511e6) (w 0x15d43aa842b041a 0x1dc12241398272 0x4fe27787e280ef 0x1fda0b5c2f50209)) (q (w 0x1e7c0ec41798692 0x114021417b809e 0x16c40c7849c8087 0x256421d4045924e) (w 0x61e23f8668830b 0x6261f5841f0175 0x51629d82f30289 0x19a20c7c5690eb9))) (q (q (w 0x60433441978432 0x66e27a86688303 0x19a20d0c4fb0cd1 0x75427e41a583c2) (w 0x6a62758668834f 0x19a20d5c1cd0cd1 0x13a433441ad8ece 0x5e00b8668835f)) (q (w 0x19a20d9c6770cd1 0x66433441b592e6 0x6de1ce86688333 0x19a20dcc20b0cd1) (w 0x19e433441bb864a 0x6760ce8668837f 0x19a20e1c75f0cd1 0x44c334403b8076)))) (q (q (q (w 0x45e08b86688227 0x3be36680ef0d71 0x157c27c83f90eb5 0x72e25a88fe8393) (w 0x6ae23481ab09a1 0x5d638981750911 0x1b0206cc0d90381 0x1b420e0c65d00c2)) (q (w 0x1cda0e6c66500c2 0x35c23b88770046 0x246c0714023826a 0x15bc23240d7915e) (w 0x12d40208070839f 0xd2413b41d38442 0x446088818683ab 0x1dba01bc11d006d))) (q (q (w 0x160c22d411d832e 0x177449a8526830f 0x16c413c807083b3 0x7642ba84ff0a22) (w 0x23c0894071895e 0x7661b183a28227 0x12620edc1350c99 0x173c3fc41df85f6)) (q (w 0x18bc194897883c3 0xdc1c541e3923e 0x7ae196862e806f 0x9ca0f6c91d01a9) (w 0x1e9c05a41f18ea6 0x1afc254845f0cd6 0x25e2da8096816b 0x4420f9c7df0d25))))) (q (q (q (q (w 0x1a42088c2e30216 0x1eb20fac67f0036 0x14ac2d187e500a2 0x7fe2ec84f307f2) (w 0x161c43281690b09 0x1b9c2e1853f07fa 0x5a62ec8587031e 0x1764213843f0fed)) (q (w 0x7ec0bd420389ce 0x150c29f84d10b8a 0x109c27382030b0a 0x5e20bdc5d90b0e) (w 0x17640bd832309e6 0x1ad20bcc41f084e 0x14ac1d9873b01ce 0x107c19184f303fe))) (q (q (w 0x17642c3818f084e 0xecc073417b8696 0x5ec06d80bb0d6a 0x17642c3818f0f06) (w 0xdbc1a586330696 0x1b0c0bc816882f7 0x17642c3818f02f6 0x14fc1fe875a82d3)) (q (w 0x161c2ec84e70b86 0x150c29f845882f3 0x10fc1a78585009e 0x109c27385870bb2) (w 0x142c2ec84270fee 0x704358417b89ce 0x142c0bd8178831f 0xc8c07f81e482f3)))) (q (q (q (w 0x113c282854d0fca 0x161c2ec81790f06 0x28e1f580a282f7 0x1343c18149089d) (w 0x5ee2ec817902f6 0x7f408088710255 0x147c2e48129009e 0x18841b285190a42)) (q (w 0xd3c223838703c2 0x17642c3844310ca 0x5ec1a481790646 0xd240bc8323082e) (w 0x5ec1a582fd0886 0x4062c385d90dce 0x1f20e0c3d10645 0x14643ad407d8ad6))) (q (q (w 0x161c2e385c90a7e 0xb5c16886fe83f7 0xc1c0558191038e 0x3ac12282430166) (w 0xbd419183bb03ca 0x1a6c3548229094a 0x5a4269819b0f8a 0x14fc2a685bd0eb6)) (q (w 0x161c43286e702f2 0x702055c2790bb2 0x161402785450252 0x2ac2e185190a26) (w 0x1a140fd82ab0d0e 0x110c03e8101075e 0xcfc1a4834f0696 0x5e42c385d902f6)))))))) (q (q (q (q (q (q (q (w 0xecc202848c8167 0x161c0f086870166 0xac405984230d12 0x196414a86828203) (w 0x161c0f081010253 0x2ce059841f12de 0x1764373841f0645 0x40627981790b0e)) (q (w 0x1f415580ab0a09 0x7ec36686c5067e 0x2ec224844d00de 0xc8c20f83eb0ee6) (w 0x2cc0bc85870bb2 0xc8a03ec4f309da 0x1a12055c1790312 0x176404386870f8a))) (q (q (w 0x2cc0bc80ab0646 0x1f427984ed09a6 0x15fc2c2407d8202 0xfac037c44d00de) (w 0x2cc2c385d9083e 0x176403740ab80fa 0x1be03e80b30b0e 0x14628980510a55)) (q (w 0x2ae0bc80ab0645 0x1ad205dc7ef01cd 0x16a405d86b3079e 0x127c077818f08ae) (w 0x13c29782ff007a 0x108c27f850f0bd6 0x7fc02881250f5a 0xd243f285a300de)))) (q (q (q (w 0x78405583f90392 0x161c2ec80b300fa 0x14610a8820807b 0x36c2298423076d) (w 0x14fc213870c80df 0x161c2ec858503f6 0x1f601e834f0eda 0x1c0a055c1790f06)) (q (w 0x1443dd802502f2 0x2ce05585d9007a 0x1bc213873b01bd 0x1443dd80b301b6) (w 0x161c0f085d90156 0x17043d9406f807a 0x109c39d804f0a56 0xf4028806f01b6))) (q (q (w 0x176401287030bb2 0xf4037816102f2 0x94051807c804b 0x1694012c1790b32) (w 0x36c3bd81fa80a3 0xf6028803d0bb2 0x9401e841f12dd 0x151c2aa85a6804b)) (q (w 0xd2c2568762807b 0x42434140518bb2 0x139c008868700df 0x9434985d90642) (w 0x1a4c1b7806e80fb 0x168a051c275004a 0x2ae1d0810f0206 0x14ac27f81c50b61))))) (q (q (q (q (w 0x176427983490426 0x262059c0250d26 0x8140d882bb04b6 0x145c0a4852b0686) (w 0x163405581530166 0x1a1c2b087f90ae6 0x1f9401e81f70146 0xc8c3c184f30692)) (q (w 0x1a4c13a85d900fa 0x1bc349403d804a 0x1eda037c0250d0e 0xf62ec803d07fa) (w 0xfd43c1805101e1 0x13b422f84a907f2 0xf42ec87b70abe 0x14ba028c27500de))) (q (q (w 0x441a4803d095e 0x1f62ec896f00a2 0x149204cc8750d25 0x113c2028099095e) (w 0xfd40088349007a 0x176402887f90ae6 0x54a01ec02512de 0x81401e81330586)) (q (w 0x2f4341403d80fa 0x3fc22640518742 0x162c1b483d10bb2 0x14401e83eb083a) (w 0x1edc0374051804a 0x1be2ec803d07d6 0x21c39c810306ad 0xfac3db806f0ac2)))) (q (q (q (w 0x1a3203ec5d9007a 0x4aa043c685000a 0xebc42180c7000e 0xbec2ac84988133) (w 0x28e028807d075a 0x125c28c804b0f85 0x4cc13884af0346 0xc7c0088279057a)) (q (w 0xfac02883ad05f6 0x12e03e85d9007a 0x20404c84210c41 0x2061d78365063e) (w 0x204051804b0dc5 0xfac3db805100fa 0x1a32025c03d0bb2 0x9ac13481d708e2))) (q (q (w 0xaec20283d101d6 0x271c140858110a2 0xfac3db804b1182 0x66c26983ad06ca) (w 0x162c2ec831f0022 0x94349807d007a 0x271a008c06f0d06 0x1bc1b2867f024e)) (q (w 0x162c01286930022 0x4613a803d07d6 0x1eaa012c1cd0d79 0x11201ec56307e6) (w 0x1162a685570b02 0x24c2025c5750981 0xb434e40518462 0xd3c297406f8db6)))))) (q (q (q (q (q (w 0xdf203ec809058a 0x2061b283af07d2 0x1f6a04cc16f0a49 0x108c34940a38aaa) (w 0x11b419d862e8157 0x23742cf859d09b6 0x4b42ab803c8167 0xb8c259879d0646)) (q (w 0x2ee2b1810b075a 0x1a4a06dc2310dc5 0xda402840e78ba6 0x3be0bb81a480a3) (w 0x3c612181e700a5 0x3c403080550cfd 0xcbc15e82bb0c6a 0x16e440185350aee))) (q (q (w 0x1561ee859f1162 0x22ac10681d10bd1 0x48433f88890506 0x200c197863100aa) (w 0x167c2bb88b10b72 0xc7402ac68707ba 0x9ec103807681e3 0x7433f89330452)) (q (w 0x1de34080610cb2 0x9140c38607064d 0x8a413d85fd090a 0x1a3400e867f1266) (w 0xf4c1ea83db019a 0x1a44030865900ee 0x1a043df80bd00aa 0x1a44107868701e2)))) (q (q (q (w 0xc84096405580aa 0x6a419140778ac6 0x78c2cf40bd8342 0x3c620f8692819b) (w 0x20e06480830109 0x1a1a042c0110d79 0x15c40ee40c98212 0x40609a811681ff)) (q (w 0x235a020c0190081 0x65c0dd41038ac6 0x37e11080de8213 0x44200fc4b5003d) (w 0x165c12b410b8ac6 0x4462af811a821f 0x29a08bc5750b61 0x640e940a78186))) (q (q (w 0x8e2b180228237 0x5203ec2c700f9 0x164c349401588ae 0x4962b586928243) (w 0x1a4a093c5690d25 0x1644349412b8b1e 0x5262b38692825b 0x1a4a0b4c5cf0d25)) (q (w 0xa9c349416f8baa 0x5e62e0869282ef 0x1a4a0bdc50f0d25 0x144c34941878a16) (w 0x63e2dd86928313 0x1a4a0cdc5bf0d25 0xa5c34941a1853a 0x6a62148692834b))))) (q (q (q (q (w 0x1a4a0d8c29f0d25 0x175c34941bb8542 0x71621386928383 0x1a4a0e3c5c90d25) (w 0x171c34941c98b8a 0x7462e18692839b 0x10c20e9c5cd0d25 0x16a428b41d78b52)) (q (w 0x7862d4842e83bb 0x5ea0f2c5a90865 0x230a0b5c4ff02d6 0xfb422741e78f3e) (w 0x4bc0f0415982b2 0x4840bb81d2825f 0x7860bb81c883a7 0x1ce20fbc3f10e71))) (q (q (w 0x27c2da41fb87d2 0x7fe04d85d083fb 0x120a101c4ad0619 0x14e2105c4050142) (w 0x45c2d78689050e 0x83634885750fde 0x7941f484410f01 0x83427f85290a4e)) (q (w 0xbf400580fb08aa 0xbac23c80e90d0a 0x4d408081970332 0xd942cb82b5036e) (w 0x6d42b181b90646 0x3942b181db01ca 0x12b420140e984e2 0x444284809881f7)))) (q (q (q (w 0x146c05784ed0952 0x4bc2a840998022 0x4ac19140af83b2 0x6840e64111825a) (w 0x774296412f824a 0x202414c82c5069e 0x39c09281d0836b 0x10fc098878c8373)) (q (w 0x12bc0a481d10392 0xd2c2ee871e8263 0x6c402741d98972 0x36401c81b18376) (w 0x73201cc20103ba 0x4940f040d9824e 0x786073813083b7 0x1ee055812700f5))) (q (q (w 0x178c0ca835d0f99 0x141c0bf86490c26 0x1fbc3ca816703de 0x1ec36d87d305ea) (w 0x1b1c09882fd08ae 0x59e07384d30022 0x59a01bc037128d 0x12ec26784cb0bfe)) (q (w 0x59e008833d034e 0xf4c0b385a10dc1 0xfa40d7801109a6 0x2ac09381d082cf) (w 0x129c16a80ec832b 0x3b636386e10da2 0x31626983d30189 0x3b406282d50d0d))))))) (q (q (q (q (q (q (w 0x441e984d302ce 0x44409840c58d0a 0xcf406288c102f6 0x38c2cd40c581ce) (w 0x8fc12181910bc6 0x71c0dc82790d36 0xbd4202838b1052 0x4c16881e10fae)) (q (w 0x1b5c3e583550f8e 0x39c26983d3032a 0x441e984d301da 0x4440b386cd0d8a) (w 0xc8a009c33d018a 0xcf400984cb07da 0x3161f688528027 0x4a071c1230d0d))) (q (q (w 0xcf41914013818a 0x48e25c8012818b 0x11441d685a10049 0x79c0e281c700da) (w 0xd4008834b01ce 0x14b426983d305fe 0x4c4009834b01ce 0x71a012c4cf01ce)) (q (w 0x89439d81b1038a 0x314091852d004a 0xfb4009834b01ce 0x940888194804b) (w 0x312012c0e7067a 0x961f680250996 0xfdc076406d82a2 0x1b442984d307a6)))) (q (q (q (w 0x762062c01107da 0xcf41f683230996 0xfdc06440c5818a 0x1b442980c50d7a) (w 0x316008802507da 0x5e2076c0110d21 0x114429583c703ae 0x137c0074123818a)) (q (w 0x2ba007c72d0f2a 0xb408c40af8792 0x253c34041318d12 0x59e367865882a3) (w 0x9e414380db0cfd 0x10040ff816681b7 0x259400881678ac2 0x64634880c90022))) (q (q (w 0x6e60d081c10599 0x75e0bd816f0391 0x786249819505f5 0x1a020f7c27b0d01) (w 0x99c47080eb0d1e 0xb3c0c68063021a 0x257424d868d015a 0x27c09983f71246)) (q (w 0x151c11382bd0e0a 0x2b603086870ab6 0x39c075c17b0391 0x1a3416780b30e5a) (w 0x89c04f89230936 0x167c1e985550a9e 0x1a1c34886810af6 0x1a04056828104f2))))) (q (q (q (q (w 0x240a059c0610d22 0x1a14031871b0056 0x1a3416782e511ba 0x22c404f89230936) (w 0x167c1e983310166 0x9f442c86f70af6 0x2b403086870d02 0x7d4470402b8d22)) (q (w 0xae15a802b0462 0x2b611c82370015 0x1a0402e887f0cfd 0x1a4401580b3815a) (w 0x21a086c2710057 0x100424d892305ca 0x724005817b013e 0x19fc0b482350466))) (q (q (w 0xaf413c81ef0502 0x15542a78011027a 0x1a0401580610d0e 0xae015820f021a) (w 0x1cea043c0ab0399 0x4440eb410d838a 0xd2099c1490362 0x6361c282ff0eee)) (q (w 0x17a426d826f01f9 0x3f620a8413102e 0x1c920e4c7770021 0x4d44d241cd926a) (w 0x1a0c35b81b7032e 0x32e06584b5039a 0x7be2ee88110899 0xebc15e868302c2)))) (q (q (q (w 0x1e3c02f82d50d0e 0x32c346845701fa 0x14042818405082a 0x24ac08b85b309fe) (w 0x63434284a505ea 0x196202fc1c90d22 0x2ac1d786890faa 0x19fc22784530452)) (q (w 0x6940d0834f0d02 0xe32065c2790362 0x3f633f86590152 0x71c0e2873b00c9) (w 0x4b406c8688831b 0x13c19187ef038a 0x4cc0c4818708ae 0x7c427f85dd0362))) (q (q (w 0x1a14348834f0d1a 0x19fa06cc0110696 0x2a434682790236 0xbd444c8105022e) (w 0x1a140088691094a 0x1e0422e8680820b 0x1afc474867f01f2 0x158c326866d0c3e)) (q (w 0x147428c80d9009e 0xc8c2278365069e 0x144428487bb01c6 0xebc17d8659020a) (w 0xdbc27f85dd075a 0x38c22640d98d12 0x177428885090f76 0x440f7869081f3)))))) (q (q (q (q (q (w 0x38c05c8104838f 0x1eec0b0850d0cb2 0x177406c80f9038e 0x1c44344836f09fe) (w 0x13fc00886910aea 0x4447d86908173 0x17740b940d9880a 0x2cc371867e81c7)) (q (w 0x9c07186830c16 0x124c272879d0726 0x12a422f832308fa 0xe842ba8563007a) (w 0x1fc413c856d06c6 0x109420e80d909fe 0x9e0088691080a 0x9fc26c84e1126d))) (q (q (w 0x1bdc45882c303d2 0x13a059c13d0e0a 0xc048404f82ae 0x1b429540018002) (w 0x5e42274003889e 0x366091845280db 0x1f5417a87131131 0x6843fd40e38152)) (q (w 0x31a07cc1c102b6 0x28c11a812f0156 0x1eec0cf873f04b6 0x70400c8125029e) (w 0xcd409940a38342 0x31e0b784ad01f6 0x76a091c12d03e5 0x61c0ca414f8242)))) (q (q (q (w 0x3c422441578256 0x6fa0b9c025035e 0x1744cf419582f6 0x6ba0e3c67f033f) (w 0x5ac03981bf0246 0x1dba039c6c7094e 0x65c1d9834b02e6 0x740e386db00e6)) (q (w 0x1ce07380930d0e 0xfb4091c3fb0645 0xea40558155089a 0x1a0c03980e702ae) (w 0x1a1c03086590d1a 0x740fa40738d06 0x1cc0b9c68302ab 0x1ce00886830126))) (q (q (w 0x8bc45f81eb04cd 0x6be26e859d0af2 0x71e341801b033d 0x79c06281c50891) (w 0xd2c073817b0406 0x71e0e38690838b 0x1a020e4c6f7133d 0x5ac0f1814f0e9e)) (q (w 0xbf403d868905ea 0x4740ca868500c6 0x72426984d501ce 0x1a34039836f0cfe) (w 0xeb40e2411d838e 0xdbc0d784a100c6 0x1a4408e868d00e6 0x133404140738022))))) (q (q (q (q (w 0x11c08381a71036 0x1cec2b283b70b96 0x36401280cb04e6 0x6841a781d90a56) (w 0x5e40cd80ab02c6 0x7040dd873b031e 0x48a012c0730362 0xc2278159030e)) (q (w 0x6ec39d81c1069e 0x9403981b102c6 0x70411080648007 0x21a001c00300e6) (w 0xc3484025824e 0x4340dc40038022 0x1572023c1c1025e 0x19622a84570292))) (q (q (w 0x462039c14901d5 0x11ba041c659033e 0x20c34140878286 0xe4c37140838d22) (w 0x32e092817703a6 0x237445888590fd1 0xbec0658681057a 0xc0425383410dde)) (q (w 0x32e179813d0056 0x32c34289510621 0x125c2a185571222 0x73c0d184950dbe) (w 0x18434384af02f6 0x406a40cb824a 0x1c6c323805902ea 0x180c309891b0c6a)))) (q (q (q (w 0x22c406b885911a2 0x1a0431b82bd11ba 0x32c22b84a111c2 0x4f4346819f0cfe) (w 0x1a0c04180610006 0xc8a000c20f0d22 0x554000408383f2 0x1406540d58d06)) (q (w 0x196409e81f50d0a 0x32e065865881af 0x15e42bb83df010d 0x1ea42ce85a102fe) (w 0x19fc06584570942 0xdbc00d80d70602 0x35434884dd00aa 0x4001868d0d06))) (q (q (w 0xec40fb82e0810f 0x18c23740cb8136 0x1a3411e823b00ca 0x2419183650232) (w 0xb3c06582ef000e 0x134c27984e70106 0x1f040b482710b4e 0x1542b084010136)) (q (w 0x2634180870006 0x5f438481ed0bc5 0x540028623001e 0x121413c80730942) (w 0xb0c15e82070412 0x1964340813d10b2 0x5a413885a709a6 0x10042b0836f0f82))))))))) (q (q (q (q (q (q (q (w 0x1a34043800100aa 0x634180030012 0xe0c108400384ea 0x434680030d22) (w 0x5ec11080c68007 0x2637b8680800b 0x51c027400f84da 0x40018272802b)) (q (w 0xe3a9868c8003 0x64434182750d21 0x1e4c000404f8002 0x4001804e80c7) (w 0x1e1c022820a8007 0x11617c829109c6 0x9cc001820f0d79 0x13e00180010192))) (q (q (w 0x13e02787af0001 0x19607f8921120d 0x214039c00304e5 0x1a0a041c0010322) (w 0x36c433408582a2 0x5c00580c10e62 0xa0434140179022 0x2382043c0010d02)) (q (w 0x10143f880870006 0x417e83a11272 0x1fbc28080cc8183 0x115c2ba868505ea) (w 0x1a2434684a10002 0x5a060c36f0182 0x1a0c1d58681033a 0x68c00085750006)))) (q (q (q (w 0xc25781970742 0x45c4708086802f 0x5c17d861909fe 0x20c00180c10346) (w 0x1a0a00bc00100e6 0x2384340867f00ba 0x1cc04180170006 0x21406e8850802f)) (q (w 0x1a0c40888e10d02 0xeb41a580010006 0x21e0398682810b 0x5c03980850105) (w 0x20e0f187fe802f 0x400b80c9010d 0x13e1b7804f002f 0x101434485510d09))) (q (q (w 0x6fc27f804b11f6 0x13c34380170006 0x64435e404b8002 0x1d8433f404f8002) (w 0xc0df84ff0d06 0x13c000801703ca 0x13a042c4d300e6 0x214031c07300c6)) (q (w 0x18d402982bc810b 0x19fc143860511e6 0x2142ba8017010e 0x13c34684db09aa) (w 0x83c031800100e6 0x28406940538006 0x45c02d88a701b6 0x1a040df804b09fe))))) (q (q (q (q (w 0x135426981e50006 0x1cc02783ab09b6 0x21c00086590d1a 0x14c11e8119002e) (w 0x33c058404b810e 0x26b448c860700b2 0x13541eb862d0c6e 0x5c000813d09b6)) (q (w 0x196447987ff0d1a 0x42ba8053047a 0x1cc027804b010e 0x21c029823d0232) (w 0x6001820f00c6 0x2b42ca88df0ab9 0x15b400085630f4e 0x1e4344868106c6))) (q (q (w 0x117c2548077005a 0x9c22640038002 0x5e00083f70742 0x56c00b80b90399) (w 0x12a403b80030bba 0xc8a001c00108be 0x74417d84e50352 0x124c112899101f6)) (q (w 0x5ec0b781330222 0x1dc33f80030292 0xe000845f0952 0x158c1d081030dd9) (w 0x2f200bc00108be 0x6740058149021e 0x12a43d380e90386 0x1a04000845f0ac6)))) (q (q (q (w 0x1a0c33f805d03ea 0x6ca001c6910006 0x29a013c0010ac6 0x502021c0010086) (w 0x10a025c0010ac6 0x13e00080030ac6 0x204400b80bb03bd 0x117c1d581390d02)) (q (w 0x9c34186590056 0x5ec2c440178002 0x1a0c00e80170002 0xe0018691009e) (w 0x200bc5630001 0xb8c000401d896e 0x13e25a8000804f 0x2029c1350001))) (q (q (w 0x118c000405988c2 0x17623c800080b7 0x2031c2eb0001 0x13bc000407385d2) (w 0x2160c5800080ef 0x2043c1830001 0x6b400040a189ca 0x2b63d38000814f)) (q (w 0x2058c7b70001 0x1e6c00040b98e8e 0x3063f38000817b 0x2063c9750001) (w 0x1b6400040c98f32 0x33647f80008197 0x2067c1990001 0xc400040d3836e)))))) (q (q (q (q (q (w 0x35608480008063 0x206bc0f70001 0x1afc00040d988be 0x37633d800081b7) (w 0x2074c7150001 0xddc00040eb84a6 0x3ee23e800081ef 0x207fc13f0001)) (q (w 0x59400041038a36 0x7e00f8000820f 0x2080c1010001 0x39400041098226) (w 0x43608d800081cb 0x2085c10b0001 0x8c000410f83aa 0x2d605a80008047))) (q (q (w 0x2089c1cb0001 0x30c00041178c12 0x46613080008187 0x208dc8530001) (w 0xf400040bb8176 0x4763878000807b 0x302000c0990001 0x6a41e84099815e)) (q (w 0x7dc00583b901e6 0x16d400b812d07e2 0x1bb40158152815f 0x36408180170d12) (w 0xc32c867f005a 0x2060c0030022 0xc000c11902d2 0x27c02540c18182)))) (q (q (q (w 0x40c05a409f80c6 0x30606080b58006 0x3ce09081a503ad 0x32406c856d08cd) (w 0x40e06083a506c6 0xd8c33f84750d01 0x40c06083a50132 0xc008815d0006)) (q (w 0x605a80030002 0x1a4433f871d0d01 0x12bc0a640038d0e 0x1a0433f856d01b2) (w 0x1ebc037409984da 0x1be000809902be 0x434380550821 0x26613a806f80de))) (q (q (w 0x364257814d0d41 0x1a5c01686b50ada 0x404c806f00aa 0x1be0008686805b) (w 0x1a4431580f30d01 0x9d4016806f0292 0x1be02a8682805b 0x22a016c02d0002)) (q (w 0x15c312808d02da 0x200420a829305ee 0xd5405485fb028a 0x15c022868880af) (w 0x434383010cb2 0xc08440458aea 0x415a84af008a 0x9b433f86810d22))))) (q (q (q (q (w 0x12440de4045805a 0xfc1a58035032e 0x18432c80e500a6 0x1a1c257868303ea) (w 0x1401680450002 0x1a4405f899e800b 0x1434181f50cfe 0x3b41108070800b)) (q (w 0x1df43414035805a 0xd601a8001008b 0x3640bd80e703c1 0x3fc08840578292) (w 0x150406c817b01ce 0x12bc002803500ae 0x14c2974005805a 0xd62ee834b011e))) (q (q (w 0x1601680110009 0x2e4034402d8736 0xbec2a3882301ba 0x12bc06d80430082) (w 0x1a0c002802d0346 0x3aa000c0010126 0x1400080c3007e 0xe0404285b48003)) (q (w 0x41c013801701ee 0x2f4269800e800b 0x141ff83f10646 0x2f2007c1071222) (w 0x144a983f10236 0x3e083800f1222 0x1a1a016c0590645 0x9b407a400f801e)))) (q (q (q (w 0xd2007c691001e 0x9b40014035803a 0x1dc227832301e2 0xd2c2ee80c50142) (w 0xd405d815b01be 0x6d41664003801e 0x37c2ee82210142 0xc07c8001003a)) (q (w 0xde2001c00f02b6 0xfdc085837b03fa 0x3e00b8027075a 0xec4013801d0045) (w 0x9e0518046803b 0x842001c2750005 0x9d4348867f00f2 0x2b42ac880a806b))) (q (q (w 0x1a24032800b0062 0xbf434886851396 0x13c11080d70006 0xc634380350002) (w 0xd602d818100b9 0xc201fc017012d 0xc613a88bd04ea 0x1c6c14681930485)) (q (w 0xcfc07181850276 0x18d408b863d0c8e 0x22c445f84d309c2 0x1a040048229014a) (w 0x1a14252865904da 0x19fc000816f0006 0x2613980310d22 0x88416680410029))))))) (q (q (q (q (q (q (w 0x6840b78003009e 0xe2004c0090062 0x88416680e1030e 0x40b78003009e) (w 0x3840c4814a802b 0xc0278221002a 0x24018800102de 0x2613a80090032)) (q (w 0x16c00ac08701f5 0x2574226803f083a 0x5c1d0836307ee 0x1a4438e82108033) (w 0x134c03e40318022 0xc433f810d0f26 0x1a1c00886910006 0x9cc2ee815b0032))) (q (q (w 0x660048689009e 0x40da80a100f9 0xc62ee8003021a 0x14ec07e85ad0209) (w 0x1a1432c867f05ea 0x13c01880010006 0x17a018c0190012 0x8842ba80d104f2)) (q (w 0xc400080110d22 0x56200cc0090032 0x55c0d88323069e 0x4440e080ab004a) (w 0x9e427f818c804b 0xbd405489871132 0x70410880250d12 0x19fc0018685094a)))) (q (q (q (w 0x43c0008111004e 0x70432c804f0442 0x1b2012c0090032 0xd3c08b852d0026) (w 0x8840e080030362 0x5840e0804f0ff6 0xe00480250032 0x34c0cb833300d5)) (q (w 0x402780cf01aa 0xc2cc81f48013 0xc2cc81e50012 0x1fc0fd802c8013) (w 0x14c08080e500ba 0x13c05d82fd002e 0x41b183a1007a 0xc004859903ea))) (q (q (w 0xb3c01483088027 0x6600080d3014e 0x1664009868903ea 0x2405d8685094a) (w 0x1a0a004c0010006 0x59c0ae40138006 0x4400486910026 0xc09480090d22)) (q (w 0xd4402681dc8013 0x33c03981130a4e 0x35406980e5032e 0x4027801700a6) (w 0x9409c8012804b 0x96001859903ca 0x1a2418486a30439 0x174005845500ce))))) (q (q (q (q (w 0x65c01a82cf00c6 0x14c069810101ca 0x1a1425282fd002e 0x9e000804f0176) (w 0x1074005811d0029 0x4dc1d0806712ba 0xbf400b857106c6 0x56000804f0176)) (q (w 0x5434482f50105 0x240138811117e 0x2ec34284a506de 0x32a004c001004a) (w 0x814104832b09fe 0x255419f89ad0586 0x59c344840d0876 0x44009813d041e))) (q (q (w 0x4a432c80090d22 0x244405740098006 0x33401a8063018e 0x13c07280d3019e) (w 0x5602980170012 0x1a2400084a50031 0x1a1400482fd00f6 0x3e0008015001e)) (q (w 0x31c08e80510d11 0x12c04f80750092 0x17bc3018091005e 0x1d640068089000a) (w 0xa2c08f83d307be 0x1ec416e88bf022a 0x81c104868101d2 0x22c416180b3024a)))) (q (q (q (w 0x4f438281f50036 0x5c1b780090056 0xc00780130b32 0x2c2002c6590002) (w 0x24200800d82d2 0x1600280158d22 0x14cc2bc84e1006d 0xbd40f1859f0b42)) (q (w 0x1a1403d84a50d12 0x2405d88bf05fa 0x4007800506de 0x160018129002a) (w 0x31c0c3812b0355 0x2dc0fb837f0016 0x49c1b183a50192 0x7417e8053002e))) (q (q (w 0x1a12004c001000a 0x1fba007c005003a 0xc1c22a833f0d56 0x34c07282cf00ba) (w 0x1294029804f032e 0x1a24007800105ea 0x260128009002e 0xc002859902e5)) (q (w 0x55400240098012 0x5cc002400f8006 0x26c00440158006 0x32004c691000a) (w 0x4c4cb84010262 0x31a004c009000a 0x5c01180e50226 0x540028009075e)))))) (q (q (q (w 0x2400b8081009e 0x360048011000a 0x13c00580530069 0x25404e8017001e) (w 0x44002800d0026 0xc03780098012 0x8407781bc801b 0x1400080e50066)) (q (w 0x35402280e68003 0x34c006800102e2 0x24029804f032e 0xec00540018006) (w 0x140278197003e 0xc0fa8001000b 0x2e03780108003 0x2c00a80050001))) (q (w 0x1df2000c0090006 0x5c406a40058012 0x14073800901a6 0x4c02a8001000e) (w 0xc00580150012 0x12 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h84 h90 h92 h94
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u78 := (R (R (R Z3962 u14 14) u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u120 := (R (R (R Z4030 u26 26) u56 56) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475731 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1175 71),(R u78 Z2374 78),Z3413⟩,⟨(R u65 Z424 65),Z1557,Z2593,(R (R Z4018 u26 26) u90 90)⟩,⟨(R u94 (R u78 Z684 78) 94),Z1818,Z2817,(R u94 (R u78 Z684 78) 94)⟩,⟨(R u84 Z891 84),Z2168,(R u57 Z3118 57),(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 (R u84 Z1226 84) 120),Z2412,Z3613⟩,⟨Z493,Z1589,(R u60 Z2649 60),Z4050⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),(R u120 Z2901 120),(R u71 Z736 71)⟩,⟨(R u84 Z950 84),Z2250,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u84 Z950 84)⟩⟩,⟨⟨(R Z189 u67 67),Z1358,Z2469,Z3756⟩,⟨Z535,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2710 37),Z4105⟩,⟨(R Z780 u14 14),Z2022,(R u121 Z2931 121),(R Z780 u14 14)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z2284 37),Z3257,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1392 u92 92),(R u121 Z2519 121),Z3952⟩,⟨(R Z593 u92 92),Z1749,Z2773,Z4156⟩,⟨Z803,(R Z2086 u33 33),(R u121 Z2978 121),Z803⟩,⟨Z1125,Z2346,Z3319,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1196,Z2385,Z3427⟩,⟨Z440,Z1562,(R (R Z2616 u59 59) u179 179),(R (R Z4026 u26 26) u90 90)⟩,⟨(R u78 Z696 78),(R (R Z1842 u44 44) u164 164),(R u120 Z2833 120),(R u78 Z696 78)⟩,⟨(R u84 Z903 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3136 121),(R u84 Z903 84)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),Z2420,Z3661⟩,⟨Z503,Z1594,(R u120 Z2674 120),Z4059⟩,⟨(R u71 Z745 71),(R u37 Z1907 37),(R u120 Z2908 120),(R u71 Z745 71)⟩,⟨(R u84 Z997 84),Z2256,Z3211,(R u84 Z997 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2482,Z3821⟩,⟨(R Z545 u67 67),Z1641,(R Z2722 u181 181),Z4113⟩,⟨(R u78 Z788 78),(R u120 Z2051 120),(R u121 Z2935 121),(R u78 Z788 78)⟩,⟨Z1050,(R u101 Z2307 101),Z3261,Z1050⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1470 u30 30) u157 157),(R u121 Z2532 121),(R (R Z3999 u26 26) u90 90)⟩,⟨(R Z598 u92 92),Z1755,(R u120 Z2783 120),(R Z598 u92 92)⟩,⟨(R u1 Z823 1),(R u121 Z2102 121),(R u121 Z3037 121),(R u1 Z823 1)⟩,⟨(R u7 Z1137 7),Z2356,Z3328,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z1213 84),Z2392,Z3500⟩,⟨(R (R Z465 u14 14) u26 26),Z1566,Z2639,(R (R Z4032 u26 26) u90 90)⟩,⟨(R u7 Z707 7),Z1846,(R u120 Z2839 120),(R u7 Z707 7)⟩,⟨Z932,Z2207,(R u121 Z3143 121),Z932⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1274 121),(R Z2434 u103 103),Z3670⟩,⟨(R Z519 u3 3),Z1600,(R u84 Z2683 84),Z4067⟩,⟨(R u71 Z751 71),(R u37 Z1913 37),(R u57 Z2923 57),(R u71 Z751 71)⟩,⟨(R u84 Z1003 84),Z2264,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z1003 84)⟩⟩,⟨⟨Z334,Z1384,Z2486,Z3854⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1723,Z2748,Z4138⟩,⟨(R u78 Z795 78),(R Z2059 u103 103),(R u121 Z2939 121),(R u78 Z795 78)⟩,⟨Z1067,Z2325,Z3293,Z1067⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R u78 Z1536 78) 94),(R (R Z2563 u58 58) u178 178),Z4008⟩,⟨(R u78 Z631 78),(R Z1763 u97 97),(R u120 Z2792 120),(R u78 Z631 78)⟩,⟨(R u65 Z843 65),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3041 121),(R u65 Z843 65)⟩,⟨(R u7 Z1149 7),(R u78 Z2362 78),Z3372,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 (R u84 Z1221 84) 120),(R Z2406 u39 39),Z3545⟩,⟨(R u78 Z477 78),Z1584,Z2644,Z4041⟩,⟨(R u7 Z716 7),Z1869,(R u120 Z2888 120),(R u7 Z716 7)⟩,⟨(R u84 Z944 84),Z2219,Z3158,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1280 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3743⟩,⟨Z525,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u120 (R u84 Z2692 84) 120),Z4073⟩,⟨Z775,(R u101 Z1937 101),(R u57 Z2927 57),Z775⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2274 u124 124),Z3252,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1388 u92 92),(R u57 Z2493 57),(R (R Z3942 u26 26) u90 90)⟩,⟨Z576,Z1728,Z2762,Z4142⟩,⟨(R u78 Z799 78),(R u57 Z2074 57),(R u121 Z2943 121),(R u78 Z799 78)⟩,⟨Z1080,Z2335,(R u120 Z3304 120),Z1080⟩⟩,⟨⟨(R u1 Z398 1),Z1553,Z2589,Z4012⟩,⟨Z638,Z1799,Z2796,Z638⟩,⟨Z859,Z2164,(R u57 Z3111 57),Z859⟩,⟨(R u71 Z1167 71),Z2369,Z3385,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1177,(R u78 Z2375 78),Z3415⟩,⟨(R u65 Z427 65),Z1558,Z2594,(R (R Z4019 u26 26) u90 90)⟩,⟨(R u94 (R u78 Z690 78) 94),Z1819,Z2824,(R u94 (R u78 Z690 78) 94)⟩,⟨(R u84 Z894 84),Z2169,(R u57 Z3123 57),(R u84 Z894 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u120 (R u84 Z1227 84) 120),Z2414,Z3635⟩,⟨Z497,Z1590,Z2650,Z4053⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2902 120),(R u71 Z739 71)⟩,⟨(R u84 Z952 84),Z2251,(R u94 Z3188 94),(R u84 Z952 84)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2472,Z3757⟩,⟨Z538,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2712 37),Z4106⟩,⟨(R Z782 u14 14),Z2026,(R u121 Z2932 121),(R Z782 u14 14)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z2287 37),Z3258,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R Z360 u136 136),Z1393,(R u121 Z2523 121),Z3954⟩,⟨(R Z595 u92 92),Z1752,(R Z2776 u56 56),Z4160⟩,⟨Z804,(R u121 Z2093 121),(R u121 Z2980 121),Z804⟩,⟨Z1129,(R Z2351 u14 14),Z3321,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1205 u20 20) u56 56),Z2386,Z3449⟩,⟨Z444,Z1563,(R (R Z2618 u59 59) u179 179),(R (R Z4027 u26 26) u90 90)⟩,⟨(R u94 (R u78 Z698 78) 94),(R (R Z1843 u44 44) u164 164),(R u120 Z2834 120),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u84 Z906 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121),(R u84 Z906 84)⟩⟩,⟨⟨Z159,(R u57 Z1250 57),Z2427,Z3663⟩,⟨Z509,Z1595,(R u84 Z2677 84),Z4060⟩,⟨(R u71 Z746 71),(R u37 Z1908 37),(R u120 Z2909 120),(R u71 Z746 71)⟩,⟨(R u84 Z999 84),Z2258,Z3226,(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1378,Z2483,Z3823⟩,⟨Z546,(R u94 Z1647 94),(R u101 Z2729 101),Z4132⟩,⟨Z790,(R u120 Z2054 120),(R u121 Z2936 121),Z790⟩,⟨Z1054,(R u101 Z2313 101),Z3262,Z1054⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1471 u30 30) u157 157),Z2541,Z4000⟩,⟨Z599,Z1758,Z2786,Z599⟩,⟨(R u1 Z825 1),(R u121 Z2106 121),(R u121 Z3038 121),(R u1 Z825 1)⟩,⟨(R u7 Z1139 7),Z2358,Z3351,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 (R u84 Z1215 84) 120),Z2394,Z3501⟩,⟨(R u78 Z467 78),Z1571,Z2641,(R (R Z4033 u26 26) u90 90)⟩,⟨(R u7 Z710 7),Z1861,(R u120 Z2841 120),(R u7 Z710 7)⟩,⟨Z935,Z2214,(R u121 Z3144 121),Z935⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1276 121),Z2435,Z3696⟩,⟨Z520,Z1603,(R u120 Z2685 120),Z4070⟩,⟨Z758,(R u101 Z1932 101),(R u57 Z2924 57),Z758⟩,⟨(R u84 Z1008 84),Z2267,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z1008 84)⟩⟩,⟨⟨(R u7 Z336 7),Z1385,Z2487,Z3866⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1724,Z2753,Z4139⟩,⟨(R u78 Z796 78),Z2064,(R u121 Z2940 121),(R u78 Z796 78)⟩,⟨(R Z1073 u69 69),Z2329,(R u120 Z3298 120),(R Z1073 u69 69)⟩⟩,⟨⟨Z386,(R u94 (R u78 Z1540 78) 94),(R (R Z2565 u58 58) u178 178),Z4009⟩,⟨(R u78 Z632 78),Z1765,(R u120 Z2793 120),(R u78 Z632 78)⟩,⟨(R u65 Z845 65),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105,(R u65 Z845 65)⟩,⟨(R u71 Z1158 71),Z2366,Z3373,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1223 120),(R Z2408 u39 39),Z3548⟩,⟨(R u78 Z479 78),Z1585,Z2645,Z4044⟩,⟨(R u7 Z722 7),(R u37 Z1885 37),(R u120 Z2889 120),(R u7 Z722 7)⟩,⟨(R u84 Z945 84),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u84 Z945 84)⟩⟩,⟨⟨Z185,(R Z1282 u90 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨Z526,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2700,Z4074⟩,⟨Z776,(R u101 Z1938 101),(R u57 Z2928 57),Z776⟩,⟨(R (R u84 Z1018 84) u92 92),Z2276,Z3253,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1389 u92 92),(R u57 Z2497 57),Z3943⟩,⟨Z577,Z1729,Z2770,Z4145⟩,⟨(R u78 Z800 78),(R u57 Z2076 57),(R u121 Z2944 121),(R u78 Z800 78)⟩,⟨Z1089,Z2340,(R u120 Z3305 120),Z1089⟩⟩,⟨⟨(R u1 Z401 1),Z1554,Z2590,Z4015⟩,⟨Z644,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2798,Z644⟩,⟨Z864,Z2165,(R u57 Z3112 57),Z864⟩,⟨(R u71 Z1169 71),(R u78 Z2370 78),Z3386,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1182,Z2382,Z3424⟩,⟨(R u65 Z428 65),Z1559,Z2613,(R (R Z4022 u26 26) u90 90)⟩,⟨(R u94 (R u78 Z694 78) 94),Z1822,(R (R Z2829 u39 39) u56 56),(R u94 (R u78 Z694 78) 94)⟩,⟨Z897,Z2170,(R u57 Z3124 57),Z897⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1228 120),Z2415,Z3644⟩,⟨Z499,Z1591,(R u60 Z2655 60),Z4056⟩,⟨(R u71 Z740 71),Z1905,(R u120 Z2906 120),(R u71 Z740 71)⟩,⟨Z958,Z2253,(R u94 Z3204 94),Z958⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2478,Z3810⟩,⟨(R Z540 u67 67),(R u94 Z1634 94),(R u37 Z2714 37),Z4108⟩,⟨(R u78 Z785 78),Z2029,(R u121 Z2933 121),(R u78 Z785 78)⟩,⟨Z1028,(R u37 Z2290 37),Z3259,Z1028⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1468 u30 30) u157 157),(R u121 Z2525 121),Z3958⟩,⟨(R Z596 u92 92),Z1753,(R u120 Z2780 120),Z4167⟩,⟨Z811,(R u121 Z2096 121),(R (R Z2998 u90 90) u124 124),Z811⟩,⟨(R u7 Z1132 7),(R Z2353 u14 14),Z3322,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1209 84),Z2388,Z3469⟩,⟨Z455,Z1564,(R (R Z2619 u59 59) u179 179),(R (R Z4028 u26 26) u90 90)⟩,⟨(R u78 Z700 78),(R (R Z1844 u44 44) u164 164),(R u120 Z2836 120),(R u78 Z700 78)⟩,⟨(R Z915 u90 90),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121),(R Z915 u90 90)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u57 Z1251 57),(R Z2430 u103 103),Z3665⟩,⟨Z512,Z1597,(R u120 Z2679 120),Z4063⟩,⟨(R u71 Z748 71),(R u37 Z1910 37),(R u120 Z2910 120),(R u71 Z748 71)⟩,⟨(R u84 Z1000 84),Z2260,Z3231,(R u84 Z1000 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1379,Z2484,Z3824⟩,⟨Z547,(R Z1657 u92 92),(R u101 Z2732 101),Z4134⟩,⟨Z791,(R u120 Z2056 120),(R u121 Z2937 121),Z791⟩,⟨Z1056,(R u101 Z2316 101),Z3263,Z1056⟩⟩,⟨⟨(R u71 Z368 71),(R u94 (R u78 Z1529 78) 94),Z2548,Z4001⟩,⟨(R (R Z621 u5 5) u14 14),(R Z1760 u97 97),(R u120 Z2790 120),(R (R Z621 u5 5) u14 14)⟩,⟨(R u1 Z827 1),(R u121 Z2109 121),(R u121 Z3039 121),(R u1 Z827 1)⟩,⟨(R u7 Z1146 7),(R u78 Z2359 78),Z3352,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1217 120),Z2401,Z3505⟩,⟨Z470,Z1579,Z2642,Z4034⟩,⟨(R u7 Z713 7),Z1867,Z2850,(R u7 Z713 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2217,(R u121 Z3149 121),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨Z182,(R u121 Z1277 121),Z2439,Z3704⟩,⟨Z522,Z1606,(R u120 (R u84 Z2686 84) 120),Z4071⟩,⟨Z764,(R u101 Z1934 101),(R u57 Z2925 57),Z764⟩,⟨(R u84 Z1009 84),(R Z2270 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 Z338 7),Z1386,Z2488,Z3868⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1726,Z2758,Z4140⟩,⟨(R u78 Z797 78),(R u57 Z2067 57),(R u121 Z2941 121),(R u78 Z797 78)⟩,⟨Z1076,Z2330,(R u120 Z3299 120),Z1076⟩⟩,⟨⟨Z387,(R u94 (R u78 Z1542 78) 94),(R (R Z2567 u58 58) u178 178),Z4010⟩,⟨(R u78 Z635 78),Z1773,(R u120 Z2794 120),(R u78 Z635 78)⟩,⟨(R u65 Z847 65),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57),(R u65 Z847 65)⟩,⟨(R u71 Z1163 71),Z2367,Z3382,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z1224 120),Z2409,Z3550⟩,⟨Z481,Z1586,Z2646,Z4048⟩,⟨(R u7 Z723 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2891 120),(R u7 Z723 7)⟩,⟨(R u84 Z947 84),Z2221,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1341,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨Z529,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37),Z4077⟩,⟨Z777,(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z777⟩,⟨(R u84 Z1019 84),(R u37 Z2278 37),Z3255,(R u84 Z1019 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1390 u92 92),(R u57 Z2499 57),Z3948⟩,⟨Z579,Z1732,Z2771,Z4146⟩,⟨Z801,(R u57 Z2080 57),(R u121 Z2945 121),Z801⟩,⟨(R (R Z1098 u30 30) u150 150),Z2341,(R u120 Z3310 120),(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u1 Z402 1),Z1555,Z2591,Z4016⟩,⟨(R Z651 u69 69),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2804,(R Z651 u69 69)⟩,⟨Z871,Z2166,(R u57 Z3116 57),Z871⟩,⟨(R u71 Z1172 71),(R u78 Z2371 78),Z3388,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1184,Z2383,Z3425⟩,⟨Z436,Z1560,(R (R Z2615 u59 59) u179 179),(R (R Z4025 u26 26) u90 90)⟩,⟨(R u94 (R u78 Z695 78) 94),(R (R Z1839 u44 44) u164 164),(R (R Z2830 u39 39) u56 56),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u84 Z902 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3132 121),(R u84 Z902 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,Z2418,Z3645⟩,⟨Z500,Z1592,(R u60 Z2661 60),Z4057⟩,⟨(R u71 Z742 71),(R u37 Z1906 37),(R u120 Z2907 120),(R u71 Z742 71)⟩,⟨(R Z969 u67 67),Z2254,Z3205,(R Z969 u67 67)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2479,Z3820⟩,⟨(R Z541 u67 67),(R u94 Z1636 94),(R u37 Z2716 37),Z4112⟩,⟨(R u78 Z787 78),(R (R Z2034 u39 39) u56 56),(R u121 Z2934 121),(R u78 Z787 78)⟩,⟨Z1032,(R u101 Z2304 101),Z3260,Z1032⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1469 u30 30) u157 157),(R u121 Z2529 121),Z3959⟩,⟨(R Z597 u92 92),Z1754,(R u120 Z2781 120),(R Z597 u92 92)⟩,⟨(R u1 Z814 1),(R u121 Z2100 121),(R u121 Z3036 121),(R u1 Z814 1)⟩,⟨(R u7 Z1135 7),(R Z2354 u14 14),Z3324,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1212 120),Z2389,Z3472⟩,⟨(R (R Z461 u14 14) u26 26),Z1565,(R (R Z2620 u59 59) u179 179),(R (R Z4029 u26 26) u90 90)⟩,⟨Z705,Z1845,(R u120 Z2837 120),Z705⟩,⟨Z917,Z2201,(R u121 Z3142 121),Z917⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u57 Z1253 57),(R Z2432 u103 103),Z3666⟩,⟨(R Z515 u3 3),Z1598,(R u120 (R u84 Z2680 84) 120),Z4064⟩,⟨(R u71 Z749 71),(R u37 Z1911 37),(R u120 Z2911 120),(R u71 Z749 71)⟩,⟨(R u84 Z1002 84),Z2262,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z1002 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1381,Z2485,Z3825⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1712,(R u101 Z2734 101),Z4135⟩,⟨Z794,(R u120 Z2057 120),(R u121 Z2938 121),Z794⟩,⟨Z1060,(R u101 Z2317 101),(R u120 Z3292 120),Z1060⟩⟩,⟨⟨(R u71 Z369 71),(R u94 (R u78 Z1534 78) 94),(R (R Z2562 u58 58) u178 178),Z4005⟩,⟨(R u78 Z626 78),(R Z1761 u97 97),(R u120 Z2791 120),(R u78 Z626 78)⟩,⟨(R u65 Z840 65),Z2117,(R u121 Z3040 121),(R u65 Z840 65)⟩,⟨(R u7 Z1148 7),Z2361,Z3353,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1220 84),(R Z2404 u39 39),Z3506⟩,⟨(R u78 Z473 78),Z1583,Z2643,Z4035⟩,⟨(R u7 Z714 7),Z1868,(R Z2858 u103 103),(R u7 Z714 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2218,(R u121 Z3150 121),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z1279 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z523,Z1614,(R u84 Z2689 84),Z4072⟩,⟨Z768,(R u101 Z1936 101),(R u57 Z2926 57),Z768⟩,⟨(R u84 Z1012 84),(R Z2273 u124 124),Z3247,(R u84 Z1012 84)⟩⟩,⟨⟨(R u7 Z339 7),Z1387,(R u57 Z2490 57),Z3941⟩,⟨Z574,Z1727,Z2760,Z4141⟩,⟨(R u78 Z798 78),(R u57 Z2070 57),(R u121 Z2942 121),(R u78 Z798 78)⟩,⟨Z1077,Z2332,Z3300,Z1077⟩⟩,⟨⟨(R u1 Z389 1),(R u94 (R u78 Z1546 78) 94),Z2588,Z4011⟩,⟨Z637,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2795 120),Z637⟩,⟨(R u65 Z849 65),Z2145,(R u57 Z3110 57),(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),(R u78 Z2368 78),Z3384,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u84 Z1225 84),Z2411,Z3610⟩,⟨(R u78 Z484 78),Z1588,Z2647,Z4049⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R u120 Z2897 120),(R u7 Z725 7)⟩,⟨(R u84 Z948 84),Z2222,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1355,Z2463,Z3754⟩,⟨Z531,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u37 Z2706 37),Z4078⟩,⟨Z778,Z2011,(R u121 Z2930 121),Z778⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z2281 37),Z3256,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1391 u92 92),(R u121 Z2516 121),Z3951⟩,⟨Z581,(R Z1734 u33 33),Z2772,Z4151⟩,⟨Z802,(R u57 Z2083 57),(R u121 Z2977 121),Z802⟩,⟨(R (R Z1100 u30 30) u150 150),Z2343,(R Z3313 u124 124),(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u65 Z415 65),Z1556,Z2592,(R (R Z4017 u26 26) u90 90)⟩,⟨(R u94 (R u78 Z681 78) 94),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2806,(R u94 (R u78 Z681 78) 94)⟩,⟨Z883,Z2167,(R u57 Z3117 57),Z883⟩,⟨(R u71 Z1174 71),(R u78 Z2373 78),Z3390,(R u71 Z1174 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
