import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2376014 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737416605737) (lf 6778806307) (lf 3424613)) (node (lf 82814444134824463330082835) (lf 9224227823600260169882) (lf 139104127393965) (lf 123157382692916)) (node (lf 6375858207) (lf 12953575601) (lf 210014909087806) (lf 6375858207)) (node (lf 2751782947) (lf 14698586323) (lf 3195179) (lf 2751782947))) (node (node (lf 13221666949) (lf 434227) (lf 1062975421309026468) (lf 3187075)) (node (lf 99516339626131) (lf 33538661785629) (lf 1657385142991847472) (lf 125357748158536)) (node (lf 4362346513) (lf 11953868503918762827780) (lf 3350935) (lf 4362346513)) (node (lf 11342766245) (lf 118761551593620) (lf 3473719) (lf 11342766245))) (node (node (lf 42333143932933) (lf 11363464594523139899412) (lf 1908937) (lf 102265050841116)) (node (lf 1261056276323008520) (lf 103915996946589) (lf 2105577) (lf 1261056276323008520)) (node (lf 12013854883) (lf 99135754527527676485877768) (lf 3293455) (lf 12013854883)) (node (lf 33538393350181) (lf 53332555817045) (lf 3342663) (lf 33538393350181))) (node (node (lf 1140957193) (lf 12953493673) (lf 59930565189677) (lf 125355600674856)) (node (lf 85837127663781805736280084) (lf 4228341807) (lf 16846250171) (lf 85837127663781805736280084)) (node (lf 95119098552483) (lf 14027432077) (lf 3391773) (lf 95119098552483)) (node (lf 7449468971) (lf 1826911) (lf 3490133) (lf 7449468971)))) (node (node (node (lf 10872832132) (lf 4362477613) (lf 1859747) (lf 3228009)) (node (lf 3556941843) (lf 35738222026781) (lf 909419) (lf 109963645616186)) (node (lf 12819095707) (lf 17248559293) (lf 17249050817) (lf 12819095707)) (node (lf 11342766243) (lf 1744981) (lf 3391789) (lf 11342766243))) (node (node (lf 22541129293829) (lf 483379) (lf 127558517047462) (lf 3416479)) (node (lf 117110136348821) (lf 106115557187741) (lf 1007667) (lf 125358553464916)) (node (lf 106113677910173) (lf 125908377215173) (lf 3514795) (lf 106113677910173)) (node (lf 58827026571307) (lf 5973385289) (lf 3391803) (lf 58827026571307))) (node (node (lf 86321394720901) (lf 11363464594523139899412) (lf 15638012073) (lf 1277980)) (node (lf 50031738724379) (lf 7084401006900703232156) (lf 2056315) (lf 50031738724379)) (node (lf 29139809902627) (lf 181426532859980) (lf 3490065) (lf 29139809902627)) (node (lf 130303739125901) (lf 68725718605853) (lf 3457353) (lf 130303739125901))) (node (node (lf 5435957257) (lf 12886376616) (lf 8389501005) (lf 105564659515436)) (node (lf 103914386186389) (lf 4228341791) (lf 1711436586065690684) (lf 103914386186389)) (node (lf 125905692565667) (lf 1062963875027648652) (lf 3522847) (lf 125905692565667)) (node (lf 12819243183) (lf 14967062686) (lf 3277151) (lf 12819243183)))) (node (node (node (lf 2483134469) (lf 3288670225) (lf 13134568226422340206660) (lf 3441009)) (node (lf 1946329093) (lf 68723570860085) (lf 7449976937) (lf 116561118134336)) (node (lf 35736342749213) (lf 55530505183301) (lf 3162371) (lf 35736342749213)) (node (lf 57727112241189) (lf 12544182333624451366932) (lf 3391797) (lf 57727112241189))) (node (node (lf 4899086345) (lf 12550840499) (lf 7047258185) (lf 3359103)) (node (lf 2080563219) (lf 139100906021045) (lf 1666398938913718322) (lf 2064508)) (node (lf 1335331) (lf 125908377182341) (lf 3178761) (lf 1335331)) (node (lf 10994736874783114616866) (lf 14564368585) (lf 3408193) (lf 10994736874783114616866))) (node (node (lf 112711552966797) (lf 12148056213) (lf 7449960491) (lf 94569274638376)) (node (lf 102815008792731) (lf 1564735) (lf 8389615675) (lf 102815008792731)) (node (lf 24741763391493) (lf 5436448837) (lf 3424537) (lf 24741763391493)) (node (lf 6936768500368374268044) (lf 68725987057741) (lf 3244363) (lf 6936768500368374268044))) (node (node (lf 14026940557) (lf 94905178124558541550665754) (lf 68726792429613) (lf 123156845821996)) (node (lf 846764701413179532) (lf 106115691405471) (lf 140754468946156) (lf 846764701413179532)) (node (lf 99517145063557) (lf 53331750363153) (lf 3227943) (lf 99517145063557)) (node (lf 12819226791) (lf 12986944728738332016672) (lf 3408225) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 97318390276241) (lf 13134568226422339960868) (lf 3359091)) (node (lf 5704425477) (lf 68723839311925) (lf 7449747505) (lf 138551351017536)) (node (lf 2214830097) (lf 55531042086981) (lf 3260675) (lf 2214830097)) (node (lf 10920940892388331929636) (lf 118761551708356) (lf 3522869) (lf 10920940892388331929636))) (node (node (lf 109962438189188) (lf 12550824083) (lf 1621353596925313064) (lf 3539327)) (node (lf 1261025489326342152) (lf 106115557138605) (lf 1859795) (lf 1261025489326342152)) (node (lf 6644129827) (lf 1630279) (lf 3162383) (lf 6644129827)) (node (lf 129205167038635) (lf 6241869851) (lf 3522881) (lf 129205167038635))) (node (node (lf 1433745) (lf 170428463464486) (lf 1941613) (lf 109962437656616)) (node (lf 981886983952621714) (lf 4362592303) (lf 8255266875) (lf 981886983952621714)) (node (lf 55528088969221) (lf 5167947789) (lf 3195163) (lf 55528088969221)) (node (lf 1433647) (lf 51132995575837) (lf 3539277) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 9224227824150620029098) (lf 139104127639725) (lf 105565196386356)) (node (lf 2080595991) (lf 1441187619047702560) (lf 140754468831420) (lf 2080595991)) (node (lf 125906229502117) (lf 114912656949392) (lf 3408169) (lf 125906229502117)) (node (lf 26941189365801) (lf 1153045214564843680) (lf 3539297) (lf 26941189365801))))) (node (node (node (node (lf 141839281831940) (lf 26941055115281) (lf 1594332548917125154) (lf 3457381)) (node (lf 10403094675) (lf 1548349) (lf 1067481769849749676) (lf 125356405981236)) (node (lf 86441664369572614550798358) (lf 12953575585) (lf 210014908956734) (lf 86441664369572614550798358)) (node (lf 3154452519) (lf 14295916691) (lf 3244331) (lf 3154452519))) (node (node (lf 13221798021) (lf 3959857203) (lf 1062977070777794724) (lf 3219847)) (node (lf 117108525670547) (lf 68723570810925) (lf 1657384043480219696) (lf 138551887888456)) (node (lf 6509830161) (lf 11953940561512800755716) (lf 3416479) (lf 6509830161)) (node (lf 11879653543) (lf 1777753) (lf 3506487) (lf 11879653543))) (node (node (lf 42334217805837) (lf 1387141674136125476) (lf 1908905) (lf 105563585773596)) (node (lf 1269787) (lf 139100905971885) (lf 2105561) (lf 1269787)) (node (lf 8338730055520019054755) (lf 99135754527527676485861384) (lf 3326223) (lf 8338730055520019054755)) (node (lf 90673421238059478307651620) (lf 68725987057755) (lf 3375433) (lf 90673421238059478307651620))) (node (node (lf 5435957261) (lf 1581237) (lf 8389501029) (lf 138549740404776)) (node (lf 85837127663781805736230924) (lf 4228341791) (lf 16846119099) (lf 85837127663781805736230924)) (node (lf 99517145063587) (lf 15906480325) (lf 3490077) (lf 99517145063587)) (node (lf 7449468967) (lf 6510338139) (lf 3539285) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 3288702993) (lf 15772442787) (lf 3285391)) (node (lf 5704425491) (lf 68723839311931) (lf 909359) (lf 116560715481146)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 141304224555201) (lf 14966579355)) (node (lf 95668787273890) (lf 51132995624981) (lf 3440941) (lf 95668787273890))) (node (node (lf 2751537157) (lf 417827) (lf 130857454583974) (lf 3441021)) (node (lf 954862087049461892) (lf 139101174472891) (lf 811091) (lf 138552693194836)) (node (lf 106113677893777) (lf 125907571875973) (lf 3522821) (lf 106113677893777)) (node (lf 32438613270563) (lf 6510288969) (lf 3440955) (lf 32438613270563))) (node (node (lf 95118293082253) (lf 1387141674136010772) (lf 7449976939) (lf 123155772080156)) (node (lf 50029859659795) (lf 9298023808194401697964) (lf 1024123) (lf 50029859659795)) (node (lf 55528088969251) (lf 1925325) (lf 3490067) (lf 55528088969251)) (node (lf 130304007577765) (lf 53332555767885) (lf 3490121) (lf 130304007577765))) (node (node (lf 3288604689) (lf 1531963) (lf 8389500973) (lf 109962706092076)) (node (lf 846764701413228692) (lf 516143) (lf 1711436586065559612) (lf 846764701413228692)) (node (lf 125906229436579) (lf 1712209) (lf 3178785) (lf 125906229436579)) (node (lf 16040468655) (lf 1843297) (lf 3318163) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 4362477585) (lf 13134568226422340206628) (lf 3457393)) (node (lf 3557007381) (lf 33539064438813) (lf 7449976913) (lf 1572928)) (node (lf 4362346527) (lf 55531042054213) (lf 3195139) (lf 4362346527)) (node (lf 57727112241161) (lf 12544200349672429617172) (lf 3424565) (lf 57727112241161))) (node (node (lf 4899282953) (lf 12148170915) (lf 7047258153) (lf 3383707)) (node (lf 1543675913) (lf 103916399599773) (lf 2056419) (lf 125359358771296)) (node (lf 2617548835) (lf 954875284611965060) (lf 3211529) (lf 2617548835)) (node (lf 10994736881380318601250) (lf 15101272265) (lf 3440961) (lf 10994736881380318601250))) (node (node (lf 253969) (lf 846776247694688404) (lf 16040960235) (lf 98967321215016)) (node (lf 102814874558611) (lf 4362592315) (lf 1007723) (lf 102814874558611)) (node (lf 55528357437477) (lf 6241787981) (lf 3473689) (lf 55528357437477)) (node (lf 8707709976289488486540) (lf 53332555702301) (lf 3260747) (lf 8707709976289488486540))) (node (node (lf 11879456905) (lf 94905178124557991190806554) (lf 59930162339885) (lf 125355869110316)) (node (lf 2214846487) (lf 105565935485086) (lf 1153060609606910140) (lf 2214846487)) (node (lf 125906229469349) (lf 5436416017) (lf 3260711) (lf 125906229469349)) (node (lf 16040452263) (lf 12986944727638820388896) (lf 3440993) (lf 16040452263)))) (node (node (node (lf 11074117765) (lf 106114751766673) (lf 1062977070778040516) (lf 3424627)) (node (lf 5704687637) (lf 35738221912093) (lf 1657385143260479568) (lf 116561655005256)) (node (lf 4362346525) (lf 46734412128261) (lf 3285391) (lf 4362346525)) (node (lf 10920940888539839889416) (lf 118761551708308) (lf 3359031) (lf 10920940888539839889416))) (node (node (lf 1155085) (lf 1482805) (lf 1908965) (lf 92369446043676)) (node (lf 1261056276323024916) (lf 106115557073053) (lf 1859763) (lf 1261056276323024916)) (node (lf 11208532131) (lf 2670663) (lf 3211535) (lf 11208532131)) (node (lf 102816082649251) (lf 6376087579) (lf 3547567) (lf 102816082649251))) (node (node (lf 1433759) (lf 170428463464470) (lf 7315742821) (lf 116559507521576)) (node (lf 1286173) (lf 532543) (lf 16980599019) (lf 1286173)) (node (lf 55528894341157) (lf 7315628109) (lf 3244315) (lf 55528894341157)) (node (lf 3288719399) (lf 68725718556701) (lf 3375445) (lf 3288719399))) (node (node (lf 1204243) (lf 9224227824150620029082) (lf 139104127590605) (lf 109963242962996)) (node (lf 6375596059) (lf 11806208975238779502624) (lf 8255299679) (lf 6375596059)) (node (lf 125905692565637) (lf 123159329734800) (lf 3424553) (lf 125905692565637)) (node (lf 35737416622121) (lf 1153045214162190496) (lf 3342691) (lf 35737416622121))))) (node (node (node (node (lf 1335429) (lf 3288703017) (lf 1876195) (lf 3506533)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 1135037413930401964) (lf 138550545711156)) (node (lf 10805829783) (lf 17248559295) (lf 210014103650366) (lf 10805829783)) (node (lf 1324083581899038754) (lf 14698569875) (lf 3309867) (lf 1324083581899038754))) (node (node (lf 1122313) (lf 3557187619) (lf 130857454813382) (lf 3375485)) (node (lf 99516339626117) (lf 68723570810909) (lf 1007715) (lf 1736788)) (node (lf 6510092321) (lf 117111747322053) (lf 3449251) (lf 6510092321)) (node (lf 8560081976655523119240) (lf 53332287332425) (lf 3522871) (lf 8560081976655523119240))) (node (node (lf 9887797112474236461060) (lf 1387141674136125460) (lf 15638241481) (lf 109961632350236)) (node (lf 32437673631771) (lf 139100905971869) (lf 1908953) (lf 32437673631771)) (node (lf 1351717) (lf 8560262142083443753096) (lf 3440913) (lf 1351717)) (node (lf 90673421238059478307602444) (lf 68725718605909) (lf 3408201) (lf 90673421238059478307602444))) (node (node (lf 2214731785) (lf 1482921) (lf 7315693645) (lf 98967589650476)) (node (lf 88521223397525) (lf 516155) (lf 2072701) (lf 88521223397525)) (node (lf 125905424130211) (lf 13758931085) (lf 3522845) (lf 125905424130211)) (node (lf 11879702699) (lf 6510338079) (lf 3277149) (lf 11879702699)))) (node (node (node (lf 872488965) (lf 35737416572945) (lf 1876069) (lf 3375473)) (node (lf 29139004465171) (lf 33539064504365) (lf 7449960495) (lf 1523770)) (node (lf 1318945) (lf 1613893) (lf 17248821441) (lf 1318945)) (node (lf 1384489) (lf 51132995510293) (lf 3457325) (lf 1384489))) (node (node (lf 4899020805) (lf 417811) (lf 130857051930790) (lf 3473789)) (node (lf 188435) (lf 103916399665325) (lf 811059) (lf 1835104)) (node (lf 123708011454621) (lf 125908377247941) (lf 3547567) (lf 123708011454621)) (node (lf 58826892337187) (lf 123709622493385) (lf 3350935) (lf 58826892337187))) (node (node (lf 95118293049477) (lf 12685058213) (lf 7315742763) (lf 125354795368476)) (node (lf 10404368998033204142098) (lf 9298023808194401632412) (lf 8389615723) (lf 10404368998033204142098)) (node (lf 55528894275619) (lf 15705260236) (lf 3375385) (lf 55528894275619)) (node (lf 130304812884133) (lf 68725987057749) (lf 3539273) (lf 130304812884133))) (node (node (lf 82209907429036952849055752) (lf 94902964506261946789871642) (lf 7315497005) (lf 116559775957036)) (node (lf 846764701413228684) (lf 516127) (lf 14020088513050138345532) (lf 846764701413228684)) (node (lf 95119098552453) (lf 6510223437) (lf 3178789) (lf 95119098552453)) (node (lf 12819226795) (lf 53332690051153) (lf 3342687) (lf 12819226795)))) (node (node (node (lf 4630814725) (lf 97318524526761) (lf 13134550210374361710628) (lf 3482023)) (node (lf 5704491029) (lf 35738221977645) (lf 7449976881) (lf 123158187999296)) (node (lf 6509830175) (lf 46734143692805) (lf 3227907) (lf 6509830175)) (node (lf 26940786647049) (lf 119311307530437) (lf 3473717) (lf 26940786647049))) (node (node (lf 9740205152083120300036) (lf 12148170899) (lf 57731139051561) (lf 3408255)) (node (lf 2214764553) (lf 139100906021037) (lf 2056403) (lf 138553498501216)) (node (lf 2885984291) (lf 1026932878649892996) (lf 3178765) (lf 2885984291)) (node (lf 102816082665643) (lf 1794139) (lf 3473729) (lf 102816082665643))) (node (node (lf 148437157003280) (lf 3422871575) (lf 15906726059) (lf 102265856147496)) (node (lf 120409073885339) (lf 35738356244511) (lf 1007707) (lf 120409073885339)) (node (lf 29139809902597) (lf 7315529805) (lf 3490073) (lf 29139809902597)) (node (lf 8707709974640019669132) (lf 68725987057693) (lf 3293515) (lf 8707709974640019669132))) (node (node (lf 11879587985) (lf 105015911211163) (lf 139104127639781) (lf 138550008840236)) (node (lf 4228128799) (lf 1581121) (lf 140754468946108) (lf 4228128799)) (node (lf 125905424130181) (lf 6510223377) (lf 3309863) (lf 125905424130181)) (node (lf 16040583343) (lf 1013431976446263456) (lf 3490145) (lf 16040583343)))) (node (node (node (lf 13221601413) (lf 864788446912512144) (lf 1062977070778040484) (lf 3252619)) (node (lf 29139004465157) (lf 68723839311917) (lf 1657385143260479536) (lf 1638472)) (node (lf 6509830173) (lf 55530505150469) (lf 3293443) (lf 6509830173)) (node (lf 10920940892388331929608) (lf 972894631594852500) (lf 3408183) (lf 10920940892388331929608))) (node (node (lf 24740957921293) (lf 33538661834789) (lf 15638241481) (lf 94568469331996)) (node (lf 1261056275651919880) (lf 139101174472877) (lf 1728691) (lf 1261056275651919880)) (node (lf 11476967587) (lf 1638599) (lf 3244303) (lf 11476967587)) (node (lf 129205167022243) (lf 8255135771) (lf 3178821) (lf 129205167022243))) (node (node (lf 11678236816) (lf 170427658059798) (lf 8389501035) (lf 1376296)) (node (lf 51129237020685) (lf 4362592303) (lf 16980599003) (lf 51129237020685)) (node (lf 55528894275589) (lf 100344827939109294114897932) (lf 3277083) (lf 55528894275589)) (node (lf 7449485359) (lf 105180088500219139439820828) (lf 3391829) (lf 7449485359))) (node (node (lf 1543675923) (lf 9224227824150619963546) (lf 139104127590573) (lf 116560312827956)) (node (lf 4228112407) (lf 1441187619047604256) (lf 7449862207) (lf 4228112407)) (node (lf 125906229436549) (lf 6107603027) (lf 3457321) (lf 125906229436549)) (node (lf 3288719401) (lf 1859683) (lf 3375461) (lf 3288719401))))) (node (node (node (node (lf 1335443) (lf 35737416605713) (lf 15369789603) (lf 3539301)) (node (lf 1220629) (lf 35738222026797) (lf 1957999) (lf 105565599039546)) (node (lf 12819112095) (lf 12953559201) (lf 17249050849) (lf 12819112095)) (node (lf 96218610196643) (lf 119860996235410) (lf 3326251) (lf 96218610196643))) (node (node (lf 1140924421) (lf 3557187603) (lf 130857454813350) (lf 3391869)) (node (lf 117108525670533) (lf 106115557187757) (lf 1007699) (lf 123159530176596)) (node (lf 87046201075363972919820304) (lf 125907840344261) (lf 3482023) (lf 87046201075363972919820304)) (node (lf 32438747504683) (lf 6510288981) (lf 3359035) (lf 32438747504683))) (node (node (lf 9887797121271134789636) (lf 1387137825643986964) (lf 15638241449) (lf 116558702215196)) (node (lf 32437539397651) (lf 139100905906333) (lf 17181769944) (lf 32437539397651)) (node (lf 24741763391523) (lf 745549) (lf 3457297) (lf 24741763391523)) (node (lf 97318390292621) (lf 51133398294557) (lf 3424585) (lf 97318390292621))) (node (node (lf 3288473609) (lf 1581225) (lf 7315693613) (lf 102266124582956)) (node (lf 88521223397517) (lf 4228341807) (lf 1711436586065690716) (lf 88521223397517)) (node (lf 99517413499043) (lf 15906480269) (lf 3440927) (lf 99517413499043)) (node (lf 11879702695) (lf 1576312652513886238) (lf 3211615) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 4362477609) (lf 57731139018789) (lf 3408241)) (node (lf 46732801122323) (lf 33539064504349) (lf 16040935598) (lf 109964048269376)) (node (lf 2214846493) (lf 46734412161093) (lf 141304157438144) (lf 2214846493)) (node (lf 22542605918217) (lf 12544200349672429731860) (lf 3375413) (lf 22542605918217))) (node (node (lf 2751602697) (lf 3959840803) (lf 1908841) (lf 3539325)) (node (lf 253975) (lf 103916399665309) (lf 679987) (lf 1867876)) (node (lf 1008911880453079184) (lf 117111747289221) (lf 3383707) (lf 1008911880453079184)) (node (lf 58827831877675) (lf 15101272277) (lf 3375425) (lf 58827831877675))) (node (node (lf 112710479093893) (lf 12685058197) (lf 7449960547) (lf 138548935098396)) (node (lf 10404369013426501148690) (lf 9298023808193998979228) (lf 8389615707) (lf 10404369013426501148690)) (node (lf 29140078370853) (lf 1679437) (lf 3408153) (lf 29140078370853)) (node (lf 130303739076749) (lf 53332555767837) (lf 3195211) (lf 130303739076749))) (node (node (lf 10805715085) (lf 94905178124558541550665770) (lf 68726792429645) (lf 1409068)) (node (lf 846763051944411276) (lf 106115691405487) (lf 141304224653501) (lf 846763051944411276)) (node (lf 125905692598437) (lf 6510223433) (lf 3211559) (lf 125905692598437)) (node (lf 16040452267) (lf 12986944728738600517664) (lf 3375457) (lf 16040452267)))) (node (node (node (lf 78582687194285503361908741) (lf 106114751783085) (lf 13134568224772871192612) (lf 3539313)) (node (lf 3556941829) (lf 35738221977629) (lf 7449944113) (lf 125357211287616)) (node (lf 53330676293663) (lf 55530236715013) (lf 3252619) (lf 53330676293663)) (node (lf 10920688686960707141640) (lf 117112149942421) (lf 3506485) (lf 10920688686960707141640))) (node (node (lf 109960827576452) (lf 12550824099) (lf 7047028777) (lf 3441023)) (node (lf 5972959241) (lf 139100906021021) (lf 2056371) (lf 138553766936676)) (node (lf 2886000675) (lf 1026937276696404100) (lf 3244301) (lf 2886000675)) (node (lf 102815948431523) (lf 6376104027) (lf 3506497) (lf 102815948431523))) (node (node (lf 1302673) (lf 4228177943) (lf 9224444023324234498218) (lf 105564391079976)) (node (lf 981871590655615122) (lf 4362592315) (lf 1007675) (lf 981871590655615122)) (node (lf 55528894308389) (lf 6241755205) (lf 3522841) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 68725718556749) (lf 3342667) (lf 8707709976289488437388))) (node (node (lf 14027202705) (lf 7010609527555859234970) (lf 130307900350637) (lf 102266661453876)) (node (lf 6375612447) (lf 1441187619047702576) (lf 139105000063164) (lf 6375612447)) (node (lf 99517413499013) (lf 123159329734856) (lf 3375401) (lf 99517413499013)) (node (lf 1450033) (lf 1153045214564909216) (lf 3514795) (lf 1450033)))) (node (node (node (lf 11074183301) (lf 1466419) (lf 1044961022799544484) (lf 3449251)) (node (lf 46732801187861) (lf 68723839311901) (lf 1657385143260282928) (lf 123158724870216)) (node (lf 53330676293661) (lf 55531042021381) (lf 3326211) (lf 53330676293661)) (node (lf 10920940892388331913224) (lf 117112082825364) (lf 3424567) (lf 10920940892388331913224))) (node (node (lf 24740957888517) (lf 33538661720085) (lf 15638241449) (lf 98966515908636)) (node (lf 1261056276323024904) (lf 139101174472861) (lf 137454121795762) (lf 1261056276323024904)) (node (lf 15235063971) (lf 1646665) (lf 3260687) (lf 15235063971)) (node (lf 1417261) (lf 14967070875) (lf 3227973) (lf 1417261))) (node (node (lf 1187857) (lf 170428463366166) (lf 68726792478821) (lf 123156577386536)) (node (lf 85835946946058649289785356) (lf 4362592287) (lf 16980598971) (lf 85835946946058649289785356)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 3326235) (lf 88255274378863047984037892)) (node (lf 3154468903) (lf 105181121531399715726917660) (lf 3424597) (lf 3154468903))) (node (node (lf 1812127763) (lf 9224218816401005428890) (lf 130307497500845) (lf 1474612)) (node (lf 6375596055) (lf 1441187618913386528) (lf 210014909087838) (lf 6375596055)) (node (lf 1368103) (lf 5704933395) (lf 3522857) (lf 1368103)) (node (lf 4362477615) (lf 7181475939) (lf 3391845) (lf 4362477615))))))
set_option maxRecDepth 524288 in
private def p2376014 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d74060462385f216bc2d986cf0aa202ec060802b006600bc34486218c3608a43c4861f8302096230ec4670945186e114818304b11856159804b03a1184e25a839a8c1706dc3dc834c8c1308842e382450bef1aec2ce456d847215b22ecc225044e145a10dc21b03a60d941cf421b86c60e7a10bc2a7042e086c2ec45eb88c619822ecc2ef00ba034413b45d5846e09fa2e5c4bd073d172631d81570c99171e110825a8b77088412c456d846e00220afc5110a2e15b42e8846f02bd16b61d587368b5307d43bb451f8b5a147a2afc5ad0abd0d262f5834880ab17ac02a40038bd6000a28cc60b0a3115fe30e86088ae318742b845638c46158a289c6230a2514ae310852a820716ec08140178b76005a2b4c5bb0afd12c630f84b08acf187c2e3454b8c5216a2040c5f7010114e62fb85388a9317dc2e5453d8c2a14f22a3c6150c25151630a85c88963186c258435d8bb20d721a4c5d50691040e2b481028a83159c08140818a960202036c54500d914f62a3806c8a73152403640558a820152295c53900a9147629e8054802f14ac00b40038a3a000a28cc5190005147e28f80028eef114c2474737886e1dda396c2290e5909f613e80548e1b0f6c39b4633844e08940aa85168a27144c00145a78c66169a03ac0750e191ef625684128c3312b412345fb8c661862201c0030806147c2d685fa8f7706dc13c47b989c209e228ac0cd000614542ad458784ea0742178c1b106920bc42c347858f0a09123dbc6dd049505060a084be8ad715ac02a47b5890e10b22b5c5390c4215aa39bc2a5013e1cda29fc4cb09d509f6305853e84ef09f425b82768f67055c33947b1848e15f40cc442388b2108a2c9c4cb0b251ebe0ad814f0cc11b8e11086e28e6f09142c9c5930e6e13aa3d6c161036e07423d5c1b702851ea626585028a23188428880028b7f18742df47a783b609623d2c1db09391e8e05680bc8f4309143cfc6eb071d175e2eb83488f3b0e9c04d86ee8ddb08c415682528b230e9c04d83cd01821bb42c8479b8eba0bfa377c0c10dde09123ccc223050a09123cbc22104b91e561d683a08f270dc41a0471185221c423c8c4bd04a51e3e2f983f28c07180c209478d894e0e3a3c5c2210e9d1e2605780ad0d951b6e0ab87228bbb0a4436d45918b2217743c3c2470f0b12bc1c7470b8ea215f6385857c8e1f086c10b805c8c071c3c301476987561da22abc46309d1154630f85508a5b14b42ab453b8a76015206cc10b01b11e0e22084c68f0301440ea45278a4e15f23bfc35f09f11b36366819e8af7187c2bd477d8de20fca3bdc19f05fa1b36366857a8ef30a243bc45d18ba20d223bcc11b05f11dde092820f0066067c060857d0c2a154a3bac4190ee717fc2bc4771862610c420c476f874e049405d476d882a12ac1c84769823a1da23b5c3a90ed300cc0604767857a142427c4765810e03c23b1c09b0721108619684208ec305440cf475f850e0bda2e9c5e50a370d2428d85d28aab17dc2aa475d8d9a15423adc28d04461b8a3acc43706de0d023abc6d505ed1d5620984a509d118c625486308ea7121c21d84268df7049437d84e88ea3026c125474f8546090a3a6c381073d1d2e2028329087a107a3a4c1750662107a3a3c2db05ed1d1636e873a8e870c941cc474184460a14121473f84261cf61ba84a28e77132c27447398dba13a239bc61f0c5507be229848f03ea07bc13c473581360ea412284af07211cce26b826e8e6312a4281472f894a12a420a86c78d8e090a2efc61f0bbd1cb6172825a8e3f12a427545cf8652106a2b1c5cf069114a629485628a4306dc13f42f18a42175a177c2ef05e1041e13d827f020e1c7a395c32907411ca625c839a8e4f0afc27a47258dd60e42391c221048d1c8614a82990ce91c7e0f6805c8e3b180c293859504951c6e202841a8e33059c12945618c52158238bc36309e11c5617f82418b6208841204713899611c4274471189a213aa387c6150c590696194841e830f058410a818703490bc6178805c8e1b07a4083805c8e17149c2ca45658a5a15922c6c6150b1917fe31485fe8ab3188c2ac45898c521622384c47d09e51c1e35d85b08b03188c2c046018c3e1802382c6790a121a122b9c60b0ae518c631882f68e0710ec26347018df217ba2cdc0bb0b3618cc2a646ff80aa0d2429d86230b9d14be297859a872b12e41ca841e8a5f14bc2d782f88dfb137c27a46fb8daa0bfa378c5b70beb17dc2fa460d8df21832318c5010de218c22d2c52d0b491be631986308a47046c17f42418a46164412046f78c6e167e30f859e8deb0e0425f46f3824a0bf2378c6330b5d166629685988ddf1644376c6290a9d1bae2f085968dd30f6c27546198c3212c2298c055006a14e431085308dcf02a412945c18b82150e02a85210a851b96025805c8dc7053c12146e18546056c12146df82ae090a276c22309da091436ec5250c55178629485e08db7088c12246d7824a1b5a36cc6d505f11b5e17c84eb0dab16c4313c6290c4d1b4e1c284be8da316bc367c6330b351b3630f85b28d97000c02a85130c4614ea28bc0030a2b145c28a46c988261b1e2ca86c58c2a180a361c221048916e629685b88d8318a42ee46bf80060d2428a861d0ba1149629285928d7b134427446bb8c5216421e9c36d07a60fca35cc3290731) (q (ReplayFast.packedGroup 6 0x53c102827107c20714061803b01da151401e853d0a2915163a9864c8a7b0e9c08e870489b3026c00b875b048e0a0c0ab84f909ea19cc260c4db09ba11ec1a643e18866106418f8687005e08440cf43d98ad217321e3c2bd0ece170427a438d89ba0d321bdc481068f11e41a6400b801603020d5c3cb07e504d60c1848b04b202de37b85008003013c00040b58d7616c43a3404f85ea006611d8268802f026c122400180021ac2005c5450aa5000600580190d1a005c28382c7037e013c169859d0b421b3c2cf854b0d82149c2d7863703560b4c26b85010a061ddc26b82d3041e122c24482fd02260484295805504fa16f42c285e907ce08a41a383b7077609cc0d88001030204d40cb8199006602dc05a843306460e4a0d5c7770d4d013e16982290a0e135c3968259015e05fc0c186a5009e1ddc356404f8b5e16cc2da85b70df215442b385470bea140428184870c3a04941f1804f09ee12cc1c6842708821a72027c45908fa083c24486af0866128c39f804986da1bfa00bc2f5002d006e2288003800616140d840198c86002a00bc61b058609a2005c01703561a34169800b0cda199416280a501e20124027801b0032007412984b709ea141c26184c10ce20dec3c78345024a1efa005c00b05a61a7c2d786f90b4e1b3c14380db0e5a02b4057815083570f641f086410cce1a2c08d81ab012a187c1e3862287c3005c00583e10cde0b4c283878f0b5e1b3c37c85a707b21cb405680af02a21da435243e1802e002c33782d30d3e16bc37c85a70d9e0f6426b872d0a0602b405783e102a213640d586a489b30fdc263844107b2136435283a70c5113661ec86a70c9613643144017802e1a3417a853d058a09a229ec2d30a7a141c3af453d85a613d427c84c909b6137429e86cf0b3e16bc31b850307c20d341af83f90f1d14f616982290e5a096405680af030614f433747bf8cd616cc2db85510ace17d41c6453d8d3e16bc2da86f90a7a140a1c6c3a7006610dc1b7876b06860e341f9475f8f1e16bc2da86cf0df20b4c11484d70e5a096428180ad015e060c337853d89ae036c100875f01860eec07680cd007615742ac827d0bce00bc090853d06ea0f9a3c7c69f0ce21dde092820f05f91dce0198437041e1dc43b9819e8ebf080414382f704e2152c2d8469f84021d7a343c2e504521a7c39646438d0e0e8c3bb86b10c8619dc16184c30c35190e261878f0c8618fa3c7c2d30452046c3bc85af0b661b3c2a883a30e091dde0df868b0cfa1aac323822905a60b0c144811b0ef2186c2d785b70a0e1b3c2d386f90bea1a9c1e984d70e660964138850103c211440c082f181920bc2343c6a50d1a1924169809502361de42d985510ed61a1c358876982360b4c3bc85b30aa208a42d786cf0a0e1c143aec3a70d591c1604a80c1017600ac017869f862a0962343c2f5098e09a432184410d45190e161861a8c4300cc1d587588c3713d427c85c189b613742bbc4810699005e32e866f002e1a940d58340862b060c18a451585ca0a4c11486cf0b4e1be430d82710a0609f406485e907cd0b86170861a86831a4c136c2630cfd06ae1ec83a30c92080404a811b05fe16bc2d98551018202ec34682d30681054611484d70e6609c428181ab07761452016c55b0199005e352802d02a209b400b83a9074e15dc2e086990a1a1ad22e0c5090a0e1a522bbc7830b8109b632982630cad054633282630cd1005e00b8151052609b200bc577002d17160d386ca8aef1e0c382837104c61a621b8c5090d250d06017802b0c410c560c08788802f054400b826d8c7e098c32141518d0e098c33b4017802e1a641318684802f005c04a85090a0e1a3c34a83cf023a1da41b785510f1d005e04a84c70b8200cc1b8811d021e04643ae83fb002e02f42a686cf0e59005e1b5842f02a20b9400b41f9894615ec3084151806615dc2e1877706860c543c4818303f2067200bc033012a1b3c2d3861b06760d042e685c50ad21b043bb826d007e0c540a8801686e3170401984c7085e0254060854d0a9e154c2a886cf0b4e1b0429385f30d3e1d741e783f307260dc418a87770e5a1e24170826c8eef06040a3819a8d3f025401980c10aa615142a686cf085e0fec1b58343062a1cb40198527015e1a7c1708257033a066c10181470f111a7e30d869e8ebb1a0413186948d3f15141a0833b040600f429e45c18d1e098c33d433b8b820cea016c6a507b200b4324865d0c3f19bc26cc20102360bfc2da8547074e0ea426c86b1074e1104263861d8a0e1ab226cc6a30d3e141c1fd84c70e060dac217861d0d410f6626c863d050e1902016c02d0c92197433783c785b6025408d820105fe16cc2a880bb018200bc01585b10d8216242d786cf078e08ac30f43c7815a080404a833f0f12145c28881830b7a0964257838f07220f641e383230ba2054c0d484610385188636786208e6f141c3c1402d805a18f4320863b0c8a080414382d300660bdc2d9857b086e067c0a281530c9a1a2621d84050cab107c20e8363066500b601684d985120a6c333402d8c52194432a865904520b4c3bc8095023616bc2d885b30b4e1b042a880bb018200b4018826d077b06ac399426d815a0254114851f0f12069c136826f077a129c26c838f07b2175a314c0950236188e31182d30cce1a24100803305fe) (ReplayFast.packedGroup 6 0x24050864c8e270a7438948398c561c4a41bc7b30a760f94281475d8eba1a9240ec125103918b61d484350c5920a610782f6903b00cc1d580c083e3138c1a641ed83da07c40a146e7852609c230cc82904b916f63c684e68a230b04373441582ae089c044824687930f2440e432187320e6c18680870c321052071c5110b7a0c82067c0e30772033a046c14d02ba1764289808d048920d60ab8418906704ac094805c9063019c03484a28cef099433b482f88c61cea416c3cd074e005a415c18303021b2a414c18f01791c06281870107dd209e054839a8c1b18342804825878a1bfa26cc4a309b20d0a411c2c10f2302a43c8839a904308ac12e40b7885210940bf8487016e16ea40fc6270af1207626784ea903713ac274835b0786174240cc2db0b75205e2318418902b092c12180970bb11ef629d851d0a26176404482448f3f1ef4121471f894a139a00bc09b002e18bc31585990bbe1e1200bc09b0e3e13ac00b872f894e1e7a316c313095d13360ab84190e5e18b222ec45d099a13a2409c48b1023122437f480f8df21ea2215c4430855203622f873a8c670914319824a8e171c2c3f9480b87aa14fa404c73b05b61b62401c36f07e1166e2cd85c68fd7200c3e144998932012426985008de315ec2a880c1047e067a29ac14f033d14ae37883f080471524011841a808b14ac29a8044893f0bf43f5849e8667134c199480782de1522402c2dd03fe0bf2199c4d50dfd01261ba80488047008c19948038e0e09121d2c36f07491b7e11086de900310ec20d47ff89ba13d2333c3b10f050e961d283f28c37186c33347fd87661e0a304c09b0c1115f62be82028ff7055c10780b5844202d412144af813612ba3fcc501094e1d8a3cdc2210485154e086800089fb083c08d879a89430eac092820f00660dbc21b80c10aa615442a385b30be6128417e84fd07e11f6608e80ba8f371e6c3ec47f789ea137430f84f88feb141c27a47f3841e080a3f8c40508511b3636682fe8fdf12f41cd467785320a2c33b47ed8dd6091217dc2fb09461fae2a385b48f7705741234735846e1eea13dc23901a609ea392c6bb0d821cd2257c157095e12b42558725048d12be0ab84ae8fd3008419a40918056024406045e989521402230c4610bd11f9e0de8142845708ac11685128fcb0ca420f84b907391f8e27384cd099e175a3f0c5990e4518b6362862d09d11f7e23181570fbb13a436e8242861f0e941c98671061e1bfa3edc2910f7e1b7438841f3885210940c5c1f3031501fe138807f089b09bc138844d019a157c2eb47d9812a046c3b547d58582028412945fb874e0f343ea84e68a47083c291444f889e17ea3ebc4410cf51b5e1e686d68df7083c37d47d58c56177c1c9439186fe0e422f4c3ff0bd1114607980bc87c311441f042e3845202bc17147d38bfe1b0418f81590ed91f46106812105fd1f3e08a80af017d174e244850087bb174c1ee47cd81f209c23cec0a104e7029400441398bf604e413943d787ae11a4273476188021e720a3c1470a2e00ac3b04147828e06040cc47cb84b20c5412d47c9824214723e3c02b02b2067a3e2c45103611e663cc842685c70b8c12d475b8d3e1d6c23285628f87049417c47c185ae083c14282f68f7f088c00b47b385da0bac29d479d8296104a3ccc17f028a06623c7c199001e06722f2c3c107dd0d4e1a983510725146e16182c50c790f7e28d85e507bd1de6289856e85ab044c16a82f88bcf144c2f383e68ed3048c3b4456b81ea03dc28141278ad6049a3b4c02f04220dd429c42e989ae0f94174475f89ae0b9c24585008eb71a7c20c83190ac50006000865c8217042c1f4456185ea09a2169c487084d018e26b8125074e0b4c1148289012a0f3c3bc85af0b6216dc36785a70df215842fa82590e66140c28080e307a60fcc0f1845100c60dc22b9c4d705a608a417c85af0d9e169c37c872d04b21ccc13885030a0202b405781e3026e0eec06681850ae615723a9c09b0c830a143204741810602aa382c3f10932141234fc45b07fe104a338c37d07820e3a325c48908b61272174c2e90a05190e193843d08350da61b5836880b7016c02b821c8c1b183424e460585ae1de2257c4150c0e18142cc85e1048e12bc3b146418f321aec2d882d705f118a60a787b28c470b7416f851c8c3f11ec23a834c8bd3054c20945c1824a046c32545778aee13e22a5c6af02a619ba2a4c405087610722a2c425085207cc2474515850a083c28a453d87820f2c2eb45158e821aec2d882d705ed000600086b089b3159c308433b8136091c2cb85950aaa152429383a7068200cc21b876b03361d6408a818306750006000868c87c30334139437187c60f9437f4341805e048c0604203806610dc0cf4019818202ec0178788800300041a082e50031030e015819a80330dc4061801882a3080c01e81c481871a9426b8229078e13642c786f90a061b3c2dd81810e5a02bc05685010b2a163429385970aaa169c09a848901860a0c15f873304e20eec0a883e70bce17a42ac858104fa03340d88203005e00f40a7819f092207120a8c4d70a0608a413883bb0e5a02bc056853d0c7a03340a8855d005609f4091879c8187135c11484d90b1e1be436785bb02fe1cb405785010b2a1b142c685270b2e15542d384f909ea1164259866f051a))) (q (ReplayFast.packedGroup 6 0x1a643428209052a08dc05a814502861f540dd848e80b7102411b84df097e0adc26f823703de016a055c3b30679016e25a84f6807301cc32e80ab0d26061c02d82db007101de07e80ba80b31c1c36140578866056418f8816807302ac0398409007206dc159823700ae03dc0e8814303ce087202bc005056614840db8039006e01dc0c380ab046e016402b82f30e6a182c264834f027e017c20481cb028605fc231820f086607a42ce85a10d9e167c31385470b5e18dc273849d05fa192c24585030ad60edc37f41e98d4a118c219825904be083c306848b03d2204c29d8543078a08ac3f1881f0f1d07a607980ff101e0bf20c3c2b3000a14840db8039030e1aba0ecc7450dbd068e2ca85250d8a18ac3aa405b807206dc15981d50276016a09fc0f703a104c61d9821881ef03dc055c131006e001400381b7056600e410b81d102ce02aa098c2b3036e085c039803903a2059c0a2803703a6116403b8131021a04b441981d9027d058604d83cd074e139c317862b0b32177c3c3413f8eba19fc356865d0d4a026c2c8802b079a21242a7801881ef059c0b0826881cb18ac25686010825016e0b381b700720acc0e9821702c2016c0fb8037000a14840c3813f028a01dc20387350c16132c27080e5084e110419b8463069e10bc0d186790cfa1f5c16d87710c1a17f430386010df216e42b4862b0f520bf40cf84e701ee0edc03288128347088423187df05321a4434787710c0218441b484a2815702ac0784077800a148403b837b0d6101de1598039036e07540028521006e074c09f813b046e001c03b8441084e07ac1c384bf09c2123a03bc077056600e40db81d502c2198c0b38685000a14840c386b7006e1aac31686a281cb07ac2474077856606dc01c81d3042e137c11b827903d2133413f4039800a148415980510072182a039c1890f5500de01b8237036e0acc1d886e5096a09e425c803901ca04ec13f810900e6074c22085a9084d01ce1d8807503d20174039807703460866220834481cb0acc01b83b10dca12e411b81b7096a09e401c80e50e3a074410b826883470e5c07840e5836e08dc0b087ad0346050a01bc2b3000a14840db8237006e0ebc19084b504f200e425c80e4830f05a418181d481cb08dc0db827904fe04241f480e500ea07a41fa807700b903960db823703a6074409d8186806f0acc0028521006e182c39a84b306be08dc38e81b704ee12d406886e501ca0ddc349821904350d7e0b4847f0841086e35682db0de616c431386b10d5e118c2164219806e0acc39a81b704ee12d437280050a42182c06880e50d2601440fb87ad03db083c32e40e58e1e086c07284c3061500de1bb81b7056600e401b81f700ea07a410b835f0212017410c81ed03aa05140b484570d2a1a3c34c86970cae118c21881f984060dbc0fc4457856600e40db81ed03aa051401b807506be04240f4805d043207dc1bb82370e3a1ab43b285ac885b1cec0fac2990cfd07b600285210606116401b803900ea0d7c08481e900ba08640db821703ee0b441bb82370e3a1a4c0fa86f30b6a151c0f6836f0946102e3ba84310cc10d7e15980ec860711dc38a41f58d6a1acc32f86810d2a0a6442a41ed8d4607d432c4037807208dc0db82b3006e074c0e8813b027e07b40c341f58cf61a843478299041e21520f6c4b5098a1b920c3c1ef00f30cf42164039836e001429082b3046e0144025834d05de102c2ea84e102120bcc0f681f5039e115a01bc1b7000a1484159803902c21eb430a8051006e0d340c385d50212017201cc005007208dc38e81b7056609a418182ef0096074c1af807886ef001429082b309be0dec27b435f86be0dda38ec1670a211c5623f834c8dcb0014290823706421d0c1a6840b09c212fa203c1e9042e0bca190c1b7000a1484159823706421c540b4840703da0e64196834d08ee17540ea81090dc91c561908399036e0acc002833506c60d940e9807503d2085c07684cd82120bca190c1b7000a148415987350c1609dc26f861300a2034404380a907320c341b1832d0f02074c0a2816103ee1c3c38a84cd0cc61a8c34286b70eea1fcc2bc86bb0bfe0c82266c4cd0ca61964330829908621c7440b44cd899a1dd621984370d4113363ba85790fe619ec26686a08eeb1aec2ff88170d060a6412547158d1e1a6434b8657086a118c3ba82028b5b16b438a867b0942194a2d6c6630b5a1a8a38ac299024a1c5242bc09302361c5242ac2f70e0e1b7a429c2e504b1027604e85d88a430acc06a84e30ada148235cc3b10d71214604d838e8fa702643e947db879a1f6a41cc5251071213e1e68392909b1d14125484b824600bc05f48498d82189c2de45d589c217523dcc1b503a1115622a87b8908f1f0c407c80f0b5d205614c8814829305540a485168f5708dc20481610f550b4e0bf82d28fcf12e420d47d588161f5219dc2210675133614c84cc8c1708dc30547d5846e1f9a11ac2350fa921162028642908713840f84841837209fa297c52f0b75005e1d383cd0532005a3f8c5b305f9133623184cc887f0b1c23c84f8878f10fc3f8434b878e19b2011c405084a15141a58453004517ee18684590bf520fe2048189084d20f615980d301dd029618883170d7d028632680a501410bee092836f05f50aee32482bb0cdd20ee235873a8143) (q (ReplayFast.packedGroup 6 0x16dc2fa8125071d014e02983a7024a099410482fd02120e9432e4109824a0e9c2d98551017602bc2db85f506da14842d786f909be0e3c27b84590211045e3e5822b095220da029c08b0132099426f8125074e082417e85b30b6a16dc2a385f5008e0e2c27b845900a60dd439f849f07e2122427d865d0af61544017884b0866065c12a8181080612c2029c047074e049417e85b70bea0db429085af0df21b3c1ce4047874e049417e85b70bea0db429085b30b5e15ec1bf81170cba1be4367830f0665005e16d825906a6005c0298046874b04941a0820d03db15443f8405389ae014c09283a704260bf42d785b30df21544280848903da04e62d383c107960f3c04c808b071614f42e885170abe08bc0668138808f1a3409283a704260bf42d985b70aa215ec02381ed8682073e132865c808f137c27b823107960f3c04380990116099412981cf005e1da40cb80470302145c29b401784b20d4c1e083cb074a09940f685af0df2005a0f6c12503da0bf21d2c12507220bf42d786f90d9e0e921c8c68d079e0e44107826507db18ec32880390f39005e26b8016874b0f041e581250d1a137c27b8459073b0e7412d80af02110e762548016872309941e7868d09be08c427b8253041e073e31d86510072073c0bb883d001101a62d985b70aa217d403480c086ff084c1ba877d05f90d4e1bf8352871f0e9c1f985210b5e16c437c86c106690dfe13281ec86a704941d382fd0b5e16c42d985b70d9e1be4360857b0bea045c1f98375074e0fcc29083350132099432e822b061e14ea19ac3a70f1a0d4c00b430f8306065c059825e845708ac3e5400d801a011214dc4f509be186a12cc00f0cfd08f626f868c84331bfc2118670825f12242e8400f801e1a4a00bc5010bca140a007c00f002e1a9c09786ab05b6132c3e188470b5e16c41f186f90d76189c28081430a7e112c1ad85d1102a051422c84630a921aa20d5c3db066902d601580c0802f0b6c007801701361ad426582990d86163c29286f90b6618ac28082f7092a050a00bc00f002e1ac2007c00f0d49019e1be837f019900d604d86c2801f1ab416d80350506003a01ac09b0169009e18c8392801f04941d3809b004e18e42dc85990a5a169440282fd0ede03040338035047a003c1ce8258806b026c391402781360e9c09287530d1a00d4109837505fa16c42d985b50b6e1aec36085510a8e17d433880c106820fcc01880270796086422c849f094612242e8857f0bb210e4123814d081e0a6c28b4035824a0e9c0d58125074e026c35d86c10bd208f41f6859b015a02bc18785af0b6616dc36785510bea09640608133001e144c28f87890a66123401a853d07490c3e1d3809b0ce2049440285cf024a20141d3809b07220e3c1c985f9094e005429685010a06030424483e5061e14c21f6c20f02aa1bcc36887ca835716c42f881aa86db0f2c1b683f28213204c199810903fe0fb424f41ab900a0bf4290870507ca0ccc24c81aa8bd319c4123878709521cc41e585010bcb0f9440945e3810e1b0a2efc5b10d761e6a2eac48109ed173e1e583328723026c338812510a2045c2538390891b134c16d848d0a0218e42dc85a50f4e0bf2197c227065d108e3f085e287230e44280439d82661e221abc35706b610620edc30d028a108a0bec0130b8e01f4035416b86521d2c0b5839c811f023c3f6829a80d70bdc17c85bb00d6076c0be459388e22022088c2f705f20b6403581110119141641c86e0811b14ec28e808d0139045e1f2811687230bf41f981dd09310cbe04785928537023c1c84215842a1ee208fc11f05360be20f5c20f03d506e611c84be806f00dc15984bd096a0e041c1800904f20cbc0dc834c81af09e406b827e89ab0d8c24143d5823e0f5419a44758876101409d854508ea1522199c81306661402084c5050a06135440940d78212035a2d6c2390da516a619e80048b3f08e406988410699164e1bf87a08b2317a412c405980b20be2034c06907e50cd614f833488fb027c36143358db214fa00ec01d0669001621d80048317132c1eb8812827710a4212813b0315001620281f30852001409d8688885b11f42164377895212941bb451582ae145221ec2b50cc9062614a814f04820622082c43d020914ae15686748a430f8c2f2442d89be10b2279c6bb0d821e12266c6b100120a74247c1770cdd027604e824287df1c84342829d0cc9045e08b83ee804710ec011446d8dd6092a03fc7cd00fd115e15e8708808711b402181c485b30b640ff82f6885b0ad4279412f8d220a643554105880a0ca42e7874d0c3d01be07580ef020a01bc0974421865a0d320d1c1a30485101e35b862d0d550da6043836887eb10140b7841e87d3053c38543a1824a14ac17c43878f5e18a4328437b86521f9c35c43778d92090a197c0a7065e0e821b4c30d07410d7e15b86fc868b0e64010839a866f0e641cd87170fd10c86010801d01dd0bce2c9824284bb10cc209421b87621caa10cc4df09ed085e10982fe82fb04cc365409d813a092a0b5c16b02fa07de1c1800883d7118c09f41e9829e092a0f3c1790dd9072e11488528377053c15182210fb90626100829505ed061e0ab819a82870a6439d413f8e8e03f636a873a81ef08b4056825c816b08843f5405b881201cc0c48443084e099c132805b0cea) (ReplayFast.packedGroup 6 0x19942a187a908ee17b41a683b507cd014e181841c806b00d4357404582b619ba01ac045006a014c035c0150a0e1ff434e4053802a014c1d4809b06261c942ce85b105b6088430486c3011e02bc2cb85950bc21b14218876d02ba01aa022c0450cfd047e16287f48223099433f410d8d9e1be412f850102fe121c2154035808a00d435b8683019b0a6404d86c30a4a16cc31580cc806b1ac40fa84630e7618bc2cc80350cfd02d62ec87bd009e085a024c5b90b320442022c2650003000432e402186be008431d8651070e082442b402189be0ad427a4001802a008428387fd002a008428383890156000400a8021008a014c35081570ea214942d980530a0e083c3e088570d1a0d7c3224001802a008402280330752014c04d850709ca0e2400080490d1a088c2a986ee80930d7c21684fd07d218f2000c4e507121c2c27e814f070e17241af82c7053600040868752808b00540108507071202ac00a80210a0e011433d811f050602d43468289050e1914024866a82730d1c335411f841e1a843ba80150042141c1f582db0e8e16bc2d986cf0b4e1be42bd87c7023e1a3426b822905c6072c396850304e2060405683bb0bcd047e26f82b109e901163ba80450d5d01263fa8049087e0e3205ac2830df90116022828306260b6c01983a9002a008428384e50712083c37e868d000213e4086845905fa1dcc26c85af02b20dcc36786868093120427c404586260b6c01983a9041e0bdc2d885b30fa6159c1a18049008902ae055870280a70a1411e8507050613d2027c1130f91008601086b08093083c17b85b30af610cc3e385670b5e1b3c1d4803306260d0c24983730c621f2a022c4330b6217fc2d786cf06260dcc20884ad0f95008617a802104d20b6c042863b008a0a0c14e828b0ca21a3411883ed009e02d4029404585b60214022804908b211ac2a481790ca10126202843b099613a409f862504121b3c37c86510a0205e4243804f084e01243464045810a132c2f5866109d21894317862b0d9e169c37c85b90c02140417b82f90916125c1048213022601542ba8045009e1a340e5822900d309bc02bc1370309013e32883ed0dd901160a280530826106403d8401063e1b2a010c04f05b60114141829d05161a3402b82f504d2101421d84cb00d219bc0bc81e7083e00843248039046a0022050c17903ce08d41394057841e132c050868308c6015a050c4cb00d20284231811e814308c43268673007202843768177016a002208fc4cb041e015e219860d0912122c219820f023e0f5c27383c50ba2175c02b82fd022604842a14057886616bc2d886cf0bfe015c3b08517015a08b412d411f8c4a18bc36785b90ad20bf43e38113024208ac29d4045899601a410782f70b5e16c42d986cf0b4e1be4313857b0a0201bc1eb845d0e7613ac243849108b2118c1e281070d0619cc2e880450c9a00e405086ed028a05dc0cc819f00120604015807b0a2d02ae0558022821300e407880eb009a034c0044107887610143cc8548819b132c1eb82db0e8e0b6417c84eb08ba084c0898824816b034c41e80eb00a2012c08384e30133167c270834c808b0114346409588d604fa042c11b035501a614f85230daa01a2037c29d107501a614f86e880c70ac4295405380a6058c0b8800880a719440bb8167001101260bf81ca808f1b3c37c81cb05a6140200ac0150d590116114807f0e5900b6069806f107a021402884b5070a167a00ac0150129005e26985d2802b073c1d3812505b601a400b801505061f0c2d985b70aa217d404c8521008a1a34031802c808b0ac415682af0cea01143274015874e049416d8017028a005434684d700c6011c129821f019a014c2d785b30b6e1b3c2d386f90aa217d439682e10396140404c8521015a06040c780c100920fcc1c5844f0271012628c80490aba0f82029c2db0eed011e00a868d074e049416d8017010e1ddc2d785b30d9e15440e5818f0181005602383a705b6005c0a2823104a6021c1d28015021209ac3e186f303820e42023c0690d6100561d383a5024a011c0cb80c10de615342a786cf0df21b0405a8015072500b602982830f8616bc37c82e90b6615ec2d386cf09ae193c05a82c104521cb40e5867504e202b40c88147005901a6034809585ea0e2412c4069802e0e9c1e684cb028a099416d83d50dae01a4141828b0d1a08c4129808707da0e940cb8776808f0e9c1d28195032e1bca00bc2f50712005c16d82f50712003c33f82650cba047c17a8389001e19fc13283a7079a04941f984cb0e020f8c10786f3008e025200bc0170d61047e09283a70bde17e436786f90b7214b437980990169033617186f705d102d610681fb022d026604c80b4812b16c436085af0df20e9c1d2833480d3132c14e86d6802f1ab412c801705621a3403180538a360ac434682d709ae0a0c09283a705f216bc2db86cf0b4e1be42fa82e90a021484114872d039602b4399827103c604dc0d780cd0ab615742af851704fa14f404c8068808b0f3c04a8125074e014a00bc259002e0b6c09283a7008a02541e78053823e01a40cb404580a61a3409283a7050e0be42db85f50a42135c2d786f90a020ba43af836d0912011440883a50ae501161d38125050e0be42db85f506da08242d885890b5e026409c837f07e6011424981c4832f)))) (q (q (ReplayFast.packedGroup 6 0x1d42518419004a0dac186813080c300841d9873703820a0c00080610d56041c0724061810a1a3416b828300c200043558647058200543364061800209940304085810a0ac40e040858142021406e863f0566199206ec2af055a18f2042c1c10142018c156866d05b60212050c0a103820abc0008646814303740df82f501b60b3c00086ab01420396132865a81bb0004355867d0d520abc0d5811b0c8d0186355865b01fa1aa2024c20102a61dea010c02100920cf4072404981ba008416d806101de0124346818d0cfe0a1408f80db0d5a04942b9411f8cfe016602c86488093065419e869d0886137c35786ad0cfe04941b780490c920adc27b8459023e114c0f784bb0a89047e1b78431088610ac212817f07fa20642ce85a10b461b3c2ff85470bea16bc208849b0e7e200c402831109120dc2077c1f50042018428383af0886131a06ec265004102ae00080b48093049414b809303da01241d087eb02ba17e431c83e3095217641e9812f0a0100860308021067a11d2010c2db00c20084055868c816b003c33e40ab8156197435785150cfd02ae34e865d015606540fa80330eea02d406e8145041e059c3bd40dd81520b1412984b7097a13d4261839a816b00cc2e0820f0ef60bf407785b30b6e15442bd85f501820674009831506e614e4356864901ba0fca055c1f5016a02ac32e40b5875e047c25a882681571dd401983af0a0e192408d8289041e1dec0bb854b09b613741618576804307d40cb8021032a1a7426f80ab0cba02d427b84590cfe04840b3c1250d590486019820f05fa1dec2d981570de20bec35940ab85060adc2e080ab031e1972055c28302ce02aa010c4df0a0e0ebc3fa8283056a131c217835f004219ec3508645024219aa010c4df02ee008432941778066083c17b85b30b6a15ec2a3819d02fe05da0cbc69d09be0ac43fa86ad016a19740928033041e12843bd8087028a1bb42a541218412056c090418f816a083c01985c105fe1b342d981570b92154435980931039059e3298683086a00cc03a415f8532057c0f6410d85ba0b7c14c871302b618bc08685b90b320bfc40a804e812b1aec04a407582a601d2072c447080a0f1c2a284250342063a030c6b100c20394356811105b60a6409284cb0f8616bc2d8822103c6202429786f90c4e1fac00981330a02022428b844b103503ee0b380fa832b07ec34e40e581ca05e619e8194812b0a64103406181ca018404a82db088e1014265819682cf046c049864081f7088c16b8299099616bc2d885a70df21aec31382710f5217740a1871101f60eec044816680c307d426580e5012a111c030868d0cee0b6c1328405008e16bc3a382090cca05bc2a48477067a1512030c26502f20a7c03083ee82f30ebc22382db02fa132c202874902f216bc37c8501090e20fc0048383037105e616d874705f2082408d866500c318fc1598060812b07d407282f5012a1a34134828b05ae0ebc26581e70876101402385af0e8e1814104863b02f219420f3c28b020d05e60bc8822812b07d407282f5012a0a7414f826905060ebc21d840503ce18f43c8822d867a04ea04ac2f504d20ebc21d840503ce041c04a865083cf08c40bc81e7083e0e5c0be84be8457041c32d420d853216e42cc87d10c46081e40a8149011218ca050c0010cfa041c14e829f0cda191c01c80a0820f083c08341e385b6177c3e140e581ca1ac202cc11b01260a5c02c410d8e26081c317851d0b322052072c6af041a00b434e80e502ba053416d833d09960a6432e846303c6050c28b8625015a04320afc14d02ba056c14c811b01260be42d886bb0c4e09140a1880d0792089c0af40e58532118c218814301ca068a106c02d02e21aba0f6c11b0126090417c402d805a1ac2077c1ed017d01d610086cc805b00b4357406180720ebc10b8383006e0024053816d009a018407780750b0d00b6106828b0d1a07d433f829f053a08ac118828305ea19bc32480390a2202a401684cc84570a7c14e83af044b08c433786490072144441383830999085e1cd834501460022106c1eb0222197207ec46301fa148a0fdc3ab0d5907d600086a483c7118c09f880903fe013a0e0c0010cf906ae14e8592832f0cf405b4195887610142a284250276063e229854882fb12d427084e308420e62083c4cb05b61d1c2d785b30df215ec2808487027e1164248810682ef13c419b84590972127419e87b482e3055c265829908661f7c23184ad0c06050a0b3c35b089903ce079856b0952096a034c22909ae01a40e541638df21b3c24581830b21051e37c86cf01f603e4398825a826b08fc0be4049852e0122084c2eb026901861598108801b01840064121852e215a06fc2c70ba902661598098819b11141bd40b5867e102a00ec365003902ae158843c813b16642b2809d048a037c00885d8811f089405a406b8242084c17e40358c4a18bc37c85b90a02125c17b4015853a08243ab806e800300d400a83890002141c035833f0155000600086b080470cf40114001819a000401a844705b609943428405010a18fc04782830cee0fbc039816f07ea15241b18477069a035419084e3001215b4369408f8002005401a82650d0a111c1f5808f02de199404ac2090129023e20282db0a92107c22c83630e7604fc40486250412084c0ff81130df2) (q (ReplayFast.packedGroup 6 0x51426080010d1a05ac0b7817304ce111c0b1834d0d2219a420d8223001e0d3c146830d098e13e412183a30592163c2cb82e50c12026c06d85a70bc202bc13782710ec60e4c0d7837d00ce0f7c2af853c82d7041426d84dd069a16a426084b30c85059e09884f8801f14240074165860e04e20b1c2670cf1057e26e84db069a11ec2a4414d83961a32082c4db0209050e102814f0afa03f207ac0010d2501a6172806881e703d407940d78756035a050c3ab014101162338044827f0fe4356413d87ee1ab209cc3fb0d5904d628686ac82670ebc356412d825a1ab2098c50b0d5904be1d686ac824b0ecc356412185461ce208fc667067900de01c8037042d011e17280468237118c0ec401384460a44268871100b20bcc31286cf0b4e1be4009411785221af2089c4090dea001a088c2eb09161e942dd410d83961cb40c280ad0ef1041e111828f0485041625984dd069a108423d880081af00c43c94007800e06dc01c80d6811f0a94049808e80370a4c00d40ff880a10ec20f40fd854207a207dc0930fb103be04982a50d8503a6147847c81cb0d841bc4083812e1eea03ac08300e9038626b801281bf0dd410884a281bb118c36d872f02c1036626f82ab0a1213d2067c2230522090a00ac2a50029031e26783c309cd02fe175816280fb11ac26581ba80eb0efc06c401b89ae09c439980c5018e1712009c07500260b9439681cb0e66140403e8133003502d623981c506b21062055c21103390276110809c814300c409180be813b0a8c282408f8d861494047409584661c62047c62b10150236111815b051a090a007c507001d02160de827880ef18ac417407585ce09bc0f0850080df0a8c426406b84921804031c4ad04b900ee102803a80c30884386405f8c5e16643c5405b81fe171a02cc7110dba1772027c71f082501263358481027101160ad8770804f0f2c013403b8866054c0cc402d879e0382012c0f500ed008611783bc802313844204001804200440fa803b004207d40168001008a139400883b104ca0b6c35686af023e19fc0248285052a1a34337805b004a085a024c22105b6078c3f5815b010e19bc012839a805b004401081f5005a00ee3a5817502ca00d600483830d7100b6357802d0d62088416d84cb08c60a642ab88090c4a18bc01a81130d9e16e42cc81a3026a1b0a012c4b50702037c1a384f680230bd4134802103ea0044000865d05b6009401d874b04a2041201dc20f0de616d42a385b30af616bc0b186f90d9e16dc357820f024a0bd421987c7022e017c01787690e7e01243bd803b08b219bc0a281d503ae079410e4025804a1ab2022c3b30fea12d426d84dd07320c941a64025802200841d987368023158401081f5076200443a5825102d5004601281f50d6200841d88010804b197435881eb0d5d0046145829d053e0894346400180020044010804f004a19fc02c86ad05061abc16d811f03c60b1c02240598cce13bc066404f804207d41d8800100220a0c158868d05b6135c35687c30b5e1104023824f0e51009617a80aa802b202c04987b68003004401082f50002143c00a866701690056132802100220bd42878015088a0a0c01283b1098d0096000822b0d55005600882f50a1e008400a8667001d0056088801105ea143c14180210cce000435586a90d4e196c26584630df5004601083b30e6e1ac40128021050607d402780750c5e1664008844907660b6c00a866f02de178c3f2404f8d62009411d828305ea013c34682cb05b603ec16a81bf05ee01ac0ff86af00b201542c240598446132c23185570c4a00d42d386f9010a068a027c2db002a19bc159805880230084037844503ea009411d82f50022198c03086b9019a12e40d2804f039a0b2a027c6b9097a0ca43ca8087056619d40c482d1009d0186010823b05ea018c167404f865211141d987950d7205f405380e9014612e41408009027a0692008c1f5004201bc222802500ea18bc030804f05ae0044346404f802a018c328401184d6008401281f500de0a0c03a862f00c215942cc85b905be0b740278651056618ec08d809305fe092c1228213044e023c311853b002202742ac80ce809f1114141820905fe013c35c8815097205140d240618b720a0c030407582861164066406f804a0a0c03786b70ff6198a037c23b05060bd4265806f0d1a0b2c16b8223037e01d433085eb01f6155c16a82f700d6189401a81ff0a76169c37c81a30b0202163998501029a1f1203ac0fb0f8101be141806f0cc201d431d82b30ca2043400a40758996155c31785990b72046c0af82ff100a0b7c109808c80df0a0c0b880750c5e050c03784690ce60214159864c810b117429183c90b6202542e840758b7201861068828804b018401080250a0e199a012c061004a19fa031c3290e96073438d40258042009412684450766093c3f2402580c6009434686b104ca135c16b828300ea021410782f70b62189c2ab867305821932042c63b0582194203ac4d70c0a16c431385570d5d018e012868d05ae0a0c01082f5037e0b340548795061a099410482f70b6217fc313806f0d6e198c233843302a61062012c283055e009406e864d0c9e11c4104813e804b0ab4141811b004a018c339846310110096132802104120bfc2da85470b62189c2ff806f0d6e198c233843302a6) (ReplayFast.packedGroup 6 0x20a027c6270bfe013a013c341004e19c437f87890c321a7a046c26103b50036219820508ce0a340c6815b011a05dc2c785950b161b3c29386c5038a070c05a81bb034e0b8c006405784460a840ad824306ee05dc2c785ab0d9e015c2dd412b825613d203cc4b900f101d6011807501d903160b487410045015e1378271034e015c062817c82cb04b415d830a829b118c148811b022e196c0cf862e8297021c01140bb8d5e1dd40e8408b874e00cc0a6833b011602ea068c0d102c902a6075802301a6052a04ac237012901be06a816901da0bbc0da8276804302a403781c7025e00820a5c04d0011038609980e080df02a40a5806e80430074011401b85ca006c18e802082ef1494300879e828310240a04175822613e20b9c0d90d2505a602580ec82cb03b40d7827680ef149403b416182ae1b1c41a4095812a066400380d504fd05361d4803308a21daa008c0d3002103b6076864881d703ac324414b82961922095c1930c9104a609486488097012c324404d809a1922053c0a70c910496095864882430aa43244113857e1922051c0a30c910146028864881ab035432440d181a21922073c0e70c91034e069864881bb055c0e9402185260082041c0dd0105006e149801a807b0a4c01e40e18fee0382078c237022503a6148817280870a8402140e5869605d2052c4e30b59001e11b800680af077c02b407180e2039204cc13302c902560b4864880fb0d441aa841880df0e6c3f78094804703c4324400f824201f400780228073072c2fb80e8802b11ac037400f80021a4c007807d0d49003e136809b00fa10bc00a822100721ac40078125029e091c2c786cf01b2053201cc18d039a0e9c110809b0996077438682bb0c921f6c052868d0d9e00e42dd82d102c20c9c195800904f6138c04c4161880a05dc20f8459028a058203ec42f02f20ec4263800108661a4c13185090cfe1abc01a807d0d6100d63a5803b02e200d20bcc775031a05e2063c2210522031c2ee41e184de0bc4138402184de1b9c0d3802083bb053c061c4cb018506ee34285350cc505b60b681ba815302a432441db84c6058a09fc61d019103ce02d80f31005030609188310181040e14a82a10206192203ac075027d010e102814f008504b60968648820f1a340ab8106808b1b1402241d9826a03220e6c1350399075e0c484f509ba06dc0eac1a502f60d320e9c6bb0bfe091c1b4883483a310c432c408382ae020a0e6c03700fd07260df867e838f172c04a839e83830ce42e18758812b0254129848f03ed06fe00082630d250496092866e81c306fc0704113822619ba003c0070cdd06f6403866e80e701cc3374095812a19ba0ddc2150cdd0046008866e80a7014c3374099813219ba01cc0390cdd06e6387866e836f1d9c337404b809619ba0dac1c90cdd06be0e3866e835706fc24241a588f219ba0d1c4770cdd06860df8482809b01343374199836e19ba0c9c2c70cdd06460e9866e80a30144337418b88fe19ba0bdc4810cdd05b60b6866e82e305ec3374169856619ba0a5c2c10cdd052615c866e8117022c3d14059879a0162092c06708ad04060da866e80b7040402d40cf83a219ba05ec2670cb902ae25181dd0935005607a826d002a03d40c98191030602ac2848135019e1c8c2c785970a4a1be42aa85e10c561a941d380bd0f9e0d0412b80ad10560e9c33886b103160492067c015019d02ae00a80ab019f026c35240ab82421c0c1d1817f0156121c0678015032606440c187230b1e165c37c85550bc202f43e7834104ae02b441586a5024b19c43fc831b0665048621986ae819f063400a807f0d5e10d406781250d39033e21784c680ff05c43814037826a052200ac015085e05fc19e8429080a1dd200ac66701ea098c33f82210a12064435884cb018619bc33380f5060a098c33f81350762064400a80130d1a00dc3244013802a033c00983c30a4a18ac2c785a70d9e088426582e505221c4408b872d07a201fa061c46b02421d3a01dc1690cdd00be219802f0076030c3378789029606640cd820f01661a4c0a5840103421ac4231825d0c0e16640d141a184c619fc36d85950d8a06820d1c6db04d90686219876108b21d9a0cfc5990f7d067611482e50e65065e17687b3105620820cac2a70cdd063e12b802f01861e220c4c2bd0cdd051e105873c82071a943498509057e199c19e85090e4e12d427c84db09ba0d341b18399096613142a2404789ae011a042c4e1046e0212057c11505da02bc0a383e5020505f62b8851c81c313d427c84b509b613541cc40c781c2033a041c463010502961e6858f0bb61894391884f03b616f2041c415086617fc052825d08321d8407184ad0105029623184370d7617fc31384150ec220d434f80c7014905de21d871a829304cc26340c9824a1e0a01ec03f007a006e114801a8043032406286fe8037008400d40bb82921472032c0bb00ca02f20aac155012e1c8a06ec3a7079a026c0ab80dc82b30a8c41640c382b2030a055c43b080a109a017c02f015500a61088029033d05c60b88125000905d6000869082e713442764171824a0cf20b7c14f040a05aa0a1c093028505ae10183d90c41058e000865682bf084441541058b7e1742032c065024d036e20d841d061a0514236839280cf139425984c909be136c26e810502be))) (q (ReplayFast.packedGroup 6 0x3c0df867f0d5e118c003868d022e189431786cf0b4e1be42cc80c6800f003415d800702520494177805d020209dc07380d30cba01cc00f4007801a001c05380a30cba01cc0044007801a0aec003401f82da0022007c6b1001e072200ec2bb025204940dc82ef00ba04040bc8190801f003c3578463086602d406f815709960884084801f07860f4400e86af082a0554007801f07a2132c1108109010616742bc87cb032e095c017401d89960082003c00d00be03ac01183b101a6013400e8009000e0e7a00bc019001e1abc355803f099606fc33f846302ae10cc11080b50212037c00f83c307a2008404181550db610542ce85790c6a005c3e58197030202cc0c34021801e1abc2c785950df21b1441b869f0ac5007e265822102121abc219815708c600c4273804f0112025c315859d0af218043e581970ec2063a00cc6af001e0e9c01f8433037e19fc257831f0632026c0ab822100321b6c0fe82110b1e165c2ca86cf0aaa1b143e5869f004a0862007c00d00420004349800f026a007c07286aa803f003c01080010d2605f4010800d037e19fc0008693026a1abc0c6814d02361a34152801e801f00840008693026a003400781bf0052007e09682bb00560c04177804b02d203140118275003e033a015c12d00560592014c02100021a4c13380290d1a06fc33f814d0d5d00c626586af08c6139c317862b0b321804031824680570aec06881b88053003400086930392003c357813504ce00a431686b1026a0aec0ba813f09ea13740244029808a198a007c00f099606fc030867e801f000400781730d61003e346802b0d5e07240ab8107051e088c2c785950b4e1b14018800f02c2104c18c83ff005100c62d38039039100ae357802b07b6073c33f809f0bba03a42c7845f08de169c014402b80021a4c0158031015500e6357846508b600a6111828f09ae00341728039033a077c0144031801a00043498189051e1efc2ca86c50d5e163c2d386cf02ce116401c819d03be04dc034810d0ade057418f8581082e0ffc0d8402b811a19fa00bc6af0d7e144c00b864b04221eca010c02101e900a609b81e0800f12d41c080068043016c010867f025a003415d8065025e0cfc01882f500820a44346805f010e015c35784630866055c265838904421b6c06e81090b2e1654292854f0af218d4362862b0d3e205c12e876109ce12ac1ab83dd07720edc3d482ed031e020407180290056049c05c405b80b60722032c1c900620104148868d00b60bd4006806b010e0192035c12d057604cc02f40658d5e015c26582210212118c0ab877507121b6c2c785970b2a149436786f90aaa149c362862b0d3e205c3b084e7061a0d5c1ee83b70f5213fc176818f090e1e5c032817f074601e41cc405b80620a94020c6af00ae046c018c1c9026a03240068133026a016c04980570eea1abc36d82210b1e16542cc86cf0b4e1b14018868d00071abc0ab869f051e135c00682e50e5a072c0ce82e1015a060400181e108ca0c741ab807d00820d72018c00d032a00c43584021801a0524096802080af009c02b816280bf184c04a80a880af0764013800d00ae198c0df8135026619fc02a805b857604b409c813d00e203b41df810a80af062409887ff03aa13e202ac6af054a01dc077403182621bf2005c3ab0062048c00580d6808b04ac26e81d502e9009e00082670d25006e02e810104ed003602f80010d26098c000869300aa04d401382050d5e054c060867f003604cc02280570286080c096800d0af204e434686bb00e204840a586da8037009c00d840700af0154013814300b5006e02a802701821a8c34d801b00b501563578027086608140a9846703f20116060869c807b06a40d686ca804f06fc04e867f01820004349806b004e011405880010d2604d41c486af02b6030423380e100b6040c15581770d1a099c2d582e50132196402b803d06d60464105803100d9011600086930156000434980270712030433f806b0206015405040278cfe0004349802701561abc00086930182056c03a822100b60a8412182670b2a011432d405b80021a4c09a812d022605d406c84f509b6016c0d0402780021a4c060806b004d02c600086930157099c331402780021a4c33f8267004e196a050c0c100021a4c03ac2670cb101ae13380ba80b71dfc03a40558d5e0dbc110815b08ce0eac121817706ee163c2cb85950be6184431b86cf0aaa1b140a380ab01e610642098837062e10040508512807f000405e401b813e1abc233815305420814035858b038a00fc0e18151008616ac21986e304421ec41bb81610b1e16540c181810d9e1b14230801b0366160c2c285810a2e01541a487b30162032c087805b0a8101ae292806a8183030402fc4cb0d5e0004349826d02b60a8c02f85568183030400081d90d2501d61b380748183030400086930cce142435840c180021a4c13186a501ee19fc013c09b074e1abc0ad84670e46163c2cb85950d9e1be42aa85e10d8a151c0604019874e12bc18f82210db61ec42c785970b2a060c0c086cf0aaa17843628027022a0062060c67108260304088875b094a20da0bec2670cb503de00086af086602f605e86928037006c35740a181ee02b40c280a102f90276357809d0cfd05e60738276816b118c21981570c2e183c2cc804f07a2) (q (ReplayFast.packedGroup 5 0x13cc19784590a9e047407d865d029e081407e83410122165c2ca85290bc2163401683930ce2010c0e180f90005001e00086a4800b03d413180048007000c01e8104800b001400082670071001633f80050d62023c0ec4005837e000407a8005026a099c0294005800219fc0098007002a00243518027000a198c19c816e8013056433f40078026001c00080f504ce001419c867f0136002433186a3086e188400585c30b9a02fc296808a801303d433f809b09960164346800900ae00bc2fd803e80130aec0188011003e003c0288009003a034c07640078002004c07a8267000a0ce415d867f00620114355869b0cb618842e185cd0d9e169c37c80af0b3200340aa801700ae00fc0038028802f000434d86210b9a15a401984370062010400f81450012066c0b5807b02bd004e33f8013002a0564358401581ea19fc00086ab044207740be401381ea19fc0188045002a005c15d801300221a3404d80590d61004e0228031002e005400086ab00221a3402a801308b2051401f4011808a210c04a80090472004402e4017802e015c00c401f8002011401d80248037013408984f4802b003c015400d818e1a2a003c0d500de049409482ef0035000607a8001009a00c402282670a12131c08f813b03e610a40118140800300c40df867f008a000400f84590d62132c15184e9001a18942298425002a047c003868c802b00c40228046800f00c40df80f50cfe01140068309060a021422a821f0472030c0048145000e0062006c1bf0cfe00c407a8267008a06ac006802f028a04ec00a833d010e012200fc031008a013c01f80270459000607a8035001e0084000801f03e2016a00fc68d09ae06fc33f80f504ce00d40188037008a017c351866305ca007a02fc67f0d1a116402a405b80b601140ca80f100120176052834c80b7001c02b802e80ab00c40228117008e189201ac031008a013c01f80550459000601a800080af05c40004055837a000201dc03b0001014e03f8000809f0334000404d80ce0002025c0db0001012610d8000800b00140004045880a0002020c689000100fe2a48000807316a4000403188760002017c0ff000100ae42280008053014c00040258caa0002011c395000100860d180008033107c000401786560002001c0030645003e0c58000801b0cb4000400786620002001c40d0003006435281bf0cfe03d400386af0442003401f86b10a12199c3ba8001020e1a342c785950b321b3c2d386c5000500060008172801b0154003c0f5000e003415d800f02f6069400b401f816e011c1d580330381005e1a685090ffd003e00681b6800f003c055800d002e) (ReplayFast.packedGroup 1 0x7a800104ce00e401880050a12131c1d182630cfe075c000826700a6011419f801b0542024c00383cf0096)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376014 : (runProg 6 (evenMask 217) (s2376014,get4 s2376014 0) p2376014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h12 h27 h43 h51 h56 h58 h60 h63 h64 h92 h107 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u115 := (R (R (R Z4142 u43 43) u51 51) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have good : Claims4 f s2376014 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1193,(R u57 Z2497 57),Z3778⟩,⟨Z410,Z1499,Z2799,Z4027⟩,⟨(R u7 Z725 7),(R u92 Z1637 92),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u7 Z725 7)⟩,⟨(R u27 Z919 27),(R u121 Z2096 121),Z3519,(R u27 Z919 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1239 27) 57),(R Z2592 u122 122),Z3866⟩,⟨Z472,Z1517,(R (R u56 Z2884 56) u64 64),Z4108⟩,⟨(R u12 Z775 12),(R Z1734 u33 33),Z3328,(R u12 Z775 12)⟩,⟨(R u92 Z998 92),(R (R Z2169 u110 110) u122 122),Z3577,(R u92 Z998 92)⟩⟩,⟨⟨Z265,(R Z1309 u28 28),(R u124 (R u115 Z2681 115) 124),Z3964⟩,⟨(R (R u12 Z572 12) u28 28),Z1543,(R u124 (R u92 Z3096 92) 124),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z851 65),Z1843,Z3388,(R u65 Z851 65)⟩,⟨Z1087,Z2330,Z3651,Z1087⟩⟩,⟨⟨(R u7 Z335 7),(R u92 Z1431 92),Z2760,Z3993⟩,⟨Z675,(R u27 Z1564 27),(R u121 Z3149 121),Z675⟩,⟨Z891,(R u101 Z1935 101),Z3452,Z891⟩,⟨(R u7 Z1145 7),Z2382,Z3713,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u56 Z1197 56),(R u121 (R u115 Z2529 115) 121),Z3795⟩,⟨(R u12 Z443 12),Z1503,(R u63 (R u56 Z2808 56) 63),Z4053⟩,⟨(R u71 Z745 71),(R u92 Z1645 92),(R u124 Z3303 124),(R u71 Z745 71)⟩,⟨(R u115 Z947 115),Z2117,Z3528,(R u115 Z947 115)⟩⟩,⟨⟨Z153,(R u57 (R u27 Z1248 27) 57),(R (R u115 Z2644 115) u123 123),Z3875⟩,⟨Z485,Z1529,(R u57 Z2925 57),Z4134⟩,⟨Z787,Z1752,Z3337,Z787⟩,⟨Z1027,(R u12 Z2238 12),Z3591,Z1027⟩⟩,⟨⟨Z284,(R Z1313 u58 58),(R u124 Z2693 124),(R (R Z3972 u43 43) u107 107)⟩,⟨Z609,Z1547,Z3105,Z609⟩,⟨Z866,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3397,Z866⟩,⟨Z1112,Z2339,Z3656,Z1112⟩⟩,⟨⟨(R u7 Z341 7),(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u56 Z2767 56),Z4002⟩,⟨Z684,(R u63 Z1569 63),(R (R Z3180 u58 58) u64 64),Z684⟩,⟨Z897,(R Z1957 u110 110),Z3467,Z897⟩,⟨(R u71 Z1163 71),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3754,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z1201 56),(R Z2562 u58 58),Z3828⟩,⟨(R u12 Z451 12),Z1507,(R u56 Z2860 56),Z4070⟩,⟨Z761,Z1724,Z3317,Z761⟩,⟨Z974,(R Z2141 u58 58),Z3564,Z974⟩⟩,⟨⟨(R u12 Z159 12),(R u121 Z1268 121),(R u56 Z2659 56),Z3880⟩,⟨(R u27 Z505 27),Z1533,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4145 u43 43) u107 107)⟩,⟨Z811,Z1758,Z3351,Z811⟩,⟨(R Z1046 u5 5),(R u124 Z2263 124),Z3615,(R Z1046 u5 5)⟩⟩,⟨⟨Z293,(R u92 Z1328 92),(R u37 Z2716 37),Z3980⟩,⟨Z628,Z1553,(R u57 Z3112 57),Z628⟩,⟨Z876,(R u37 Z1906 37),Z3434,Z876⟩,⟨Z1123,Z2343,Z3665,Z1123⟩⟩,⟨⟨(R u71 Z364 71),Z1470,Z2771,Z4010⟩,⟨(R Z704 u110 110),Z1582,(R (R Z3205 u110 110) u122 122),(R Z704 u110 110)⟩,⟨Z904,Z2029,Z3501,Z904⟩,⟨(R u71 Z1172 71),(R Z2460 u64 64),Z3759,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1220,(R Z2567 u58 58),Z3833⟩,⟨(R u12 Z455 12),Z1513,(R u56 Z2869 56),Z4077⟩,⟨(R u12 Z769 12),Z1729,Z3323,(R u12 Z769 12)⟩,⟨(R Z992 u28 28),(R (R Z2164 u110 110) u122 122),Z3570,(R Z992 u28 28)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u121 Z1280 121),(R (R Z2671 u51 51) u60 60),Z3886⟩,⟨(R (R u12 Z567 12) u28 28),Z1537,(R u121 Z2942 121),(R (R u12 Z567 12) u28 28)⟩,⟨(R u1 Z830 1),Z1765,Z3382,(R u1 Z830 1)⟩,⟨Z1058,(R u37 Z2285 37),Z3619,Z1058⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2753,Z3987⟩,⟨(R Z651 u69 69),(R u27 Z1558 27),(R u57 Z3123 57),(R Z651 u69 69)⟩,⟨Z880,(R u37 Z1912 37),Z3443,Z880⟩,⟨Z1129,Z2347,Z3679,Z1129⟩⟩,⟨⟨Z386,Z1495,Z2788,Z4019⟩,⟨(R u7 Z716 7),(R (R Z1629 u28 28) u64 64),(R (R Z3210 u110 110) u122 122),(R u7 Z716 7)⟩,⟨Z908,(R (R Z2060 u103 103) u120 120),Z3509,Z908⟩,⟨Z1183,(R Z2485 u110 110),Z3764,Z1183⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1194,(R (R Z2511 u33 33) u51 51),Z3780⟩,⟨(R u65 Z418 65),Z1500,(R Z2802 u120 120),Z4028⟩,⟨Z728,(R u92 Z1638 92),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z728⟩,⟨(R u27 Z922 27),(R u121 Z2100 121),Z3521,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R Z2593 u122 122),Z3868⟩,⟨Z473,Z1518,(R (R u56 Z2885 56) u64 64),Z4112⟩,⟨(R u12 Z776 12),(R Z1735 u33 33),Z3331,(R u12 Z776 12)⟩,⟨(R u92 Z1001 92),Z2223,Z3578,(R u92 Z1001 92)⟩⟩,⟨⟨Z267,(R (R Z1310 u28 28) u58 58),(R u124 (R u115 Z2682 115) 124),Z3965⟩,⟨Z599,Z1544,(R u124 (R u92 Z3097 92) 124),Z599⟩,⟨Z859,Z1844,Z3390,Z859⟩,⟨Z1098,Z2332,Z3652,Z1098⟩⟩,⟨⟨(R u7 Z338 7),(R u124 (R u92 Z1433 92) 124),(R u56 Z2764 56),Z3997⟩,⟨Z678,(R u27 Z1565 27),(R u121 Z3150 121),Z678⟩,⟨Z892,(R u101 Z1937 101),Z3456,Z892⟩,⟨(R u7 Z1148 7),(R u63 Z2385 63),Z3715,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1198 56),(R u121 Z2532 121),Z3823⟩,⟨(R u12 Z444 12),Z1504,(R u63 (R u56 Z2815 56) 63),Z4056⟩,⟨(R u71 Z746 71),Z1656,Z3306,(R u71 Z746 71)⟩,⟨(R (R Z964 u67 67) u91 91),Z2124,Z3530,(R (R Z964 u67 67) u91 91)⟩⟩,⟨⟨(R u12 Z155 12),(R u57 (R u27 Z1250 27) 57),(R (R u115 Z2645 115) u123 123),Z3876⟩,⟨(R Z490 u76 76),Z1530,(R u57 Z2926 57),Z4138⟩,⟨Z798,Z1754,Z3338,Z798⟩,⟨Z1028,(R u12 Z2241 12),Z3593,Z1028⟩⟩,⟨⟨Z287,(R (R Z1314 u28 28) u58 58),(R u37 Z2703 37),Z3973⟩,⟨Z612,Z1548,(R u63 (R u57 Z3106 57) 63),Z612⟩,⟨Z868,(R u101 Z1892 101),Z3408,Z868⟩,⟨Z1115,Z2340,Z3658,Z1115⟩⟩,⟨⟨(R u7 Z342 7),Z1447,(R u56 Z2768 56),Z4005⟩,⟨(R Z701 u110 110),(R u63 (R u27 Z1571 27) 63),(R (R Z3181 u58 58) u64 64),(R Z701 u110 110)⟩,⟨Z899,Z2011,Z3469,Z899⟩,⟨(R u71 Z1165 71),Z2435,Z3756,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1202 56),(R Z2563 u58 58),Z3829⟩,⟨(R u12 Z452 12),Z1508,(R u56 Z2862 56),(R (R Z4071 u43 43) u107 107)⟩,⟨(R u12 Z764 12),Z1726,Z3319,(R u12 Z764 12)⟩,⟨Z980,(R Z2143 u58 58),Z3566,Z980⟩⟩,⟨⟨(R u12 Z161 12),(R u121 Z1270 121),(R u56 Z2660 56),Z3881⟩,⟨(R u12 Z548 12),Z1534,(R u121 Z2939 121),Z4147⟩,⟨(R u1 Z814 1),(R Z1760 u97 97),Z3352,(R u1 Z814 1)⟩,⟨(R Z1049 u5 5),(R u124 Z2266 124),Z3616,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1339 u122 122),(R u101 Z2729 101),Z3981⟩,⟨Z631,(R u27 Z1554 27),(R u63 (R u57 Z3116 57) 63),Z631⟩,⟨Z877,(R u37 Z1907 37),Z3436,Z877⟩,⟨Z1126,Z2344,Z3666,Z1126⟩⟩,⟨⟨(R u71 Z366 71),Z1473,Z2772,Z4011⟩,⟨(R u7 Z710 7),(R (R Z1604 u91 91) u127 127),(R Z3206 u122 122),(R u7 Z710 7)⟩,⟨Z905,(R u56 Z2030 56),Z3503,Z905⟩,⟨(R u71 Z1174 71),(R Z2461 u64 64),Z3760,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1222,(R Z2588 u122 122),Z3837⟩,⟨(R u12 Z456 12),Z1514,(R (R u56 Z2880 56) u64 64),Z4105⟩,⟨(R u12 Z770 12),Z1730,Z3324,(R u12 Z770 12)⟩,⟨(R Z994 u28 28),(R (R Z2166 u110 110) u122 122),Z3572,(R Z994 u28 28)⟩⟩,⟨⟨Z247,Z1288,(R u124 (R u115 Z2675 115) 124),Z3960⟩,⟨(R (R u12 Z569 12) u28 28),Z1540,(R u121 Z2943 121),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z840 65),(R (R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43) u51 51),Z3384,(R u65 Z840 65)⟩,⟨Z1060,(R u37 Z2291 37),Z3620,Z1060⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u56 Z2754 56),Z3990⟩,⟨Z652,(R u63 (R u27 Z1560 27) 63),(R u121 Z3136 121),Z652⟩,⟨Z882,(R u37 Z1913 37),Z3445,Z882⟩,⟨(R u7 Z1135 7),Z2348,Z3707,(R u7 Z1135 7)⟩⟩,⟨⟨Z387,Z1496,Z2796,Z4022⟩,⟨(R u7 Z720 7),(R Z1630 u64 64),(R u63 Z3225 63),(R u7 Z720 7)⟩,⟨Z909,(R (R Z2061 u103 103) u120 120),Z3510,Z909⟩,⟨Z1187,(R Z2487 u110 110),Z3774,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1195 56),(R u121 (R u115 Z2516 115) 121),Z3782⟩,⟨Z436,Z1501,(R Z2803 u120 120),Z4032⟩,⟨(R u71 Z736 71),(R u92 Z1639 92),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u71 Z736 71)⟩,⟨(R (R Z940 u3 3) u51 51),(R u121 Z2109 121),Z3524,(R (R Z940 u3 3) u51 51)⟩⟩,⟨⟨Z141,(R u57 Z1244 57),(R (R u115 Z2641 115) u123 123),Z3873⟩,⟨Z483,Z1519,(R u57 Z2923 57),(R (R Z4132 u43 43) u107 107)⟩,⟨(R u12 Z777 12),Z1749,Z3333,(R u12 Z777 12)⟩,⟨Z1019,Z2234,Z3579,Z1019⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1311 u28 28) u58 58),(R u124 Z2687 124),Z3968⟩,⟨Z602,Z1545,(R u124 (R u92 Z3098 92) 124),Z602⟩,⟨Z864,Z1870,Z3394,Z864⟩,⟨Z1102,Z2335,Z3653,Z1102⟩⟩,⟨⟨(R u7 Z339 7),(R u124 (R u92 Z1435 92) 124),(R u56 Z2765 56),Z3999⟩,⟨Z679,(R u63 (R u27 Z1566 27) 63),Z3158,Z679⟩,⟨Z894,(R u101 Z1938 101),Z3458,Z894⟩,⟨(R u71 Z1158 71),(R u63 Z2392 63),Z3746,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1199,Z2541,Z3826⟩,⟨Z446,Z1505,(R u63 Z2821 63),(R (R Z4057 u43 43) u107 107)⟩,⟨Z758,Z1712,(R u124 Z3309 124),Z758⟩,⟨Z970,Z2135,Z3531,Z970⟩⟩,⟨⟨(R u12 Z156 12),(R u57 (R u27 Z1251 27) 57),(R (R u115 Z2646 115) u123 123),Z3877⟩,⟨(R u27 (R u12 Z496 12) 27),Z1531,(R u57 Z2927 57),(R (R Z4140 u43 43) u107 107)⟩,⟨Z800,Z1755,Z3339,Z800⟩,⟨Z1030,Z2260,Z3613,Z1030⟩⟩,⟨⟨Z290,(R u92 Z1325 92),(R u37 Z2710 37),Z3974⟩,⟨(R Z621 u5 5),Z1550,(R u57 Z3110 57),(R Z621 u5 5)⟩,⟨Z873,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3432,Z873⟩,⟨Z1120,Z2341,Z3660,Z1120⟩⟩,⟨⟨Z360,Z1468,(R u56 Z2769 56),Z4008⟩,⟨(R Z702 u110 110),(R u63 (R u27 Z1572 27) 63),(R Z3183 u58 58),(R Z702 u110 110)⟩,⟨Z902,(R u56 Z2025 56),Z3488,Z902⟩,⟨(R u71 Z1169 71),Z2437,Z3757,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1209,(R Z2565 u58 58),Z3830⟩,⟨(R u12 Z453 12),Z1511,(R u56 Z2863 56),Z4072⟩,⟨(R u12 Z765 12),Z1727,Z3321,(R u12 Z765 12)⟩,⟨Z982,Z2145,Z3568,Z982⟩⟩,⟨⟨(R Z164 u3 3),(R u121 Z1271 121),Z2663,Z3882⟩,⟨(R u12 Z557 12),Z1535,(R u121 Z2940 121),Z4151⟩,⟨(R u1 Z817 1),(R Z1761 u97 97),Z3372,(R u1 Z817 1)⟩,⟨Z1051,Z2276,Z3617,Z1051⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u27 Z1355 27),(R u101 Z2736 101),Z3983⟩,⟨Z635,Z1556,(R u63 (R u57 Z3117 57) 63),Z635⟩,⟨Z878,(R u37 Z1908 37),Z3437,Z878⟩,⟨Z1127,Z2345,Z3668,Z1127⟩⟩,⟨⟨(R u71 Z368 71),Z1487,Z2784,Z4015⟩,⟨(R u7 Z713 7),Z1606,(R (R Z3207 u110 110) u122 122),(R u7 Z713 7)⟩,⟨Z906,(R u56 Z2031 56),Z3505,Z906⟩,⟨(R u71 Z1175 71),(R Z2483 u110 110),Z3762,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1233 u120 120),(R Z2589 u122 122),Z3854⟩,⟨Z457,Z1515,(R (R u56 Z2881 56) u64 64),(R (R Z4106 u43 43) u107 107)⟩,⟨(R u12 Z771 12),Z1731,Z3325,(R u12 Z771 12)⟩,⟨(R Z995 u28 28),(R Z2167 u122 122),Z3574,(R Z995 u28 28)⟩⟩,⟨⟨Z261,Z1293,(R u115 Z2676 115),Z3961⟩,⟨(R (R u12 Z570 12) u28 28),Z1541,(R u121 Z2944 121),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z843 65),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3385,(R u65 Z843 65)⟩,⟨Z1067,(R u37 Z2296 37),Z3632,Z1067⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u56 Z2755 56),(R (R Z3991 u43 43) u107 107)⟩,⟨Z670,(R u63 Z1562 63),(R u121 Z3137 121),Z670⟩,⟨Z884,Z1931,Z3446,Z884⟩,⟨(R u7 Z1139 7),Z2351,Z3708,(R u7 Z1139 7)⟩⟩,⟨⟨(R u1 Z389 1),Z1497,Z2797,Z4025⟩,⟨(R u7 Z722 7),(R (R Z1631 u28 28) u64 64),(R u63 Z3231 63),(R u7 Z722 7)⟩,⟨Z910,(R u57 Z2070 57),Z3512,Z910⟩,⟨(R u56 Z1189 56),Z2488,Z3775,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1196,(R u121 Z2523 121),Z3783⟩,⟨Z440,Z1502,Z2806,Z4050⟩,⟨(R u71 Z739 71),(R u92 Z1644 92),(R u124 Z3302 124),(R u71 Z739 71)⟩,⟨Z944,(R (R Z2112 u97 97) u107 107),Z3525,Z944⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1245 57),(R (R u115 Z2642 115) u123 123),Z3874⟩,⟨Z484,Z1528,(R u57 Z2924 57),Z4133⟩,⟨Z782,Z1750,Z3335,Z782⟩,⟨Z1025,(R u12 Z2236 12),Z3589,Z1025⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1312 u28 28) u58 58),(R u124 Z2688 124),Z3971⟩,⟨Z605,Z1546,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z605⟩,⟨Z865,(R u37 Z1875 37),Z3395,Z865⟩,⟨Z1105,Z2336,Z3654,Z1105⟩⟩,⟨⟨(R u7 Z340 7),(R u124 (R u92 Z1438 92) 124),(R u56 Z2766 56),Z4001⟩,⟨Z680,(R u63 Z1568 63),(R (R Z3179 u58 58) u64 64),Z680⟩,⟨Z895,(R u101 Z1941 101),Z3463,Z895⟩,⟨(R u71 Z1161 71),(R (R Z2404 u39 39) u43 43),Z3752,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 Z1200 56),Z2557,Z3827⟩,⟨Z450,Z1506,(R (R (R Z2856 u103 103) u120 120) u127 127),Z4067⟩,⟨(R u12 Z759 12),Z1723,(R (R Z3314 u120 120) u127 127),(R u12 Z759 12)⟩,⟨Z973,(R Z2140 u58 58),Z3563,Z973⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1253 57),Z2647,Z3879⟩,⟨(R u27 (R u12 Z499 12) 27),Z1532,(R u57 Z2928 57),(R (R Z4141 u43 43) u107 107)⟩,⟨(R Z809 u76 76),Z1756,Z3341,(R Z809 u76 76)⟩,⟨Z1032,(R u124 Z2261 124),Z3614,Z1032⟩⟩,⟨⟨Z291,(R u92 Z1326 92),(R u37 Z2712 37),Z3978⟩,⟨(R Z625 u5 5),Z1552,(R u57 Z3111 57),(R Z625 u5 5)⟩,⟨Z875,Z1905,Z3433,Z875⟩,⟨Z1121,Z2342,Z3663,Z1121⟩⟩,⟨⟨(R u71 Z362 71),Z1469,Z2770,(R (R Z4009 u43 43) u107 107)⟩,⟨(R Z703 u110 110),Z1581,Z3199,(R Z703 u110 110)⟩,⟨Z903,(R u56 Z2028 56),Z3500,Z903⟩,⟨(R u71 Z1171 71),(R Z2458 u64 64),Z3758,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z61,Z1210,(R Z2566 u58 58),Z3832⟩,⟨(R u12 Z454 12),Z1512,(R u56 Z2866 56),Z4073⟩,⟨Z768,Z1728,Z3322,Z768⟩,⟨(R Z991 u28 28),Z2152,Z3569,(R Z991 u28 28)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u121 Z1279 121),(R u56 Z2666 56),Z3883⟩,⟨(R u12 Z564 12),Z1536,(R u121 Z2941 121),Z4156⟩,⟨(R u1 Z823 1),(R Z1762 u97 97),Z3375,(R u1 Z823 1)⟩,⟨Z1054,(R u37 Z2278 37),Z3618,Z1054⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1358 27),Z2748,Z3984⟩,⟨(R Z647 u69 69),(R u63 Z1557 63),(R u63 (R u57 Z3118 57) 63),(R Z647 u69 69)⟩,⟨Z879,(R u37 Z1910 37),Z3439,Z879⟩,⟨Z1128,Z2346,Z3670,Z1128⟩⟩,⟨⟨(R u71 Z370 71),Z1494,Z2786,Z4018⟩,⟨(R u7 Z714 7),(R (R Z1628 u28 28) u64 64),(R (R Z3209 u110 110) u122 122),(R u7 Z714 7)⟩,⟨Z907,(R (R Z2058 u103 103) u120 120),Z3508,Z907⟩,⟨Z1182,(R Z2484 u110 110),Z3763,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1235,(R Z2591 u122 122),Z3861⟩,⟨Z459,Z1516,(R (R u56 Z2883 56) u64 64),Z4107⟩,⟨Z774,Z1732,Z3327,Z774⟩,⟨(R Z996 u28 28),(R (R Z2168 u110 110) u122 122),Z3575,(R Z996 u28 28)⟩⟩,⟨⟨Z264,Z1305,(R u115 Z2677 115),Z3962⟩,⟨(R (R u12 Z571 12) u28 28),Z1542,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R u12 Z571 12) u28 28)⟩,⟨(R u65 Z847 65),Z1818,Z3386,(R u65 Z847 65)⟩,⟨Z1076,(R u101 Z2317 101),Z3635,Z1076⟩⟩,⟨⟨Z334,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2758,Z3992⟩,⟨Z673,(R u63 Z1563 63),(R u121 Z3138 121),Z673⟩,⟨Z887,(R u101 Z1934 101),Z3449,Z887⟩,⟨(R u7 Z1141 7),Z2353,Z3710,(R u7 Z1141 7)⟩⟩,⟨⟨(R u1 Z398 1),Z1498,Z2798,(R (R Z4026 u43 43) u107 107)⟩,⟨(R u7 Z723 7),(R (R Z1632 u28 28) u64 64),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u7 Z723 7)⟩,⟨Z917,(R u57 Z2074 57),Z3515,Z917⟩,⟨(R u56 Z1191 56),(R u57 Z2493 57),Z3776,(R u56 Z1191 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376014 ok2376014)
