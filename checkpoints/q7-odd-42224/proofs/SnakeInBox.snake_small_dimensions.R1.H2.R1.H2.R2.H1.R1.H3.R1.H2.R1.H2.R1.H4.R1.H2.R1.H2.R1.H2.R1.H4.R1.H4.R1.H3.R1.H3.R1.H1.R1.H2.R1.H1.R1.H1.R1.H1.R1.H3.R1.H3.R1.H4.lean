import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2469819 : Store4 := (node (node (node (node (node (lf 286739) (lf 1044936280432255142) (lf 9076770979996205891734) (lf 3260675)) (node (lf 1695919) (lf 132504104607889) (lf 123710025179345) (lf 3178845)) (node (lf 828750302635278472) (lf 141300197744817) (lf 128108608659657) (lf 126454307012636)) (node (lf 123705863954589) (lf 1794243) (lf 9445818464106941382832) (lf 131954818023496))) (node (node (lf 1122439) (lf 11812577420) (lf 14564384921) (lf 3178773)) (node (lf 14026940553) (lf 9076653869361651925158) (lf 15772459235) (lf 3285391)) (node (lf 2214830107) (lf 13758963909) (lf 7449960547) (lf 12215222326)) (node (lf 8265006124671624773776) (lf 62128917192777) (lf 2023543) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 12819226795) (lf 14698569883) (lf 3309861)) (node (lf 151734483877906) (lf 344090) (lf 61029808136231) (lf 14362402902)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 69826572574767) (lf 13893025846)) (node (lf 1368103) (lf 8855446076609906966672) (lf 16577650871) (lf 1368103))) (node (node (lf 918828891648401540) (lf 11216124835161333678096) (lf 105785658223678075989245982) (lf 3342661)) (node (lf 118209782145171) (lf 69823216672815) (lf 57731273498697) (lf 123155503644696)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 9372022478413690945710) (lf 139650862661696)) (node (lf 100617059360931) (lf 1769668) (lf 9445881521099197104318) (lf 100617059360931)))) (node (node (node (lf 1335429) (lf 1044936280432255112) (lf 53332287348809) (lf 3350935)) (node (lf 3288473609) (lf 12282388627) (lf 1153045214564909216) (lf 3211615)) (node (lf 7969822190145161576584) (lf 1153027620231119024) (lf 128108608430249) (lf 100066832859176)) (node (lf 88521223381137) (lf 14027432077) (lf 7919648850) (lf 15033172047))) (node (node (lf 1122313) (lf 4228259887) (lf 15101272265) (lf 3211543)) (node (lf 188435) (lf 9076653868811560468630) (lf 15772442787) (lf 3187075)) (node (lf 87971467575436) (lf 13490495621) (lf 16846250155) (lf 1409103)) (node (lf 811043) (lf 12396644407632502259728) (lf 974903) (lf 126458870415456))) (node (node (lf 6198790635083801870468) (lf 16040583343) (lf 745501) (lf 3326247)) (node (lf 47832447000599) (lf 4362592287) (lf 4353927054535982366758) (lf 16107233392)) (node (lf 14966595743) (lf 44535120453641) (lf 110621361578709332567638062) (lf 126456051843126)) (node (lf 56628003282983) (lf 6107586579) (lf 2089087) (lf 56628003282983))) (node (node (lf 385055) (lf 106114751783081) (lf 140202833862871) (lf 3162443)) (node (lf 7896026205551489900678) (lf 140200686117047) (lf 62129454243881) (lf 139648178307096)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 7583965233) (lf 14362894422)) (node (lf 8486285992611741450374) (lf 52232641372183) (lf 141304358904001) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 129204361732267) (lf 48934106505241) (lf 3326217)) (node (lf 5436219409) (lf 64875347238950) (lf 1859683) (lf 3342687)) (node (lf 87421711769747) (lf 1153027619828400288) (lf 132506789159081) (lf 11274936360)) (node (lf 123705863938193) (lf 647239) (lf 2023603) (lf 15435874383))) (node (node (lf 40134926082057) (lf 4228243495) (lf 1008925627905540248) (lf 3244315)) (node (lf 5570224147) (lf 106115288604825) (lf 127558718603460) (lf 11275395112)) (node (lf 2214846491) (lf 15369543813) (lf 876645) (lf 15302230116)) (node (lf 12013854883) (lf 123709085556881) (lf 7986798679) (lf 131956697071716))) (node (node (lf 86321394720901) (lf 62126769446959) (lf 53332690034775) (lf 3326251)) (node (lf 10256777031044749778962) (lf 69823350956087) (lf 9076870068535266394310) (lf 11543969816)) (node (lf 12819095703) (lf 3837319124235667931144) (lf 140203907735783) (lf 109964048269376)) (node (lf 10847144907794660253730) (lf 1728659) (lf 69826907979838) (lf 10847144907794660253730))) (node (node (lf 1187975) (lf 97318390276241) (lf 140202699579551) (lf 3293515)) (node (lf 1677910025) (lf 140200551833759) (lf 7584161893) (lf 105563585773596)) (node (lf 53328528744465) (lf 876635) (lf 132507192074417) (lf 16107724912)) (node (lf 2751782921) (lf 4353854988144777674774) (lf 141304291786944) (lf 2751782921)))) (node (node (node (lf 9463472261) (lf 128654538793122) (lf 6510288921) (lf 3244303)) (node (lf 11879456909) (lf 105015777091735) (lf 7181492323) (lf 3244397)) (node (lf 86871888846994) (lf 1859779) (lf 1925227) (lf 125355600674856)) (node (lf 123708011454617) (lf 1695943) (lf 1859795) (lf 17046683727))) (node (node (lf 92918464454789) (lf 11879702695) (lf 745499) (lf 3244321)) (node (lf 945853788618670227) (lf 105565532782744) (lf 15571132612) (lf 1597575)) (node (lf 2080595991) (lf 1468220762757857351) (lf 62129856929895) (lf 105565330604086)) (node (lf 335907) (lf 132505178546321) (lf 17114783959) (lf 139654083887216))) (node (node (lf 112711552868493) (lf 62126769446929) (lf 69825498701855) (lf 3326257)) (node (lf 100615985504407) (lf 4228309023) (lf 9076870068535266164902) (lf 109961363914776)) (node (lf 1318945) (lf 128107668906183) (lf 140203773485231) (lf 123158187999296)) (node (lf 127004935774371) (lf 14497235140) (lf 140203773386943) (lf 127004935774371))) (node (node (lf 1302663) (lf 132503030833297) (lf 6510338129) (lf 3162451)) (node (lf 396334361072549896) (lf 4362584112) (lf 7584161833) (lf 13892812828)) (node (lf 87046200935750735069642768) (lf 1794253) (lf 1153054011731804368) (lf 117661166649416)) (node (lf 128104984289447) (lf 122609976533143) (lf 3187075) (lf 128104984289447))))) (node (node (node (node (lf 17314365458) (lf 1044931881915957384) (lf 9076798002144061472918) (lf 3285391)) (node (lf 927837191354318982) (lf 8855301943827497320592) (lf 123710025179297) (lf 3277149)) (node (lf 972865490711134344) (lf 141300197695649) (lf 128108608659625) (lf 131951865233436)) (node (lf 106113677910169) (lf 1925339) (lf 1153054011328954544) (lf 139651399532616))) (node (node (lf 1237127) (lf 1433647) (lf 123709622509769) (lf 3195157)) (node (lf 11879587985) (lf 9076653869361651925142) (lf 15369789603) (lf 3309935)) (node (lf 237595) (lf 125907840344261) (lf 7449960491) (lf 12886310976)) (node (lf 1335331) (lf 53331750363153) (lf 1040503) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 16040452267) (lf 16846119067) (lf 3326245)) (node (lf 1237015) (lf 1564735) (lf 4353927054535982596166) (lf 15033491552)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 69826438324327) (lf 117659958689846)) (node (lf 30239321546787) (lf 1728595) (lf 17114816747) (lf 30239321546787))) (node (node (lf 253969) (lf 97318524526761) (lf 123710025195735) (lf 3211591)) (node (lf 118209782210711) (lf 69823216672799) (lf 57731273498665) (lf 125354526933016)) (node (lf 18143888220177) (lf 7969930299079227113608) (lf 1974385) (lf 13423370312)) (node (lf 127005875298467) (lf 1761367) (lf 9445881518900173848766) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 1400875) (lf 6510288983) (lf 3178761)) (node (lf 5435957257) (lf 100067571941522) (lf 1153045214564843680) (lf 3244383)) (node (lf 972878685320454280) (lf 1153027620231119008) (lf 132506789388489) (lf 105564391079976)) (node (lf 106113677893785) (lf 13758931085) (lf 2056439) (lf 15034081376))) (node (node (lf 22541666230281) (lf 7449485359) (lf 15101272217) (lf 3227927)) (node (lf 221203) (lf 106115288719529) (lf 1876069) (lf 3219847)) (node (lf 10738704538) (lf 125907571875973) (lf 1126030764498763946) (lf 1695916)) (node (lf 2886000675) (lf 12396716465226540187664) (lf 8523800679) (lf 131956428636256))) (node (node (lf 7379382255801213173892) (lf 1450033) (lf 794653) (lf 3195179)) (node (lf 47832446984211) (lf 8523358271) (lf 4353927053985891008550) (lf 17046757502)) (node (lf 10671579287) (lf 44535120437257) (lf 110621361574202983892762670) (lf 131953610063926)) (node (lf 56628540153895) (lf 1522266157846519826) (lf 69826438225983) (lf 56628540153895))) (node (node (lf 647199) (lf 132503030849705) (lf 140202833862815) (lf 3195211)) (node (lf 7896026205551422750854) (lf 140200686117039) (lf 7047274569) (lf 92369446043676)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 508967238012370992) (lf 15033983072)) (node (lf 8486322024707295297670) (lf 4353854988144777773126) (lf 141304358772929) (lf 8486322024707295297670)))) (node (node (node (lf 1597587) (lf 129204227498147) (lf 5973401625) (lf 3244301)) (node (lf 2951695242168969035784) (lf 64875347238934) (lf 6913040483) (lf 3228003)) (node (lf 120407194837147) (lf 1614019) (lf 1080992019110461640) (lf 13892911144)) (node (lf 123708011454621) (lf 778319) (lf 2056419) (lf 15436734566))) (node (node (lf 1188972293469110281) (lf 7449468967) (lf 1794139) (lf 3277083)) (node (lf 10403111059) (lf 105565532897448) (lf 15571132642) (lf 1409159)) (node (lf 2214846487) (lf 8412634141899923931268) (lf 925797) (lf 15436447846)) (node (lf 15235080355) (lf 132505178579089) (lf 7986798647) (lf 139653278580836))) (node (node (lf 95117487743109) (lf 35737416572945) (lf 69825498701915) (lf 3178801)) (node (lf 10256777044239291965458) (lf 69823350956079) (lf 9076870068535266394278) (lf 100065759117336)) (node (lf 14966579351) (lf 3837319128084159971336) (lf 132507192058031) (lf 12885549120)) (node (lf 10847144912193109418018) (lf 14698602707) (lf 141304358756543) (lf 10847144912193109418018))) (node (node (lf 1302673) (lf 132503030833321) (lf 9371954918371161129118) (lf 3342667)) (node (lf 5972893719) (lf 1144019871287591070) (lf 7047258185) (lf 13087506460)) (node (lf 53330676293657) (lf 181426532859982) (lf 132507191877809) (lf 17047249022)) (node (lf 3288670217) (lf 122610110881991) (lf 141304291655872) (lf 3288670217)))) (node (node (node (lf 13221568645) (lf 96768634470540) (lf 5973286937) (lf 3260687)) (node (lf 14026940557) (lf 100617327796375) (lf 6913024035) (lf 3309933)) (node (lf 119857371906203) (lf 1613893) (lf 909419) (lf 126455112319016)) (node (lf 123708011454609) (lf 1827023) (lf 1859763) (lf 17047347326))) (node (node (lf 92919001325701) (lf 12819243183) (lf 14967070931) (lf 3178789)) (node (lf 204819) (lf 507946) (lf 1892455) (lf 13422878792)) (node (lf 4228112411) (lf 1468229558850879559) (lf 69826572574827) (lf 13087719478)) (node (lf 827427) (lf 132506252353681) (lf 17114783927) (lf 827427))) (node (node (lf 95118293049477) (lf 11215908654132681310224) (lf 69825364451415) (lf 3350935)) (node (lf 118208171548823) (lf 8523341879) (lf 9076870067985174806694) (lf 10201194520)) (node (lf 35736342749213) (lf 119311039013061) (lf 140203773452463) (lf 125357211287616)) (node (lf 100617059377319) (lf 1769682) (lf 9445881521099734106334) (lf 100617059377319))) (node (node (lf 1433735) (lf 106114751733905) (lf 6510338081) (lf 3227987)) (node (lf 88520954929289) (lf 4362584096) (lf 62129453998121) (lf 117658213859356)) (node (lf 87046201075363972919820304) (lf 1925325) (lf 1153054011731804336) (lf 123158724870216)) (node (lf 101716168335497) (lf 9076798002144061571270) (lf 3195139) (lf 101716168335497))))) (node (node (node (node (lf 1106053) (lf 1044936279962468488) (lf 9076798001593970114710) (lf 3293443)) (node (lf 1187857) (lf 8855301943827497287824) (lf 1153045214564909264) (lf 3293533)) (node (lf 972878685320454294) (lf 141300197630113) (lf 132506789404873) (lf 139648446742556)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 974947) (lf 14362001487))) (node (node (lf 1368199) (lf 3288719403) (lf 123709622509721) (lf 3227925)) (node (lf 14027071633) (lf 9076626847213796245654) (lf 15772475619) (lf 3342703)) (node (lf 270365) (lf 112713432342661) (lf 16846282987) (lf 1597612)) (node (lf 319523) (lf 62127843385361) (lf 974951) (lf 139652339056726))) (node (node (lf 110512261177481) (lf 12819226791) (lf 1126021967331868826) (lf 3211559)) (node (lf 30238247673875) (lf 4362592311) (lf 4353927054535982596134) (lf 15301927012)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 69826438291503) (lf 123157516910646)) (node (lf 56627600613411) (lf 6107619411) (lf 17114816731) (lf 56627600613411))) (node (node (lf 385041) (lf 106114751783085) (lf 140202833862875) (lf 3227975)) (node (lf 6715326495144419672198) (lf 106115691372719) (lf 7584161895) (lf 126454038577176)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 7584211025) (lf 1597519)) (node (lf 127005875364007) (lf 52232641470535) (lf 9408965512754617893054) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 1342130966160039970) (lf 53332287348761) (lf 3211529)) (node (lf 3288604689) (lf 1499191) (lf 9445746397715736690848) (lf 3277151)) (node (lf 1269787) (lf 1153027620231053472) (lf 132506789388457) (lf 13087604776)) (node (lf 123705863938201) (lf 1695823) (lf 2023651) (lf 15301640271))) (node (node (lf 40133852274697) (lf 4228243499) (lf 14564270233) (lf 3277079)) (node (lf 679955) (lf 106115288719513) (lf 827491) (lf 10201653272)) (node (lf 10537353356) (lf 15369609413) (lf 7584178277) (lf 14362706006)) (node (lf 6644097059) (lf 12396716473473078771728) (lf 8523800663) (lf 139653010145376))) (node (node (lf 7379454313395251101828) (lf 35737416622121) (lf 191321466421276) (lf 3244331)) (node (lf 47832447049751) (lf 35738356211759) (lf 131407277777063) (lf 85772107743256)) (node (lf 12819095707) (lf 3837319128084159971396) (lf 132507192090855) (lf 139650191573046)) (node (lf 56628540137507) (lf 1761491) (lf 69826908110942) (lf 56628540137507))) (node (node (lf 647215) (lf 132504104607919) (lf 140202699612375) (lf 3244363)) (node (lf 1253401) (lf 140200686117023) (lf 7047274537) (lf 11544002588)) (node (lf 53330676293661) (lf 745551) (lf 141303419363561) (lf 15302418532)) (node (lf 1384489) (lf 4353854988144777773078) (lf 141303419248833) (lf 1384489)))) (node (node (node (lf 1597603) (lf 129204361715875) (lf 6510288969) (lf 3162383)) (node (lf 9731940489) (lf 64874877337622) (lf 7181475939) (lf 3309923)) (node (lf 120407060603027) (lf 1630403) (lf 1049465172316979368) (lf 117659019165736)) (node (lf 106113677861009) (lf 909391) (lf 2056403) (lf 16107044943))) (node (node (lf 1188989885655154697) (lf 7449600047) (lf 778331) (lf 3326235)) (node (lf 12013723795) (lf 105565532897432) (lf 127558718603460) (lf 12214919222)) (node (lf 4228128799) (lf 1630279) (lf 200118633316452) (lf 16107536496)) (node (lf 12013887651) (lf 132506252353737) (lf 7986667575) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 62126769446953) (lf 69825498701911) (lf 3244337)) (node (lf 100615582834835) (lf 69823350956063) (lf 8781695141208057757862) (lf 105563317338136)) (node (lf 14966841503) (lf 3837319128084159954952) (lf 140203907735727) (lf 13893107776)) (node (lf 96218610196643) (lf 14430134419) (lf 140204578824415) (lf 96218610196643))) (node (node (lf 1433745) (lf 106114751766673) (lf 9371950412022486253726) (lf 3178833)) (node (lf 18143619768329) (lf 1581121) (lf 7047258153) (lf 109961632350236)) (node (lf 53330676293649) (lf 1695949) (lf 141303419314353) (lf 13422420040)) (node (lf 468400752277372936) (lf 122610110881943) (lf 141303352131776) (lf 468400752277372936)))) (node (node (node (lf 13221601413) (lf 11812577450) (lf 15101272279) (lf 3293455)) (node (lf 10805715081) (lf 105015642742935) (lf 13060772241828668530722) (lf 3211631)) (node (lf 119857371898002) (lf 178127595176005) (lf 876643) (lf 131952670539816)) (node (lf 7084274890716363292816) (lf 1958095) (lf 1728691) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 16040468655) (lf 16846151899) (lf 3195173)) (node (lf 237587) (lf 507930) (lf 57731273252903) (lf 1105999)) (node (lf 6375596059) (lf 1468229559387799623) (lf 69826572574823) (lf 109963377180726)) (node (lf 827433) (lf 8265082710607389065360) (lf 16577781975) (lf 827433))) (node (node (lf 112711552966797) (lf 11216124835161333678120) (lf 69825364418591) (lf 3178821)) (node (lf 118209782161559) (lf 8523341871) (lf 1908841) (lf 13892780056)) (node (lf 35736342749209) (lf 114912455598217) (lf 8855513644349823500462) (lf 126456722931776)) (node (lf 127005338443943) (lf 14497235140) (lf 9445881521099734106302) (lf 127005338443943))) (node (node (lf 1433759) (lf 132504104607913) (lf 53332689952801) (lf 3277139)) (node (lf 119307817394327) (lf 4362469408) (lf 7047028777) (lf 123155772080156)) (node (lf 88521357631641) (lf 1794255) (lf 1085498367650955440) (lf 125357748158536)) (node (lf 128105521160359) (lf 8191327264458147414166) (lf 3227907) (lf 128105521160359))))) (node (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 1777753) (lf 3326211)) (node (lf 2214731785) (lf 12282388643) (lf 1013431976446263456) (lf 3342685)) (node (lf 972878684850667656) (lf 869299194036617376) (lf 132506789404841) (lf 11544100904)) (node (lf 123708011454623) (lf 14027432133) (lf 811091) (lf 14362992726))) (node (node (lf 1630343) (lf 3288719399) (lf 119311441666201) (lf 3326229)) (node (lf 1204243) (lf 9076653869361651826838) (lf 15504007331) (lf 3252619)) (node (lf 88521223397517) (lf 15369576645) (lf 16040943787) (lf 13423181896)) (node (lf 352291) (lf 62128917192721) (lf 974935) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 16040452263) (lf 794715) (lf 3227943)) (node (lf 30238650343447) (lf 4362592303) (lf 4353900032388126785574) (lf 15436144742)) (node (lf 12819112095) (lf 1646665) (lf 110620845065368920025317422) (lf 125356540198966)) (node (lf 30239724216359) (lf 5839151123) (lf 139654822969562) (lf 30239724216359))) (node (node (lf 647185) (lf 132503030849709) (lf 123710025195679) (lf 3342663)) (node (lf 7895918115861830975622) (lf 106115691372703) (lf 62129454243913) (lf 131951596797976)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 7584210993) (lf 1695939)) (node (lf 6715398561535624495238) (lf 52232641470487) (lf 141304358904033) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 96218878664867) (lf 5973401673) (lf 3227913)) (node (lf 5436088337) (lf 34638307581975) (lf 1153045214162190496) (lf 3318163)) (node (lf 10404368998033204142098) (lf 9445602264933327044768) (lf 128108474212521) (lf 109962437656616)) (node (lf 106113677893777) (lf 663631) (lf 2023635) (lf 15302516836))) (node (node (lf 40134926016521) (lf 7449468971) (lf 123709622395033) (lf 3195163)) (node (lf 1812127763) (lf 101717107875993) (lf 827461) (lf 10470088732)) (node (lf 10738704524) (lf 13758931077) (lf 925803) (lf 15033794656)) (node (lf 11476983971) (lf 132506252353741) (lf 8523800631) (lf 126459138850916))) (node (node (lf 17985404941) (lf 62125695688745) (lf 1826911) (lf 3309867)) (node (lf 10256632915856673923090) (lf 35738356211743) (lf 128108608413863) (lf 92369177608216)) (node (lf 14966579355) (lf 3837283095438648967176) (lf 140203907735787) (lf 13087801408)) (node (lf 10846928735012546469922) (lf 1794259) (lf 69826908110910) (lf 10846928735012546469922))) (node (node (lf 1216014783430770704) (lf 106114751766697) (lf 140202699612319) (lf 3260747)) (node (lf 2214797335) (lf 140200551833775) (lf 57731273269289) (lf 100066027552796)) (node (lf 35736342700049) (lf 876623) (lf 132507192074449) (lf 15436636262)) (node (lf 3288670247) (lf 4353827965996922093590) (lf 141304291786976) (lf 3288670247)))) (node (node (node (lf 873787397950718084) (lf 128654538801323) (lf 53332287234073) (lf 3211535)) (node (lf 10805715085) (lf 105015777091763) (lf 6778806307) (lf 3342691)) (node (lf 120407194820755) (lf 1728707) (lf 1080992019110232232) (lf 123156577386536)) (node (lf 123705863905425) (lf 1712335) (lf 2056371) (lf 16107823216))) (node (node (lf 1188989886728896521) (lf 11879702699) (lf 745555) (lf 3178785)) (node (lf 12013756563) (lf 101717040758936) (lf 15369781444) (lf 12886007872)) (node (lf 6375612447) (lf 56630687899719) (lf 1957999) (lf 17047060606)) (node (lf 1017911383730471075) (lf 123709085524113) (lf 17114783975) (lf 139653412798566))) (node (node (lf 112710479126669) (lf 62125695639569) (lf 53332690001951) (lf 3309873)) (node (lf 118207768879251) (lf 4228309039) (lf 9076843046387410583718) (lf 13087473688)) (node (lf 8191210140627843104918) (lf 119310502125765) (lf 140203773485287) (lf 117660629778496)) (node (lf 100616656707747) (lf 14564352197) (lf 140204578824383) (lf 100616656707747))) (node (node (lf 1695889) (lf 132504104607917) (lf 1843297) (lf 3342673)) (node (lf 2214797321) (lf 35738356162593) (lf 7584161865) (lf 10469629980)) (node (lf 87045020344130017658339344) (lf 1679555) (lf 132506789224625) (lf 13893173320)) (node (lf 97318121824393) (lf 119311441649815) (lf 3162371) (lf 97318121824393)))) (node (node (node (lf 107761535877253) (lf 96768634470540) (lf 14564384969) (lf 3326223)) (node (lf 11879456905) (lf 7010591510958326464662) (lf 15504023779) (lf 3244399)) (node (lf 1286173) (lf 21744091205) (lf 876587) (lf 139649252048936)) (node (lf 8264866511433774596240) (lf 1712209) (lf 1126035161941164210) (lf 125358687682646))) (node (node (lf 110512261111941) (lf 11745452199) (lf 14967070875) (lf 3227941)) (node (lf 237593) (lf 4161093658) (lf 61029808365607) (lf 1695879)) (node (lf 4228112407) (lf 127008023060679) (lf 62129856897071) (lf 12214460470)) (node (lf 160535408869410) (lf 8855378520966094717072) (lf 16577781943) (lf 160535408869410))) (node (node (lf 918820095555379332) (lf 11216124826914795094032) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 100615985488019) (lf 8523341855) (lf 7047274597) (lf 117657945423896)) (node (lf 53328528793625) (lf 128107668906181) (lf 9372026984762365821102) (lf 131954281152576)) (node (lf 127005875314855) (lf 1720516) (lf 9445881521099733975230) (lf 127005875314855))) (node (node (lf 1695903) (lf 132503030800529) (lf 436900846807679008) (lf 3342675)) (node (lf 119307280507017) (lf 106115691389089) (lf 132506789404901) (lf 125354795368476)) (node (lf 106113677910173) (lf 1925327) (lf 1153054011731607728) (lf 126457259802696)) (node (lf 828759099802173576) (lf 9076798002144061571222) (lf 3252619) (lf 828759099802173576))))))
set_option maxRecDepth 524288 in
private def p2469819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84024404b8042012a1dfc397077d0ef61cb83bc87830e5c1e040e78046039a075c02301d503a601180e88fcf08fc3f341e9804a07a22aec39d0ab9079e01281e683d700940f54473873611ca199c3130665157e1ce855e88eb0e6c23a4345862a0d121a0c315068115861ce856086870c541a1485f8736217a072c02301c925761db808292b70ba42f4830e92b3124c262495785d217ac18749558bd6254e2348488918f16f419f84d090c70cfc463461b8c3601ba314c00310c618a24a8c0c9052917ee2fd8002929f00e40ff494d8a7a173a4a5c4f509f21ec2336c373093a19b435386929293084c10e482d900604aa051c0a31059251e25181b6928b164c269494381c20a8a2fbc003037e17dc354863a928311a41da893f884612122b9c46b091615cc2f0493d84f2099c041493b8186070414a493980061274303865b0d2d24de10981b68bfb043c00185fd0c6119ae1b985470cd61aac34e49358b82038c151483d8b7611ac41e89338b2e177a498c023004a1b2c2dd82a8925f03741fe492d808e042a495c6cf037a1b8a494c1bd0f61249e14083bb0afd06ce0d981b10b3d249615b83109117222c08149238bd215442bd4921894612da48ec91d00dd247e24f85bd09b505de0378177123b185435486369237155c2ee440387360e5c24643fd87fa163c2014919837e191431ec6ab0c79245e2de833f080524562fc865c8c371a8430d48678aa2219c46f48a38b46228a489c1bd0e6124462d385a90e85243e2f68310921b14142a88580921705641864909842614aa421c2a305420364421490789ca13dc3bf490582a2020a44ec5a31139240e06183ec854f0b0c06182a692030b9c172808291ff0e741cd87410e261e4c2f088fd85861f0247dc5950bb51fbe3f784fd09d61c6a3f7c7ef0e1d23e635884fd0d75209e13d88268bc70bbc17880828bc3178c2c585e091ef127c26848f58a1612c2479c49f11bd23c613e830e91df030c22783fe91db127c250856091d7011410348e9878a11441f548e780aa062409748e58d5217dc001465f8d4e197a471c3a10ad5238606183ee8c1f1a9c30748df8b6e154426848dd8b6e129c2cf4831855620c246dc40108060f4c23948d984de0c2246bc3df07c20f3421846738ce60dca46ac2a303f60aa2469c42907c123461d1835290570a9415182451055233e16282fa919b166426d48cb85860aa2464c58b0541231e0238366918b126424d87d0917f00a445f48c3818e03143ea48c187420d5245fc1c103e922f606485b5052522ee19b84c6917309d413280828f93096c3e4806e8c2f185c03748b78926130a45ac595091e0e1c1ec48b3829e0472458c1cb058a22be2d48290915b08dc10b48ab83be0a82454c16d05f9229e27f84b2914b038415248a38b521d32450c66d06e5227e06e8400911702cc445489d8b4a1eda44dc5930a1e12ca44cc20b0581225e1258306912b03ec0ff489383ae0a82341c32d096d19be341860386e6180c337489180ba0882447c1c705ae0a42446c23f035e0862445c14b02391fc60c287f0911313ec1d08352910f03741524885893e16f419f850109ad220e2818200909716b44254881800603042fb86a90c4121fe19683d890fb127c193887b8a0212d243cc3310969036e06d83fe90ef153425284d090eb118c439c3d307f521c62f68199091d21be16882f890db09ac041486b894212c2434c55103be134a433c5930bb919a6140826d010517e62fc866906e5219606e833f0801218e35585fa90c30d14284834090bf053c21f8472812b0d44045834c8033080410182af00320254025485d8aaa09ac2c0485b831606343ac48598b5e0b6c1494857894612ca42ac66b06e5214e23485b90bbd214616d8760909f0f341ed484d831a040a425c4550ba121262cc83da908f0ed4217848e908b0bac17680829087076c041484184e6082241fc49f096120f62dd82f1054520ee0ef820490730cfc2de8400906f0c9c25a483583ae0a1c152483385d216ec2ee483183b620a641482e5105f1644153482d847620ae0a3808290530b9414f482784d2020a412c3cf07b5208e0cc8102904316e41ff462f8c521aac317481f903e09bc139875e903f1c8c13e8734903b143c101464b8d56192a40dc327103312c440bc59907b120561e880b890271d6c0cc87a690231c3c3be850d0f01203e2168106901b0b6c2e8480b80de0dcc30b86ab0cd5202615082a502a2039a403c31b07b920161e684009007043415e480187a2167a3ffc49f0a06134a072c14b016603923fec3cd07fd1fee0e584c48ff309e4110809b0b051fde20987788feb0f341fd47f387a20f6a3f8c19701051fbe276877e8fdb01bc01b86150d52182a3f5c5b305291fa605082028c3f199c304c06f0c12187a3f3c1af03d51f9613b830c8fc709cc39347e1830e066c04147c18b661f023efc17305f51f761dd848a8fb7015411047d982da0bea3ebc50d04fe082405085828fab000c03785fb0d56185a2ffc0030bfb17fc2fe47d387a610123e8c00306e617f4353866c8f9f0eec13f85808f9b0ac418847cb80de097c3e4c6150d52194a3e3c1910302020a3e2c19306191f0e28381df040d1f060e58290881b16d4064840d07dd1efe06682cf05251ef63de840b082a1de23dec79d081e1dea3ddc32707b1) (q (ReplayFast.packedGroup 6 0x29de22d85ad0a7a173253ac2d305aa202a539c31b07bd29be2748a6e8a83150429d880a854f0bec15380f894e307042644a6f8a7e15aa067c0a9019d29b6273833706a524ce49982a294d70a1c2df81e3055129a645c830894cf0e8423f4935889e11fa46dc3fd0802236c2ce81551269299619b84c88a5b14b44504a63879a0f62530c5870985297e252859e94bb0f7400d810694b70ca41ee4a59874e202a52bc33709852956303866094a70e8427d856a84f7063c13d831094a3127c26b4a4f8186113c3b74a4d883e0f72525c2cf1493058417d4a47852a0a44300813f0c5a0342522c245048e1772331c5fb0cc60ce2436c27f10d9290e19c86651141187e26284c30392187c19c4a41834a131251fc42b147b16741ed4a3b8362079a4aec489091e11ac4ae4a3988ca122251bc3c5078e1f4251ac28705120c4a1d9c279076615fa519c5b9085628c623487f4945f0b442d785d0945b16b422a85cc94570af40578a2985760af428f810f0c6a19ca513c0e107aa20e2512c5210b11288e16d884a94430b6c3e042d785b20b5c3024a1f8a6e173250ec7891015286e13a87da943301540974a17867a0d4a098c2c902620bea50ac2c30fc904c609882bc9427152c2b54a11845619aa4ecc0c713b1283e2c384c6941b153c2e185da892f228424b85fe94170a3c0fa4a09849a0b4c17c464b8c96185a503c5bf094e078c2694a05846a202a500c9bb137e27dc30b80bb1401280e30b8a01837217ea4ffc61700de17ec32b826113b927f616d85ce8d3714d41b9869a93f709840fa49f985820aec09d810e93ef094c4fac16f05f927ce3d887a70bce1eca4f8c03106a119be337844c93df04e415e49ed80620d4a4f5c729101527a63c6880a93cf0b0c17d49e587a6167a4f1c97f06a515ce18685730cd1278614889810525277e0b7860493bb06940fa49db83a607d24ecc2d90525275e16589d584aa0be24e9c797002a002c009801693a3092c18649cf82e60bf24e6c2550e45272e17182e10c2d272624d84c6938f0e3c1ca856a938b05cc4e049c3862e0c642cf49c1871e0e4c23f49bf82ba26f616482fa9377093416382f8937318a406949b7826a04dc2e849b5923a05ea4d9c3950726173247ac45911e926c616e85410b9d26b638989ac935f0b2c2e849ad80160054009869493570b2c4a649a985860c1a4d3c53d0b56173247ac2df0ba10c8e19188f490f70c8c43d49a5858614dc2ee49a3823a04a24d0c31106160b9c45c498f8eaa263a4c3c00b130d267e16982d50c092676165884a93371d0400a800b00261bca4ccc23d0ab9265e16582f8929b16ac4a649958c0a199419d49938926131a4c8c45308b2202a466c8cd080926260058988931f0054009800b0d5d263606188589317148c001c0030c9e08324c4c013002a1a4a4c3c01500261a9a4c2c4910b1126060e3898093071a3422f49818386230a4bfc3910c3e0cf24bec5af052125ee2db855709a125e62ca83da92ef1e243ea49758776179c247497384a214bc40549718776179c2c141fb83820a54061810303f604124b7c5d105f60be409b843508be0234304869092db155c252852a92d7196c3ea496984de0ac4183496784ee17b418649658eee10543c549638dae104c35549618e8a1064369495f8dd210643d648618e1a106436b48558f5a102c3d248438e7a106c36947f78dd2106c3c147e78fce1fdc36c47e7881e106c36f47738ee21b8420d877a8ee3106420a86d88edf0ff41ff85bd06851db6250859e8ed70e2c1ef47698b2a0f723b3c10b0202108407547658b3a0f7a3b1c6eb0e9f06f437f44d589aa163426c473b86260f7a392c01d00bd005e36480168e1b1b0c39246d78d5a1b5a379c6b50e191abe35b86f28d571b0435546a98d8e1aa2353c6af0d4d1a8636286a08d2f1b2c34b46958d621a52349c6b30d251a3e35d868e8d7f0e6443043858d7e0e1232dc6bd0cb50c5601383148d7300943f3434587320d121a0c39906810d0e1cc83428d0b1afc342433d87220cf219dc39106750ce61c88338870b1ae41c24015802a0e12005c00b0709004e0098384802f1dc400b47258ed6005a36bc6d7002d1c3639d80168de71d3c00b46ab8ed2005a354c76f002d1a9e37980168d431db400b46978ee6005a34ac70d002d1a4e39280168d1f1d8c00b46858ece005a32dc765002d0e061c08016862b0c5400b4317862e005a1bbc377002d0c4e189801686330c6400b46078cb6181a32cc65b0cb1194632d86508c93196c32446438cb6190a31ac65b0c69189e32d86268c23196c30843738d1e0dca037c68f00dd000e34780028cff1a3c34246018d42180233dc6a70cf50f2e35383ca8c8f1a9c323463f8d4e18fa315c6a70c55189635386248ccb1a9c332467d8d5621522fdc6ab0bf5188e35586228c3b1aa430e46158d52185224ec695093919ee349849c8cf31a5c24e43cb8cf60f2a338c67f0795187633c83ca8c3319f41e543738ce20dca037c61d00dd185630a806e8c0b186403740038c0a000a300c6010005181e30380028f7f0abc42145b58b6a1efa335c3950cd520f6178883c90c30c5443048418a1a21022a4c3950a910eae1c783aa8a8f0e542a3454b872a152a230c39308c1117e1c9845e87530e3c1d443ad871e0eb2476c39d11d90136010804c8093) (ReplayFast.packedGroup 6 0xb4443785d10b9e0bec28d822b086a26dc046880a968b168c59b85e70f352d0e26e851d0a3614c43c7850b09fe1ddc52b879295bf1e5c1cb839b073a179c2bf85e11597092c56f49ff84e61caa2bac797072e0e743aa85750e261434283827d0f1e1e4c2bf85ed0f1623fe22384930b4a0e342988589037602b43e845758eaa1e5c1cb839d0aea2d3c3c548cd87320e742c9858b09b515d62ba87550f2e1d042d481ed07320e6c1ce88cd0f3617a42f088ff0b6e2b2c1618b4a919b0e641cd839d05b625f442c884b0f8207040618787119a1e4a2bac7550f2e0e342ba86dd16a21e2c4ff87870b4e2d0c3cd84550b9a02ec28d8b1b15052d0e1cd839d0bd22d124ffc4dd0eaa15d436e8b510f1617045a187550f2e0e641c6839707360e741e687f5080a107c061877700622c3407c815f01762d1c2bf85e90f36168c4ff847b164d2d0e1cc839b080e104c5a14b518f2e0e5c1ce8b4e8aeb1e5c1cb839d0aea2d3e2f68b4e8aeb1e5c1cb839d169e1e2c15685750bd21e6c5a8878710960b0c599830696a30e6455b4b4f968e15fa59bc39907360e742d085a30b4a16a42d3879b0f261d043c385e1166e23ec2c9829d09b52d36061840496970a442c981c109b52d261cd839d16892d1e13b872a880706642014aab955622825a2c2e90bc12d0e3c38b418b821fd259dc5a50b522cea59fc0a905292cf61cc85a30b4a1e6c479879296771e4c0ef874096730c9c1b04b378b762b2a59ac0c5052923362de88cc96670df41bf83750332062c3c5844b105d2cc60de87ae965703d40fa45858b0a0a42477c8ef0ba118a631480ce95bf0b0c17c492992521c72468c02f11a10186095812d012e01824bec2db12f92a861c383e0920b1c845958adf0606064c0c587410d6a05fc334818f153e0adc550821d04862412596c3310ec92b7e08f8b2b03161ad43a08a9f02fe19a40c9874515be1d3445186d30176111c47a8b2d043a1c82597c5ff15052cb6105823f0582043c3188b1b0bfe1c240dd82010a1a1d1a258c3df11ae142c2584b2b8256043439082770582082c10e4adf8bd22b7c590817f0cd12ca602d8220964f174411a85cc964b00ac07c46a380de1a8a591c0310e792c86188830b05022112482c57f0af614441de423b84fa0c4204fc02106220c2c11d809f12092c7e223880a963b054415081b704820bca58dc1b90bfd2c6615682a2923b24740bc4b178b66072c14a4b158aaa15ea258c59909612c4e41b8327085a205a588c4f10ad52c3e158804102012c360158a8890cb170443249338b7624ca585c025004e1352584c399073a13522b9c5ed0ae515061ca854094b30e3c52c495d880625724c8c393132129862d88a6094870e4c521427b855609ea583c799101520ae56e882a90cb109c4324aeb85562baa537c24f14dd24ce178893290cf16dc433494f84e2253a566c5e915992a662dc8a98913f170444f48a7893e229a43dc49f10f52c162158af4914b17044524ae78b822b9a4b6c5c312d925ee252897a93131cac4c444cf804a133a392c38b0e491afe01386be868b009c1a24343804e0d0a581c2f905fa0b1c0ba860495ef1e6c0058af696032abc0754aff813a0132024c0a100912bf61d084e706992bee1d0834c95f3072c4a84af78f360054009869695eb163c1ed4af3870e0efa578c4e7066e298653083ee95df16342594ae983be16fc5284a4388aa114c521427b95d209ec4804a518a062942576c31b06992bae0ed82690401202656e88088683009c1a04987930e012c1024ae986120c2c1348a9e9327129c0ec84d289c313844c94ae787aa03842024ae5874611fa45dc4e1092622ea571c53115052b861d1835482a30a940a882a095bf0c4418482eb153d2b661988ad895bb008c01282a4850708044c3828295b709c401c820891270a1c4494ad990f22b5e2cc83de941f283c1f747db84e21f6a561c0b315852b562d582d30a8a173a569c33f06cd2b4616d894c959f00840128206959b0bac2aa85dc95970e741cd85da9593011c1044ac7808a0822562c17505ee0aec0d382250fa92b0e0a580e686b3134c1ac84da958310b41f04abf88ca17142ef4abd850e078c15244cf899e0d0a55dc2870629261e100809f0409229614488a4905f1be44c3429f905e0a7a26cc5bd0a120cfc26c49e58b8a16e44f248fb87320e6c1ce85b911f610123e9c3810d560c5401185b90fa50a2e00a801300160e1414589c2892f125424b4ab981aa203a55bc0dd0b8210844024ab58a9e20ca41dc2af10752ace19f8a3095630abc06c8108955f042c0a28106955b191c3024aab817a17fa554c22b044e1312552c1bb15492a9e0dd85fe954b02f42fd4a9f831e2a7a551c54d094a134a550c27311212a7e0bf8082953b127c25947cd83161f3254dc491096d23ce27f88f2953311a42f385da952f15442db85db02aa177254ac08b010e11fa549ca0f07d525ce0e584c8907b036441e4653866e0faa12fc2cd059e1854329844712e6097a548c8a1034a17fa547c25912e52a3619b83f09517032407c813511792a260b880f8950f071c0e187d492a316cc4a84a0b941603e2542c2d112f92a0654082f89507111c4504a8183de0a4253fc25302ea0bf253ec159020129ee30b80bb0bf524ce0a28149126529a60c7817f120229a253cc32707c1))) (q (ReplayFast.packedGroup 6 0x14043ac80bb026227dc4dd81b912ed14062d28965149a1d4c3ae844701762c6c45088a70a5e1d7a024c3cd064e140420f833f06ce0d8452d8048949b10642d385a502e6293454f877f0f420f345904a9f949a169c24f8a9f079a05cc20c85a90b422c84584859f13ca170c1ef8331065a004c597c0150d1d2c862d385a509fa00c417e8253049a0f7c17d80f9063604fc4bf835096131cf414382890d1e2b7e19883de949b169c2d2832710fa1e841e68a4c95a713f427c8780953f05cc1a088f3104e1e8a534c3cd0f7525962d1871f0b4625942d387a513eb0f3420e83da92cb168c3b0879901da1eb44af817312ba25943c1803101f20bf44fb82fb049a26860dc813f14f525962d185a7083e1e924aec5a3127b169c42787a49227008c01384009203155404147138e26257247dc023004a0a7a47bc13f01f1236e0a18a66919b070445cc2c3053d21be05b844490db1544269484592261c1a415c43508c1209e12a82fc8aeb164c259409f879a15d203bc077013d200603b88268fe301dc590428b80ee0a2a13dc07704f51f8603b8a688fab01dc46d47c780ee2a7a3dfc07710d915ce03b85728f3701dc4d0400b80ee002a009c07700251e4e03b88b8802b01dc00a478f80ee2402051c0770145178e03b85e28f1701dc422478780ee1efa3bbc07712791d5603b882a8cd301dc334474180ee1fc2395c0770fc1020e03b80828e2701dc3e346f9946a200236ec49f106d0c9601f832515a518f618d83e08c5f14c4340461d8a06127c43c8986887b10f42cf4575883e1eea201c0af021e18bc069439d937203e21cdc2cb05f50e5e19b8afc871b09644fa437f811615aa1bac175057f096417e42a7831625a203bc39706ea1d5438980770dba062c395808184de25a410e812b0586082c08682be80ef01dc3c582a706ea1d54389838d01020dfc29784470ce61cac137821d0432068c1ccc0bb0c0d0e5e03b878b08961be203bc0770f360dd43aa85eb072e100c36e439780ee1e6c1ba875516921d041cd839d0bc20b0c59b88bd05261e1c06188fa80ef2d3c03b83970eee23dc3c987d5109e1e1a1cbc71307320e5c2878b3880ef2d3c15385630b9201dc2f7841d08521e1c3bb87d512c901de15383750eaa1c4c03b838d0c7a1e1c5a5878f0c3a0ac415586dd0e8215d4203841d083e1e2c3bb83a109ee23dc3c9853d134e25342b5852f08b2114c17087c9114200b432f8685863e0d522bac74107320e6c2ba461d8c7a1e1c15383750eaa1c4c342861d0b7a1e4c4a682c3119a0c2230ec741079a0e641cd861c8d0b18f43c38b4b0f1e0a9c1ba875507320e6c2e0886f0d0a1fd43c5841f0eee0e8447b87930a7a25342b582c304960c224b2c8f70f252336137872a8c7b0a9c46687930c7a23de3898399073a127c2818aef09a123363ea8777054e14f41cb839b145a1e2c21484848fab0a9c29e84e50b460dd43aa8713081e0cdc57884c9129a030c0e0828f05861d04155829e8e2701dc389437d857a0be4098837c8d0b0a9c1cc839d09ba139447b879286eb0a9c1ba863d8a661e3a1bac3750f2601dc3898399073a140c24f8b0912ca13440e081df0b6e1d043cd82d105210dd65a5878f06ea0a9c17a80770e26158c1cd839d0b4a139429781310d0a0b0c16282c70e8216ec2f28593113612dc3bb831b0c7a0bf43ea85f50bc11f560ac838d072e0e6c24384070faa202c047808706a91f5621a843710de194c3c3463d854e01dc1c68259151e185c21b863d0b12126c0df4685854e04c41c682bd05f20df621c8a8e86eb0a9c4d5879a80ff06943ea4077854e01fc3aa825500ee1d04142c2c505f101de03b807f0ea901de1be837506fe171c03b81ed054e158c04082f5050a09542c98adf072e0e6c1ce85330f1e1cac17c82fd096612dc16181590bc217d424384290a2e23340f1868504322aae00e821e86eb0a9c03f875504aa0e6c1ce82f905860b2c59d879a80ff01fc153838d06fa0dfc1ba852f03722aac417812b1666064c36e878b01762cba555c38d08922aaa56fc2a70a5e029c1c68b4708722b7a5a8c22d000501fe086837d00fe04740538b46969f2d2c3c74b47968e2d36160822d05792d2e29982a6968f0a9c5a2c2c10a5e069c0014b4383320c2a201c42b08052cf6156818b060d2ab655681d2967716ec2f24adf963622824ffc3d1062d079e0d781e6932f14bc541898d81762c6a3cbc0c307e10a9e153898d073a0e5c3cb85790bda1d542be85e70f36092c4cb498d8f2e0a9c1cb839d131a15f24d7c0d5054926364ff87130f16092c1c6837d00fe0dfc1ba844b105e1cac13b875505fa05640b0812b160604740538b1a92cb169459d8b090f2518765a688588aeb26341fe42a78aea1e5c1538b450c3921be1cc839b083a2d0230ecadf0f3621bc3a084770c3a10d44d7461d8f2e0e641c6861d0dba2adc3c38b430cde1a6c47fc0bd0d0306ec3e8461d871a02fc05d844d0cde1a0428e8b430c3a1622153c7970f160a9c389850d0a0e1e3c47f8792854f15d43cb878b088e2d2c153850b168d0a9e3c981ed0f2e1e2c59e82f509ba0e641c6877712ca1454255869b0a3a146c5a184c50f0e07040e58741156e170436e82b902e600c41534b4b89fe2d1e0de878e967b169459e87930f1e141c0de871290df0e3456f879b0457) (q (ReplayFast.packedGroup 6 0x1d743ab8739079a0fdc59d875a87ef2d245b343258b52169c2d285010092168419287490f521e443d0841902e60f341fb87b5095e0d0c05d8b390f5e143456c862f0d52075c14384a3036e12d42cf89e50a522d6a317c3cd0b420a24573846d07be2d6c2b4c5c30ed912be2d385a516421e821fbc5a70b4a1e843c885330f5e027c317877e864b16a40248569064a1d1439f80bb16721d1c2838a9c864b14042b485510092141c5b680ed0b42077c19284d309aa1dcc2cd849f066a0fdc3bd87a709e61cbc13984af040600a41a843f7879a16840b983db05f60fdc46545698b5203b42b489610e8a1cfc3a581730a661d1c43e873d0c5f0bf42238a8f11b60bea2ebcb610f5515a607685a1009214045b683250ee6077c1e685690f5614cc2eb87a68ad3168c0b9876905fa02ec17d89c1088e15a431787b08ed301240ef83cd0b42175e281849f14a22d9c26985970b8617142eb8b5b05520fdc3b4432583be0f3420f8a27067e142426c891307f6135c4bd846d0baa166c25389c3064a002a5b6c5a70a0201242d0891103be2dac3cf85330f46141c2a884d509a60d042cc83db06ae0f7a5b5c5a110fa0d045284b678a06127c43c8b630b3d15a61148173083227042d382590ad2050c30d868d105515a62b4847e89e313c43d884f30f0113c627b84f10ef92d8e0ef805714a12d5628f82c09577076c04148b58b8a228e5ad84b48e5711b457345018b461eb42d185010f661e6459d463d8a062a72280c5a30b4e1e941e685a1113a127c451804903be2944281887900ae15d42cf405785122aea024c5a30b42140402b871f0b4a169c2d4871b0e2a1c2417480490bd611a455f8853106617844d684718b2e156c49888b48093168c02b871f0a0216a438482e90b4e1c542d2871b00921c64299871d0bd215445ac88330bc2165c2e28471126226b43348ab3070e15fa024c0570a02168c38f85a50e36169c38a85a90e121cac38e80ed009218f2395c2e90bd2154447984ff0bc2009c23886690af518f602b870f0e2e10642d385a50e2203b41d084f7090714bc22388a111ae199418d833d0699015e280863d090617ac02b82e905d616a448886b508d21cac20e848880af140431e848300ae17ac5b28b6310a52a7e550848e9067170c5aa448380ae168c5a343b1883a2d6c5314057953e2d24280863d153e168402b82e912220f345b340578b4e16942f585a30b42214c2ef85dd12221e84419846b0ab60cb41d88483017e0f7c02b86fa87630f641d8859d12621caa5b3c41d122617ac42982eb0e56255202bc59d1262020c02b812e8763123c1ec83b10b3a24c40414a9f8c7a2a7c2d185a70f4a2d8e20e8978953f18f42d185a70f4a227424f88a30b420f3420e859f05120a1c34b899786620f7245ac72b083a22d2419c5eb0b4e16942d089110f420ba44198abf0aae257e0058013002a1aaa31ec5a516c62cc45b1895f0c7a2ccc2ca850108322a7c0de899716ce1ec43be8ab30bd21544018831b0e620d5413b8b69873e15fa5b3c4fd09ea1df25b2c5a714992a7e2d381bd153e1e7a5b1c95f0c7a2d262e185c516b62ace2ca83de932f10645a48775132d18f62d28ab30c7a2d7e3d4874f88961c0231ec63d15661d3c4af85a90a022d7c3a28b590f552d7e2d4844b16be1bba3a7c74f16c314cc3d3474f88961d3a559c63d166618f42d28b310c7a257c2d4850115662d7c482c9050e952d7e2808b5912512d762d3891116b21e8a559c4190c7a257c2d381bd0f3e0f345598b490ef92ace2d481bd0e8e169c3cf83cd083e289c52d86a1050e23724d0c0bf0df918f62d485a70b4a03b42d0863d0f521e743a2849f079a01242cf8289050e2acc386463d92be16a42d385a50a0203b42d0863d13421d243d087b505d217a441985df0a9e11b404f88d716b70cc419683851613004c00a8312934316a42d385a50a0203b42d0849f10fa2d2c1e689a10b3e1d2c14482871566005a31ec4190b4e169431e87a1079a2d2454f877e8c7b127c43e841909f216a42d385a10c7a0f345a48b090b3d18f60768779086200c41d0863d06a92d662f4855110652d5e009801500161aa25aac55710652d4e05f86ec92bf168c07687ad12be2d1c2d185a70f4a0f3444e80ed00921e0c5a48b4f914e1ee25a4c03109fa0e845398354968f06f43d94ab38662235a51dc4a30b3d268656685e9093e154427f859f09a620cc51d4965865a12e249fc5511531140649f85010b4e27d438a493f8b4e169428089650b422684203841b127e1d743ab8ab30ea126862808965127e169c3ab84690b4a1d742d0841d0fea0cd419f8751006213f431e8350927f14044b28b49127e27d42d385a51696293249fc5a70b4a16845a385e7076a2684234893e9343169c4d08a4c968f1e8c5a387b496970d043d088f30f4526863d1842913412d262d485a504aa13e44e389d505fa27dc09a80f7037207d41188aac968f108c55949a1864e0ed4285836110fa298c1a2480983c62022280c5010e221c5c4d08719167702ec59ccaa715c526862d2871b0e1605cc38882fd0262111c54788a70e39140628089a1166f06f43ad49a18a022684599c1bd0f4d268620c817316662cdc01882fd04a6093417d80f91382268259bc1bd0ef92cce2d38a4d16430f3454fc41f07b529360de879e8a03) (ReplayFast.packedGroup 6 0xbf417d892b84a6267a488c15b02d21812465c7ad112f1c5c504878901da047c165839b10e704c417c808d12392026216880890c70b54524485387222652414c16d073520263ed87990e3e1e0c0de84470f6628145a747db85960e6c23d85d08f8716fc55e476989ee0e8412889e289b30abc0ef85bf0a0e135c2cd82a502a203fc3e144d385960af21fcc3d501c202e442f8ae686d327bc51540db894e2dba024c0111011006600c87690b4a16a43a480490dca036c197c2af01ba108455b8343008e041a06dc5a500321c6c06d8b30848b0c9c285881881b716942d480190e920124372876908420f344658ab6803316a402485a112ba0cbc1b4801912221b4c38486b501b60fe43a540db884a11a42a885070bce24fc31787cf0bc2165412280db01050fe600c85a907f214cc3a343698b5200641b483f90e8d0da62d480190e8a16844ae891100921b4c197870906d214cc3a5872108421544283827308961bbc3ed857c87f316a400c832f0c7a1c2200cc86303be214c2d0801901ba0abc414401990c6077c429895d0092168443986e30a661b9c2a885071546136426a8b0b140e134c2c9859b07f2178c36882ef04fe086400c821e87f317941fc82a890e72d24526486390c6214a432c0ab034e2202431c32f00922ce436748538b4e0cbc38a81df00921b7c4ae85a108e20d04528893d0f3d0da6213833f008e1424431897b06d20e1c4cd846d10e520a645282a50b3a0a1c3e9c0dd08422adc52e83148df3166c54c8b6288e3011c284883a86ef02ac562432f86ee1f4c4ae832f0b52012448886d3084a06644aa43778fa6257417480490b46169c19785eb0b422afc1bb82ad16850dde2f5883305d21b7c4bf846910a611c42f0432f92560cbc59c8910865f24ac3e9895d0b420ba415688fb065e037458c829f1052165c2ce81c116b2219456981010052225c0fa432f92ba1f4c174892b055a23ec2d385a10df2165c2e185c516320a844af80d503c60ddc1978ab28df3169c3e9895d16ba14cc3cf849f0f3a0ba449582ad11f6168443e83410e5a112c37c86fb134a062c59e812b02261e4a5a5c0dd0842041259cc421109d24ae0f68049167224ac5a4cb4912b92ce6024895d0fa616a43698b590dce14cc3718a4d893e01242d486d30b4e1b7c2d083cd0b3e0a241438adf0dad25fe005801516f91f4e3e9897f083a25fc3e98049149a108436a4a4d92fe1f4c526897f0fa6108459c4a05904e27541ba8a9d0a5e05845024b3980921b8402486db093e12cc27f813113761b9c297844706ea202a526c42103da0124495497f8fa6169c02486df0856169c52685a70eae1e743c280490dbe1f4c4ae85a5085a1de45a5882702c205d429789d516722a723e9c97f109e1f4a567c5c30b8a00523e9c5a7149a169c488895d0b42127c43e83410fa6170c2e289a48fa7127c37c89a508ca0f3c4cb859f050e0a243e949a596b612da37cc49f090600940f184b706621be4355497f934a2cdc5b289a5171a16a45c98b3303da2e444bf844b0ec525fe08f80dd12fe01240de81b9088e1e34440869b01562d524bfc5a70b4a25fc5674b93837a1d1a5c8c33f156d2d964d28b64971f02842be49a58b4e2694529c84f0ead269642789a492ff105412a82fd02b205840ba89d514a6040c11a802912fe22224d2c95d0b4e16944d2887d169526962d085a712ba1e742b182550bea21f43bc83db13aa16544d28a52971b01242d3884f0dbd2e2e34b803b03fd25762d180490dd2169c3d2842112b920a61568b8103ca20a25c4c2af02092e1e15781df053d246e2e1891a970b171423685e497070cc425b4b81832a060c0414aa18b8a11b42ed47db8fb62a841de4b7f83ba020a5bec0130dad2dee166825105f12de60c4808296ef02ac4404b758016004c00a86a08f871efc3e14b738ab614020d7c1af0a552dc62e28b5a96df078c26b4b6d95ba178c3c3405180a2007a5b5c76d16b52d9e161853716c3113c2f04b39846a2c7a021c04316712b160b08ac496bf010c0414b398312042a567c5330ef92a7612a8a529533140c43c49618076041a44ec51b14210c9629987b280930124192889d0ed211a42d0841d0fea0d0c4b085e7076a12124b0c0490b4a2584513c7af142f14cc3da496180920c9444e876908d2168420e83cd0fea232e3dd83428093012446583248c5f154431748cb93ea2442317c5071195140626d86bf09a50126280804903be0c944fa862e928b13dc1a6462f8b4e2dac3cf862f068224f629987a311b7141c2a884d48c5f169c5b5879f0c5e154429987a28c5f14242d38b6b0f3e168458584d30b2614cc3d185e70c5d232e4a28a988c5f0ed454b87cf10ba020a280c5a30b4e1e94192841d1279120e2ab84a509b5100e09c8402864b140402483250c5e16942d4874905d20aac24187af0a661ed42f4827d0611120e31785a500920c942d48749055614045af84830f6a09f44ad850d159e2bac3e344838c5e16943d484190ed2027c3bf879107c603b448383a109051da62d285a70f4118be192850116da16a43b4862f0e891da62d48b6d064a1404024844b0c5e1bbc31e87470a662412317c0490b42077c17482ab053e0a8401180e3100207fc3b2801b146912be3338a1687ef077c10043258a0201242d085a50b4e16a419287530eb2)))) (q (q (ReplayFast.packedGroup 6 0x1cdc2eb83e107b60cc44ff40cf82ee1c7c0b587b7109e21543d280cf00522a445028782952313b419b8351063605ac1f040cf819e28160bb8b47127b0c9c56040cf82ee1d843d687b709da1e643c18343082a2adc3d2833711a2033c382816d05fa0bec1b0824d0c0a115c09f83f0819f05dc14687ad0f321b2c0b580ed023e24f41f583ef08ae030c06781030c5a05f40c4861b0446020a501c4c10ad526f60ed826303fd1f564dd8a028baf127c2df828703c6036c0db84db09fe083c109855e8a8705844de447183ae287a0bbca9902d611c42a187d502ee28143ac417783be16fc36182af007601042eb80d501b21c3404181771125175e2df87c3054a0a24386454388e22a640b585430d860abc01e83450f7a011c55785d692ab14cc3d545438eb21b0c54c82af02d6255437e8543008e2c9c06e80d9068a175e5728abd0bad150e3d487890ef60d0c2a18ab70f39150e05e84eb066e233422d88c50986131c2a18a90940b0abc502810a8a0314dc28047db855e041c08289e300761d542ce8a3507b911c654c82af02d61f6c57e87d508e12bf654c816b0eba2bf43ab82af08aa102c46687510d6e2c9c06c8ae5134e1d7a593c047055e041a57ec16b007920ee281883a82ef129c0bb47d583be16fc15780dd0faa229441a896106292b9602385110f7e0822562c047157b0c9c2878366957700840834aa38f220dda407c047055e0374407403d855e00f2466c4eb066e1e5c466493f8c4a03023eac0dd0fa9218e2e68863127a146c49f83ec95332a64439c8730eb10d8605e8b1a807b170406e87d5013a041c01e834280af0c9c2858360807b00f402b409d8b8203740838105013a1d5254cc7db0e1605ac076844b037206f41f0875b11020c9c05480ad109e1ef43ab845507d92a362858b12922b024423f489f84a6181226cc59d00ae227a1fcc69d0a9105ae1fc87610f5a05ac26c84210f4a1edc203842d0f06297420387b7085a1e0c19b88e909d60abc06180d901fe0fbc5308587098e07043db8783066e1b2c3cc81ff040a1efc3dc851315fa14e42558915063d297619b88e909d60abc14680ed14ba1c140b680bd05f60b0c14f81c1098e161c24d83eb07de115c3144a5d866e1e64076811f14ba29f61e380a907dd29764628a4d910229260d284c6943f07fc131892b84e2020a1fcca1f0eb205ac3d484d9055e0fe406180dd01b203fc216879d080e1b0c3bd84eb066e0fbc53085870a7a131c3d581c10f7e07fa1fcc7a907f20abc5248047125529263ce84070f120abc3bd84eb066e255437e80bd119a116c22e8a4905f60be40b488c5098e2aa44bbc1a512ed292616185cb14e20a7a515c5fb0c8a073a4aac0ed023e219616582bd10ca0aea1fcc42706860abc2e0883507f225543864a1f8fb6287c22a84210ead287e3ed816b0eba101c50f80c301ba1d5c2168a8d0ea123361f585870ba223342634a1f8fb605ac3ae84d9055e101c210842d0eae1d44275833710960b0c14f81c11525281e01d89e3020205f4041437785960af41cd837705f128160ac839a93df0cdc1a8473b862e1cea4f1c041031204024cac17d16f10fe614483f892bb23ec55d829e92ab00ec495c2cb119729f417d489788f60bea26cc16b080e03b426c87610e161d643ae844b084210b43ab88970ea113660b584d90f5a1ea43c4871715aa232a488c2f905f6094c48e44d982d624ac26c844b0e09136626c844b0dd5136621084d912220e54516491188aa112c22389110e0124ae0b58407051a03b4495871f0e361c444318421085a1c543878455145a0cdc2a183f1127f2a0c31580ce9257101c08f816b051a03b421087db0f321edc3d284ed127a10b43c1833707d60fbc4688457019e18b430d824d03920be411a84c8922317344d3854311eb06f434d489788aa24f432948738f121c5c44b86fd105302f458d8a0912212026043891c8ed30e6c4dd8131123a0b2c04682f88c970cdc37a44d98f0a1bec0b680bd11520bec58d892a892b00845af4177849214020b5c16b055e05dc3b08759084211c6404875682ef05dc3d684710dfa0486165839b02420af2238c1770f5a1b0c3c4816b01da047c2388495068213643d582cb073626c44394495855e077c06e88a5170e1f0c161870d05f600ec53e417782d605dc15781df092a1c140b682fd05f6092c1618b8701fe07fa24ac8290ed105de08f816b03be16fc20380ed08e21da43cc86cb02ee0d043d28a5109b21ecc3dc8375037622041e380a901560fb422b8589057a0b0424a82c70c9608320bbc0dd02ee2e1c0b089e68ed311c40ef85bf01da218c0bb834114a226743b4480988aa077c2df884b0b9a0b0c29b82a10b3614023b4c79f05960af40dd8b7682ef101c15781df09760f8c06e8427114a2e1c3e182c305f20bec125815902ea0fdc0808507005200ec00b87690d1d05ae20388090ea61d84385875902ee1bc4210842d0eae1d4422a816b11ea02f458d8b270c0905ae0b58ae482ef20243ac87610e16101c3a985bf051a03b408f8421085a0d043ab875108aa05dc23f83a3127a0fb449f813f109524fe067862d164e186a49ec3c7037222020bbc4fd08aa1d4c49e89b7164e05da49eca1f011a00bc0fa81bd03821d6c24f84da901320243d687890e2e2824465c8cb0dfa02f458d89119222) (q (ReplayFast.packedGroup 6 0x2ca25dbc257049e202a1dcc3b90b012ed6165889d8b4617442e782f90ace22725d9c45507e12ec609a8808963b2c7434d413d85be0af409e85d086cb0d941cf856a90eb14e443a4baf88920be417d815b151d2eb656b84b69757006422581bb11022ea62568952974f0b7415d822f0b9d2e96283886d8b6e21b25d1c1d7143d2e862868582973f16ec2ee85970f2e0aa2434c5bb0a0e21a25cec9410da12e6e28388de96032c040834abb80462aea5b9c1dd16e52dc61ef856916e2167a5ccc6a909be1a825cbc14501cd2e5603c80df0625297e2e18a5e8f970aec09882f9044a1f2a5c9c2d902822a425c6c197170200f25bfc5a7066e13ac26348f7826a23da351c3950d4615224a0c72112821cbc16287de92a702b42c4494193ea1c843968913858a22f2317c41d08d20f3441085b9122625d44a98941090a05141a183bb16fe18ba5c5c1df1156166c26b49438512250a079c8490965034e07980d302d618ac21a868b08c12e160d384390bf9254e20e89528e2714441da84290e252df62888b79864e12e23ebc50d10821f5c25c83310095236e0ef88da916b164c45a4b7788da2d6a518c1a50bed25d620e8a308e27217438947bf8f7e09cc0068005001e1a4a01cc039003d24064ba83d38b76178c48040e587a611b407249418bce25025b7c35f0b052db6302898d0f952d9645e874896c713942624b5f858a1d12293c527048615724e1c3850026270a5aec785101524062f385df0bba11ac4804b4f8a621cc236bc00d000a1b5a5a4c51b0d352d0e1e8801681cb10140728444913b10d444e4b2f8c2a0eb633a83ac964f26344ef4b1d8a3621d624c84c287630f3443a876d07612c3e21c866e95fb10d41e2c3c507d52bc6075810295cb143c40d4ab1830a2ac2563c33107c12af61298a4e89cf14f427384c2954b0f841e78b5a8a8f13ac26f877c835725f415d85cf0466148c0d585471543192435249c3801600544e141ab835625f22d9c139052504de17d82f9011a04da0d0c3930341138e2d984e293ff16ec55040498b7e012247dc5a713fd1f6600c87d891df0abc47d45ad8b6223ba0b6c38f02d914062d685008fa70f343e94a078b622bc242ac005140d138e2718854943f003c50f4aa1855e2db2024c2870091014601c80508c5f16e43174a9980320a523f8c5e90fe1037e14480de94b710b452d48bb8b6222ea37cc5910df120fe281883e8dbb13fc36e4a93832a2c3a341c4a30d05249e2f68926952300641494a858b722e12540c5b91541246e2db891a890716dc24140db8b7e036a3edc38b0fb5079e11f81e694bb01040ff4a5389f207d2071c02301c6020a527c16905f9221e2e08886949b004c0058b2e826f04dc48e49df82ba277a4edc9dd13b506ae15d81ab03a128be01881f4942314443df8a1103b6080206fc0df022202e2508c5110f7e2b1c0414a058082042a4ffc4db066a0fba24ac42f0e82041408580d909292676026810092ef109449748fb91f61e1c0208197021522ae2df88aa92df27645144959834a25f248bc2430ac122de11884c48cef184433b489f952a03e2431c3cb0b1120e60e08029040511c625084b2819b17ec3068036807b03343b0803d0e9a1eb43cc822794960b1403fc29301520be417d8291011a089c03f417785fa0d8444f40cd82ee1d6401e8745019a11c2280c2d110c60a4c1f385d0819b033445b87a905a21b0c14985d1018620e43ce83e70b12124457a850090730f3441c8910916f1e2416888630526174456a83e712dd14061688a850b9e0704280486385a2162454284bf0b9d033616884210f3a0a4c54280cb019a0be417d8227011a25da0bbc03d02ee1ce45118a530842218a44bcaa50c2d21ce26f88b682ef225c01e81770e7111c6238887291df1024277833715251f66477829288e300f4238873910c611c4385803d0e721f6416d83cd007a1adc39c88590ba21f04061844f0eba245c3b74915879e14645ad4471807a245444b8470922b1f6442749118526293c2e8489785a2225c5174855839625623ecc03d08421f643a287170eb21e7416887c110aa116c2e782f90a36095450848558e8a0b442e847d9884200f44ce803d0842215448887d908e1244637789150df51f6616887d890ab00f4076811f084221543c487450e2e1d643ce82d10ba21174447891090ab108401e8855133b1ce4431ca230ead2156210803d10aa1c2448a871490ab047c210886310a9245622a8a2e90c70b445404855880e03b439f874308aa218a3edc01d066511c64ce8742834310d424b41778e7e0dda0b6c08f123905ae0468914819f14f454e403d82ee033c15787610f5a1f6c382816d007a16fc0ef82fd04960bec1618b87112603545c5403d82ee1d840b580cf0fb61eb442a803d068a011c15786cb020e042c55780d5034202941b183290e6e11c434b48558f6e1e0c1a18ab70f4a105419b8a5d01860fbc1e183da8fb705dc3b0816b019e0abc36588550b7e077c3ed80d501b21cdc4ff803b0d2e0a1c2538b1c93ff0abc365810b031226f40414855823e1eb415786cb0f6e00f43d2885513fe1e0c023804302162abc041815903b60bf412581fe93ff03b4275833714ba030c1f78587078e29322ebc1a51101033e0bb871f019e05dc0b5884f0bae29e45a345d782d605dc1a08b470d96) (ReplayFast.packedGroup 6 0x1d7401687a9176a1edc39986e50f221b1c2f380bf0e021c4c5e887d70f5d1d3e1658522892b1b9401687a9092a1ccc13781a10cd7064c18844958dca068401687a9092a1cca0c8c3d303222402309c2ad060e092c3c980d9020222fc14f45cb8082184c14489fe805b00b4513874f095600b43da87910b960c9c1ef83c30cb30064223852f0b120dcc0d4849c8b9719ac17a84ab005a1ed43c886c70efe241c1d08415088e14bc54186730cfa197c3328659063e0d541a6833d0b96088c3e3812b021a2d322e5c69d0a5e24542b5854b10960b7c2e58a950c2d245604481f304b519ae01687b50f221d741ba852f0cd6218e16482c7163d19ae01687b50eba1e441be42f784a20bdc53384470286202a07ecb8101fa20c2318c42d1589184e2dd82af0d8e00ec02086a90bc6224a2bbc04705620822069c42d15c900b601680d3037a1c6a0d0c0bf0e01034e01687910aee112c38081a101a61d7413e87cc834306843a481ed01a61d742b180190bd21edc16d81aa834300b43c881a10aef2cec372425d817e1b920d0c74f01a61d74155827d0316256c3db81a10a220d0c59e82ab00320b0c172884b0ba21e8422785c101ba2b9c41a8bd68343034c3ae82ab04fa1b1c0d0820704ba1e3c14e8a9284bb034c3ae827d16790686069875d04fa1b1c020878f1679024e01d8208809f075c100402d88961c04069875d0ac600b40c580930f6e013c59c87a081271b1c2f4873314361e2c3f2404f909628b411a84470a3619aa016c0d30eba112c37284470176158c00c8791005a17a43db869b0a36147428f85cd145a11643ea8631021e0b02016c0d30eba1ebc22587010dca106422380bb0ac600643c886c703421edc2bb82c30e661a6c13b87e50a36147418481590f8e17345168223089e116423c87a1013e0f341a1877f0faa184c32a8605009e00b454480930186097420281ed0b820ada3eac01910c515de22380190f222d242e741a181761c04069875d00321e440d082c305d225bc3a441a181a61d7436387330bd209dc2bb416194fe1f52069caa317c2158c00c8791122a0584372817301760bec17e8229137e111c5b6816b011203e406983e70b1214740d0869a82c32f940b08be297cb0bec1648be38e9e047c076856300321e445d584470d36147428f8589058202b408780c10c4a18c248ac4190dca2eac48a87ae97c31e4411348378a1620da485c5a9101915de18687c70aaa15ec2bf85e1089e0e7c2bb890b08fd2f7e1da842900ad2c964b3873282c7058c59241c790a6071c14a490f8326243a5eec7930e652f6e188830b05ce20025eccbb50f6d2f5e42a86a894bb0abc14381d714ba27fa5e9c2af01aa0a244f189fe844f00641134857958e1fcc42b86a896df1e445b3c2c516a316a452fc13100fd12562f587b7092a064c095810d0e92267616d82bc892b064c08f84770f221b1c5e9812b092a1e3c08686e512ce1ed416081a7147d1256156819317a604bc3c7805b167a0a9c1328793092a03644ce489b80b604ba2bac575065a2aca2bac6710e36297c3db857516ae14a45da875d0e6609bc10e457594be1edc2ba87b50ce21c6c00c858b0b2a165c2c987910d8e10cc09e8ba707b614bc203880b07be12cc44d8bc70a46021418d84dd0efe1d2416183a50f0e0d5401686e494bf17142e18b568aeb19c438d850d0ae919c62c981ed166219c426e88370fdd19c62c98b31003212dc18d84b3037212ac0f6858b0b2a165c3c8832707b62dc43bf8517080e1edc2b1813d174e19c42c4851d0cf627d634c85348ce306e400c80ad086e2c6c303869b0c0a19c428d809507ca173248ac415151a1dfa468c5a509d60cdc5b3435b87b60f7c1ad8b6e8b5b0c84560458589fa169c0e583370b5a2dfc47484c908ae12642c2823511a119b62db8a5e876306f43ad83b10eb227d41d881bd023e1d6c3ac80190ea606e42238bad064e1d445a88757122a22040568a7d0b120cdc28e866c922b0c9c07680bb08621f4448a83da96a300643a983e3079a0f6c21086d50176181c3e8867114d314742c449f5880e102c20a875714d21d421d8c1b916a20ec43af48d3864e234a1d8c1bd0eb60ec40f68bad114e0c6c193875d0ea21fbc20d803106a20cdc4fa875696a30ec423b811f0ea628fe29780bb0cde10e41608b5105790ec623b81bd0eb607b408f87530daa06e439183b10ac614bc440866f085628fc1f08849014e02ac2198ac712f20c9c19684b30d5e0b044c78517041624dc266852a87631d6c3af8bd707622c162858b7887631d743a883430daa1d6c00c811f0ea62204582842b147e02b44bc8589076214743ab869b081e0cdc57e4bd78eb6229c3af4bd5808e14241024bd3832228625e8c0190a6219bc2568bcf886e1622459c43f11652f3600c858887ef141c1fb4bcb849e095c30d440187aa035c20048d191a2202a5e4ca370b11034614a8291027e0342291cba705760af42e78523034e02ac0014bc7974e0b6c42c897d0576173c05481a513152f165bd8bc3059e2eba5e1c52f0892202c5478a4e96130ca41908b0891c30e1400a800b00260c4c18b83d8854b16741e188e105492f0629f81c9099100be0178bbf84ae07d2488c2db12212a260168a88977b0fcc1a04bbb903e0822517c4ef145d2d9e06488bd14c22d9c1f84bb9903e))) (q (ReplayFast.packedGroup 6 0x16542e2838506420f7a0cfc07b0b86288c365411d866e00b2038c97915ea20940078005001a1c340388079001e0014006811d089604ac353407180f616a400782270dae068403c8005001a1c3436080c9051a01c435e819f023a0a54096844707c20f6c1c583c30516162428c81ad01761f420d0c02700460ff4227807b100a16e40d04227801e0014006870d044e112c353422780f600840118103001e0014006870d0d7a062c11386ae8433003c002800d04321c34430840b16721b0210cc40700f616a4013800f000a008c006821912c620141fe85b9089e068210cc40700f616a401380210d7a003c0028023001a0864357823904561a5c0818a33031a1b04353840f0d521aec56286c48473086403d8407051a0acc55d4219880e0084011882283432034365407b8d6a01ec2dd86cb001e003400281a107a61aba0d0c6b500f616fc01685bb0d96008c0128219053e0b0c4a686c903421704360884b0d86243c13b86b28433086435a807b0b761b2c2e086c10b7e00b42d0858f001e001400682ab055a1ac436b84ed027a2e9c05d81bd03720f7c4b586c506360c9c35d83370129086635a807b0b82003c002800d12c60ab410c41a1800a003400781a10d4d086635a807b0b821b040078005001a0bfc4b141a18d6a008c0128219053e0b0c03d85bb0d9617043608573001e068210cc6b5001e0ab40d0c0bf0dad01ee0d086b700f61ad40128023043208e414f82c305d21b2c360802100460cbc14b42ff8042008c203840b05fe04222b9c02100460cbe080884b05ff066436142978032003c36b80bf01760aec15e813d170908e62ce86b50d7a003c002800d05560ab414b86b10dae02fc35383db037a06e434986c507be0c9c2188477032628fc4b386c88433068435b86b5004a003c0028023001a0aa456e82c305fe0ab436b80bf105a1a9a0d0c07b03421b0400786d7001a00144b189bf0d6a009401086bd043202ec35882390e1a0ddc3ef89cf088e0b0c1258a8f1262080c364859d0a2210c41ed4239817e169c35a80270d7a11dc5e886c515d2234c01686bb066e13ac57e866f118a146c26142198d7a28020d0c0250d6a008c010800f000a00340d0870d088e086435882af03fe2b2c14f42198262006435e8a7f02c226ec40580ad14d1068635a82190d620abc0d042198856008435e800f000a008c006810302b2063409889bb02ee1a9a0d5c46912ed01ee35a807b004e1af40078005004600344028ab7079a101c20e841f0dae101438686bb089e22cc22586a716761a4c22381ab0d6e04ac0ac8a670d921a6c13b8519043208720d5c4470d7a04c43ef89cf151e0b1c0b58b6c834310ac55d41918dce1c743d18af90e9500b600c81ab0e360cbc3da81a1005a1ea40c8875d033217b442382390912113c3bf8871077606f43d78ac716720f6c02687a10786040c207890283570cbc3da81a1005a1ea40c8875d0bda08e443883bb04fa06aa197c5cb065e158c2b987490dca1c6c59887330e261eda399c239005a1ea40d081910eba06642f58a39153e2d5c2388a790a2d1c4e00c8bc68e0326a454846e5847200b43d481a103221d740cc80190d8e07b415881fb03fe041402085330186020c14a8223034a24640e845738b960cbc2b18a170f5e00b43d481910eba0684156819912ae1edc2b18239003215cc143885712420f6c19385230b1e145c16188ee8b9708e401687a9034206443ae81990032172c3db86e5178e1d22372c239005a1ea40d081910eba0664156867181b204122e5c5eb08d61222197c1910eba1b1c5ee41ab805a1ea40d081910eba066400c86c703da0ac418782c30f1e1e2c3a481ab0f6d08e60d0802d08561ea20c8c1a1005a1ea421582390e361e444dd8131032204940bb4191865e1ed45b7874904721c6c33881a101da00b43d487910d8e1c043b481910f6d0cbe5b782390e360684076802d0f220f4c12a84f906fa0b1c164852f17860bf40b688090ad6276c550854a8473172c0d0802d0f5210ac5b787490e66068401687a90d8e0cbc11c45cb96de1d240d085cb17b108e61578ab1040a082411c892a865f0cbc3d78b6f0e921e4428687b5176a0df43db82c705921b945e18700865f12ac38981a100321e445b78749065e14c43d081bb095a2f22389cb310e351b9601687a90342063415785cb02151aa6298844911fd15d6224852f0ae915ce0d0802d0f5210ac56387f30d5112561338b1487a70b2c12ec0190a45068637281a10e261ed412e875d092a0ad415c857307a61eba2b9c11f005a1e445e8425d8fae00b43d4857303260974380466b84fa0c322b9c573005a2c943d44573805a1ea42f685730f6e158c24a80190d8e0b0c335841d091e0eec3c78749056e07b40d5466b85861b9401687a90bda1b1c3d0866b0fba1e3c5b2466b8f4222fc2b9802d0f521b1c0aa8475070619ac4938082917f0b0c37282e516c919ae12485608ae700b43d485ed092a1b942b982c305d21d2415b862f117a1e822b9c02d0f521b942b98193034115ce01687a90d8e15ca24ac4950e361b943c8866b14021d72335c7130f6a1b940d0802d0f5217b439982770cd515d61b088a087a700b43d486c70aea14345da87b707a609fc4b84495892a1f5e3da87138dca02fc01680190f2214bc33784370b1206a451f4495892a) (q (ReplayFast.packedGroup 6 0xb96171811d0bb9060e17281830cd10cfe19f84008f5f04742ed47a9852e06b227fc1df09fd1e8602081088f37203c0128ab68f2702fc3704791892600643c78897058e2aa417c478f8592056c17d478b8f1229ec48e42e58efe0c2417286ca8f0f0ab44ad477f855a0c2c18882810d6d1dde36286bc8edf030c548430185620c04364876981b20a7a324c53d09ca0cdc53886488ecf00644fe475d92fa1d122dfc2af03be16fa3a4c8550e830364041473b84560aa2399c3cd05c2167a002c00517b5184e002861281fb001407e471b800a2e3237cc00516111b9600289948dbb001448846d7800a2842365c00517011b2600288008d8f00143f8427b800a09ea362c0050fc11b0e00287c68d83001451a46bd800a1e6a35dc0050f250c4e00283128633001418c4381800a0e0218bc005062d1ae6002876e8d6f00143c740a3800a028a2f1c0050bc51ad6002878a8d6700143c346b1800a1dda334c0050cd11ab6002874081070014041433986722722354c739120a1bba336c0050e75192629e8a07018622e44a64647852e08ac0ef81a08c7b2d845cf46238aaa0bac2f044bb8976266230ec4bb122d149e25d8526805b2e6c016460b96e600b2300c63d0059172e336802c8b7f2f5401643f787ee00b22dec869005916de5d2802c8b6b21b401645a1971600b22b9c8db0059158643b802c8abb264c016455b91f600b22abc8ab0059154e574802c8aa320ec016454d972200b2296c7c300590126024802c8a2f1ffc01645158df200b2289cb870059142648d802c8a0f20cc0164483890600b2282cb590059140e41f802c81b7036c01644ff910600b226dc6dd0059135e30e802c89ab294401644d1918e00b2266c867005912f6535802c894f229c01644a5952e00b224fc8f3005911ee43d802c88af248c016445192da00b2206c97b00590ff625d87ee87cb247c01643a3921a00b21c5c8dd00590e1646f802c86cb21f40164359910a00b20f2c1e5005907760ee802c83b3076401641e383c600b219fc33f00590d162a9802c86871334016433b8ab600b2197c55700590c862a6802c85ff129c01641df83be00b2171c5b700590b862de802c852f141c016428b8a0600b212fc509005908e625d8514845716fc01642278a0a00b210cc4bb0d7107a625d81e883d712ec2ae41d1897607aa0e3c4db005906b626a802c8343135c016419f89a200b208ec55100590336252802c8117127c016407b89760d12038c4bb0ac1009e25d8512804b12ec1a1402389fe00b2010c4bb0a2d003e13e8ba0801b0c34185826f056d00160108005001a003c045807b043201c423b8027004a1af42158429083a1b5c35d86c10192244c45e88590d6e0b0c34b85eb11a21b1c5e884830b6e1b1455f849f134900860388005001a003c04586a700f6213c36080210dae032448988590d6e1a5c0c985eb091222cc09540218042008c426408b80f601c4010800f000a008c00680bf0d5a10ac08181590332233c357407f87120efa03cc0c910b101c603f807b0b520864038808b08421b0421686bb01da003c002800d0e1a0a3403c8027004a008435e80cd0d4e062c3b382b10d6223e42c281bd03721b1c3628881093e02b4054829507da07bc22a86970b6e23cc47d86c90a6e238a066c00f000a0034225870c80ff022c03d85a9007a003c00680050d5e086403884210d8210b435d870d051a1af403f86b10566161436380270042008c0de86c5020223cc0ac88270d9101fe0078005001a1c3410c807b0b5201c404584210d821abc2da842d0d7603b435e81ed00fe0b3406682fd115205d430b86050c46191c0608001015229f414a833703a103360f6807b004a008435e824b04be080c12c83a30112137436483530a0e0472045c00f0dae022c3608071083e1aec002800d0e1a1af405d8447019a14bc45087d103521f52066c6c900f616a405d86bd088e2cec362869b114e147428d802d0b1213ac30c84c5039a1802045c00f000a003403d85a904321c3436b807107c610c4064808b07da033423d80f8819b003c03d86d7117a003c002800d0e1a01ec2d482190dae032403883e30862022c1f6845108ae113c206819f03421a5c1a382c3019a1b1c19d85b70cca17942a886c9035a1ac458681c6835b009c01286bd14a214b436240cd801e01ec2d486d700e20f8c218808b019a1b142498588819b003c36b807b0b520864064807107c610c4002800d0e1a022c20680cd07da115c1a3802700421af419381ad046213040e586b10a1e1fb4044836509621b220d6ca9900f5033603d85a9097a0a52045c07b0b5208640078005001a1c340d08697068e03241e183c7117a0a54066845707ca089c58681710d6203e4044808b035a00b40e6822b17320c9c1ef422b8d7a298428d8a36835b01c401380250b6e06b452885370aa21b1458886c8844f08c403d82190d7a1854305847b01f22a1c01b40cd80f616a410c88bd01920a5411883c7001e0014006870d068e0fc411381cb039a08ac4b580cd11ed08ae0b8889e844f08c41a3833b0cce192411381a503a1089e333807b0386181a0d6cb0b06be0f7a0d0c34700f6032445e8bb305c20b8c14a8a2d098214dc363885316162c3428486b0833f01ec06480250b26162c0cf81a10d9628b45d9853706b200b426082948343) (ReplayFast.packedGroup 6 0x20438b8575007a02543bd802501ae2adc37080310282018c0e480bf09da16943d582f50bd21eb44db89b5011e15e2031c0810e2e15d404a877b004a035c55b86e1006228bc0a0828d07c61e240dc80bf01762c6c31c865500c602341228069049a05ea122c08d0caa277c130406381f226e4034806311ee0bec13040d781021c5c3a281cb007a15d42d287ab108e19343ac85e90f59025620f80810e2e09e4599403d8aea1eac04087170cf600f43ce809503961d1406b8407048a05060128ab70ee5035e0408717012a072c3a2867b007a1e7406b814104f21dec0128031156e1b8213cc575048a1eaa0a0c0810e2e107c210877b00621b8206bc03d01021c5c2768095038a072c0a0879d083e108446b879d083e1dec18d835508421b8405d80d700c6023c1ce40d7817615d406b4095807a1e7404a85b90b821d743d6409581021c5c01e879d04f2107c3bd84210dc213b42d28a2f04961cbc2ba87ab012a0e240408717007a1e7413c841f0ef6108437080310cf613b42038a2f0aea124424d84b706360d5404880a901af23941d64095807a1e741e680810e2e19ec2768095066a15c4202844f04f2107c3bd84210dc216942038a2f04961b1c29b84c50fd612443a284b706621b045b880d68d8f1dec04087170dc200c42ba87ab0afe0e7c2bcc3550636235a2b8c0810e2e00f43ce8279083e1dec21086e109da1694517824b0e5e15d43d5857107130e242624571807a1e7413c841f0ef6020438b84210dc200c433d84ed0b4a101c0618a2f04960f342ba87ab092212dc14a831b06621d141aa86c101c20e7c5b8859f0e1a15fc292861d00e2091c4a34279807a0506427879c81af17343d640958cf616942ba87ab012a1dec41b8491098d02560408717068e025437080310aea1eac3b984c9145e0d4c29b824b16d10256012803d0f3a0f3433d85750f561cbc55b84210e8a265c04a870d01ae128c49085b902821fd42a78b7682831a0c4908a81159e24245ad40d792fa1eb204ac421079a100406b85910b72205442f86b8807b19ec1f180810e2e13b4363877b066e1ef413c803d06360d3404a8140807b020438b827903961d140e087930b6219ec1f184ed0d8e1dec19b87bd0e5e15d43d584b9096e00f424884c3071314dc2bf838904410506040871703961d140e481c10f2619ec1f185b109da1b1c3bd83370f7a15d43d58789073e050429b8579007a15fa0a0c5b1066e130c53085870ca60504597403d8aea1eac39782770d6215c401e82f10c7909e63c985b10cf60f8c040871709da1b1c3bd83370f7a1cbc2ba87ab16fe132424885870a6e12dc329831b089e0d341cf857f04ee09e43ac803d0bc2178c42347938cf60f8c040871709da1b1c3bd83370f7a1b84218803106a20c6c40b84b68d8f15d458287aa8cf71e9c04081bd0e2d19360408a210e2d15d604087170f1215d40408717037214cc3d380190c9a1d6439787890dfa14bc3ff86e1110219bc21a818b014e02a40568b3911361c343ce892107da0c9c3de464d8102158c3c487170d8e275416385330f4e006408f852f037219bc21c84370582162410684910c9a12dc259867b064e0082363c0810e2e1e242ba86fc8713026c1c444e784e2098c04141f98d96076c44a8830810307e43d580810dfa07b43c485330a5e1124450863f02461fc40df41f989ce1cbc0fc87590bd2020437e826f0f260ac4363438987120ef2273c0810dfa07e43ac872f09ce20043d380bf0dc20ac4411480181022032273c7ad0f56020437e84490a661e9c300894d05b61d143d380190f1202fc05e86e1118a034c3cd877b0f3a0cdc27347ff8a5e28fc3ff866e87eb143410e82430af50206040872f03f21d6408f826f0f1220043d3821d04160fd416087ab0a5e2c3a11fc21d047e08040ff850f0095020639781f90eb2216c040482d858620b23f7c77b09d61e743de89ee83f31fbc3708789003207e4157874516be297a0fcc2f5106617d441989550f4e20fc397827104c6020c12587ef0dc20bd414282f90e8a0b0c06c829f03f220ea41fc7ef0dc220cc4aa87a70f561e2441f828b109a07fc020884b16be0df2426c5a50f560bd43f786e1007a25543d3852f0e5e1e240e0884703b6212c042807306fa04c41638bc3143a1bf421986e500aa2f4c4d1484b85ea169401e8a5d0b761cbc4ff85e30b36165c14485dd096e1c342938aaa908f1d145af8290907f0bd41008209008220ee5778601096616942c9859b094600f44ff8a4503a120ce3f786e105ea1cbc3c482731066047c00c883b17a21e9c420850d0082080401e850d04e6259430084b3077a166c251857d13fe091c0e8483b8a222b22419c7ef0dc21cbc411880d0f4d208e13988410a1a11c402084b904021c9410fc88d043d203637e84490f1214c445086fd017a2a9a404c289135d1fbe4d087ef0f4e200608f878917a11fbe4d080ed07ea1eac1c6878906fa26fc3f782c714f61ffe21c87f1834e0b023f7c52f071a1e241be89bf058e28721fac50d08e22df425c84b315b22d6c2c985990b36128c18983db022a10c440a83f5088916de17f81d90b6d1fb61fd85e1004a04720cac19514091b1e36383090fc3065435a47dd8b2e2c623ebc2350a911f1e19386310f87298c03d47b793ca2d6a18cc4a306311ed6011808b0b69))))) (q (q (q (ReplayFast.packedGroup 6 0x1602022c3b5085202540a485810f7e09ac23380450df20daa0a4c3b508520d14022836b104a1be2022c429012a01140418149091d01a604a8353071207bc3ca809506a60c8c3c6839307221e140348407085610a45de86db0eea096c242871107e226cc06487990ae61cfa034c785012a0d4c034839d0ee90e8e0cc810480d307bc3ca809506a60c8c3c683b513661e64235806907461ac43944069892601a20f7c1ef06470c8c3264389936611a43cc4323812a0c8c0d68774864710a4193850b10d60f641c4881706450f6621d83d8890b0e441c780d686a70dbc1b6806d00d6019c2d185a70be61e6204ac4850eea19341a9862302f61e644128389141a0b8c2dc8094890b19341a983b50909188e1d78484873b103c1c98391071e19221a9c64d07260e441c78407083a10ac21487850db61dd41a085a7073a1e34279825b07e226cc1a980c90f3200c439f85730e21096e279825a873b188c2d3849f0739193631c87948c930fac1a683c3100d18e60d6877501020dbc1b6806d00d6019c299836513d1029624480a5090918be20e884e8c4713ac12dc5b107260e4412d45f5876a160a04ac78509d6103c2d88393012a15e22f9c46916b917be2d588cc8bdb16ac32445eb8822234209ec5b1027916ce1bc88a28b5f16bc2d941f9856207e22f3c42d0f8d060e15681828af316c432944fb89d22f02017c4fb005d15d620b8a88832b0ac40ca433f884e0cfa002c2ab000915c62f486228a4701d438d44cb8a1a12e223bc4770bdd130e23b85f2886311dc218448d88ee17d21dec47707790f0623b83c088e711dc239403d891a00f2243c4870079122e245803c8913122401e4485890a00f2247c48f0079065e0cb803c8337066c01e4181830200f20c2c1850079061e0c3803c88c7118c01e4199833200f220ec41d00791096212803c8847108c01e442f885e00f2240c48100790eee1dd803c876f0edc01e43b5876a00f2235c46b0079119e233803c88cb119401e446988d200f21d7c3af007912c62f3803c831b063401e44a58bda00f2215c42b007912562f5803c8327064c01e4429885200f21c4c0150026002c32d41ad835a0e2438880810c0207be299878c835b07bc01e83890e220d1c0408795052e05ec3cc811d0bce1f3c24a8341070a06b42c981dd094a020a24ac5e70c5d07be00c89b3082a0e441c781ef063612544a28794892b020424a84f3094e1e3224ac1ef063610541c8838f069907be1c48711010207bc281878c83df07bc1d6c5330f2907be20a839307121c443cc8391003212543a981ef075a1b6a24ac081052e09f422b438987220e3c27e80d70db60e241a6831b00320e4c1c883ad875a1e141f583c307bd0eb62108a62871300641c7839101ae1b6c27e8347080e1054207803d07120e764d98798871302043c283cd05c211a435c80c301ba1cfc54882c307121e544e3824b04aa1d4c0cc85eb06190e2623485e70fd9035e27e80d685ef295418f425b87d602562c3806881030e4c1c8838f003202542c38081007a096c3ba84eb027a10543c2834d063609e61e683de84b70254249878d09220c9c25b4081812a1244249878d01021e5441b809502f61e642c38393003200943ba813d0f0a16e44ba408188ee0254249878d0936096c3a9808106da06fc31d864111ca19fc05e844c84b713940bd8799072a0e3c2f582790db6096c39f82e90ad6092c3e280bf0ded096e272839100320e5426480950926126c0e582f500da019c1ca838f0ad6096c32a863f037d09e627283950722006417b873f04f20ac41c4427985ee1cfc0cc817b0f3217ac13c82ed06150e264b9871084f309e416187c10e221b24188427984f20c3a17bc19902f61e642f582ad12ae20f413cc6bb0e5105ee1c98395028300642e64095803202543c684df00d1025600c80950f2a13940344095812a1c441ca8391003201a426584eb03821dd40a0817b064e12c20f7c419138905ee0bd81ab84e61ca20bdc047103905061938bdf08521f0a04ac01909da01a2040c4ed003201a424880810f2a13b41c8838f012a1b6c41b877501af106c4f6409581021e5439484ed072200641ca84c903961cfc1c985cd0f32161c04a803d01ae00943ba813d03561e1209ec40f0ca5035e2f383b5085e142c2c184950d621ab4235848c812b124404a88370ee902561c8838f082a07c41a9408189da0e541c782550ad501a61c88395098500de20c8375088e05cc4e082fd0fbe2a0c17b8a8f0c1e00dc47b40638d021a6a01ec67b0aea1eac253803d0eb201a4031879d0aea020438b85a50f1206f409889bb0372035c3d3878b02de021c4408095078e261201ec063007a15d404087170b4a1eac397878904ee17a43d681bd03721e9c510813d174e148c3a282c301ae1bf459e86e1096229ec18d832700561fba06bc44902462d5447a40958aea1eac0318837096e0c6c3f7406980c61e742ba80810e2e1eac3c4875905fa0bec03486e103e607bc0de87a7151a1dec3f78b7f06362a6a034c24d04a6104c5b681f311ed018e01e857501021c5c2d287ab07c60f3404a877b004a035c14685c1156e0504370803100c607040e2806901f2030c05484051372113c47b85d10f5a17a42e982b9053d01a6040871700c6072404a802501ae2adc370878900d22c9c3ac40698f12) (q (ReplayFast.packedGroup 6 0x36414e86c9060d0c06157830103fe010435b877481fb03f4157877f0d920c0406c81f702011dfe07e82af060e1adc02081ff053a04023bdc7530cd91dd60fc83068ee70f8457980730142042c08187f316720ab407546f78596089200bc0170dee1ec43aec5310d8e134237bc6f70e3a1d743b387808ebb12ac37b871d002e0064223860109d61d743738b390f461dae394839c8ebb006400b84470dee02ec34085f704b6290237bc01701a7112c024c4470275005e37b80170f0210a41938ac71242012200bc0170eba13b40f686f701a61b9c1a3841b00620084238896513a60f3c41283df083a0c6c4f787a28db710741e685b90db51d9e2878b788ebb1bdc00b875d09ba13ac3c0842910351d7637b84ab002e034c373801901761d4c2fb81a30936069402484c7085210743c083370f451d4e1988bac80932d0c1ed401785ea034c3a982b90caa1d2c11586f701161d743b380491706005a024c287009210740348a628ecf0f441448b708ebb2ed43dc47538ea6180430d87b08eb310a4572475381a61cfe05f86e681a7034c37b873f0caa1d2c39a842b158e1fcc1f08849104a005c5ad86c1126e11c401081e28e7f1bdc069878108560bd400c8ac70fe60f6c59c866d0f46103c0c1873e8e8b065c0c280828307163c157818303ae0cdc15246f78f6218c611e861a81a710ac069818d14f224a437b82af0e7d1546023880f0c6201ec2a840d38e061d1411e80d30f611d162158a7912510c5e1e883168e7f19543a543b7876e020a0a3c5b908d2122405285db028e1564041472f88520ed4247466b894a19aa37bc42f12590da616d88591216116c1b4423b856208ea342c3c701960fb2333c2b10ccd0ec61d886f08ccf09f4183466584d21b2a257c08b09651216023842d02150d662528199061d0d4e168867a86730aac13e8339067b12941844339894a1bda0e1c38f130503163a6878309f203140e58a2f153213fc19e40c589f203b43fb8783018a06f419c40c5968e13e407687f70f0600c40e180c506a607d419ec1b9049e07ba0e1c03101f22a4454c80bb026a070c2428399011e12ba19cc03101922a2c07c8a990176070c30384850cc2023c34240d78192031c19181ef0cca0ce2062c0c90f4a031427c802b04ae13fc4ee81c10396181c1ac86670f060cf41d280d689ff00ac5df4283876a0634217848e847b14c42998449017a01120c1c22b03be060c14584ff0a2a054411e87bf09ce0a0a394c51d0a3619ca38dc5370ce51c5e19b871194fa2202351c2330d450fe61c483f881bf03544f180df01051c3614382890d2d0afe33c858885772a9c2fc82bf0645089615d82f905f602ec11281a70bfe17e2339c4eb14ad108e26f867280cf108c033412d896615ec12388ec80d711940964067876a11a4033857100d600f237ec51110b91be620784550bdd1bde35b819b00091b861cf89348db711a41fd424185861ad43e083bb023a15fa04bc221043a025c0a382408d631ac42bf4615830e066c04145f580e201d41de428583260c32046c28505f6023430a42418482020a2f9c5110be9100e2dc84690bbd0f9e1f38402827706e42f9851f05820aec09d80ab0bf91b1e00c8ba9154d1ab600c869a830708ac0c1469b86e609ac24e89528d03146c1ce467f88e2228a33ec3cf0f7504b617187ae80c301843b5812c80c7197c1944045808a018a122c045048919ee0228b508ce701143c8466f808a2db232dc0451789196602286588cab01145b34653808a218a0b0c04502c1161602285848c9b01145564649808a2f2a31cc045176d18a60228bc88c3f011458e461b808a2f4230bc0451761185602287ca8c1301145e14605808a2eba1bec04506f9180e0228a748bf301144ef4137808a04da2f9c04511e905de02281768b9701144144497808a125a1bbc04506ed16d6022891c8b0301143e44573808a2c0a28bc04515c513ce0228a8e89a301145414485808a2a1a233c04514f50da602283688883011451b443d808a28a221dc0450c3d0b5e02282d687d701144f043d9808a267a1d6c04513950e76022869a872b01143374393808a202a1b9c04506e50e4602285f8871f01143014389808a19f21c2c0450ce50dbe022860886db011430d436b808a185a037c04500dd0d5e022861486a701144c04329808a2282191c0450c0909ae02287d084b7011446241ef808a230a0d5c3af091d060e0ef851682f713dc3874139827218a20a4c5370ecd02560c1877e810310ec21e406d8882110c2cf406b830e020a033c3b7033600f2022c019008a0e441c7817b0f1a019c3ba841509e62bb404a406783560ca4022806b0f0a102c033859b07260e4404082ff019a196c37c844b0dee04543cb881480d7019c20f884880cf05ec3c683ad06de019c036806b06da01140a4840b16ba06b61e6840707b505260a4817b0f1a06b40de8710835b02040d68775044e01141c983950b9a27043cc8159023a0e142da85bd09a20d5c0e0873f052a1e1406481fb0db506ae0d58ac10db506ae0228419012905ee0d6877501020d920a4c095008a0dbc1b6806d00d6019c203840b14c62d7204ac39307220f7c1e183cd07d61e12034c3cd0b96022c3db4045808a05ec3cc84b10c990116191878d00d2137431c84f509e6137c3ca87110eea0ed402283210356) (ReplayFast.packedGroup 6 0x33c49e8726819f054439189cd09f203dc4ea81f50462277441381350ac607dc39881ed051a0d1c06785fb0c8a0dac0e9808f004215ac26084b906360d3a067c6d10e4605444ea89cd09f203dc0fa8231038227744138135051a02f406787370b7605e432685b5082a22242608a9c82f30d1c0ba808f085615ac59c88490a6e1cb41a081c7081e29b2067c3470382033c0ba808f085615ac59c83db109214dc29e83410b1e071a067c64d019e16d207bc723003205444ea8827026a07dc043821f0b9628241ec835700de183c312863701ee05e40608035000202b454e851b0a7a12742c4421f8e4605440fb89cd043e209c04389d5026a13e44dd832306de2c6c07b80bd0c1e1a9436880350c2e2a741d084150a360d342a58335066e2adc396421f904e021c4ea813509f2087c191865f063d087e11a856b03720d2c18e865d0cc2239430880bb006907de0de8150832f02ec0fb41518e0e00640a886d100220f8c10387310aa21c9c1a0840f0aa60cdc0cb42078eba18c20cbca7d146202620a8c7230e0e054439382070ece065c39842078e4e10a40cd8a790e61066e05f861a832f06ec1cc8447169e0e120a8c0bf0dda089416480bb02a2186c39885f70ea6068c0d3869305820f44086806082a30064383875d139e111c39885f709e618040d2849b0d0213ac262414b89620b92090c42b0745046e0c6810988561222058c0b101920f2a06fc4950c2a0c3a02cc0e100a31074402404f85560a7c1878b970336051400381ff0dae012a021c14b088900ee15582e70d6e1b24475402780da111200ec04100760abc4ff85e30b3a1b0414f80ff07b900460088421004e010c0ac89e70039010e00880dd171100e601380110b82037415784250072136444381db03be010c3aa808301fa0554012892e808701040cb81088073004421280dd055e2582013c01101ba1e6c289401d80220abc2e080dd106a001401386af051222944a1809d03b6077c21380250039009e06e82af00761084083401d855e03741ea80df01722b9c0a6843f02350046008828703ae054439640118072004409085bb055e1cb400e8289101227fc0208271004e001c55c8332804f0dec02c821e803b1cb401c8121055e013c189801d03fe253c27385e30ed100763968121009e007401c82af137a00440ef80430df61b94347810b15b60d7c01340438e5a00743d181df00221e7c0028757084609645278422803b00e400e8273044100e602880430f460a5c288872d024208dc09085c9000a1d5c157805309a6013c35586fb137a016c01c868e80871cb409085bb055e010c0ef880902a2166c143860b0d56253c2f1808301b2144a0a8c121055e16ec404804f13fe05444a78ba30d55010e02180110ac601440138047055e10bc55783c68087158c0288011004e10b42b180510022009c02386bf055e0d8c10386fb0b5a010c1e04207800a1d5c008879f06ea108a028c121055e01444ff80410e5a09c41044051855e0a2414386ab0a460a2414386ab00a20d0409085bb000a1d5c15785e30b421cb404982630d1e1632028c121040e01444ff4207808e0abc17981df0bae081a179c04700f610b41b340518b3a0a241438a5b0d5500460088121055e011c287820909720cac36085d713fd004609085bb055e0144008828703ae013c0a88a1f0e5901461a0855302421724002875700a2014c355405180a2048401d83410aa600143ab82af09a61bec179868f855e1d222ebc2710e5901461a08553024200143ab833100a2163626986fa8a472b6c3964121824200143ab87a501da2192090c00502421d5a26fc3bd0afd048609087a489a71e6c2e480530896013c157842b155e013c21583c6809f00ec020804f0d550f1e157810b032e020c179c9bd0e590a6e2d28337081e0fbc1e385a5141e298411981f7834a28aa029c01f0512014c4ff81f684ff175c04c41f781aa0a240538005055e0a340f6879b102a1e9404c81c1034a0a7c515814d04460bca04ccb7f1176126c2fb40538b4a010406a82af00a6148c08040538082035414482af0b760264151401f803e00143a880d505120abc02987830b7627fc151804101330b0c46540538512035440a810d000a134c3a8401f83ee1e0c00f803b00821a3c027c28713fd007e0fb8783000a013c157809903b6075c347801f13fe020c14d8aaf020210ac2468932803f09fc198801f00a61c9a13fc02715b61c9a04cc1f70f0616ec02782af03fe081401380990d1e0a1c449894713fe028c13888ad0ad224841eb810a8133013c1578205004e07fc0fb87830662007c04c876513fd07de0028751009e26ac3c0404f809e07dc3474237850e297413f89fe83ef00143a885a50e4e09cc52e874f0f05013e2b181ed009e20443938273047a2ca437a404f855e1f8c049804f0d1d045e15784dd09ca13ac26f87810efa045c4208726822f00ec10b868f01aa0a2402082af102a07dc46a895d0b1a045c33f41f780820abc0fb814d0402076c04141f781aa0a2415787bf03ee05440a6858f0171085e157828703ae251c027823704e611c410b46a38d6e19961dd848e86030b9c3b4429d941e1a8c53041f9833210ac08540fd808e10bc084400581fa001433281f881fb03f418081db0d960abc14e8109008207dc35b8306853b0c040ed86cb055e))) (q (ReplayFast.packedGroup 6 0xf3c198831b007e00b41268347086211b42dc844501ca0cd40128069016e1a4c0d887b50e6a13dc57d402d849a00fc39085a916721cb4016873509ee06ec25581af0856288c1d0873704be098c18d833107ae2d6c1a68433066e022c1718b7108961bb403080b70d26068c297869a84c72eb40dd425f96721cb401f8721035e10ac5118737005a1cd41d081bb049a13dc1a38341175a0c6c1a683370906103414581e708a106be0dd803f0e420934016873509ee0d1c59c83410e5a2b1c42483e112f21fcc412831b065a1a4c5ad825f14460e8439b834d066e0cbc0d7848284bf00fc390873504be06640c687230cb61bb212fc03f0d26068c39a872d01da096412f83bf00e60284578425f807e1c842d48487091e113c24a86850e46196c4404259807e1c843898736837700b4091873481fb1dcc247402d807e1c842d48b390e5a00b439881bb0a6212b43144051889e04f2016c03f0e420d1c59c83410e5a03b412685a904b21bb407e8737093e0cdc028802c81fb00fc3908a2306a610ac3918ac70fe6129434981a301f9096659c83470682158c12c8023089610ac1ed83e1104a163c19685611311096601f872109562ce439685a908921daa126c24d0e6e103c3968407068e0f3401f87210b521b72126c40f0e5a106c3688415080e0d1c01f872108d216e43fa8025049a1cd412c84950e46196c376818d07c2121c579809b025d0966234825906761d1424442598b7211a44bc85da849b16e423484b1141a04743118a8113110816258811d052e178426684690681074e01f8721005a074c171824d038222bc16182e50b26165c2ca8b71040909363da82058eba1cc20e9c727007e1c84016811f09d6074c39685b9040a09340e5825916721b4212cc0bb0eba17da126c4eb0b522cfc2ff84d10932146c2624205807e1c842d481bb034a06a40dc8731115e1314383850d058614dc23888b50bb9074e01f87210b5217ac19b80518b0a29f413f402d823e00fc39084b1005a0724393802502360b0c4578a91034a030c0548051110217ac396411b838a074c4bc81a50352100c08d41c9896200fc0e48283173a1c8a0e9c03f0e4216a40e2897908061cb42f58716838b00fc390841d08561cb42f586d0805b12c4171811d038a0b0c17285e10b26165c2ca897916e221140168429177907162b1803f0e4222bc54881c1034a02a43da8881108a03b44a0881f052e080422b82b482372dfc39640518b72014207ec11f007e1c842d480ed02362ce4440844f0d0a1cb207bc03f0caa1c82067c50f008e03f449d820480fb16a427687fa809f0eb41f5403f81ee00fc161825d0e6d00ee0ef825f007500fe03e873501ee1cdc067801905ea0714002881f05560fdc01f872703a61cb419b82630df2138425281c1009d074e06782ab0b82250c449833d0eba1dec398403f819e0bd440f873505560fdc00286d10032144412681d30e5a17044a188930d2600fc5dd424d894a17ca0e9c413145a115429b851b0a8a15f41cf847f088e05c44db89ea838b03dc39b807d038a21120e4c4a503261cba0e2c7350e0e074c253825909561cd412680190e4e0094131872d156e1b440e28535131a1a620e2c5c1079a006428e851b098a173c2e681c1038a07240a1844f05520fec061841d0aea119a131c40f066e1ca41ce845b0789093627e84f509da1c9c26d873080fb01f4091c5330e6101f607b873703a601f42c7822b0b8214f44d3872d145a116c29783db072a10ac09141d38b3a0a241438adf0d2501f612680190e6e074c2b1807d0a7a0a7c0e084c9098a12442cf83cd0e5a0cdc131429f8a7a033c0e982a105520ab414f83cd01c209143a98692853f1b44061872d0826281c131c72704b30c9c5d6407d8956033c045859f0e660f0c1e8872d04c60ab4368841304b20aa406180e70ab601f42af8519179a06a41cc867884b30f44045825884c7022c2cf83d1054209660f18b830d25093606784f909ca1c1c11581df055614541504245850e28ea0e9c5950b26158c00c81d30e0e26c42998ab307b614bc3988327037212cc01086ad088e10e421582c10da202ec00141d38b16165c12240f781ee074c06787350b760ba406782ab1126091414486930a662cb43984245819e0aac44980050da207b400c8557054213940e0853301761cc42fb81a90ef61d9c26389430e4e0cdc39641d383a603dc39a87070b76033c12283830b8614cc39884a1175a0c9c19886c109662dac01083c30a0e196424a42458e6a26241e784330b76006429987310a5e2eb4194833116361b04056898516e1074e07b837b06f21cd429981d2846f11241b0852f0651048e05f86d081ef03dc091421f8bd215c430a848a83ef17a42ea846b0cd215fa091c0cf02a2048c0e9c73116b62eb2091c0cf024614142c985bd037a1c1a0a8c5e90b862ad2091c4930ac600642988589015a10dc02240f78b76033c17485e90b8a177c232846d08de19a456683cf08961bb41ed86c306b61e1c21840cf81ee033c0fb81510e62048c3688b390e5a1cd45468727037204ec2538881079210d409e412388920e7428f8123058103de06781510e4603dc16482c713ee263419140f785f60be44c6824d0489033e3918151139a13e441389d5026a03dc0fa89dd0462033c0bcc9f708cd033e0fb87310da2) (q (ReplayFast.packedGroup 6 0x75410a81b6818b08cc11a88ae8163086c016406f8e720044385402b805603b42d481cb005e112c128402b8b5213b40e5802f0f820b64161829512fa223c458807d018a1ba4092841900de00ac23c80c905ee046c34586890162051a037c1cb09da05640b880f500de07d432b824b04c20c342b18476818b031406b85a90396094206bc5a909da072c01787c105b20b0c14a888f116201f429b8419059e178422782cb0057072c16c847f0056035c03783570cae19d41d5803113f50b3e01785a903960a5406480c30f820b64161897d111e22c403e8537059e113c16b85b90bca16544108405083e009216bc41909da1d5c2f487a309fe0db434685650ace2cac17b42cf805e16a40e587c105b20a5444788b1059613b43e0802f083200ac2d481cb052a032459a888f00fa111c167402b805605ac50542cf85b20b5c1c983cb14490b2e03e81cb09da05c407a806f03ea195c2b3826081af072c27f8a6701ad0316225802f8b52072c03e80c5005d0a160768250818b03b44be888f018a09460dc82d2818b08dc128402f8b521f0416c82c303960a544be888f00fa13b401786e9024a0314382844904a214bc27f8b06818b03243d2828d050a1ee429987b3013e0312142c193094a093e3f2802c805f072c14a80c30f820b64161897d111e22c429b802f04a20a140648177049d0a1636a817782ee00b2128c4490a360fe2017c537039614e401682510daa05dc224853307261b8c01786d904af10a453c4251805a030c06484ff049e05dc2248392849f1d5c0f9c3cd083a16e423483fe82ef12542f0846908d61aec142813f8d9a032437d4125858a2142048c1b9059501f604880cb07c601f2065c1250196072c27685a909920244076825103e604fc2b58349075219dc01a413f84ae0dfa065c09109da072c07681250f8216a43f5813f03ea1924316834709da072c09281f5049e1f043f5813f04ae0c8c0658b1a824b01ec092809100fb03b40e585a900fa126c1654125805a0dbc0bb809104a216a427681cb14ca04943a8819906de0be450a87c0824b1f04167812485f3129425887510a021e0a0bbc2510122072c21783b500ae2a643e084e3027e0b0c092875b094a0dda092c09101da0b3417c812502ed0dde12880910eb6204c3f2436f89da02442d481cb14ca138c3d8893d0f010dae3a281aa868f02a406842f7905611fa128c07d0932072c2d48b3f16361342078c44b0dfd031e21083cd0b7220143dd80248123094457c8251018e12ac0e584ed0b522cd43f5807d09921f0424d80910836198a048c1cb068e198c27680f10062024417b835486cf18bc3d140c784a2072c27685a9166a01f427187eb0992126c24c80c9018e0cd43cf834706ce12641ce8447086a1b6c2e687b286cf18e4223862e868f28bc33140f181e203bc505822903dd094612882f9046e0be4255807d089212641ce42f9962e02a403e849b11010b4e59f888085972cfc523406780ce009436d425189c61b8a09bc1370da908e61ba85430ae6094419141fd8d6e0c2201dc03b05f105a619b82e9068e12ac249871b0af618f411c81fd03b6037a0adc3b3005904de1bb816902b60b2c2d181370ba105a656a82d31139056e1cd85a30892056c0b4860906de0e4c37386910a62146c37185cd08be0d9c2e586ce86cf2df430087290db10d8e2e0825886bf14bc1c9435b8ff200b21a7c5a510e50d2e358802c867b1434577408d858a023219dc4e90a7a0e841d3845508b210ec24c8991148613ea199c6550ec10c5600a800b00260c52195c3bd0142082218fc3370ead07960f28082863b2c8c38442f385620bca17cc5150aad0bce0cc8495061d0a7e35e802c8507077c26b427784ee00b213fc5330dfd09e6158802d04de23643f0831084c709bc016425f817e1c12031c063063d096620e87f4849b1c5455b86ce83a7107436f41c980222adc38a4147944a0e22091c4530b99046e21a847e820f08d445b40f7820a2bfc08340eb8b820912034c3cd083a1b72030c3d1079a03aa01fc6150912123c23583b6805b018439a802d024600fc390836514f2027c3b3842d0e5a1c1c57c86d080c300b45828563005a01a439b80f70e461cc45a78845103e14442bb86d1017e02ec3768aa709a20722016c0690e6e03dc3918727049a074c034873702360b8c39380f70e4600fc390802d0da2051c24a80610b86142419782c30bb622f4234872c828f1c9c01686d1017614bc08d853309a21cc458d86010e0d046e393824d00d21cdc01f872101ee1c8c12c811b092a00b43688147063607161f082790861046e01f87210e4e093412c80690e6e00b436880bf0bd61cb41e6811b14e6051e2d484eb017614cc46080f1006228c414a411b807e1c8401686d10bd61cb41268061038a046c2e1814684b31c9c12680690e6e03dc39181d38e6a17a401681d316a61b42027c5fb009d06ee29886c7095a2f3c19441b1879a0b843ec41af8e8a121a080c4290cf900d601a8a52807b0ed401e40e58ede0402030c0610e620394299873481cb00fc390802d0da216a403087310ac614c405d84ad179e0112030cbad16b6018412c4069807e1c4c3904061807e00b4368882500c201a417181c5092a25043914069805a1b44412841d0e5a1714232803f0e4222f448982c30e4612542ef40618b8a) (ReplayFast.packedGroup 6 0x10dc2bc86fa805f14bc00c809f003a00bc1318395087222640fa402f8dde02a400c809f005e1baa077c2c3129902a600c809f09560d9425386010c5e1bd438186eb0df6103c29781b9072a110421a858907da02a449c40ad84c60754265850d0e4a0d6c259809b0bd20b3a04fc0ad013e1bd425586eb0c0213ac22380c704b617dc2c481a501321314139851b071d031e00080ab037e2d5431f84d0815b027c37a84ab088e06e409d852f07420dcc135869b0c9e02ac537820d0581027e19383df0b320f44490809e803b0074056875d0dfd007600e80ad0dfe14c41ca401d815a1bfc00e84930b4a2f3a056c6f101de1bac00e81670dde0f4c0dc870502de1b3444080c7015202b437d893d0b4a1bd4325840f07dd00d6191860f015a02a427685a5104e09542da840b14fa0fb419b847d140600d20b7c1b9137626fc0bc40c781ba031a0b3c5a5039619ec58b82cd03720b4c4fb81ee82cb072c169415d874210541aa414d86ea0e4a077c0ef0dde007437883d30e0a2eb419381ed065a0cc4360814d079e0c5c41781d700a9053619886c1004a1bd42dd84ab0ad22d6c2e282450b3e1a9c24880a70bee06945bf872b0df505260df812d8002030207acafd0729007600e86ef01df1954378401d803a1bac0ef80ef0e060a5c0a384a704021bfc15786cd05b6186a077c01d0dd6180413f401d8de207b43b184a70e0609541b286f5003a00c452980bb13aa209c58d82310bf100760f68763011600740f6876303722204053809f97061a9a00ec6f1003a1bac0de86ff013e129c381409f837a1bfc34189d70caa1c143778acf03c60a1c1c58055079e20ba00ec6f1013e1c0c1e98705003a0d9437f86550dde16fc07a401d81de0b8c0ec834109aa195437f86ef050e007407ac6cd017626fc11282c7057503be0d183e30caa1bbc00886cd137e0e3411282c708cd027e17f86f10b6e1c1404f86ef0c8e03d41f183410b7e03ba07ac6f1013e1bbc2db8705002203be37b86cc813f16dc3828297013e05242ae40db8b4626c2069c4b1023a0b9428485e10b8a20bc23583af0695027e17182e10e0a0da437d401d83be0abc4ff801d036e07fa048c5a5163601f40e587c10d3e02443eb852116fd01ee0d484970bed01162b1807b008a034c38f4045813e1ecc022807b02ce1c140b9824b0ec1027e16d807b80f61ecc17b807b0f66011404f876102ca186a04fc04502b219ac19c874d0032011416180ef052501ee12f807b029a1d8203dc09f0e9a03b403d87f70f0601140ac81650e0a03d438f803101b60f7c2cc83d112422e0c34b40db80f61e0c27e831b06a20cd4198807b0f0618bc3d283370046022c115819f01b615841a28697062e2e545ad8083024a0b5a07ac09f0e9a1434022807b0ac603d456b84b481eb0c6c31780ed0fee00640ae816f0f061e941a0855309d60cdc394835101ea0a7204fc2f90665011604f83470e3e112c38280bb025a1d842238563008a14c43d9824b96fa08fe286827d0996129c196826f047e07d41de861d0af904b604f83470e3e0bd417e82db0986092c3d9850d16fa132c5d0832d025a1fa41de4347813e158c06942fb889604ea129c3af0b05027e0cd87b3013e1e0c1a3876105fa18bc3d282fb045202ec2b18913137e19bc2538253032e026217cc25f029b03b40c98277094a0c4412782f9025604940a686b70106099415b4347894a02fc3828193105a093a17cc193025d0bde0de871e813f01ec0cd87b280f710a41da850b064e015c080809f10d62bdc03d847a85b702ec553851685af045409442cf91da15f2165c1990ce219a43518358854f00443a1427589de295a139c0ad0c3109c600b871c8017005400542138952084c295426f8a1a11c2134c05f0161002e009800b0cd900b64de802c812f025c01642678eee00b2132c3f500590036006802c84c3184c016405580aa00b2128c949005908fe50d802c846b25a401642338d7600b2110c8e700590876420802c84230844016420f841e00b210dc26700590856132802c8427084c016405b80b600b202ec05d005907d610e802c83ab088401641b784e200b20a3c273005903fe13a802c80ef005c015871c802f01dc00b844b0e0501de03b874b023600143738017017e1c0a03bc11b002e1c0c05f86e7056204840618077092a21643dc40778236005c38180bf0dce066415881f900ee0482072c24903d501562548936802f046c07286e7002e1ee407f811f028e06dc22381d50e9600b4362805483ab02ec16d899d0b5e25642fe41b781fe051c17a8193103e0c420a3c01708ee064c3dc80ff00aa1d2c095810d1339015617a802d103e0c1c09780550d6d005e08d82f5002e03fc016881f060e286435a4017802e1d7c3618193031e039437380170ebe09a407f802d088e02ec0228bb90a6208fc3d8412580aa00b207fc02d02360aac3a580e50dce09bc07f8193025604341b388bd133a0b0c3dc8495061903fe08d826f05561d2c00c80e50dce047c22380bb13b21c4c3dc843d008a087444882c30a3214c44e987b1079e18043b383db0a4e2a1421840e581ca0ac408d40e5802e1d7c002874b03160494016881f054e1f3416180e501fe010435a84770241049609281050186051c3a580050235051e00b875f103e1c02092c18b0237005c3af40d78952)))) (q (q (ReplayFast.packedGroup 6 0x5a62c7848107b5059e008855307c60d020a4c22f1315051600082390c4a18fc0a440f988ca006a000c0bf028a000405d89bf02de17dc0d382c10872113408786350d0d000600c8145083202ec0b982fd0fbe08a422380bf003a150c0b782c5000217dc33781a7035202240b582c10b120f9c07c4165817a09aa0b0c37b0b65054624d8b62829b14bc2238a4b0299052e10c80b0820312c400d4057820210a419383b50a16015c43583150b66166443f414585b6066a09fc469003504d632886788003089408f8001017617da000c2c7059200040d382c1021e18cc1c6836c81e303c400281338e261d1a078c1ed01da006c13c85e9092a1ec4078811f088e14bc1b983910c8218840a440f184f203c424a404d800a1c64225804d003904be025802c8257165c46440fd879e03ce21583da81bf04bc00e40cf82560072036c0e1079a01b405c40cb83ce14aa063c4470d01017602e801c818316a403440ad81da06b43f340a98936292204fc2110a5502760a2862f01d10246215836a811f0ec4385408781aa03da035c06b0035014e1b9864e8007147c0014045831a007201bc31707b500be0998a90803700bc37480450f7214cc01b802f0dd2006c05d80bf0c5e1e940648a99034a027c2fb4037806e1c7c01786e9003601143dc80bb088e14bc29984d104d61ecc03d8601007306944a887d4806f00bc37480bf005e027c374402f805e1c7c0de87b3006e24f43c14037805e1c7c00d81bd0f6606e40768019006e1ee42538165017a024201bc02f0e3e13f400d81b9037a1ecc0768019046e14bc44082d3014e07040f88037088e018c0ae403788562b1c1f08825147a1a5c02a8b5a805f023c3d280390f6600bc02985630be20ac404e8087006e006c00c80cf020a07ec3c183410186103c1ed83c30b1e0fbc19b84d4811f0274427405380721ecc0f682710a1a00dc21580f2807300bc01b81ed0a6609c42528052805f00bc0f68271006e021c04e808f008e00e407e8760813b00dc215408f83da00bc13880870036042c1588332810f00dc00d818d0332007432d8760805f00dc043818d003a08f43d981850f7e10ac0174087807208ec3b0405380721d82017c50d04a609bc01740378eba00da01cc655003500de0f687b3006e09c42868b130072130c137850d094e051c4b28ba10bea15ea01cc7b3003600dc0f682710a1a2c4c14682b104fa024c10482010082129c11f8965043209a201bc44703da03b4297844b0722188406380c0803700e404387610e9a006c38f80370dd2004404783e306821e0c205809d0f66154c02980a904e20e5c18d8bac8153006c38f874d0a1a085c56c8696813b1d7401c408f80361c7c3a680370dd200e42a88bab0f6500de04387610072006c02282710a5e00da043c03900361d3438f80050dd2011423b844b04f6007201cc01b00721ba40228271064a021c00d871f0e9a023c2a9862f0681023e047801b00721ba40228271010e1fdc2978783003218bc05487a4811f00e405f86e8810f006c38f80390dd2011413885330eb21eca01cc74d00361c7c31887b30aa2006c38f874d000a1d8431887b300720f8c00c87830682103c2a9842b07b6014c0c1877a80cf1d14085810500821d0200dc01b00ce05bc37440678036019c3a680ad0f66027412a82fd02b21d4c38680ed0372021c34b80a71101021e04e825509f2275416180cb01da034c04180d9097a021c3d285c10552070452980290842040a043c0190372095417e8035010e023c529856b0a5e12fc31440359376275409a85b5006a0582069c1e1041e251a065c221003902b60338533013b2d1c3dc809d00921e0c00c842b0c5e0f6c3d28aa5081e129c28c80a9866e03d204eca8d0f71006e3a6806700361d82026c18b04421adc130401b803a027c37482ad0036111c09d856308ee099a00dc18b055a07b40fc842b024228f404e80d9168e10ac1f0801b127a209402684750142121a04fc1ed0032011405d87b90a6614bc3d9898d03721344194860702ce10dc15f407388120e5a033c74d046e1ee402286e900c21d84156844b094a10ac165406193762af41b0878f064500fe026807300c100f60c9801c805f209457b401d803a1c0c017827e803b0074382802f0dfe168c0dd401d805e1bfc3ae801d013e1bbc2d480a90dd600f416182eb0d6a185414980c3007e07cc09f403f88560ac43d0403d803a02a4375827d013e1bbc2d482f30d9a00f422784690df604fc20983f1007e192c102403f8bd210a41da86fd007d00f600e85e9005e1bfc2b885e10c2a14dc08e834f00ce1bec3258429007902a600e8277003a02a42e285c3105e0ebc0fb821e8153027c37785a9003a17a405484030296032c0e58537050a05dc14a40a9813e1bbc00e85e90481027e00e81510152119441783af0b76027c0fb8acc813f02a423486fb0b4e00740a88465105e027c17485e9005e1bfc30a81ab0e5e101c37a816901a502a604f801d05d200bc2b880df05561d8a04fc277003900be00e8019013e00bc38184a504ee02a413280ac815302a401787030032027c00e84a509561bac01586ef012a1b3405d813b16360dc44fa402f8152006404f802f02cf14bc2b18bad064e0e54010843308e22d6a017c01d005e14bc0548019013e001436687590dea0e5420d862f086a) (q (ReplayFast.packedGroup 6 0x6540fb4061803a07b4030856301190186001865b0f61013637180bf0005007600180bf0dc61c64215804d05ea204c0018237003a1ec2026c7190eb601840014035823a01aa00ec21f091e12240d58979077605a407c8b7503ee0b5a001c00300021b8c00e8019006a01341a9874700d21e7c2e083cd084203741ff844f018e1732034c0c71459013600086e306a61d1c0268719002228b429e853b00bb111c44e83750c05013612a89d505fa14bc0ba84470c0500d601a800300021b8c02e818902fa020c00e804d05a607cc024871912ba03ec016405d80060004371803505a60174001801d009a0b4c3d8803500021b8c02484470e32051c24283f70efa05e41ce404d8006013400e405d96961e7a026c447028a04c41ba89bb06bd00d600180010dc6007401a82d3055e012438c403580060004371801d006a0abc38c804584aa275417e852f02ea194a01ac2d3000700d43ad801d0032000c022818b06060c140c7817f0dc6020c111825f0ac6111c5e380bb02761d1c38c819700f61a041fb86d70a8e1312022c01d0eb600d4223800304be158c06f80cf024a04344ce87470d6e02cc09d8718800700d43ad801d0032000c0c586e3088e02ec5e38747019a0aac38c81b9027614bc1354003806a006402286e301762e9c067810d00060b02022c0350eb6007400c8045012a2f1c3a340358eb600d40db87b1003a01340c586e3088e02ec297826b070a069c31a89f8809b1d6c01a81b70f62007402286e30176111c067810d0a5e0b040d3826a808b1ec40788719129601343a3852f0056111c0dc86ac806b1d6c01a818f02fe020c11981f7031607540fa812700ba016c1088243041e0a545ba82db044a1a8411781ef0b2203a440a4035806a1b8c05d80cf021a0af4160822d0007069c00140358eb6007400c80f10e3200d4186830b04ee0ab43d88747005614bc22381b90d3500d610d875a803b00d41e9803500021b8c2158a3d008a007400c89f3020201a4169819300fe1c644a5825513aa0bf416482c70c2e14bc0b68a5313ba0e542b58439086e0b042c4820d097e04d203fc2af140a1aca034c0010dc601140f0848705a607c40f980830142040c14c810a806b00743ad803d043e129401a86e300fe0b7403480848167098c1558306810b1ec405d8b4480ff0af4034c10d019d00d600e875b043e00f401a82ad026500d621583e10362042c08280cf06ba02cc4598486803b01a400086e3008a10ac1f08489091e25e41c3801d00fe1d1c1e980010dc6088409f80f90f3e2dd40c9822f037a085c0fd87b10106019c0428719006a209a00ec06900021b8c022842b0912123c03f874707a6055402280f903e6020c09280a11116007203fc65500d31d6c01e8069061a09dc1198215019e037c0a7848b02b610a403f40698eb600f40348747013709e435b40698eb600f410d82c30032026c3d8872f03621b8c45e80690f3d06c6215827281371d6c01e821b0586253404d86e3117a1e7c20e81b0813710ac1f08489019e037c0aa88b3087e1f6c04d823e84370b0c0fb880304f507f61318282825303e414240cd853e05fc0c7823303f902460c7808280d70b4c1e980010dc604040358295075e15fc10d809080d7040411580cd047601ac15d822102522dd2066c0cd064214642b1852b04160b0421c839c85c300f412742db83ce064c11742c5835a04740fb815305890b5e0de822e85a719543a342cf80021d5a166c0310271032e0d68217034a032c0e342cb850206dc18742c5823a06dc11742bf83ce087c187427384e60f8213ac2750e150aee0c981f3045d0aa60d481a514990a9609f819b04750a7609f819b04b10a5e03e86d2849309240388209008207de0fc81f701050a4e0808292852b06a40d28b748527064c11d42858326079c11c4153835a164c0d481a5062a067a021c15300850a0e158818b0621089e11383b884ff04743d44191879a10740cd813f03221ae213dc125003909e609280de84eb2cdc13484a70ebd09ce3ed80de84d308dc1d8426784260d0c02a4265866e10441a8419d80e61d5a0c0c0cd042e08ec0e3813f0681039611d80e50471056e24480a50302020a094c15b0105047e08f819c80bf047c02f4119823e046200ec129003906060c0801c82fb05f400e417f82fe0072092c1250039016e02d801c831f063c00e4189831200720c5c18b0039044e089801c8223044400e4127824e007208ac1150039097e2e4847684b71724261424b8b92171a122c5c908e501c62e48070848317242af423f8b9211d200dc5e5003508ee2ed801a8473177c00d422f8bba006a112c5e100350886235801a843f125400d4217865e006a102c46f003507ee2ac801a83f30bb400d41f785d6006a0f9c2ef003507c6178801a83df11b400d41e785d2006a0f0c5d30035075e2aa801a837b153c00d411d823a006a0ddc5d9003506de2f4801a835b0b8c00d41a98b8a006a0d2c5c30035066e2dc801a832716ec00d4191883e1ff20c6c5ab0675061620785ee80db0a2403640878b1e0a92003c007010d060e0b3828282f3169c39441778b6219ca0aec5b104e904e627b815c80cf0abc03340af815e04e208bc017032100ee155803a8147045c1fe40978146025a0b9c147174105be2508b8282d70ab4180409b85c20cfa03fc09b00fd) (ReplayFast.packedGroup 6 0x2763608164812f13f44f8402782aa005a00dc01b0062009c0238739023a025c3a5809d046e1c22013c01b0062047406582b50236033c013865b04e9009e0f481ad011607c40c08987045a07640d483cf004e03e44378380819f00c400d80cb056a033c09d800104e9033e0f4808b03e2060411e8987045a07640d483cf01f20c4c08a84448197047404b873f01be027610f81ad011607c411681a9079e009c07c8239088a07e405b8118812f087c0f481ad011603fc04e82b7068207c40c0823d02fe06840ec83128037006c0f4873d0da6022c08e874b03d61c24166831b02c9006e00d82b50062047408d80cb020a112c04b40cb96f6053204bc1e9011607c40c08987045a076403cc317035220941c08431022a07bc222401b8062112c0f4811d00f2111c29783910c76083400d8825005b022c1f083db03220f34016401b83d210c408983cd035a022c1ef816b0322069410b80cb0306084c1f9866d003602dc04b80ce82270f3404581a903de1ccc1ef844504ae02dc0898313046606d40fa420d83d2022c0f681f1030205fc11e81bf03460c4a03cc73f009209c2018c0790062022c0b2816b0856022c07980fd0b3a165418b819f04ce08b2018c03100f2083439c8447113a0b5459c874300d228b41ba8540841b01e40188a2316720d4c3ab4079806204dc1068137000207a403c420d8002079622581eb011d04ce21581e5026500c608e80310e2608343a581e9026608dc0f58708841b0474389803104be1d2c225844703fa1c240bdc52f0372089a06dcad302f609c2018c11d03d2022c0f582110062083426e81a302ca0c6c13687130da61cf4421831d04ba036c16f8355074a119a136c7130e9505ee569817a84231cfc06fc237009f02fc3674031823a07a40f5820d09ba09b418d816b0626029c018803d019e037c08a8111024a06441198083042207d2018c0310e2614bc2688b1b0e1100c6138874b0f021b9c018804f082e2b82136c08b02c905fe11e81f103620644131808b03020454067817f031e012c04181dd0405081e38986a880070c640014069840e01a20b7c16f0005015e02b800281d703ac0014257965a000a0a2c2070289059e0b38002801f003c001425584de000a127c8190005034e0698002848b0cf400142439706000a11fc965000508f6281800280c7081c031423b975a000a117c2070d0108b633f8002844f081c356421d8ece000a10dc2070d350836257800283f7179c00141bf840e06fa0f9c3e5000507c6145800283d71804001408b8116000a0f4c3650005079653c800283c3081c30f417382e6000a0efcb6b0005071e265800283772df400141b188e2000a0d3cac70005067e5528002832f2a340014195932e000a0c8cb5b000506263418002830f081c1ce41838eda000a0c0c879000505f610e800282eb081c408416d865a000a0b5c331000505a6259800282cb12dc00141618946000a0adc4a100050556286800282a70c9c001414f829e0912094c0550482071a06ac21f035204a202dc62f007a033c06f8ac300b6049435b84bd0cda0a2406a403b800600ec15581828277195436a4135834a004a00ec003011612dc2578b5b0196133c00e4133833210ac06787f311661dcc2434027835203e41e78026823b129c00140dd84ae000a011c0030116008c0b081ad023a06dc1628153033e08ec1408227068207bc33f4007800a0ab4210854d01ba001c29687d2825705fc119409b812a062c156825f04ee026c183412783fa158c12f405380a60832090c5370695035639d811103c9030606a812080f31ce403c80c10ead013e2d181b9009d03fe09380ff025608ca098c1b704ee049a068c1d70af5026604c80d0812305fc048412b83ee05fc185412786120c440c781f6823f09b4187410d855a079c0c986cb05960364041404780021b4a008c73d008e0f8c008407f88620f6a001c07f0eba000a085c44b011d0416134870a8207098c07440fb817e03a2078c74b0776122c1dd81bb0695036606c816b03d20a1c58c40c78326079c1568199018d03a601e830c81cf066410f866503ed027620e809c818f0afc119822101b21f74142409d827e064404e8488814b09dc49240a1834a07aa04ac2ad0199021632a8742808f0d0400f804680ff000c11e861b000501862d385a900dd011e0ef827e808711240b2400b827e06441e6841d0c46011c00581a900861224052811e808f06940de82a4805b0d04065401d835a06940c040038006112c016800300c200743ad8005008d00761e9801c80c3000c0238003003a1c642e5875b005a0ab411b87b104ee0d64026c2c304b900b6001802d008f02fc371402d8e8e011c00e80f10059011e38c801d0e8e00b417a8003003208dc05f87b10dc6129440984490d02093c16185ce805b0d4c3ad401d803a0184016804c806b0aac01a8263057d00d60f3821f055600140c981870c2a076c41882a102560a24142813f01cd00b601a8061003a000437182af008e10bc0168066806b018400e8035009b1d6c002804c806b00740308193000600043718011085600643be8a3d00fe158c224803501460cdc30f407f8efa00043718011055e0a340f680030f6213c430282c30aae0a8c061829a80c31d1c030875b003a098c3ad821f003a000c05f86e30562204c035c42b061e))) (q (q (ReplayFast.packedGroup 6 0x1912019c0070026002400c853d134e116c019852f065218fc0278053000e04441f187e7055617b401f4053817e1b4a027c0070b4a06fc0e681508067001c4d3845b005b14bc1ca40138032004c019804d000e14f42d285cf134e1124297802c809b158c0994041800e03bc11a4033802600640198095000e25341618715007a02cc568874280670064317402d8286070a009c007003209c42528277001206640098715004e0ac42bd802d061d004e003819901da09c425285a5022200942128033049a004a019c00704ee04440128027038e0914158857b01261004187820104920c4c1e6852503650026003827104ee00642528111004a002405687e70d9e009c122825304b20954231897e8013001c019801904e20104275804f000e09dc2528027038e05cc2bd825306360e7c1dd8355005205f410182ab0432091c0e880b10012017a020c111007f02fc36c403384e209dc00c84a5009a03a2016c255049100ae25281730776009c0fe81030d6e028200cc019005a00ac0198007055a064c0f3844b031600fa019c44b00b600ac00380330742010404d86cf0a5e111c0dc8a6f00a50106052807b000d00ce08886d90e1e14bc22380bb037209aa015c44b0032001408882ab005a079c1318307031e0244067812e8033001c02d8563005a04440158041004201fc22580ed003201940dc823b110205ac03680a70de50066003841501da1c2400c852f088e134403183890c1e04e403986890066118454a402b80b601dc051802b000d028e03b807f01461c24052c2cd063608ea051c065007101fe088873d00ca1c3a03bc44b00ee01fc13181f50416026e29784d1058202ac49f407f800e07b403dc52f088e02ec268806300f601cc3ea407783da044436c873d0073001c297844701761344135807b00710106225800704c60ac40c5823503ee0104092814b03fd016e016807f00ee112c0f3818b00b6001c138818b0222028c1304077805a01dc03f4089800e2c6c03e869f018a152203bc44b000e0bd43548077031606dc13b830d010307dc09281d480ff112c003802d00fe04443b8808903da02040108193022201b411d816b02da1b04189831700f204d40ef408183ce0202044c1e7022209c40db8277061a063c048823b03ae05b426f4081836e09dc18681590122075c2bf86e1044901fe225802d05ea1aa4025806504e1012e09882b7004e028201bc00704522532017c0070af2161c0ae402d805e00b4225809a805b001c025802f022200b4010806d00fd00b6225802f005a04442188277019e00dc0c48251104a2382016c02d0b820f3413b8080805b0444016407f819e00b418b807e8103058414380eb04a2034c0ea824b0122049422180810d6e020c071815680db05840b4402d800e17041e68025019e0714336816d0d8201b40708ae7005a10fc05c404b809600bc155856304be112c066404b822200bc00282ab002e009c13e8aeb000e071c0be825502d6012c0388b8e805f112c05a8089000e04441fe818b014a158c29e894d134e097c161802f000e0e840c6870e816b022422580a5000e158c12f82b7129a0b0c006812b0611029617a82068113112c04481270112005c13e802703160ac417a86a90cce0b0c45781c104010226052844b0ac6097c00382630b5614f409184e502221dc44a685cd058611640068091044614bc0fa8a591322083c2b5802301120c6c5708bc70e7902962258027002e0286003827d0222071c0ea816b03ea049410c804b0405025605f86de80571b4c01586ce8117288400340658056001a02ec21f03ce03a410a823304420a14050822480b7001c0f382ad000a04340db811e807f0c1c10a80d9046500c633480d1010500be4e8856a805b164c2cd815b1385008e1ef859904860c5a00dc4a5014900665c982d9005e299a00ac1a707b62c0401f80f680272f1c38440078026001c02d4013800e004c00a842b003207a407e802c8033004c215808b03e220941164015800e005408e811b03d604141ba852f0ca60df200ac01503d2006410f801a803b03e4244401b802603f400e40198036006422381b905f614bc10d401b802a008c0f480db0e1e09c41d0801301da111c297838900c6183434e8139006601940448a12802b06b4009808b056207c40c08263045a082410083cf035201040ee81d90b3e07dc04186cb070202dc05a820502ad001e00980310116001c121809d002a03ca003c007002600c408e811b03d2059c082852f00b9001e0188013000e04740f483410116090c156809d00360304065401b84be112c04a40138036004c02d411182a608ea02dc22b0116090c04e80150b3e069402ac1a9007706445594015879e0c5c0c481e300aa0052009c01b0026044409b803b0d9e0474373823700b504460008013003604440f58274822302fc02d40138036004c09b803b0d9e0474373844702f5004e000801303c901b614483cd00da0384573814f0171033e0b581c4802707a400d808b0486004c2188341023a1fcc045809d019708ac04581650626034c0f181288027006c0f48771023a004a036c06d0701004e0458243013a1ccc225822b02ca0c6c0b680130626068c06981e300aa0054120843303e60cd4065852f044d032e3c0809704e1004e0b2816d079a038403680b900260444294823303e9) (ReplayFast.packedGroup 6 0x93c036824508020c4a004c00b0012001c138800d0b4a003c00884eb066e23a40f04011800209c40cb870f011a0042007c001000e09c40cb802503920212006c0070002065c012819b079a10840ca8401104a0f741898191037a0694109400b8002001438580610002001400381fb0ea213ac0008005000e009c0d8823f131e10cc0fd875116720c7c0f04009800a09c412d8009000e00041388197001e00941a9806903921c22004c005001e1c2a001c0ed0003001c00680030b4a0024000800b09ca08dc367852f043a009436c829d0035002e00280070002000c00685a50012046c02b81010db2002c27586df066e11240f0400d8896000e0038009000603740128013053a000436c86df000e0cdc2d2817901e9000e001800d00020dd429780190d9e194c4ea4019800607b40a2400d800a046c000800d00921b3a000c001000500360048027038e06ec0d8806d02d601e40c84003800a0034002801900061b540048005000e13942d280dd004a02b43a8829d003a1d5a00cc44b000a023c0038005000608743a883a10ac6123436a841909ca002400c81930052008c2278a6702be05c4223852f070a0e4c05d86350a7e043c2b58229057900a60c981a5000e00140b7815b013a05940c1831b079a0672011c007001201540724019800a07b436a800300721ce200bc1bd034a0a4a001c003000a003605f86d48007001404780050ebe002401381c7037606c4036816902d606442c98599000601e408a80f9088900260028009017e04da004c005026e00240028001011d00260038005026e002408d801701ba0094056800d0002001400385ab0a7a13940a0844f00320d8c167801d866e21d407a4019800a001c39c862f059e03245034017800a04dc004811b00020014003853d145a0b3c1e684e50282116422781ed002e1ce42e08b21004a003420283a1018615ac2ba80370b01005e003853d088e14bc1c28643009d00260028009026e005c00c82b9000a001c02b85ab001a13ac31782cf066e061422d80070ac6078200cc005026e005c0048005000e158c0138057001a13ac01281c7048a051c036831b02d605a4189849100b20b3c132883916fd005e002813704b6003c00080050215003e0038563004e05cc0e38147037605b412a857b077a01d40384009800a04dc004800f0c5e0b3c00b804705a222f200bc005000e1ce457c870a801f001c00281370012015c00684eb056a003c1678007038e05f418d802904c9003e3178009800a0ad409b825b00120004002873900ca1c2a006c00500021d42004c563004e06ec0b981c7028e0e1c195400580320014004800d043e031a006c007003200240028111001a158c00780210332087c215801d036208b40c88816801f0ac40cc821f04c601aa006c199043e00340fc81f701e2001c00682c30f8209c421580e6801b04440cc821f001e003439e874b04ee005c29b8109089e04fc3a1840f005d005e112857f01f208841dd83af1336008c041400d800e072c03e8537044a03e409f8221002e1e0400687a2802f0d2c1dd83af0106005c006895f0047056c0d2809e802f0aa4526815b013d003e0078199043e09c4215801d035626b40de81a502de084c3f98694801f066410f82b1002e003c478400d800e16941488b7f0586161c028822480130064002800d006a002406f800d0012158c002801900ba001a006c007001213940888019000a1694012800d0a5e0a7401f80bf00371b7c19b80a90085003600c803d000a087c07f82b7001a098c040400980320014004801b00461cfc0038111002606e42d280d5051a087c012803f017e0a7404a80bd066e00ac227802f07e2052405782c08057079c1128285037a00ea011c007000a006c0888019001207b40118021000e079c10f80e90466088411281b10975008e0f3821f05c1006e00c8005001207b415b80070222087c01280ff017e02f436c86d301120a740e5849916fe0252009c007004a0a743f3400f843e07dc1dd800e801309c400c8005043e09dc00486cf0026079c07d40138032001413880090d9e02fc0254009843e009c0b98245077607dc01882210472164c0b440058012001400c8013046e0132009c0130892061c28c842b033e0f6a009c0070b4a04cc00382f5094a09dc00980e911fa1aa2004c005003608dc00380090036269c22d80190059006e003811100120f8c3f3800509da169400d8449030e078411781790a3a173c2e686d9020e0d8422e83e902c60c8a00dc007022200241f187e7000a07b42d280190036004c3c086e700420cdc03680970636008a009c4a504ee004c074401b800e00f400d81168013001c00c8009129a269c0a1852f086a070a004c00900320d9c00381110b4a00942528277002603a42248095017e08bc0e985cd089e2d02009c4a505860b9c35b85cf07760482004c00500320024045874a8013001c252827704ba0b0c0748449017e08bc14b40058032004c0048199000a001c272853d0b4a0444020870f081e0cdc4a68a0709920a3c38482ad0bd90016003811104e200143878337081e0ff42d28afd03c100160038277094a009c0b9802b000a0ac404982530776080402f814a8013001c088801307c61f9c2d280090a7a1394019870f0d9e173c19b8a77140e05dc43a84c90192126c11881cf0712)) (q (ReplayFast.packedGroup 4 0x15b42b7848e8017001400640038006158c00580078002001c004842b0029002e003800309ca002c003800103f6003c00480fd08561fcc0d3862f07c20f6c51e866d054e0c6c0c883c3081e0cdc1a6813d01ae0e7c22781ae801719540054003800a001c00180090236015c012801107fa1c3c0098709049a001400b811a80270014004811b00ae004a00ac111109200840b4400b8002001c00480fd001607b400a856301e603742cc8021045900560038001000a002400584ed0236015c0128751002a1ce455b8757002f00040038337001203f42d2842b07c20f6c0c883c3027a113c00b845b03c10056002800900ae002c0f68013851a00361598001001210ac59c80f307a20052005c0050002001c00580090856003438585a5002214bc22483290c5618fc009873900de019c157840f066e076c04383da8027001c00185a5037e02f40e680988023001408d80270002002407e842b049e09540c8400b800200140038003001210ac00685a5167203cc1f0875707a2069c189840f066e068c38840098012002c022800504d1002e0058008801f0004003801f0e79002e22580030a5e111c1c286270c8604b40df4009889601240058008801b001400080070e1607ec3a8400b880e069c003800104e2065c0128407081610540ba87790e1e) (ReplayFast.packedGroup 1 0x180010ac607b40034001800a0004004811b00ae000c0f680fd08561fcc0d3897907c228f4424866d0322002c00080090856034c0b482130e8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469819 : (runProg 6 (evenMask 217) (s2469819,get4 s2469819 0) p2469819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h28 h29 h33 h58 h60 h62 h64 h74 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2469819 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1018 u82 82),Z2220,Z3323⟩,⟨(R u71 Z332 71),Z1228,Z2466,Z3742⟩,⟨(R Z593 u74 74),Z1641,Z2676,Z3975⟩,⟨Z788,(R u101 Z1898 101),Z2910,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1128 u82 82) u94 94) u118 118),(R u106 Z2253 106),Z3412⟩,⟨(R u71 Z367 71),Z1389,(R u121 Z2519 121),Z3823⟩,⟨(R u10 Z653 10),(R u106 Z1749 106),(R u37 Z2712 37),(R Z4000 u22 22)⟩,⟨Z808,Z2028,Z2999,Z4142⟩⟩,⟨⟨Z184,(R u71 Z1169 71),(R u101 Z2320 101),Z3495⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61) u157 157),Z2613,Z3924⟩,⟨(R u7 Z723 7),Z1813,Z2815,Z4040⟩,⟨Z917,Z2061,(R u121 Z3041 121),Z917⟩⟩,⟨⟨(R Z296 u69 69),(R Z1206 u22 22),Z2408,Z3641⟩,⟨Z535,Z1571,Z2650,Z3953⟩,⟨Z768,Z1865,Z2858,Z4078⟩,⟨Z954,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3261,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1022 u82 82),Z2228,Z3328⟩,⟨(R u7 Z340 7),(R u121 Z1277 121),(R Z2484 u110 110),Z3752⟩,⟨Z597,(R Z1654 u94 94),Z2683,Z3982⟩,⟨Z795,(R u101 Z1935 101),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61) u185 185),Z4118⟩⟩,⟨⟨Z141,(R u7 Z1137 7),(R u106 Z2260 106),Z3424⟩,⟨(R u10 (R u1 Z389 1) 10),Z1393,(R u121 Z2532 121),Z3866⟩,⟨(R (R Z700 u74 74) u110 110),(R u106 Z1753 106),(R u101 Z2746 101),(R Z4006 u22 22)⟩,⟨(R u18 (R u1 Z821 1) 18),(R Z2033 u38 38),(R u60 (R u57 Z3003 57) 60),Z4148⟩⟩,⟨⟨Z188,(R u71 Z1175 71),(R u62 (R u46 Z2339 46) 62),Z3506⟩,⟨Z503,(R u29 Z1556 29),(R Z2619 u179 179),Z3932⟩,⟨(R u71 Z740 71),Z1825,Z2830,Z4045⟩,⟨Z924,(R u57 Z2083 57),Z3211,Z924⟩⟩,⟨⟨(R u7 Z314 7),Z1213,Z2414,Z3661⟩,⟨Z544,Z1586,Z2654,Z3959⟩,⟨Z772,Z1869,(R u54 Z2875 54),Z4088⟩,⟨Z966,Z2188,Z3299,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1053,Z2232,Z3359⟩,⟨(R u7 Z344 7),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2488,Z3757⟩,⟨Z626,(R Z1658 u94 94),Z2692,Z3988⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121),Z4122⟩⟩,⟨⟨Z161,(R u7 Z1146 7),(R Z2274 u124 124),Z3445⟩,⟨(R u1 Z402 1),Z1437,(R (R Z2588 u118 118) u122 122),Z3900⟩,⟨(R u7 Z707 7),(R u106 Z1758 106),(R u62 (R u54 Z2758 54) 62),(R Z4011 u22 22)⟩,⟨(R u65 Z851 65),Z2052,(R u57 Z3013 57),Z4154⟩⟩,⟨⟨Z284,Z1191,Z2383,Z3525⟩,⟨(R Z515 u3 3),Z1560,Z2641,(R Z3941 u22 22)⟩,⟨(R u71 Z748 71),(R Z1842 u164 164),Z2837,Z4067⟩,⟨(R Z940 u3 3),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z319 71),Z1220,Z2427,Z3668⟩,⟨(R u10 Z548 10),Z1598,(R u60 Z2658 60),Z3965⟩,⟨Z776,(R u37 Z1885 37),Z2892,Z4096⟩,⟨(R u18 Z973 18),(R Z2195 u171 171),(R (R Z3312 u124 124) u126 126),(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1075 u69 69) u93 93),(R u60 Z2242 60),Z3385⟩,⟨(R u71 Z363 71),Z1373,(R u57 Z2499 57),Z3813⟩,⟨(R (R Z646 u69 69) u93 93),(R u101 (R u65 Z1704 65) 101),Z2700,Z3993⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z4130⟩⟩,⟨⟨Z179,(R u71 Z1161 71),(R u46 (R u37 Z2285 37) 46),Z3471⟩,⟨(R Z436 u74 74),(R (R Z1446 u90 90) u124 124),(R (R (R Z2593 u82 82) u118 118) u122 122),Z3914⟩,⟨(R u7 Z716 7),(R (R Z1787 u3 3) u33 33),Z2807,Z4035⟩,⟨(R u26 (R u18 Z866 18) 26),Z2056,(R u121 Z3037 121),Z4164⟩⟩,⟨⟨Z289,Z1202,Z2392,Z3551⟩,⟨Z525,(R u29 Z1565 29),Z2645,Z3948⟩,⟨Z758,Z1852,Z2847,Z4072⟩,⟨Z947,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3257,Z947⟩⟩,⟨⟨(R u71 Z327 71),Z1224,(R u46 Z2437 46),Z3697⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2665 60),Z3970⟩,⟨Z780,(R u101 Z1891 101),(R Z2906 u118 118),Z4106⟩,⟨Z1003,Z2214,Z3318,Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1019 u82 82),Z2221,Z3324⟩,⟨(R u71 (R Z333 u69 69) 71),Z1232,Z2468,Z3746⟩,⟨(R Z594 u74 74),Z1651,Z2677,Z3976⟩,⟨Z790,(R u101 Z1901 101),(R Z2911 u118 118),Z4113⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1129,Z2254,Z3413⟩,⟨(R u71 Z368 71),Z1390,(R u121 Z2523 121),Z3824⟩,⟨(R u46 (R u10 Z659 10) 46),Z1750,(R u37 Z2716 37),(R Z4002 u22 22)⟩,⟨Z811,Z2029,(R u60 (R u57 Z3000 57) 60),Z4143⟩⟩,⟨⟨Z185,(R u71 Z1171 71),(R u101 Z2322 101),Z3496⟩,⟨Z493,Z1553,(R Z2615 u179 179),Z3926⟩,⟨(R u7 Z725 7),Z1814,Z2817,Z4042⟩,⟨Z919,Z2064,(R u121 Z3142 121),Z919⟩⟩,⟨⟨(R u7 Z304 7),Z1209,Z2409,Z3644⟩,⟨Z538,Z1572,Z2651,Z3954⟩,⟨Z769,Z1866,Z2859,Z4080⟩,⟨Z958,Z2170,Z3262,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1023,(R u60 Z2229 60),Z3351⟩,⟨(R u7 Z341 7),(R (R Z1282 u90 90) u93 93),(R Z2485 u110 110),Z3753⟩,⟨(R Z598 u74 74),(R Z1655 u94 94),Z2685,Z3984⟩,⟨Z796,(R u101 Z1938 101),(R u121 Z2935 121),Z4119⟩⟩,⟨⟨Z158,(R u7 Z1139 7),(R u106 Z2262 106),Z3425⟩,⟨(R u10 (R u1 Z392 1) 10),Z1425,Z2541,Z3868⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1754,(R Z2748 u118 118),(R Z4007 u22 22)⟩,⟨(R u1 Z823 1),(R Z2034 u38 38),(R u57 Z3010 57),Z4149⟩⟩,⟨⟨Z189,Z1182,(R u62 (R u46 Z2345 46) 62),Z3519⟩,⟨Z509,(R u29 Z1557 29),(R Z2620 u179 179),Z3938⟩,⟨(R u71 Z742 71),Z1831,Z2832,Z4046⟩,⟨Z926,(R (R Z2086 u33 33) u42 42),Z3231,Z926⟩⟩,⟨⟨(R u7 Z315 7),Z1215,Z2418,Z3663⟩,⟨Z545,Z1588,(R u60 Z2655 60),Z3960⟩,⟨Z773,Z1870,(R (R Z2884 u64 64) u184 184),Z4090⟩,⟨Z969,(R Z2191 u171 171),Z3300,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1056,(R u60 Z2233 60),Z3375⟩,⟨(R Z360 u136 136),(R (R (R Z1364 u25 25) u28 28) u155 155),(R u57 Z2490 57),Z3769⟩,⟨Z629,(R u101 (R u65 Z1692 65) 101),(R Z2694 u124 124),Z3989⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),Z4123⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u7 Z1148 7),Z2276,Z3446⟩,⟨(R u65 Z424 65),(R (R Z1442 u90 90) u124 124),(R (R (R Z2589 u82 82) u118 118) u122 122),(R Z3902 u22 22)⟩,⟨(R u7 Z710 7),Z1761,(R u62 (R u54 Z2764 54) 62),(R Z4012 u22 22)⟩,⟨(R u65 Z853 65),Z2053,(R u57 Z3014 57),Z4157⟩⟩,⟨⟨Z285,Z1199,Z2385,Z3545⟩,⟨(R Z519 u3 3),Z1562,Z2642,Z3943⟩,⟨(R u71 Z749 71),(R Z1843 u164 164),Z2839,Z4068⟩,⟨(R Z943 u3 3),(R u121 Z2102 121),Z3247,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z320 71),Z1221,Z2432,Z3670⟩,⟨(R u10 Z550 10),(R Z1603 u93 93),(R u60 Z2661 60),Z3967⟩,⟨Z777,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z2895,Z4102⟩,⟨(R u18 Z982 18),Z2201,(R (R Z3313 u124 124) u126 126),(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1123 u82 82) u94 94),(R u60 Z2243 60),Z3386⟩,⟨(R u71 Z364 71),Z1381,(R u57 Z2503 57),Z3816⟩,⟨(R (R Z649 u69 69) u93 93),Z1712,(R u54 (R u37 Z2703 37) 54),Z3994⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z4131⟩⟩,⟨⟨Z181,(R u71 Z1163 71),(R u101 Z2313 101),Z3488⟩,⟨(R u26 (R u10 Z443 10) 26),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61) u157 157),Z2594,Z3916⟩,⟨(R u7 Z719 7),(R (R Z1788 u3 3) u33 33),Z2808,Z4037⟩,⟨(R u26 (R u18 Z873 18) 26),Z2057,(R u121 Z3038 121),(R u26 (R u18 Z873 18) 26)⟩⟩,⟨⟨Z290,(R Z1203 u22 22),Z2394,Z3613⟩,⟨Z526,(R u29 Z1566 29),Z2646,Z3949⟩,⟨Z761,Z1855,Z2850,Z4073⟩,⟨Z948,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3258,Z948⟩⟩,⟨⟨(R u71 Z328 71),Z1225,(R u46 Z2439 46),Z3701⟩,⟨Z577,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2666,Z3972⟩,⟨Z782,(R u101 Z1892 101),(R Z2907 u118 118),Z4107⟩,⟨Z1004,Z2217,Z3319,Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1020 u82 82),Z2222,Z3325⟩,⟨Z334,Z1233,(R Z2482 u110 110),Z3747⟩,⟨(R Z595 u74 74),Z1652,Z2679,Z3979⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57),Z4116⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1132 7),Z2256,Z3415⟩,⟨(R u71 Z369 71),Z1391,(R u121 Z2525 121),Z3825⟩,⟨(R u46 (R u10 Z665 10) 46),Z1751,(R u101 Z2740 101),(R Z4004 u22 22)⟩,⟨(R u18 (R u1 Z814 1) 18),Z2030,(R u60 (R u57 Z3001 57) 60),Z4146⟩⟩,⟨⟨Z186,(R u71 Z1172 71),(R Z2325 u110 110),Z3500⟩,⟨Z496,(R u29 Z1554 29),(R Z2616 u179 179),Z3928⟩,⟨(R u71 Z736 71),Z1817,Z2824,Z4043⟩,⟨Z921,(R u57 Z2076 57),(R u121 Z3143 121),Z921⟩⟩,⟨⟨(R u7 Z305 7),Z1210,Z2411,Z3645⟩,⟨Z540,Z1584,(R u60 Z2652 60),Z3955⟩,⟨Z770,Z1867,(R u54 Z2862 54),Z4083⟩,⟨Z961,Z2181,Z3263,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1046 u5 5) u22 22),Z2230,Z3352⟩,⟨(R u7 Z342 7),Z1341,Z2486,Z3754⟩,⟨Z599,(R Z1656 u94 94),Z2686,Z3986⟩,⟨Z797,Z1958,(R u121 Z2936 121),Z4120⟩⟩,⟨⟨Z159,(R u7 Z1143 7),(R u106 Z2264 106),Z3427⟩,⟨(R u10 (R u1 Z396 1) 10),Z1426,(R u54 (R u18 Z2548 18) 54),Z3896⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u106 Z1755 106),(R u54 Z2754 54),(R Z4009 u22 22)⟩,⟨(R u1 Z827 1),(R Z2035 u38 38),(R u57 Z3011 57),Z4152⟩⟩,⟨⟨Z190,Z1187,(R u46 (R (R Z2351 u38 38) u42 42) 46),Z3521⟩,⟨Z512,Z1558,Z2627,Z3939⟩,⟨(R u71 Z745 71),(R Z1839 u164 164),Z2833,Z4049⟩,⟨Z932,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3232 u61 61) u64 64) u191 191),Z932⟩⟩,⟨⟨(R u7 Z316 7),Z1217,Z2420,Z3665⟩,⟨Z546,Z1589,(R u60 Z2656 60),(R Z3961 u22 22)⟩,⟨Z774,(R u37 Z1879 37),Z2890,Z4092⟩,⟨Z970,(R Z2193 u171 171),Z3310,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1062,(R u60 Z2240 60),Z3382⟩,⟨(R u71 Z361 71),(R (R (R Z1365 u25 25) u28 28) u155 155),(R u57 Z2493 57),Z3773⟩,⟨Z632,(R u101 (R u65 Z1698 65) 101),(R Z2697 u124 124),Z3991⟩,⟨Z801,(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),Z4124⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u7 Z1149 7),(R u46 (R u37 Z2278 37) 46),Z3449⟩,⟨(R u65 Z427 65),(R (R Z1443 u90 90) u124 124),(R (R Z2591 u82 82) u122 122),Z3906⟩,⟨(R u7 Z713 7),Z1765,(R u54 (R (R Z2776 u22 22) u38 38) 54),(R Z4013 u22 22)⟩,⟨(R u65 Z854 65),Z2054,(R u57 Z3015 57),Z4158⟩⟩,⟨⟨Z287,Z1200,Z2388,Z3547⟩,⟨Z522,Z1563,Z2643,Z3945⟩,⟨(R u71 Z751 71),(R Z1844 u164 164),Z2841,Z4069⟩,⟨Z944,(R u121 Z2106 121),Z3251,Z944⟩⟩,⟨⟨(R u71 Z321 71),Z1222,Z2434,Z3689⟩,⟨Z551,Z1606,(R u60 Z2662 60),Z3968⟩,⟨Z778,(R u101 Z1889 101),Z2903,Z4103⟩,⟨(R (R Z995 u28 28) u148 148),Z2203,(R (R Z3316 u124 124) u126 126),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1124 u82 82) u94 94) u118 118),(R u106 Z2250 106),Z3388⟩,⟨(R u71 Z365 71),Z1384,(R Z2511 u33 33),Z3820⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R Z1735 u2 2) u33 33) u38 38),(R u54 (R u37 Z2706 37) 54),Z3995⟩,⟨Z805,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z4140⟩⟩,⟨⟨Z182,(R u71 Z1165 71),(R u101 Z2316 101),Z3489⟩,⟨(R u26 (R u10 Z446 10) 26),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61) u157 157),Z2604,Z3919⟩,⟨(R u7 Z720 7),(R (R Z1791 u3 3) u33 33),Z2811,Z4038⟩,⟨(R u26 (R u18 Z879 18) 26),Z2059,(R u121 Z3039 121),(R u26 (R u18 Z879 18) 26)⟩⟩,⟨⟨Z293,(R Z1204 u22 22),Z2401,Z3632⟩,⟨Z529,(R u29 Z1568 29),Z2647,Z3950⟩,⟨Z764,Z1857,Z2855,Z4074⟩,⟨Z950,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3259,Z950⟩⟩,⟨⟨(R u71 Z330 71),Z1226,Z2444,Z3703⟩,⟨Z579,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2667 60),Z3973⟩,⟨Z785,(R u101 Z1895 101),(R Z2908 u118 118),Z4108⟩,⟨Z1005,Z2218,Z3321,Z1005⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1021,Z2223,Z3327⟩,⟨(R u7 Z339 7),(R u121 Z1276 121),(R Z2483 u110 110),Z3749⟩,⟨(R Z596 u74 74),(R Z1653 u94 94),Z2680,(R Z3980 u22 22)⟩,⟨Z794,(R u101 Z1932 101),(R u57 Z2926 57),Z4117⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1135 7),Z2258,Z3420⟩,⟨Z387,Z1392,(R u121 Z2529 121),Z3854⟩,⟨Z680,(R u106 Z1752 106),(R u101 Z2742 101),(R Z4005 u22 22)⟩,⟨(R u18 (R u1 Z817 1) 18),Z2031,(R u60 (R u57 Z3002 57) 60),Z4147⟩⟩,⟨⟨Z187,(R u71 Z1174 71),(R u62 (R u46 Z2332 46) 62),Z3501⟩,⟨Z499,(R u29 Z1555 29),(R Z2618 u179 179),Z3930⟩,⟨(R u71 Z739 71),Z1818,Z2829,Z4044⟩,⟨Z922,(R u57 Z2080 57),(R (R Z3155 u93 93) u126 126),Z922⟩⟩,⟨⟨(R u7 Z306 7),Z1212,Z2412,Z3651⟩,⟨Z541,Z1585,Z2653,Z3956⟩,⟨Z771,Z1868,(R u54 Z2863 54),Z4084⟩,⟨Z964,Z2183,Z3298,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1050,(R u60 Z2231 60),Z3353⟩,⟨(R u7 Z343 7),Z1358,(R Z2487 u110 110),Z3756⟩,⟨(R Z621 u5 5),Z1657,Z2689,Z3987⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121),Z4121⟩⟩,⟨⟨Z160,(R u7 Z1145 7),Z2267,Z3443⟩,⟨(R u1 Z398 1),Z1428,(R u54 (R u18 Z2560 18) 54),Z3898⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u106 Z1756 106),(R u62 (R u54 Z2755 54) 62),(R Z4010 u22 22)⟩,⟨(R u65 Z849 65),Z2051,(R u57 Z3012 57),Z4153⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z1189,Z2382,Z3524⟩,⟨(R Z514 u3 3),Z1559,Z2630,Z3940⟩,⟨(R u71 Z746 71),(R Z1841 u164 164),Z2834,Z4066⟩,⟨(R Z938 u3 3),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1219,Z2424,Z3666⟩,⟨(R u10 Z547 10),Z1597,Z2657,Z3963⟩,⟨Z775,(R u37 Z1880 37),Z2891,Z4094⟩,⟨(R u18 Z971 18),(R Z2194 u171 171),(R (R Z3311 u124 124) u126 126),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1073 u69 69) u93 93),Z2241,Z3384⟩,⟨(R u71 Z362 71),Z1368,(R u57 Z2497 57),Z3774⟩,⟨Z638,(R u101 (R u65 Z1703 65) 101),(R Z2698 u124 124),Z3992⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121),Z4125⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u71 Z1158 71),(R u46 (R u37 Z2281 37) 46),Z3469⟩,⟨(R u65 Z430 65),(R (R Z1444 u90 90) u124 124),(R (R (R Z2592 u82 82) u118 118) u122 122),Z3910⟩,⟨(R u7 Z714 7),Z1773,Z2806,(R Z4016 u22 22)⟩,⟨(R Z859 u82 82),Z2055,(R u121 Z3036 121),Z4161⟩⟩,⟨⟨Z288,Z1201,Z2389,Z3550⟩,⟨Z523,(R u29 Z1564 29),Z2644,Z3947⟩,⟨Z754,Z1846,Z2843,Z4071⟩,⟨Z945,(R u106 Z2145 106),Z3252,Z945⟩⟩,⟨⟨(R u71 Z322 71),Z1223,Z2435,Z3696⟩,⟨(R u10 Z557 10),Z1614,(R u60 Z2664 60),Z3969⟩,⟨Z779,(R u101 Z1890 101),Z2904,Z4104⟩,⟨Z1002,Z2205,Z3317,Z1002⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z1125 u82 82) u118 118),(R u106 Z2251 106),Z3390⟩,⟨(R u71 Z366 71),Z1388,(R u121 Z2516 121),Z3821⟩,⟨Z652,(R (R (R (R Z1737 u2 2) u33 33) u38 38) u42 42),(R u54 (R u37 Z2710 37) 54),Z3998⟩,⟨Z806,Z2011,(R (R u121 Z2945 121) u122 122),Z4141⟩⟩,⟨⟨Z183,(R u71 Z1167 71),(R u101 Z2317 101),Z3491⟩,⟨(R u26 (R u10 Z452 10) 26),(R (R (R (R u29 Z1471 29) u30 30) u61 61) u157 157),Z2607,Z3920⟩,⟨(R u7 Z722 7),Z1799,Z2813,Z4039⟩,⟨(R (R u18 (R Z887 u2 2) 18) u22 22),Z2060,(R u121 Z3040 121),(R (R u18 (R Z887 u2 2) 18) u22 22)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1205 u22 22),Z2404,Z3635⟩,⟨Z531,(R u29 Z1569 29),(R u60 Z2649 60),Z3952⟩,⟨Z765,Z1858,Z2856,Z4075⟩,⟨Z952,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3260,Z952⟩⟩,⟨⟨(R u71 Z331 71),Z1227,(R (R Z2460 u64 64) u176 176),Z3706⟩,⟨Z581,Z1638,Z2674,Z3974⟩,⟨Z787,(R u101 Z1896 101),(R Z2909 u118 118),Z4109⟩,⟨(R Z1017 u82 82),Z2219,Z3322,(R Z1017 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469819 ok2469819)
