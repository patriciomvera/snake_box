import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2429777 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 131956697071716) (lf 125905692565667) (lf 125905692565667)) (lf 1827023) (lf 16712016073)) (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 7449600047) (lf 122609976533143) (lf 13577312605488510992464)) (node (node (lf 954848893111279748) (lf 116558433779736) (lf 954848893111279748) (lf 954848893111279748)) (lf 1107986125593821334) (lf 1826911) (lf 206716307046456)) (node (node (lf 86322065875085) (lf 16644522104) (lf 86322065875085) (lf 86322065875085)) (lf 7896134315035445444742) (lf 59930162274341) (lf 3383707))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 132506252353737) (lf 1941613)) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (lf 16174686383) (lf 136903762043033) (lf 1007735)) (node (node (lf 100615985488019) (lf 14228357204) (lf 100615985488019) (lf 100615985488019)) (lf 1432213954964602910) (lf 122610245099679) (lf 17114816747)) (node (node (lf 4228112407) (lf 16107044931) (lf 4228112407) (lf 4228112407)) (lf 119310502109321) (lf 61029942616135) (lf 3473689))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (lf 127554490237064) (lf 14430150867) (lf 1080994218402152652)) (node (node (lf 1204243) (lf 1523847) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 1794139) (lf 2056403)) (node (node (lf 31337759285257) (lf 14362706006) (lf 31337759285257) (lf 31337759285257)) (lf 1859779) (lf 123710025179297) (lf 14093884496544365527102)) (node (node (lf 88521357631641) (lf 14228774996) (lf 88521357631641) (lf 88521357631641)) (lf 1794255) (lf 9076870068535266164902) (lf 3178801))) (node (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (lf 97318390292621) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 5704425491) (lf 15435874311) (lf 5704425491) (lf 5704425491)) (lf 34638441930775) (lf 53332555767885) (lf 7986667575)) (node (node (lf 972865490711134344) (lf 125356540198966) (lf 972865490711134344) (lf 972865490711134344)) (lf 117111478853765) (lf 6778806307) (lf 17249018097)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 15906513101) (lf 15638257893) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (lf 62127843418185) (lf 7315742819)) (node (node (lf 1187975) (lf 3473785) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 9076770979996205891734) (lf 13577312604388730732592)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 8120639513) (lf 53332690001951) (lf 141303956185305)) (node (node (lf 121506840682637) (lf 1695811) (lf 121506840682637) (lf 121506840682637)) (lf 44535120453701) (lf 13134568224772871192612) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (lf 11208532105) (lf 8855446076609906966728) (lf 7584194661)) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (lf 11879686289) (lf 136903762026697) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 15436316774) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 2097312) (lf 9371954918371161129118) (lf 16846119099)) (node (node (lf 10805829787) (lf 17046683715) (lf 10805829787) (lf 10805829787)) (lf 8560226109437932765320) (lf 108203214782563847118798918) (lf 3277083))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (lf 163830319898658) (lf 14430134419) (lf 62129856929895)) (node (node (lf 82814444134824463330082835) (lf 13422362631) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550824099) (lf 16846135515) (lf 1728691)) (node (node (lf 10330428900450345598984) (lf 16107536496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 55531042054213) (lf 141302345474257) (lf 9445881521099734106334)) (node (node (lf 15100813471) (lf 15301640271) (lf 15100813471) (lf 15100813471)) (lf 1925339) (lf 66527500755045) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 792728653582860428) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 5704425477) (lf 16644104312) (lf 5704425477) (lf 5704425477)) (lf 65425170161703) (lf 12839366271999406669900) (lf 16712130743)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 125907840311429) (lf 15772459235) (lf 3162371)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 13758931085) (lf 136904835915977) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 53331750363153) (lf 16040960235)) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 1071953480082866342) (lf 119311441764553) (lf 141303419363537)) (node (node (lf 47832447049751) (lf 1409180) (lf 47832447049751) (lf 47832447049751)) (lf 137451504287914) (lf 105784551419033653416149022) (lf 136905708339416)) (node (node (lf 990879889489084556) (lf 14228676692) (lf 990879889489084556) (lf 990879889489084556)) (lf 12101532526851584983048) (lf 130307497435301) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (lf 15637733513) (lf 1728595) (lf 13429734148749317144652)) (node (node (lf 14026940557) (lf 10201653272) (lf 14026940557) (lf 14026940557)) (lf 1974449) (lf 123709622395033) (lf 811059)) (node (node (lf 1253401) (lf 12215222326) (lf 1253401) (lf 1253401)) (lf 1597507) (lf 53332690051105) (lf 893021)) (node (node (lf 14966579355) (lf 116561655005256) (lf 14966579355) (lf 14966579355)) (lf 647245) (lf 108203214782563297027211302) (lf 3359011))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 46734814781461) (lf 69826572574767)) (node (node (lf 10403111059) (lf 1695879) (lf 10403111059) (lf 10403111059)) (lf 466981) (lf 14967070875) (lf 8121147495)) (node (node (lf 119307280507029) (lf 12214362166) (lf 119307280507029) (lf 119307280507029)) (lf 55531042021381) (lf 8302034753247350751392) (lf 1153061708850118878)) (node (node (lf 10805813393) (lf 16107044943) (lf 10805813393) (lf 10805813393)) (lf 6241787981) (lf 66527500755017) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (lf 1062944631225090188) (lf 47834326425623) (lf 9372022478413690945710)) (node (node (lf 86321931657349) (lf 11543969816) (lf 86321931657349) (lf 86321931657349)) (lf 93696104703966975552176150) (lf 123709890928845) (lf 16577781975)) (node (node (lf 102815008776339) (lf 1523791) (lf 102815008776339) (lf 102815008776339)) (lf 8412634141899923931268) (lf 1876069) (lf 3260675)) (node (node (lf 15235080355) (lf 136353804124246) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898083468) (lf 132506789388489) (lf 3260741)))) (node (node (node (node (lf 873787397950718084) (lf 3227987) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503515811) (lf 101553901283135817486237712) (lf 16846282987)) (node (node (lf 1695919) (lf 3441021) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 136904298930391) (lf 8892402629997261095088)) (node (node (lf 118207768879251) (lf 1597596) (lf 118207768879251) (lf 118207768879251)) (lf 1126002723126591642) (lf 140202833862871) (lf 1007723)) (node (node (lf 4228128799) (lf 15301640259) (lf 4228128799) (lf 4228128799)) (lf 128107668906183) (lf 1044961022799544484) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 15637815433) (lf 6107619411) (lf 132507057823949)) (node (node (lf 11879587985) (lf 1409159) (lf 11879587985) (lf 11879587985)) (lf 450611) (lf 8265118743802991411352) (lf 2023651)) (node (node (lf 18143619768329) (lf 13423181896) (lf 18143619768329) (lf 18143619768329)) (lf 811075) (lf 1585320401457348640) (lf 69826438225983)) (node (node (lf 53328528793625) (lf 131954818023496) (lf 53328528793625) (lf 53328528793625)) (lf 1695949) (lf 9076870068535266394310) (lf 3309863))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (lf 129205167022243) (lf 1531274456545656852) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387139474911428628) (lf 1810525) (lf 8523800663)) (node (node (lf 720660063086346376) (lf 13893025846) (lf 720660063086346376) (lf 720660063086346376)) (lf 117111747322053) (lf 9445746396616225063072) (lf 17249067257)) (node (node (lf 15100813465) (lf 17046683727) (lf 15100813465) (lf 15100813465)) (lf 7315628109) (lf 66528037642313) (lf 3506487))) (node (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 12618104422856248573974) (lf 62129856913457)) (node (node (lf 702645114753925252) (lf 13087473688) (lf 702645114753925252) (lf 702645114753925252)) (lf 135252212596902) (lf 1008927827197329612) (lf 206716307161192)) (node (node (lf 981886983952621714) (lf 15033909344) (lf 981886983952621714) (lf 981886983952621714)) (lf 98530627489893313900199942) (lf 55531981545509) (lf 3416479)) (node (node (lf 6778298373) (lf 131956428636256) (lf 6778298373) (lf 6778298373)) (lf 778319) (lf 15638241481) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 136354743648356) (lf 11611185285) (lf 11611185285)) (lf 1958095) (lf 9150666052579048063176)) (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (lf 91277957943850287122169894) (lf 9076798002144061571270) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 53332690034775) (lf 141303956300009)) (node (node (lf 121506572230805) (lf 17047175294) (lf 121506572230805) (lf 121506572230805)) (lf 8486430125394151096454) (lf 13134568226422340206660) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 123709085524113) (lf 62129722712165)) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (lf 1450157) (lf 123709622493385) (lf 974947)) (node (node (lf 118208171532435) (lf 14362574934) (lf 118208171532435) (lf 118208171532435)) (lf 17248428193) (lf 140202699612319) (lf 17114816731)) (node (node (lf 6375596055) (lf 16107724912) (lf 6375596055) (lf 6375596055)) (lf 119311039013001) (lf 57731273252903) (lf 3490073))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (lf 127555161342088) (lf 14698586323) (lf 1080994218401956012)) (node (node (lf 1543675923) (lf 1597447) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 6376104027) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 15033794656) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1613893) (lf 141302345490641) (lf 14093884494345342271550)) (node (node (lf 10805829789) (lf 14362001487) (lf 10805829789) (lf 10805829789)) (lf 1925327) (lf 9076870067985174806694) (lf 3211569))) (node (node (node (lf 10268844169) (lf 3309933) (lf 10268844169) (lf 10268844169)) (lf 130304007577771) (lf 990910679573217476) (lf 132507192058031)) (node (node (lf 1677893637) (lf 15436144742) (lf 1677893637) (lf 1677893637)) (lf 34638307680295) (lf 6510321749) (lf 17114800375)) (node (node (lf 972865490711117960) (lf 126456051843126) (lf 972865490711117960) (lf 972865490711117960)) (lf 125907571875973) (lf 7181492323) (lf 17249018081)) (node (node (lf 6644080675) (lf 131955623329876) (lf 6644080675) (lf 6644080675)) (lf 14027432077) (lf 136905372803303) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 139653412798566) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 62128917192781) (lf 7449960547)) (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 9076798002144061472918) (lf 141303419363565)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (lf 102816351084699) (lf 69825498701855) (lf 1153058410315186392)) (node (node (lf 121506572181645) (lf 1597519) (lf 121506572181645) (lf 121506572181645)) (lf 40136939708425) (lf 13134568226422339960868) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (lf 15637733541) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 9731940489) (lf 3506559) (lf 9731940489) (lf 9731940489)) (lf 16174686381) (lf 119311307448473) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 16107405424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 17181311136) (lf 9371950412022486253726) (lf 8255283293)) (node (node (lf 10805829783) (lf 17047249022) (lf 10805829783) (lf 10805829783)) (lf 8560262138234951729288) (lf 108203214782563847118798886) (lf 3522847))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (lf 163834346455083) (lf 14698569875) (lf 69826572574827)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 14832853147) (lf 1126035161941164210)) (node (node (lf 10330428900450345582600) (lf 16644407416) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 46734143692805) (lf 141302345474209) (lf 1153061709118619886)) (node (node (lf 88521223381137) (lf 15302516836) (lf 88521223381137) (lf 88521223381137)) (lf 1053962173398220994) (lf 57731273498697) (lf 3424565))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (lf 1062946280693907620) (lf 990910679573102740) (lf 9372026984762366017742)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 93694038668630720082395158) (lf 123709890978005) (lf 17114783975)) (node (node (lf 102814874558611) (lf 1523779) (lf 102814874558611) (lf 102814874558611)) (lf 125908377182341) (lf 15369789603) (lf 3195139)) (node (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (lf 15906611405) (lf 16712016103) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 10846928735012479320070) (lf 62127843385361) (lf 15906726115)) (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 136903762043093) (lf 141303419347177)) (node (node (lf 84023517438318590189256710) (lf 12215091254) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 137451504287898) (lf 105785658223678075989245982) (lf 140754200363224)) (node (node (lf 990878240020267148) (lf 14362001475) (lf 990878240020267148) (lf 990878240020267148)) (lf 12101532530700077023240) (lf 1062977070778040516) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (lf 11879620745) (lf 5839167571) (lf 132507057873125)) (node (node (lf 10805715081) (lf 1277959) (lf 10805715081) (lf 10805715081)) (lf 16174686353) (lf 136904298930329) (lf 679987)) (node (node (lf 18143619768341) (lf 1523884) (lf 18143619768341) (lf 18143619768341)) (lf 565315) (lf 53332689952801) (lf 208915397443676)) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (lf 745551) (lf 128108608413863) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 1531274456545771588) (lf 69826438324327)) (node (node (lf 12013723795) (lf 14227767303) (lf 12013723795) (lf 12013723795)) (lf 466965) (lf 14698569883) (lf 8121147479)) (node (node (lf 88520954929289) (lf 13087719478) (lf 88520954929289) (lf 88520954929289)) (lf 97926090784102505085681668) (lf 9445746397716005191840) (lf 1148555360443678942)) (node (node (lf 15100813469) (lf 16107823216) (lf 15100813469) (lf 15100813469)) (lf 7315529805) (lf 66528037642341) (lf 3408183))) (node (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693858444) (lf 12618104422856248672326) (lf 1974385)) (node (node (lf 117108525703317) (lf 100065759117336) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407757334) (lf 123709890928797) (lf 16577781943)) (node (node (lf 120409073901723) (lf 1695930) (lf 120409073901723) (lf 120409073901723)) (lf 8412670172895966150788) (lf 57731139264549) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 139652339056726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1695823) (lf 16175145189) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (lf 12282355879) (lf 123709085556937) (lf 16040943787)) (node (node (lf 927837191354318982) (lf 3473789) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 123709622509721) (lf 9445818464107209818288)) (node (node (lf 100615985504407) (lf 13423050824) (lf 100615985504407) (lf 100615985504407)) (lf 69823216672815) (lf 123710025162911) (lf 1007707)) (node (node (lf 6375612447) (lf 15302418532) (lf 6375612447) (lf 6375612447)) (lf 119310502125705) (lf 1062975421309026468) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3244383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768164659336) (lf 5839151123) (lf 132507057823917)) (node (node (lf 14027071633) (lf 12214255623) (lf 14027071633) (lf 14027071633)) (lf 417827) (lf 9150593986187843240088) (lf 2023635)) (node (node (lf 31338296188951) (lf 1409103) (lf 31338296188951) (lf 31338296188951)) (lf 1614019) (lf 1585320401457250336) (lf 14093884496544902529118)) (node (node (lf 53328528744465) (lf 136352864600136) (lf 53328528744465) (lf 53328528744465)) (lf 1679555) (lf 9076870068535266394278) (lf 3326247))) (node (node (node (lf 9731907717) (lf 3457383) (lf 9731907717) (lf 9731907717)) (lf 1053937981860438178) (lf 119311307530437) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 53332555817045) (lf 8523800631)) (node (node (lf 7969714099905612644488) (lf 116560447045686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 125907840344261) (lf 1859683) (lf 141304358904033)) (node (node (lf 15100813457) (lf 17047347326) (lf 15100813457) (lf 15100813457)) (lf 100344827939109294114897932) (lf 132506789404901) (lf 3522871))) (node (node (node (lf 918820095555379332) (lf 3391859) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449485359) (lf 135804653084887) (lf 62129856716849)) (node (node (lf 954848893111279762) (lf 109961363914776) (lf 954848893111279762) (lf 954848893111279762)) (lf 135252212596886) (lf 1008927827197329564) (lf 1693419988264484920)) (node (node (lf 88521223397525) (lf 15302344804) (lf 88521223397525) (lf 88521223397525)) (lf 98531217785703672605851654) (lf 59930430971973) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 136354475212896) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 909391) (lf 136905372803273) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369347237) (lf 139653278580836) (lf 15369347237) (lf 15369347237)) (lf 1712209) (lf 1925227)) (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (lf 11879702699) (lf 8191327264458147414166) (lf 13577312605488510795824)) (node (node (lf 30238247673875) (lf 123155503644696) (lf 30238247673875) (lf 30238247673875)) (lf 8120639543) (lf 69825498701915) (lf 141303956299993)) (node (node (lf 121506572230797) (lf 13422362691) (lf 121506572230797) (lf 121506572230797)) (lf 8486466157489704943750) (lf 13134568226422340206628) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 132505178546321) (lf 7584194667)) (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 136904298930389) (lf 974931)) (node (node (lf 118209782145171) (lf 15033663584) (lf 118209782145171) (lf 118209782145171)) (lf 1441952) (lf 140202699579551) (lf 17114816699)) (node (node (lf 6375858207) (lf 16643981379) (lf 6375858207) (lf 6375858207)) (lf 8560262142083443769540) (lf 61029808365639) (lf 3522841))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (lf 127555161325704) (lf 14295916691) (lf 1067481769849749676)) (node (node (lf 5570207763) (lf 1105987) (lf 5570207763) (lf 5570207763)) (lf 12282388643) (lf 14967087323) (lf 1859795)) (node (node (lf 10330428900450345598996) (lf 15302230116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 46734412161093) (lf 141302345474265) (lf 141304358887647)) (node (node (lf 10805829785) (lf 14362992726) (lf 10805829785) (lf 10805829785)) (lf 1794243) (lf 1908841) (lf 3326257))) (node (node (node (lf 13490069641) (lf 3211631) (lf 13490069641) (lf 13490069641)) (lf 130303739125925) (lf 990910679573217428) (lf 140203907735727)) (node (node (lf 46730922074117) (lf 16107233392) (lf 46730922074117) (lf 46730922074117)) (lf 34638307680279) (lf 6510321741) (lf 16712130791)) (node (node (lf 155037179559963) (lf 131953610063926) (lf 155037179559963) (lf 155037179559963)) (lf 125908377247941) (lf 6913024035) (lf 17248952545)) (node (node (lf 6644097059) (lf 136353669906516) (lf 6644097059) (lf 6644097059)) (lf 14832738501) (lf 132506789404873) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 53331750395921) (lf 8255299691)) (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 9076798001593970114710) (lf 132507192107217)) (node (node (lf 47830836371475) (lf 136349643374616) (lf 47830836371475) (lf 47830836371475)) (lf 138001260044443) (lf 69825364451415) (lf 140754200477928)) (node (node (lf 720662262378037388) (lf 1695939) (lf 720662262378037388) (lf 720662262378037388)) (lf 44535120437257) (lf 130307497681093) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (lf 11879637129) (lf 8855378520966094717072) (lf 7584194637)) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (lf 132503030833297) (lf 136903762026649) (lf 1007667)) (node (node (lf 7896026202252887867526) (lf 16644276344) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 17181311136) (lf 1843297) (lf 1007725)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 8560262142083443769480) (lf 108203214755541699262988326) (lf 3178785))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1744981) (lf 69826572574823)) (node (node (lf 10403094675) (lf 1695751) (lf 10403094675) (lf 10403094675)) (lf 417829) (lf 14967070931) (lf 2023543)) (node (node (lf 88520954929301) (lf 17047060606) (lf 88520954929301) (lf 88520954929301)) (lf 55530236715013) (lf 123709622460577) (lf 1153061709118619870)) (node (node (lf 10805813401) (lf 15435874383) (lf 10805813401) (lf 10805813401)) (lf 1679437) (lf 66528037642343) (lf 3506485))) (node (node (node (lf 86321394720901) (lf 3375473) (lf 86321394720901) (lf 86321394720901)) (lf 8707655931444491223180) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 117108257235091) (lf 17046757502) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407855654) (lf 123709890977949) (lf 17114783959)) (node (node (lf 120407060603027) (lf 1597626) (lf 120407060603027) (lf 120407060603027)) (lf 8412670172896167502018) (lf 15772475619) (lf 3227907)) (node (node (lf 12013838499) (lf 126458199326806) (lf 12013838499) (lf 12013838499)) (lf 14832738445) (lf 15638257865) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 62128917192721) (lf 15906726059)) (node (node (lf 1433759) (lf 3391869) (lf 1433759) (lf 1433759)) (lf 167129056133136) (lf 119311441764505) (lf 9445818464107210014928)) (node (node (lf 84023517546408279781031942) (lf 1523868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 137451504222362) (lf 123710025195735) (lf 2056315)) (node (node (lf 990879889489035404) (lf 14362894422) (lf 990879889489035404) (lf 990879889489035404)) (lf 12101532530700077006856) (lf 1062977070778040484) (lf 3358995))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (lf 15637815461) (lf 6107603027) (lf 132507057873069)) (node (node (lf 11879456905) (lf 1278087) (lf 11879456905) (lf 11879456905)) (lf 16174686353) (lf 136903761928345) (lf 13651140118577370775602)) (node (node (lf 13745439023113) (lf 1409091) (lf 13745439023113) (lf 13745439023113)) (lf 581699) (lf 53332555735073) (lf 2089087)) (node (node (lf 999887088878043286) (lf 125357748158536) (lf 999887088878043286) (lf 999887088878043286)) (lf 876623) (lf 131407143526599) (lf 3326245))) (node (node (node (lf 9739988966106397196292) (lf 3359079) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102816082649251) (lf 1531274456545771540) (lf 69826438324271)) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (lf 3825508373) (lf 16846119067) (lf 8121147447)) (node (node (lf 119307817394327) (lf 109963377180726) (lf 119307817394327) (lf 119307817394327)) (lf 97926681079912863791333380) (lf 9445746397716005126304) (lf 141304358969585)) (node (node (lf 10805780625) (lf 16643981391) (lf 10805780625) (lf 10805780625)) (lf 6241755205) (lf 62129454227529) (lf 3424567))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 12618104422856248672278) (lf 62129856946257)) (node (node (lf 117108257235077) (lf 12483493912) (lf 117108257235077) (lf 117108257235077)) (lf 100617327796375) (lf 123709890863261) (lf 16577650871)) (node (node (lf 120409073868947) (lf 14228602964) (lf 120409073868947) (lf 120409073868947)) (lf 1630279) (lf 59930162520133) (lf 3326211)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 663631) (lf 136904835899593) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3342675) (lf 1409359877) (lf 1409359877)) (lf 15503581351) (lf 132505178579145) (lf 16846250155)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 136903762043081) (lf 9445818464106941382832)) (node (node (lf 118208171548823) (lf 1278031) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672799) (lf 140202833862815) (lf 8523833451)) (node (node (lf 2080595991) (lf 15435874371) (lf 2080595991) (lf 2080595991)) (lf 114912455598217) (lf 1062977070777794724) (lf 3408153))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (lf 127555161342116) (lf 6107586579) (lf 132507057627309)) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (lf 417811) (lf 9150593986187843141784) (lf 2023603)) (node (node (lf 18143619751945) (lf 1695916) (lf 18143619751945) (lf 18143619751945)) (lf 1630403) (lf 1585320401323032608) (lf 14093884496544902529086)) (node (node (lf 1297054836638023696) (lf 139651399532616) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 1794253) (lf 8781695141208057757862) (lf 3195179))) (node (node (node (lf 10268778629) (lf 3506535) (lf 10268778629) (lf 10268778629)) (lf 1053944579064422562) (lf 117112149942421) (lf 132507192090855)) (node (node (lf 1677893651) (lf 15301640199) (lf 1677893651) (lf 1677893651)) (lf 31339772796967) (lf 6510321755) (lf 7986798679)) (node (node (lf 972865490711134356) (lf 117659958689846) (lf 972865490711134356) (lf 972865490711134356)) (lf 112713432342661) (lf 6913040483) (lf 17249067249)) (node (node (lf 8264866511433774596240) (lf 117661971955796) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14027432133) (lf 136904835916005) (lf 3211583))) (node (node (node (lf 918828891648401540) (lf 3424627) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 122610110881943) (lf 62129722695761)) (node (node (lf 954846693886673028) (lf 10201194520) (lf 954846693886673028) (lf 954846693886673028)) (lf 1107986125593821334) (lf 1008927827197264028) (lf 206716307161144)) (node (node (lf 88521223397517) (lf 15436562534) (lf 88521223397517) (lf 88521223397517)) (lf 98531217821735768159698950) (lf 59930430971941) (lf 3514795)) (node (node (lf 11611185315) (lf 139653010145376) (lf 11611185315) (lf 11611185315)) (lf 1712335) (lf 16712081641) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 131956831289446) (lf 15369281669) (lf 15369281669)) (lf 53331750395977) (lf 7449976939)) (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 9076798002144061571222) (lf 13577312605488242360368)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 69825498701911) (lf 136905775456473)) (node (node (lf 121506840682645) (lf 13423370312) (lf 121506840682645) (lf 121506840682645)) (lf 1646665) (lf 13134550210374361710628) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (lf 11879637157) (lf 132506252353681) (lf 7315742821)) (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (lf 16174686381) (lf 123709622493337) (lf 974899)) (node (node (lf 118209782210711) (lf 15302099044) (lf 118209782210711) (lf 118209782210711)) (lf 2097328) (lf 8265145767599913156766) (lf 16846250171)) (node (node (lf 86441664369572614550798358) (lf 16644595832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7969930299079227113608) (lf 61029808136231) (lf 3195163))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (lf 58827026554915) (lf 14698602707) (lf 1957999)) (node (node (lf 5570224147) (lf 1597575) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 14832853203) (lf 1859763)) (node (node (lf 10330428896601853558792) (lf 15436447846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 55530505183301) (lf 123709890961569) (lf 140204578824415)) (node (node (lf 123705863954585) (lf 15034081376) (lf 123705863954585) (lf 123705863954585)) (lf 1925315) (lf 62129454243941) (lf 3375413))) (node (node (node (lf 13490135177) (lf 3285391) (lf 13490135177) (lf 13490135177)) (lf 130303739125901) (lf 972894631594852500) (lf 140203773485287)) (node (node (lf 5704458261) (lf 16643981319) (lf 5704458261) (lf 5704458261)) (lf 34638307581975) (lf 6241820749) (lf 16712130775)) (node (node (lf 87421711769747) (lf 136351656640566) (lf 87421711769747) (lf 87421711769747)) (lf 117111747289221) (lf 15504023779) (lf 1157564758855909600)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 15906480325) (lf 16175145191) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 139654083887216) (lf 56628540137507) (lf 56628540137507)) (lf 62128917192777) (lf 109412288176133265261609002)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 123709622509781) (lf 141303419363561)) (node (node (lf 47832446984211) (lf 139648178307096) (lf 47832446984211) (lf 47832446984211)) (lf 102816283967642) (lf 69825364418591) (lf 140754200477912)) (node (node (lf 990879889489084564) (lf 14227767363) (lf 990879889489084564) (lf 990879889489084564)) (lf 12101532530700077023300) (lf 130307766132933) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (lf 15637815463) (lf 8855446076609906966672) (lf 7315693645)) (node (node (lf 11879456909) (lf 10200743943) (lf 11879456909) (lf 11879456909)) (lf 1450129) (lf 136904298930377) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 17046929534) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17181311136) (lf 53332690051153) (lf 1007709)) (node (node (lf 10671579287) (lf 13893173320) (lf 10671579287) (lf 10671579287)) (lf 8560262142083443753096) (lf 108203214782563847118569510) (lf 3277089))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 51132995625029) (lf 62129856897071)) (node (node (lf 12013707411) (lf 1105999) (lf 12013707411) (lf 12013707411)) (lf 417813) (lf 16846151899) (lf 8523817079)) (node (node (lf 84122774184073) (lf 12483739702) (lf 84122774184073) (lf 84122774184073)) (lf 55531042086981) (lf 9445746397716005191888) (lf 1153061709118554334)) (node (node (lf 123705863938201) (lf 15436734566) (lf 123705863938201) (lf 123705863938201)) (lf 5436448837) (lf 62129454243913) (lf 3522869))) (node (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907596) (lf 52232641470535) (lf 9372026984762365821102)) (node (node (lf 117108525670547) (lf 10470227992) (lf 117108525670547) (lf 117108525670547)) (lf 93696104730989123407855638) (lf 121510733455517) (lf 17114783927)) (node (node (lf 120409073885339) (lf 13423296584) (lf 120409073885339) (lf 120409073885339)) (lf 7822338331541218279556) (lf 15504007331) (lf 3252619)) (node (node (lf 11476983971) (lf 131955757547606) (lf 11476983971) (lf 11476983971)) (lf 15906480269) (lf 136905372803301) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (lf 12282290339) (lf 101553310987325458780586000) (lf 16040943843)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (lf 167133284016144) (lf 123709622509769) (lf 9445818464107210014896)) (node (node (lf 100615582834835) (lf 1278019) (lf 100615582834835) (lf 100615582834835)) (lf 1126002723126591642) (lf 140202833862875) (lf 1040507)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 119310502125765) (lf 8707908163813707907236) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (lf 15637717129) (lf 5704933395) (lf 130307900350637)) (node (node (lf 14026940553) (lf 1409031) (lf 14026940553) (lf 14026940553)) (lf 1466419) (lf 9150593986187843240136) (lf 2056439)) (node (node (lf 31337759301653) (lf 1597612) (lf 31337759301653) (lf 31337759301653)) (lf 680003) (lf 1585320401457348688) (lf 69827243663423)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 12175328519692063703106) (lf 135805726941383) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 129205167055019) (lf 1531270608053633044) (lf 69826438291503)) (node (node (lf 14161240211) (lf 14362001415) (lf 14161240211) (lf 14161240211)) (lf 303125) (lf 9224371956933029675162) (lf 8523800679)) (node (node (lf 119307280507017) (lf 12214460470) (lf 119307280507017) (lf 119307280507017)) (lf 97926681115943859833552900) (lf 9445746397715736690848) (lf 141304358969569)) (node (node (lf 123705863905425) (lf 16644694136) (lf 123705863905425) (lf 123705863905425)) (lf 7315497029) (lf 66527500738633) (lf 3473719))) (node (node (node (lf 112710479093893) (lf 3539313) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 12618104419007622332438) (lf 62129856946225)) (node (node (lf 117108525670533) (lf 10201096216) (lf 117108525670533) (lf 117108525670533)) (lf 100617260679318) (lf 121510330736797) (lf 2039929)) (node (node (lf 981871590655615122) (lf 14362820694) (lf 981871590655615122) (lf 981871590655615122)) (lf 56630687899719) (lf 59930162520101) (lf 3350935)) (node (node (lf 6778298403) (lf 126458870415456) (lf 6778298403) (lf 6778298403)) (lf 647239) (lf 16712016101) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (lf 15503646887) (lf 132506252353741) (lf 9224444023324234498218)) (node (node (lf 2214731785) (lf 3539325) (lf 2214731785) (lf 2214731785)) (lf 1450159) (lf 119311441666201) (lf 9445818463007429755056)) (node (node (lf 118209782161559) (lf 1695900) (lf 118209782161559) (lf 118209782161559)) (lf 1432179319744348190) (lf 140202699612375) (lf 8523833435)) (node (node (lf 6375596059) (lf 15436636262) (lf 6375596059) (lf 6375596059)) (lf 128107668906181) (lf 1892455) (lf 3424537))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 1044931881714614408) (lf 102157552558725185994768402) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 1523719) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 9150593986187708924056) (lf 2056419)) (node (node (lf 31338296188949) (lf 14228488276) (lf 31338296188949) (lf 31338296188949)) (lf 1728707) (lf 123710025212065) (lf 14093884496544902398014)) (node (node (lf 1297089471455674384) (lf 14227767375) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 1925325) (lf 9076843046387410583718) (lf 3440943))) (node (node (node (lf 110511187370117) (lf 3359083) (lf 110511187370117) (lf 110511187370117)) (lf 97318390292645) (lf 121510599237781) (lf 140203907735787)) (node (node (lf 46730922074131) (lf 15301927012) (lf 46730922074131) (lf 46730922074131)) (lf 34638441930791) (lf 6241869909) (lf 7986798647)) (node (node (lf 972861642219094152) (lf 123157516910646) (lf 972861642219094152) (lf 972861642219094152)) (lf 125908377215173) (lf 7181475939) (lf 17249067233)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (lf 14832771277) (lf 128108608659657) (lf 3244351))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 7449468967) (lf 119311441649815) (lf 62129722499121)) (node (node (lf 954848892909928580) (lf 13892780056) (lf 954848892909928580) (lf 954848892909928580)) (lf 135252212498582) (lf 1008927826794610844) (lf 1693419988264484920)) (node (node (lf 121506840682651) (lf 16107651184) (lf 121506840682651) (lf 121506840682651)) (lf 127008023060679) (lf 57731139018789) (lf 3547567)) (node (node (lf 15369281699) (lf 126459138850916) (lf 15369281699) (lf 15369281699)) (lf 1695943) (lf 16175145161) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2429777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5125f4c3490baa162a5f3c34915a72b4c2c34be586922b725f1c34908b12f86250870e97bf08142ca4bdd868611625edc4b30e1d2f663688a0a97af07d416c4bd581ce115a5e9c6d117a3174437f4bcf823e0bea5e6c29306492f2e0a9823a906f085c17c480b906e1dce1db877310152f2603c8272978f1b041ac849108c52f1614581ef04b92f0e380814511162f0642487a2977f0d8c2cc4bbd8d5216125ddcb9b040e09042ca859907ce00b41b74bb9881e0e4a5dbc11f05f92ed62b386f106fe177c2df4bb38bc208f25d8c04100860bc22f7c5ef175f1d843864bad914620aa5d5c2c306252ea61f5861507952e9e0ea8ba5855e0cb23f0c78f10ce1f825d1c5f71743081c1204b9f835a02e404d4b9d8ace0d7c2ef85989737081c1b5859897331b3c37e4b97888e120a5cac11b01352e3631985690b252e2e5c68b8b12552e3638085c50ba617342ec89271252246c2b386fd0d9a1b4c36a892312260dfc10f85be97171c045c5891b171a1bf25c9c0f508cd2e462b782190b7d2e3e02f836107552e362e286cd0d9e1b4436986d5125e24a449189130cc20dfc10f85c097171c042e285d70ba2249c49486fd0ace1b3436786d5125e244c5c4c661170f087c2dd4b858d7e1d2a15ac2b50542026a5c1c6cf0df52e0605c828901352dfe41088950e661aac38d871908aa114c1db80e9100b0d54402888f0fd52df632685070e812dee2ae858496f30e142f6838096ef0c4c268875296eb1844337828d06212dce19d83410b352dc6303860b0b052dbe0d884d10a512db621984748e870e44051838e8e831d0c350874096d71a9c356873e96d30a3c144824296cf2264411c8871045073e25881ce96cb2d8c04d816906252d8e126831096c309345a84b5f86be164a5aec64d0d012d6e1bf848c96b3201c1db4b578dde0bea5aac16903692c5e1828b1696a71c943b34a73858a29ca5a8c16901352d3e1288316839f073c0ad4b4d8daa2d2e18286fc9693141c39f4b4783520c4a5a2c29901352d0e3008b2e96831b142324b3f8daa1bf259ec24303d2091259dc4e30a792a8e55188549673180459a4b378436026a59ac6e90e212cce1538b31840a0912597c4b50e252cb61898b2b85960b2400c4a278daa1bec5138b089653159c2cc4b278d0e2c96438877b8ef6221437c4b2395da0eac1d6835b085d0c66392831896430dfc3788488963f198c34c4ac7958e2c1a58ec71116371b94373838496172c2c5714b198d72165258bcb090f921de63bc88830df92c5617d8b138d6e0c4a588c87511352c3e1af8598961b085c16282fc96170eb41d58359085d293e36a82b9060a293c16c4b0985720c1416c4b078aba17242c34b0583b212cc0b04b038dde1d2a580c01915ff0cec19e83aa95fb214443a882495f7086c57cc2f70d7a0bfa57bc01915eb085c16282f695e71574368858715e321343bc88830df12bbe14f821b04852bb61fe83ff075928ae515884c95d70a7c04d4ae990de2b9e44b884c95cb110c2324ae3875a0eac1ee837295c314f456fc77b10892afe362856b157e119a56ec43308ad2b6e31d82ab15b310843b2869e958f21343bc8883158d2b5e2e986fa95ab0dfc2df47a791221e9a569c6af08ad2a46548882095a30a8c158894894b329644264acf85462b3610285f9047d2b2e25580ed02bd1ef644887bc959328c44414ac78b921bea4c8c99100312b162e686fa95871b142314ac191aa270404d4abf81da006255ec44501b1213e443884e957725b44608018957312c40ec8160956f1dec4118458956b0ac41214ab3896a127c4f84ab185621a72557c6e90e1d2ab62fb8712955717dc3864aa98e762a144204aa7836205da552c6e709261c3a551c8a310d92a860a28a9f8fa2228c3cd464f8c9e192454ec087076e1e2c448880695371b1422d8598953312942798464952f1b942ee870c908f21244234a95895a1c42549c8951523225c4214a8f88821222546ca4910dd2a2e39d8a89950a21b242cc88710b11f6e3bf87da950f17dc2ca4a8591462282541c859110e229a540c887110929fe2b38a7d8bc216ea53dca3f110129e60d780d1025129de283853894eb140439d4a73858e00623eac8870fa929c64538a6f910e20ba536c63b055a09cc058869e94d713d427683ca8f9f1dfc3e74a698882120a533c8970f3929963be87cc94c703b4222846494c321e435a4a5f810e015c3c4888f0f05297626c873294b701c413947938ff21dde04387770f2529663bc88830df5295e03880be94ab07bc1124a538392076c04d4a5188821232527c7cf0dfe1dfc4464a4d8686115a3bec77d104d292e139826f03d60972524c8971129291e256870e948b28f44404a43841a07d411e444b88961b2a520c84b147f228c42a4a3d91461f4251dc5fd0e1928e600280870ed622443c5476f800a1dbc3b64a3790ea214251ac6e30e1928ce223848c9463225c4104a2f800a0edc3b6887f10111f2e3bd87ca8567109c159869c8eeb00143bb8774945b2254515c897110528a63e882ee944f220c512c8970f911f063c4888f0f81288e3908723079528860e9832a943f25bc4bd89750692114a1e3c3c700312876370810b08ed286e108864f0b55286623a86b305dd285e1af8462942b28544ff85cd140128562e985c9140d284e4b085d312c9) (ReplayFast.packedGroup 6 0x2d34073888511062c5c443889703ea2264410845508b21aac1a187330c4216044a285f10b3921e60e7886110f13346310827290f3113427d8879055616dc26c85ff199a1bf46658883009622c444b823f01ce333e0fa87c8999b1b3436786d50da2317c4b489630eba0dfc5c2c661170a3172665c44d09f616dc26c86fd110a220c4438897113220846638cc911ea253c0738b1708aa11640fa86ab06861ccc31085810b3a25ea664c4fb193e2d840bf81c301360c56126830f862a1b0c1874cc79106225c4108885110e226426c80db03161f2422a81f50d5633161398cc38c421cca43cc2ab03a221e25fbc6cf17ed2186226886096c3323427d8b2b16c232fe1f584f8995f25e44a7845112f52d8664f8c8d09f62cac27c83ed031a2d841374b2b899632840c680751655328626484cb0625327e1dc83c109f1317e36986d512b9295e4bc89830a0e25da43cc42514ad2186655835585620c920e7c355039d151e6508cae86ab1d9466182ab084217fc34f863506aa011c21087650d3a151c6508caf0992132c262855714a60a3418a896c8a8f151c19545b7860a0c2447943558eca10841558cc30bfe1a7c56d863506aa16d6101824486ab10842ff869f07d611341aa849706e616d41d4437386760dca2dac69d067a01346578385098e13242da85b70d962cac4b6435599420dcc1d741cf839e2534498830505721b3c38b893d117224dc49a84210eca19cc1c384d90dfa221444389111132074c53587330c0a0d544a084970aae146c15a832a86ab1bf444188971042220445188790866225435a845507ae15d4074863106aa1fbc43041cf8eca073c64f8910839f1d946618cbf0daa0c143b282ab089a14b439a8c5f09b21bf44428883110e225c44c8821039e1f2422a84590d561ccc2c08a21124d073e3b282ab01b6039c0e7853f065925b64b68a6b1229073e0248047116a073c4584cc18bca198434e4cbf8eca10841558cbf1986254c5358912993f108449e88b9126e13b4535865f193e24f449b8cc099870aac2ff8c92998317fc6574cbf8cbe18d434d4a23892e288a29fc53f14a63216332874e96a3094c510831505360aa45a84c5f855618ec2f8869f19262b6c21284fb11b627f464281c3065522562198c5f0df9213603a818516560c5a228c6d5060a1bec44188971042221444388991102228c43c82b908a2289c22c84550b021aac399445185ae21344108451112a114c39685750d69114635784510b0d32f608c8486997718842ce4b29840a2ca265cc2050ace165a65bc43308a932d60168598966f0bec17c811b166d32ce0fa85f30b3932c610d82f8995f1a7434f83eb0c220f2a656c11701d60562655c1cd03b213ea654c03501fd329e26384c509052f663678bd8994b173437c4ca387ca0f7c1d24a758de20dfc2b385b90916191c53a4a238ebe1bb428c855707be288c3a64ca186760cf41d24c9f856a14743a74c9d855e2baa64dc11f02c1326637c84770ea32eb4440474f8ea21adc3a74c978be618cc64ac5690b29324e20183fd0d3932463558452991f10cc23b4c8d87760f1427c4c8b879213e2644c40f0d11321e10e86690b75321604d86650d2e1a6c2f883df0855320e2b385b889ff17c42c944fb89fe0ef427d4ba180c22e82640c8c1013531fe392896d144531f60818501090d31ee2b385690ce131e630d825a98ef07f4128826898eb09440f94c738872140c2394c718e2e1cfa637c6d30df131b6447876900091fbe43f87ee98d709dc3414c698da6174c37c4c6781ce06f2632c0670485318e442888710e131861d38b79075d2ef625a860100ce0eba44ac4e31042213444a8c310e660b5c5de4c5f9592114a62ec6eb0cc216e262dc6eb0ade1b2a56fc539105f2b7c4174c598912122c223852898af282c36f896898ab27cc370896898a71ba417f82310e1931461518326989f28fc4494c4d94ca1152625c6e50e2131261a48a04988f11a423584410979203e40783b694cf039c271814b14ce1f22622c2b905e1310e2548710983b12a460e4c418d76118a61fc41107251de63bc8894987b1c9c5d54c3b8d8a170a61cc40f0e022b86570888497af0c24073814a96cb013c0fa823a8f470c2410d8afb020605143d18bc3109217143e68bd704790ade47681d113b6070c04d82b7057225a44c1821b16ca1adc17c4c3788660d2422b8afd0b0530d625a86011867019c1d5434b8b9e0d2c61985ad0b52083c3248a2e9867158c2b28a2e9863138c22a4c2f9042309c616c6ab08a930ae0838105147130a615c82d897e30d245f84c279042225422c8733068618842cd47c98f922084612c2d90d661152611c763184312643874c1f893a3076300871098371d8451d4c158bfa17dc60a8a0e98332a343444c1782161b841774c158c522812609c5f70b3130461bb85ac968b0aa45a247c1852a1f040434c0f90a2160a588c73310a32c44428479f910e1e7a3bfc77f0f491e2e3c58086981b0ddc514c55d0b5105e60d881788f031e04370810b14511c2e2f4870a98171f443c08c0991021bf2603c21f05f1301637c8a2b16f5300e36984330dfe2b2422a4c0187d2166a5ffc5db0b292ff608182fa97f7103c29e4bf9824a0bf25fbc6d512d12fd640483b697e7299c4104bf18aba160a5f7c60117db12d43884beb8a62)) (q (ReplayFast.packedGroup 6 0x220c477891b1146221c3f4889701ce1f4442a88990f4a20843e4845508b207d4355834306921ccc49386210b3a0d2c2f9892a8697136407387c903ea208422c83430692249c310859d0b8a0d1422a8435086e1abc012891d122e22cc15c86d50c4a0edc40488070bc221fc44889290eda1f7450d834b000a0e2c1078bd7028e0bb42d581970c9a0c82413c82712de1b5426c86fd1106225c410897311ea25b407387c908b207d41a4897b0ad230ba413c6d509b2113441389af11f6232c4c380e719aa29ac37e82530e4e220c4268897199e09a2413c2b90daa136437e8881110a223444188a3110e1fa444b87d110aa22643d288211762209c20083ff11fe039c3e4845508b207d421886ab086610dc21a834306921ccc4e289cb0c4216744158103091a1ae4617482b8692272c1a2898907e61b540a3838b0be617844e9834b139d209e15186d50dfa220c44b8821110a221c44c84d9104e231c4588a6b01ce334a413c6d50dfa220c44b8821110a221c44c84d9104e20ac4d188f90bb2039c513845508b207d435583490e66266c3108b72905729ac450872710561d7c5a8482783a6209a58bc2a3065d29f62ec86f8942725644a98a6b0e4e22f4129884d114209a431086350c6e07d44b28a1312c21c045158be89447143c2868a9c914329ac1298727109a09ba415c4d90c421ccc355871708a626ac1a48a6b0c6e2812413c2ab100b1d941974451839e136437b844d191a327c4028931128624e436a8b4d110a220c2288887112e251444c88451042209c25f88f101ce2c5c618845903ea10c4355843306861ccc4a086210b3a20ac3768939117217cc2f089490706103c24185010a6d20ae4a18931169a220c44b882111e2039c22c83430daa2c5c0fa893908a225144428887113230c435587330c42167421a84370d5e22343f487a51102228c4508855060a25342e28345127624d445b85f30bc225244a3834b0c9a16ac1c5873d05ce051a413c44d09f6250c26c8b4d110a221c4998871108a24e445c8c9f104e20ac66348618e4a0a843ae82b502d20c3c18986bd059231e43a5482b85261c9414f82af15a2026c2ec840f02d214dc34383130a02191c35e8752904f250c5a68885110e21c44228881114620ac3e884d9127211444a282b9060a1b544a688271282331c14982b11292176420785370d0e191c3268739128e0bb42b386f1041a29f2413c433112a141c430418783a2061c6644805889a288c40286d50da2258c4af81cf12aa2fdc35286a109b2209c61880e7199a23ca413c821104e225c4248883113a1c0439985c50bb218844b28ad1195f1d743308696900b11344028a23995e16da402c2a3100a13640e786fd110a221c44c896f12f2253c228897b1106225c410844d09f6327c64686f7198e23d407387c908aa07d435587330c4209cc5e4818909f2131441088f501ce11641a187c903ea115435587330c42167421989770862113425f88c10be617841c1832b09061bb43b347ad8f5a021a430c537071211ca228c5d708a1201615181cf0dfa220c44b8821089a327c37b8cc7097e2014024804d0122236c45880e7186210c421988d9090a122426286ed0a51201622684fb10c2323466481d100e22cac0c684f902d631dc1f58bc9040600620dec087037a1eb63c4888f0f5919f631d848b840a16720e7c4d9070e073c33e848b0b6e288c66b8935127624dc49e894911e2039c37e8cd1110a220c5358887112e181444c88210f92115422c86ab086a009439986291009288e36a8a2303a6244a66bc5b709b23184668c6fd110a220c477892b110e225c073889910421f2422a845903ea1aac1a187330c4218a4668892698c30a8c6304cd585520a6c0e9809b02d20c3c129826114d6063400a800d01f9334e3e4825308aa07d413586ab198533462fc859c98c3074c1924ab9840609a2245c44d1956288c6668931060a11346558cc7127a22e449b84b109b20a7c157806701362ae4194811d0a9225042458c6099971d7c1964a238daa317c5fb895312b2288a657ccab16ff0a8c1924b6188020ff42ab448b86862252242c4850d76122a596c10302b919f60e7838709b22cb433e8935127624c44a488f10daa2d34073888511062c5c44388971132208422a84590d5610d401287330b021894402c62d100a0eda33ec5b7089a323427d84d916c21a9c35086a50daa259445e895f11e6039c22a8821104e253c44b88491086220c44e87cd0e021ccc16c85c5142619f431081f50b3a2cec15183e5036e09cc27c818b16552d86151844d09f62d840c38189036e334c1c384d919aa13642db86fd110a221c4228883112e11346658cc90b8a23d44bf894f12f225ac4b8845101ce2cec3e4840b03ea33445bf4b618546334c26c85b7089a13ec4308cd519962d842e285f9195d3356023804b11b6239445e8acd11be174c2284cd3889a13ec2db81d1055201c40328861031a02fc26583df09f12cb62268c9f191a13ec0e786f71956333445c8933198e0abc14f806701360ca40b4876716a60c3c1898b2d0d7a0b240ac8c7903661d4a596c18301e22cb2666c2a3198f1134655832490f30c843f0c7e1010d1e3e433878e90c3331c37e41cf89b2073c4308cd310f2011c0328cd50daa1b4466685e512c5335615585ff1995334e49888f10daa) (ReplayFast.packedGroup 6 0x216e46c885a9093238c424483f916a20fa419c8df10652076476881c903722e440d48199196206243fc3ff16f10f2e46883ca901b233c40647e7807a1f9a19ec04d06790cc6462833090fb0ffc58d487b809629521c2c3ff07090e061ff838087070ffc1c1481191a220421bec3f706f90dee1fb837a86f30fdc1bc437d866a0df21bdc33506f50de619a83788797231c1e54017802e0f2a006c00d0795005600a83ca8033268c00c4875932e0062439c8f90031219e4d3801890bf254c00c485b932a0062424c99f003120fe48c80189067266c00c481d9356006240dc937003120664c380189023263400c480d931600623f3c8c300310f161e28018867b0cf400c43318662006219fc33f00310eee1dd801886770cec00c4341868200623f2c7e70fc91f163f387c48f771f9c3dd47b58fce1ed23ccc7e70f311e1e3f38786876f20fc1db4087907e021a002c86700091fc643387f0887f21fc21f47b790fe1eda3cbc87f0f2d1fde43f87f68fdb22445ac476b91221daa3f4c8910fd91e264478788834f1fa40d346b5910e1ad23ffc8870ffd1e5644b879487b7225c1ed4803909220ca400c84910051efe43a88728f6321d442d47ab90ea2002307c8a30c1d079e45181e68193228c06446b590fa1ad23cac87b0d69183e42f860e887f206421f4791903a10fa3c6c81b087d0f6e40883da876f20341db42838f7e0a0a0f3c7b103cd069e3d581a681931e5406440878f22021a3c4c789010d1dc63c68086800b1dc40024a758bbe29d257fcaff16152cae1e28b2a8fa332943e845479926151a615c04118552eee0068bba8a7f1d9429f41cf87f6073a61cc5d918712dd62018b7496ef1ca45bb4b1d867a2c7255fc341157d2b8e57f8ae294bf00fc52f4b1585862c52655c6d11589286e36f8a1a994b0aac5a94c878dd6321a64fc5e119712e3e2558b8e96f717245bd4b79867a2de2646c2c316c52cce2f98b3295b717c456d42138086084a10ac043042910fe19b843e88330fd420c465987f6196232dc3fb0cb5144e1fc85128a230fe4288435786660d5a1a9c33306a5015e01f805680ab00fc02a437d808a0df21bdc04506f50de60228378882f0fd420b411580820452089c041022531ee2018c7a9703100c5c04b9f88022e7a58dc33d16350dbe19d836e80d3011c034442d87fa10b2215c3fd085510be1fe842e88530ff4214412b809204aa097c049025d04a6024812894ab0a2c52a466d880619b2112c04b044914a6200852886db0cec1b6437186760dc2335c4030cd519be201866e8a57100429545278802149a1c2c33d07090e0619e83808ce3100c3384383867a0e0a096c049025931e61468c7896df10045b74a79809229e2640c64d189b15742d54c3392fa17444b74c2f8ebe14642a94c278de20dfc2dc4ba98866042c23a4b7386fe30ca3c7c78f010d2d4e3ae832c96a31bbc39287528fc31f8418f4b4d8ace165257bc21d05211dae3b5800494e71c5c5134a6b833614da530c5010ea5289e2718a2689eb138c27a4a2d8e2e1b3c513c7790e65284e0128769800a07ec3b4888f0f6525b635882d890cb174437c48218a32108424b854e855b228c530429d855a0a7404d48078206083417847a384a20c4227dc7270621073e1db8659100e22444324187950a22020c1c1cf030e060c48842f780ba05820c1c93d117224dc26c84fb0f460bdc47880e706121f240fa8933058625b4535875f187a1c9c4a68183030a05a40b583110d9e0a1412c86fd0136006444180b5112e00ec4108bdc92db13ec3d18933127a22e437b82b1055e0a7c5a9809b02d22eaa17bc4fb0f460c8c49e88b9126e0abc14f82f7013603ac078811b15ed1e8e26c893d1172331c47880e706121f2416687a291431cec402c50109051e8e19281b703a2070c3d1809a89f724f419382af053e0ca40e1880485ef0abc14f809b0236056402e822d14e60bda0c3c187054613ea442c6f5024e0bea430c6c30e9921561f583ed04dd152e024804b11da1bbc18044fb889a152c27d484d8d860be22a5c3250a960c9a0c3cc61030d2016415809b05862012415c9731901209e16187a58e4e165e1298310856f1c5c5c18189945a1cca0c3c2a3030e19cc0e786f703122304025804905860c0435b86ef17561d9c0bf832a8313061c339844d193e32340e786f7064a0c9c0c481d103861d9c04d86ef04360be43618a73040609cc1348ba9051a13143a9418785460adc2268309030e0c9465588f4830f0c9465588b1030d0ade0e7859711820a8c0e78597089a327c2268325064e06dc65581d10386026c57d810312fe1d7415b86cf0dfa223447a87e901ce1e940a242b7836e0adc48780e70f45165e1618597100b012402582f68f93039c27a4597854611340c3832489eb1f2444b88830dfa1a9c3528c4d05b111463688ca4869718ec2ce41cf869624440e7834b12620c1436a893d126e114426c844d09ea074c53588050dfa22144418887112e2264194875f0a8a253438b87330c4218a44a28569064a209c06d80e711e2058c11c823300ba0dbc2cb48278f9207d461348098bae1bfa402c34b08a225240e98ad110091f46430832c8edb018c0ac434b88a2073c2268ccd0b6e0d2c4aa88bd12b2244c4a78cd514250d2e26c8ccd0b6e073c22888270daa1bf44408885111a))) (q (q (ReplayFast.packedGroup 6 0x37961c2849d070537066818dc10b25378e2f587109bc3103c29d4ddf9522114a6ebc71d1bad377621984729bb70e3c2d48a3f0ff534963118d249bb31104231462b881e1574315834716ba2ba42c14dd78e3e2a723c9c50719d61e4c1a3838e9bab229445588a915ce20043df8587072a1a1c0fa804f1ba70a4c11d4dd18d5e16a26e7c0f508ce00b40af4dcd8c020e0a6e5c71f0e752e4e1b08b9299bf105466f4dc9982e1acc23a4dc7947e16a26e2c4750d562d226e1c37508f133763728cdc9b8300e41b74dbf8c021c326dec60116861c4c47a84a9111e25d26ddc6e51b7317ac386470b8dca12a43854db78c9a2d746dacaa30b5136ce2d4885d10b2200c453847302031aac6be40fb81f600240804aeb9b660ca40e18aeb064d36ce0e88ba4953f0bc454f81469b6310cc22a84731b5f28c44164dad8b9615742198dad069213642c18afd08a536b61bb86dd086615741a48c370b06212c4298bad100211dc239838f0722140420281350a9e12cc47a4dab8bd625f25f9cbf3028936a6219844d143d369e252870e9b4b200c42e4d199a3235f26d1c5670b7d368636484649b3f1b9c2498a689b3b0a3c3a54d95851636526cdc1f905b1366616487a29b2f0b2c0b583129aef305c6bb888e9b2b07bc12d4d938692157436e8377186e2b7440f8825147e1eac2d48675071d364616182fa98fb0de43fb8bf497832f04423814518fa14e26c7c1ab0251363621083ae8faf1ec43eb4d8b88ca362601b8370931b26341f28ca4972b0be417d82231729361e21c843b145d361616282c70675043654e8bf50a121dbc0868b6c857f0afc160876a9b070d4c3f487849b030d7c2cc86c508cd2b7e56f888e9aff1cec54486809afb1b64283873a9a1f1b645d68a8508e6343c39d4d7b88b2136c1a28a9c9af3115c5f981469aef200c3ec4cc99a0633242cc4c238dd2308a554caa90a6d35d621984e30e6622644118d7381ce1152691c6e71a4535c6092844916412ade2718ab70e6535be20a81bb167535b630582ac8c9f1a2434184150816193a6b5c4e308661b642838c3108ea04cc29c4d698eb228d26b3c4e3081e1ccc1ca87ff113135963ac8328956f2adc44c4a5b8552296a6b1c97b176a25ba6b0c55f0b05197e32f87210e91357e5fa85610edd35764598917153934a6155832490c71fb469f8d29153918c631883b710c5356e0dc81070291202e1928885168913a640584e89ab3139c6abc62d0e65355605386889aa70fd41fc85369aa30cdc199845297632ec445d4d4f87ea0fec3404d4d8ace177c2ca4d4b927622dc49a8a9c9a9327244cc88dd1539351e0dd805302952d6e3788b5a9a8b15ac2cd4d438c56188c2c0880f0eea10dc06f845691ab270446a4d418da62db269fc31d06361e2a69ec1b903422f0a69dc3f507f61a1a69cc3d1079e116269bc33f06821b2a69ac3f507f214ea699c3d708b134c621a82ac9a5f0cdc19984568f5b06640cd873e837f1eb40df4d2d87f60fe439d4d2b866e0ce41564d298ca21cf2610c6e71841349e35a88a69a4b18ac5fa4d238bea12743884d218c9a1b5c39d4d1f835e064268ec53b0cf61d0268dc6230abe161226dc43509b6115227fc35b09fd346654486829a2f013c0a548d5801a235268ac9311a271ba43864cd7801a335a688c6e30dd225a201fc041007e051a67cccf90e95341668284889a1f0dd432385b89a1b2b9c3fe4d0b92b2005c006801510bd342623a8bad0f35341e57385849a0b049c29484829a07159c2ee85949a0316e42df828f0cdd33fe39d8a7108e533f61a4858699f7136c270880e99f3191c3414cf786ea0e3a5a4c6d9169133d624e85e90e2133ce36b864d0e7933be3b887f706f51f3608584330f8e1f345d68bc10efa33ba678c55d0b5933be4478beb08a933b63ff88a699b3003466c4cd3801a334a675c5050a162a7261dcc3b091933a621b81050191336e0068cda99cf10dc22a4ce599c6052a670c48509121d146704ce38f561e82670c6c50b71337e2058a9c99bb178c3864cdb802a005c40d4cd9802e005455d4cd7802e005441f48d5802e235266ac83d0a21334e00b801510cd1e4e1fb879306f9334637286e713d9333e2ee8567199b16642ca8cc987ce0dba663c6eb0cce16e265cc1af01a204ba652c6c108c92cb61068b2d05e13286198880d14712ea61b580390c8209ca5bcc25109f6005a3d2c2cb0f4a00525acc2cb194213dc0b580150e4e0c4a591c72909ad2c7624284870de20e0a58dc5690d950c66161831896270b2c16483c4961705bc3948baa85770aec15e876e82e71ca40b98baa95ff2bfc42a826f07d211a257fc3eb07ce11a252ac72911f20c4a4d5c7250621269e02d80be93471c94189429b85360aa44ca499f8d7a2c4a4cdc5050a0e203c3b9878d0eea1584156499785962af24cac09b132305a4187491989961ca448c82c9062d263636084669317058c0ac8495025d261e364846892a70ae4177493785720bb248cc729078a23e416583168b7b16f435c85c091f305d41e248d5802a221a463c6c90592230e19d8468916b09341288811013501ee019807a914731b43b787b317ea18bc0fd489796462bfa3e8c75d0fa122461ff8b1c911f1b845d4401991ca006243ac8db10e921ce458887290cf23a4433485f917a217a443c8d51321) (ReplayFast.packedGroup 6 0x338c6d54d779a1a25dc3fe894f021614b4149898314ae1c5c19383250ec206dc4bf81490f361e7c54288451afa19ec29d4d09811a01a254ccced0e1e1c444bd87590ec2260c6db897e8fb31b9c2498aa5183a1c442f583830eb238ba307c7fd129e1f6435986e11a1a041c6848979153235dc0a484a5095e1e6c4ba896f175a38b423a897d0a1e183c6dd4d098372142468481489aef1ff44a787d90d661b846868107153205243cd8bad08ea143c4c186e30eae1c3a54cc1b70ec60cba3ecc7fd129e1b8468681071b7a1e6c71b8c170fb2200c0a3814901b606e40cd8979122a35dc23a897508622a6271cc7630e2538de3fe894f1a1a041c0cc81489b7b1ff44a786e11a1a041c51e8bad182e0c740d289830eb236f44b78dbb12fa38d61bb84788f43052434487bf0f4133d63728cf49c671d8c6104e318dbe042c1bb8e3108ee1acc35782f10fae16b2718c6df106a20c43ed87b105e21ac42d64ce186fe33826e4c4e30a7122b638b87350ffa253c686810b0dc211b44bc8a57169222b445587db10063722717c44109261b9c6cf8a8f1bd206cc23284c50a5138b636f810b06ee323a715c0df01ca1daa714ca851af938963738c1e9a1b389447a4a3b8b0634341c7410d975a28fc3d58a3702191d5637187551475389e2fe87610e2537362fe85f71b9a25fa712c9151266388e0e68b7e9c430734079815c9c3f1aec2334a8d8e2e1ccc5468b5c9c3b1b942ee87109c371b8c3ac8a469c331b8c70bc7590e1d20be41785369c2b14242818a9c9c27036c6fac4d908c921860d581ad10c11ff63fe8a8b92e6230448a89331bd60ca250fc7fd143e25ec3748aaa943f384c4bf8df512e623043148a1f12de127425a84af12ee23d44bc8e0b09c6208c44c8733122a1c5c4998ded1305287e709897f0c5237d41a48a8b0942126447a897901ce287c3558ab69517384c4bf86290ffa25dc2198a1f12f236ec5454a1f869217541c386290ae211342718a1f104a208c51b88990b061aa4399410d8692172c2ae86dd06ee2fc42c38c730e8616a42d6862f0c4e07e40fb827f0219384e3fe8e0f8dd228ea702cadd08b225dc271849912f137d637487fd0e1d36b62fe8712951736b44be460f8eae260a124c2490c1d1ff63fe876312f11ff63fe88f51bea2a2c073897495171d84545897e9bfb116c6c286ca9beb37d4702821f12fa383c54589749bf714e46f0896f095237ea545ca8b1c0a087c4be86dd0436085c296846d0ffa1d644c18a570e2e193439d88a5115229243df8dfd0c4218a448a893312f617dc1028a5b1c230d7c2ce4e0f95161b74296846d086630c43b0881f12fe2a143ac898314ae1c5c326873a9bf7136448a8dfb08d611941b0844515753836328864b1539382e21980e7186138167028df49c1300a401a82409c0f00b401c82409c0b1ba47038711151611b43fe88f511821d644c18e05114a22ac4548a311006211c3d88d6b12ea12a44b7838105f21b1c16382c50b7e2aec4be8bbb0b9e30344bd4e07951617f42fb897f12f636dc3ac89829c0b1c5c3748d7d0c8e193417c897d0d8e17ac2dd4db78c521b642e285eb0c0225f44b7855d081e0ddc6db4e038bee081411e4dfd8e2e1ccc26c891512660a8c6fd8dfd1576111423284a912de38062078dff8b9e2d726fec20300ea09cc134861504b937ee07780f7157537e62f585c095172a2c6fac76112fd35ee10685ae983310c46184a8b951630644ba4d67881e138c38b87331132226c44e88230f7e211c3408d6f0a7a1944325813f037235ea0a0c6290692175455b81411acd2a2e4bb875913061c5c3b189790dd2230424987110b8a36a44b7840f0bee17ac4bd897d070618a432686d714d22d742808a8a9b531ba460f4c1992ee1ba460c8c1f12dd30663b1897909c61d644c187170ffa23d41c38df512f630646d4873298331d8c4bc8c190526103c271889d108e14f46fbc1b7064937d631483491a1f039c55b4c198ec625e420784e30eb2260c38b8d0f12f618a42ea8c190e65343e3b18979081e138c3ac89830e2e1ba46fa873311361efc34486850bee343a6fac3870ffa36a63108933122a296e2fb82a3040a091452d859d005a01a2687c5cf0c8e25f42b38b868ffb1d8c37489790ffa12d42508709095a25bc4bb897509c610cc3ac87611306295c4bf87170db2103c29b8aa91082210c3268a3112fa36a42b38d0e9b57173c1bb83928ffb1ba438887fd1b552a4e3998a930a6d1ff6374871112f237d44bf86010eb225bc4c187170ff920be41784729beb1ba42fe87109be7171c36b864d145132062e38c80981b1b643268c0c9b9b18a44bd4ced8bee1c42611c50114d129c635186a90313062437c47fd8a5a1d643fe89830dae1934081811f12ee295c1bb8d7d14e211e23fec6010ffa073448a47fd8b3e308c4bb896f06ee1b7437485c519da12cc256870912f225d420784e30ffa0e4c027815901b636c42808a5710c3218417d47fd92ea138c21987fd146217dc50f4ced86ee2abc0b087630eb2013c4bc8983081e193438b839319da35f2611c4a10dd225cc4608aaf18461d646e68de69be303043b54def9b4a11e26f6cd650eb237ae0e18b45064d2a8655089529bd3122424181b3019604a26e2ccf30d5216a23eac7d90faa200c4538dc49bcf122462c86c91109)) (q (ReplayFast.packedGroup 6 0x1b9437486e30e260e8c38e8a838606259238ec69f0d3a0a3c308867082131b9c37286e90d9a1ae43008293048a08f41068a83074212a425785990606255c45d895112c625744af896112b6039c32685070202392c09d810910ae217442c8a31108e229c26d8d1d0a7635f413c871d19bd2a0e37386e90d72180471c8a830b2a2c3c31083031ca1394e21984e308a539464ae895f12b61c5c6ba4a838dce1b9437486cd0606258c4ae895f15062582727c64d112628fc72541018a0e1934725885d10b2200c453810108e93936389890f120624244838e390ec224144858a838c9a1c5c6be8a831c9715742e385aa9c9338e43b0842e9c8f048417d4e4580ce0912721c6011c8301941224e3f835e04aa1ccc5bb0732170a71ec0f3095611aa2d9c5b3070538ee162833c816b08f405a82409c6f087c17c8dfb858604d26efc2c705f12fe61638bf89b9b159c10381ff067a16fa23fc5eb0e22087c6de847f15f136f610f85eb0b7e36ce36382f899af247c66b4d639bbe14da6afc6e51bc53536355873a9a870ddc36c85071b661aa43578cfe8b831bc42f6837f0b8130061f78c009a1b005400680f898ff30b43994c6d88ae1abc2c14c338b02350c21a8456963f1a9c3588b1f0dfd2f7e282853897a72fd43c6871d05592f062af8d5e972b0abc14f809b02360bfa565c11715952e1e08f86f5092a2a3a56dc6eb15b52cc63798b9492db118c232834301b625b42c347eb98da1fac1a94b1f9456161256dc6690e952b3608d81609517058c0d5815e94af09ec13b85aa94970d2422b4a3383ee1dba345c1d10d150e7632e856d184d097609a89810b8a097436686d10da61b54367897d12ee253c4c1839d12fe1984519856712f6175c4b7837f043e16f2519c5c5170d0e7610f839c91830a9c5e4442585620c9a1cec135130217642e98d6284bb0e744bf81351302174c4bd85cd12fa2cc44998205054617146a68637084a087410c825d04d225cc4608915064a01c4345c1c30135109610282a304790e765988a8b0b8a04d44c0839d12f617244be893305622204542897311821a2c5e089791466101420e842514ae260c52589770de20dfc61385bd0d8a15b410e8cd90136148424681ab0649295e375875d18fe1d2a525c88b108e141c19281b70a7528ce158897311821a6448a83250386074404d8af7043a099411e468b8562191c32e86630cc2260c38b873b1466295c3458a4b064a25cc46080ad0136070c48a4a578a02260c09a898112e6230434f832b0c4218f45298a2d19b225e452b84e30de20dfc2238483092225d2519c5010cc2198c32e897311821a4420e8421084a0cac66c8a57013606ac378837f14650e765988a8b1116211c2e28adb056224cc31d8205163e0d2c135861b051a19c412e875d03de1a7c1ce8acc963f0ac431d82050d320d2c1ce8b3295b725cc460856712660aac56d863b12f22d7c4ba8915064a138c0db81c303a214f404d8405163d2f063b284210d392cc62e28135130225bc61985d70bb225ec4bf89331533159c31d8bde951704d437e898094f70284051868890c31bbc194832710c22e0252cc1b717851ff6051809f0a751e8652c8b7a8e0722045e9460f94f616ba09ac7fd129e34341818dbd151604d42e285eb0bfa373430087030e1225f44bf896f1a1a04c43fe88c10ec625e454c840f12ee2a343ec84e312e904d63fe894f0c1e013c3d0893305720a8c121820d040a25ec545876112fe2cc43b189791b7a1b6c38b8d0d026223046fd8a3d17820bc437387d9026a307c4ba896f06922ada6fdc7fd129e183c02787a112660ae40fe81f515161d8c4bc876112fe36f439a8d0d026223043e3884105b204f407389750fb2295c6fd47a18f420912598c629126625ec1518b309c0b124c3884bc192f236f438b87351a1a1ff44a7897714ae042c5e04dbd9182260c3ac879f064d35de220849308c92f0636d8a3d175a2a1423a84791afa1acc1ba864705e208342d385bd12f91a160dd85351c1a1a12456c7390a661a12307c60f0f430a8c499479f853e0ac4371875906522e7c3a6874f0e4236ec336460f9782343409887fd129e23046bb89791b7a25d43ec89770216183c4c186e30eb235a43aa8c1d065e17146e6897f12de06dc20787a08c1f23043fe8d0d026235dc6de89750fb225dc307894f02161b844bc88bf12d625c438b8507115a0c6c19383250ec206dc4bf81490f361e7c5d68a85108a11d46be853b0872192c66f4dbd9aee25e46868973118222fc4b5897109c60c9c3ac8761130625fc38b8325036e039c0a589150f3a1e7c0e181d11492211404d87331ab237246b782750c4a33aa6dbc02b00d135de6db8914978335dc1498d0d01ce2f04414877f1bee052a5e0c293122a36dc4bc8d771b7a2f044bd4dff85260c9a5e0cd0d01ce138c7058c3117c625dc21886ab12de1b9c24e86010e261d844bf86290e6622746fb8bc09b7b24cc6868d7701ce24543fe894f05720a4c09885f71c0608146b4820d13061c5c36d8a9f021625dc3738e331a4633b42f7897912de296c702897f09c618841a1840f0e66166444d85670f7e37fc4be4db78ec628826bbc9751aee25e41498763064d35de29682931a1a04c43fe894f11821f644bb810b1aee1b8c3ac8755183a36ec197897f12de25f40db840f0292) (q (ReplayFast.packedGroup 6 0x236e0848baf13f2236c4fa499585860bec17c821b042e0e6c15182af013626540d78c3d04b5236e4e388db124a250c1518e0304360e6a4fcc9f91bf62db24fcc9c711b627e45758924975f18046df4b6d8dae193431485c70d0621b417c8a3f146b083472541e98c0207a409f890483d328d44878b6d120e2ebc4858c1f0dd204d41618e25120607a471b8908983f23cc5d7890b16da241c51a890f0212389448187170c52346448486e5183a307c480881f08660e8a68cc5c70c9a3462544ca891af92ebe51a890f0c022ebc47987610e2612a424e890112061c5c6d44baf8dd218045d74b6d96da0a8c4784b6d9a46240c51a890f116218045b686b90d761ba443e88f30e2e36a448084a91c921c4a6d4c43305c236a25b6cd2312063074480843316da36a640f83a296db348c60e89010c022a4451a890f1206141c36c8bad183e2db4479810305f62bd41638872983f240c51a890f183a240438b82e095230184428c207048919ee27185070e2e226442288a70e6614dc33a8d7c826f1b6409b46778c0204fa09bc507026d04fe2578e38827731e43a94137886604dc09f813b1b5230c209bc4e30a7221044218bad14622db409b8cb683d3040410682f8821319dc6ff867b02120a4c548876310a207a41498e290dd230743008e57026a0b0c17c82fb041a08a410d81031cc20e6c576849d183d398636b892109c6398472789231a46249a714c6e90c02395c4e3813505860be410d892507371a2c19241e9852621443b18e2903d20e6c4fb4e298dd230741cd89e083d31ba4714813505860be417d81e9043e27b409288490406251a428c7630eb21ba460e89e713fa21441cd8a0a90a3138c07381f51cca382c4f98d23140a18a4625885118fd39960fa8825146e312c5028bfd840a2532080c6d917fa04021cdc6010dd21c4410f8243073636f2548c1230ec62a42731c761140d2a4654881b7179939862838e0b1b5336bc5b64a918dd2307472889f91b5239642838e0b1522372272cc76113dd22861bf83aa8cef042472c86770406228433d4e598cf604240fe88a1860624c233bc67b1bfe1d6433c876115061d8c33b84a9093a396233cc30312d119de33d8dff0ec22a0c3b18e5b0eb204240fa86771cba138c18180e710be25a438b8e2912ba1b9c691844912c218a4399889311322a14411884f1862312c35286af12c616141bf8679114119de33d8dff0ec22a0c3b18e5b0c020a4c72b8c1d0fb21aec72a8d1d0cee13642328463067603bc18189129cbf229452487329c9318041af8b5f142e0eac1d283eb00ca392272ec30312b5396e181895e9caf011c025824298a718046894b7d8cca1d2a33dc67b121e28d63008d688cf7180433d871716fa24042548c1d0dca1b9c484890318a6229451a8e39120928d66be864d1469314e5be8901183a1b9448486b9095218044588891021219ec0fa8ae70ec2242c625890706be2d7c1d283ab07c202dc7244c4b8c5239325bec67b146a180433d8109189623cc5be87170ec6241427188f1040a241c314873311262a1462987109ca7142c39f4e4d8aba171c2c24c538db61cd437286e71212393416f8cf298971ba460e89010cf618043888b7d895e1274482890309c619dc51ac761121519ee3008d130c0223cc38984a9120212bc482849d0cf6240a386c2430cff2cf411242e18db2141c170467b8db2141c14984e30e2e19dc485867b05c32eb45428b6d05c22d2233dc841112614dc39984050c421a7a1d1c2d31861042614986011c8608f4122820d021223fc1d1890b0cf61c4c1d084af093a24144818a35121e314c47986d90e1a36ec35c89090b3219344838e4b0202216417088a716f919de38b85070ced19ee08483a3121638944818c4b095212bc48089050eb2243c38b850709c619de33f8d7d0cf619dc549467f914a22ac52488470e6619fc29b4c4b821238941d1890b0526180411e820d0c021d643b189051896240c48786d90e2e18044848e4d0c9a1c446be86b9114a2c3c2cc8a3112020d0c7294e4f8c521c5c7274c818dae32021d1c6010526091411e87610c021c4c1d1870d0dc61b9438e41238eb21d8450741098c02042414982450246018411e8e430c021c34025876113a60c0c4b282170436391c00c49f98ec227e2728c76113c536fe2578710824736fc084860102461c32629c04b0436026c19681ab18a5307e4e389c11c522712091c763183a1804149824500c208f47218e510246307c72b885b058e395272bce57058e221c71488749ca3307410682170432394472cce551caf0c0c4ad8e2912bd3956181895c9ca3307469183030e2e256c4af896312c2138c36b864d0c52392c627cc4f0e65048e3b18673183a0184025860102460cf4443887506760eec714842f10b612741d241238ec630747288e550e2e0834181895b12be138c714895d093a348c0918961043a18a44b18e4f8e661b5c72741238892012c112809b02462c82714c7171c1635d440f86771c51395618189589ca31d8c02586010436087c72889c7139e0bec3268717024a27146be88a50e2228c42548e0b138136fe084860105260914030823d0096390c6df875913b60c0c4b4821704362074723c09b058e391a728ce47013504260848d1d86063442084c6e90c020a4c122823d021234743b08a829a3b) (ReplayFast.packedGroup 6 0x20dc17c82ff0d920b1c02480fb115a120c4fa883313be2244526c709065a06dc59d49f58bee2eec19d85929333156c3578a4d0b3123762ae85d501ce0d246978ddb072a2b4c02283f700a207dc6194141881e27844ef85cf05a10496092871703e2087c3ec838700960e0c10b821b081e1ba4296873513ea03ec05588ad0dae193416889df1396266446e89c909c6359c55486210a02251460882a31066080c0a0888508ff01bc13941418d920bd4246412583e2087c3ec838700960e0c10b86e90bee27d407d80ab1b6e049420083f3119a26244e08c111ace20443108207127a16741518da8824b1ba420786d70c9a087c1c3804b070617dc10d87170282085c09a89951b22049441f4141840e016c44286c70d920bd42ca848d0c4214046bf40b395de086c14f80b3005608f2055c47f01f61f641c381f10a5a1cd447188ad13c205044ff85f7015511fe07d81f10dd211fa07dc7d9070e07c407d8cc91b7903ee3ec80fb03e138162078d4313d60b463148b5d10de0b446fecae7189503ee37480fb1a86271446c8dfc81f71ba407d4dfd826a26544914dbd8dd236f24fac7d903e2173c2ea89f513fe37563748e369b83159c2dc8d01077e18446e043818ace12e41c085b91a021864308859306d637f24fac7d90b9e17141c381f10dd202ac4fa821f0ace16fc664c04d070127d63ec81f10dd2173c07dc8e3139e27d449440b3811a01a457740ab8a5a1cd40988db71992012c10f821b042e0e0c4e789e101ce1c5c05580b30b3216541a18621156d02ce374820710920b1c05940ab9b6e1ba436388850156081c1a080b3824a0bea055c2af01161b1c362805b048a0d0405980ab024a30445b7852901b213140c880fa910b221404d4cc98dd204c46648dd51b662eea6eacdd51bbf02d403482409bab1ba40ff8ddf109133266db86e90ace2eec6ef8dcd199136d61618cb09b5300b41224d89908e3782682c46308ca00dc0658340979b236c17d4a8985f21b2424147d983e204c408087d880b70abc02d8244915b1ba46db8441092617dc2f583831b3e34141de84c51aee362423147d9919626bc37489f5123507c60988345020207c46d4434586060c244b341f1826237541c3830312ae22ec4a883451b6a173c6a18e551b6e39740a08d6712c2188449882a3040a380c2ca859d048a07c4016868580d2023411243458d0a0c0c71487170e660d146ea8303081e226c44e87bf108e14dc29e8507036e39546db8e5d028225847048bcd11591a1618188bd026238146ea83870a5a138c72e87d91caa0e0428383030e2e1a146f0884110862a145738d7d0c8e16e42ad856712c2175431482d10b091a1626e84e512a222ec4ab8717037206ec3428e0d15110d1618188bd02621c5c207852d068a39743ec8e551a86141c5a48db5115622a442387bf0a6e14ec342c6851c5318a470489608d0b255c4a884e5117613740dc81b7179a1a121a2c30312a222ec4ab8717081e050407384e312c20e8c6da8e090e662adc4498899113a0d145428823108e30c426d8d6f16761a9439f819b1c1a1cf2704c6211a06081449843a389c61c5c20786d70c9a173c6798a8d1552229445588a90c4a18b451888470f621efc1d18d6f0d0e1abc52b8cea9bab04c429685f70bd636d46a18e55060622f44b087d90282397251ac55d115237543d88a3482831c5c0a04e058dca1b9c6da8d431ca937fe31487329a87173c3268d429bf7002c0148e09006e09142cc82870ace08926f7c56f043216ea664c567199136de3738e0499e3172c6784cfd86861662608c449024a12325b4c5cb0aba33f238ec16b03251c362e5855d18211a361a3834d145d0ace2fe879f02021d8415887131b76383c159842b8d1a1a5c34e83e108560234386468d8d1a1a7c38e808d051e2da238ec671077e10ac386c0b70e191a36308868d0ce21c740468b6996d236dc11e4dbf8e2e1cea2a6c6970d3a0f8405d842a85670ac42a6823d048600ac034808d0566109c33886110d3d1536158871d0a9a0cb23cfc7590f3d36d618189629b530c0c4aa479f8f3e0c9a68cc80310a5314e36f8377021637bc2d44be9858e04aa3cfc2a311721e7a16ac5d50692208c4278c6d05aa2fa261ecdb50d0104fe5cd836b027e15a427b84ef0019307e233846507ca0dc25d7c04900960bf218cc8db0631224611e802b04850a96152805b0b6920de1628836827f2e6c07b81098d8a11a2080c13f0dd21804388813f0202042447689db0dd204d40f4c995125d042624e813f0dd204d43928108827f04040f486011ad219e2080c7170201042616182fb11b60c4a080c1e9021204fc0808303112238944ae48918606224409b8e5c912322f430084a9183a224438986b90d761b943b08e4912c62a0c4b08b6d8c5234624fcc06106c60ea2080c13518a61d8408481011a461ba416182f9009627e45d78b6d13a626544954baf85861ba417c821f0096273c4ca892893f30b0c37482f90096272c4ca89268203314c09f86e905860bec46d82f9042e086c10f804b041a1d8460e81e902120c3c61e825b05460c940d58baf020227e45604baf8dd204dc72c89c513da2db404d89eb13f3081472148db81a238fa080c9dd13c6277c08089e0827f04fc374860111b636fc3748e3713ed27d64ca8134827f07a4300813f1cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x39c6888303057207d437389f3021623b443e86e51416276436686b90efa0d0c0128599140a0d244de8707153e013c1d584af143e27f2383c6e30dca282c35c8599140a157408681f313ce039c688830305721b9c4f9810b08661b3410682110482013c0a3879b055a1e0408686e303e6279c07386e713e6276468887070e5e32da383c0e70606042c40f8829175a1dfc44781450e0e051a3bec0e706060ae408584331af22f5400f881f105228f45d6877f182e0bc44478e2d028a0844383c1a5013e297a086c6e3121e23b443e86e70dd21c1c08689bd0efa19dc4fe477d8a5a30d425a8067075a0f743be88ad0ce610bc05d8bf28efb12d403383ad13b61df433988ac8efb002461a83dd00ce12d42178cfb0176032c0b0410d8dc6043450281f3121e1c1c1c38bfd0dca1ba45458ad2821b1b8c37389f303e6279c3728a0b13b223ac4d4877d021a1d8c4fe477d8dc607cc4f386e514161b9c4f98707121e276447589a90e2612cc4fe810d869210cc2718453103e043441247078dc6243c0f989e70dce27cc3728a0b13b223ac4d48d110d9a171438386010bee17f44de8a05141e0ddc2ae8391069207e40fb8c1517e230dc51d884b16ca03842098a3f02221dbc50d877087230ddc219855d0b960d242c3884b10a62eb4400877d08ee0e4422b8103009e036c0af4ad38d723332545c00b00ba2e8c51cc245050e0892456ca0f024636b20f9c6e303e622b468e890f095a2a2a456c6e315a622b450281f300361b9c4f986e51416276447589a91a221b346978707095212b425289bd121e27f41bb85cb1c62042c1068211041e09040278ce31ace1e6c0a38d5b01ba28e26b3ca3d175a254c23c8477034a359a671c41103760e4c67181489a5f1b8c0f98d2f01ee24ba697c6e303e62a2c48786bb08ce0d0c1b0802d1a5e26f26b3c43b147134be37186e51416344437389f3115a28142e58e31041e08340858ad30aba07cc00d89d911d626a436682410bfa283c5b28d178c52160a5b2c3771096214c5d68a35100211dc324838f0812361a545c0090dce1ba435d80f500ba373c545812e95a71b8c0f98203129922b60f9820703e60dac35c8c128b2f1ae42fa8b0e8857094c18b41f39a2e1b8c5b281f3129a1b8c35b81fd1b2e20720f9cb650dc6345c569842b070e165c48786e5141628142e586e713e6344437486bd0d7222b40778679103a38c410681f304a225325b2c6e3130522b63718d1715a610ac1c38597121e1b945058a050b961b9c4f98d110dd21aec60f87070cf22d922cbc6bb095a03cc60f442b8dc6345c2cb80ef103a10ac0fe894c88571b8c4de8601095238e468886e30dce27cc68b859701e6243c08589bd0202036c476887d0dca1ba436682b90c0212a44ed88ad085619cc44b804f153e083411e82a31299165e37189bd0dc6345c35d84a908ca119c1f284ef15aa1adc35e81350b2e2532569c6e315a6253268bc6e3125d33ee300806702c6225c05d83ac8857283c09182b10bfa1c4c25484ad085531f620785cf071d30ce1bb89bc97e7022c031812f02c12e861a681f90b0d2d96718820d1bbd2b564ed8017002a2072569c6e50dd20a8c701887b0d6e1af41888134943f287c0db8b7f1299287e50f89690262040456a8ad296bb345c1224ad581ce382c0858bf295a738944f94a1f943e1ba447681e993b607a252ac3dd085929362ae85cb0b090fc60378009007200ac12f8265062602fc1f8817f02ed292e16580130012295251ac5cf06ee27d65d68a3f1ba211da46ec3250fb30a8c4a540ab81561f6246dc2c710cd22b61578e4090e3039c525485d85860be23ffc21f15f11f66184894b054619cc3c9c7350c5714b43b383268c471bd446d42ff8de6087c2f682ff15a90e8e283850518f90cc62fc8ba085ff1b1c35c8c0685ab2be4168c227064907c62fc8592828317846d141258baa103c38b86290e662a4c44c889b113a142c3ff87bf108e1a0429e864b0ca206ec3c940fb8e2e18a427284dd1c1a35fa055c0ab024a1f641c381f10dd214b439a85cf05a203ec70281410926050e456804911a201340488c588283167c0a080431a86173c32686d7081e0b6c07382ff1a5e0cc42ae862b06920b545f18a3508ae376c5ae86870d5610dc1fb862304ee1cec67d8ceb0a1614c43cc8053022a0e5467181428663039c16d89c918621aac0738d2f09b6010c2e7864d0dae103c27183a31ace18943168aa904fa1fb428587dd063d0bfe02185cf0c9a103c41288230f5628dc3df88450d0e0a4c13b82ff13922cec0dc81bb0f810bfe2ae8349072a2d942c342d590de21c45188ae70ffe237416a40fb8fb2173c09281f10dd203ea168c7d90b9e04940f886e915a60b4407dc5f701f636dc5fc82ff00922be217fc6e9106e36cc2fb8387177627d4198880d0fce221c3108d6685a3350c374885d05a20bfc4f58bf9106e251441982a31121217637480491b2204d217fcd430b9e103c1c386e905a227ac4e5885d055e0a7c04d812705fd0b462e7840f05a121762cf83830a5a1cd44f588ad0c9a1b5c37489df01ce30c421886ab0d5e16ac42e8859108e229c39d8501149a120a569c7d90b9e193436b8125081e0e1c0f886e90a5a1cd440f8825104628fc54287bf108a392c2d785ab16ba1a1c1ba855b0d521884149873b0a02) (ReplayFast.packedGroup 6 0x1c5c46683f3145a18bc313899b18e2359c29c85370332029c3c54b1f87fe100415c82cd163e25643988a9f16222712583c3c107860ee4526881101de335a526c203005e09ca408c8d1012e023c40888b503fa09aa062c0c50e620b5c52640c5950a28fc38b855d0da2262446683f3145a18bc3138ba1059e0b5c1568b07018a266c6388d670a7214dc0cc80a70712324c69f85ad041e1daa5f1c4e306922f8c16b8b069b670ffc20186bf0d6e170a238c4710b59324e46683f30fc12d8673383249623141c6fb853890cb07645b042a789c62c445f840c393a624f406189d7054e17f473540c393a624f40618864990710c423448658c76272c3108c830d2639944e785c90da20a9c432823c8187274c49e80c319070a9c19340c393a6178c49e863b1396030c6418959043e36cc4e74c839696178e36886d51905030e4418ae7041a274c49e863b13960f0415385e307860ee44758cd71926256418280c29927087c4e78325061e15742e4817d1c8d030e441862113a60f0449e863b13961d744ed8765138e0ee41e18cd711d62b9c4408a3d0d260a9c2f182b9126e0bc418d830f02d6030c2af8c9307fe0ff43d085850b12273c2eb834314d226bc1d480611021030e1dc83c10786274c49e863b1396220c524862119ae23ac2f1830f02d60ae438b873309ca138c26e888d0f9e220454282a71312233464987a105b2273c0e780c314d21cec408801b1335324e0fa826902fa2dfa641c9cf043e2562602c30917311e862e487a096bb0ffc20186e5190521960fa8c048ef71b9c5f045e38bc624f23bcc865135d178e2f189d312e618841e083c307720944132826304ce18ec4e5877919261d743b2876113b6271c4eb87170dae17240c489c10ef6226439984d919ae39a40db8e6711fe0c245cc888d11061dfc5738b7b05ae2d723bcc77913a539b620084030e9d2946160810505e11de63498263064d178e4e983c30772273c528864504c6178c2f38c9319b6087c4ac8761060a275a2f1c9d3139e29441e183b90c8a098c3bc85e31cd71d84649477993a6273c52889cb13ae1de42f3821f19b529461e1863b0bb6365466d477992b21b544e789d312e618841e183b90ae21914128826504c6099c3bc85e708060ff434e875d13b61c5c36a83ff07820f0c20083b90e6613643b289c7144e270466b8e69036e399c12288ff009e2e64446877f0292040c08589c50de22942734c191032a05ac07b881098771bc461d4e6787820f0c1dc81cd19ad39962f38cda950f15ac0ff8a869cc336dc6218cc89c9306840a24b4f93be039c483429d853a18f413742f384a22d3c724830e85d70bcc35382ea8443088417c4e5d81ce138c399889f11321f3c4118c249cb714646644e578dd22172402ca3f150a37cc690837510093956073890c96f318a415b4b4f8022002c5a7807916f129a610c8a689c9305a40088b4518ed391e13782690c4207d42c24e43950a38fe38b8b489c2b18dc70a4e378572305a70ac63f002d3836314858a9c130d6427b84629c0b0d8407b84669bf3128425a8cc89bcb063c0c980ad00f9322e1df8c8a969f05bc3948b13169d374658f82d881bf037c67346758e3e141439d86750a6d373e6ad88829b9b1b0c5be4d299a52253a6e0c72516f936f634e83e10d2d34a669488bd12b21a2c0e182b51b7a24c2674c469188e17c46744dbd849a0c3c0b7817d1b7a09ba694cd29126136f631e86351a1536ce2e486f89b531d84697418989c606226c9c34918d9361e27184589af301d41394d678e7e0a0439d425784ae0c426aec4b30e25356e5188a4918fd34ee5188c249a5f0ac41974d1d89ee13bc6854d11849a09a2682c72902de0c4a27dc61509f533fe0e8806d032932f62248cbc98eb1d8c2528aae94d30b242b781fd18e904a62208a691bd206cc60f8009025133ee12986350cba187a675c16f164533a63628592933734ac4cd48638db6218a671c6e51b812ea61b38ba887470cd41d148958da622525fcc0df17f1292e0078a4a99c31c94390872311d5337e025804d0b79336e1ff84030b79266e1fc899a90c734b4431464f9a76193a5d4c03317510e4636e83908d1b0ccc3464cd987f63832669c3f519bd2a861818aa0998f0fe470a4a198dc22862511c3f91445328636c8cfe8fcf1f9c6504aed87f233aa44bcaed112d27d636e89f487470fe41d14c498d8a341261bc00f1c8d2a662ed8a988fd70ccc3f54c158dd63382608c3371b0d30362e78d92977724746ae4b7985922de2198c33117752ffe2f08dcc97fb171c60648c18c7a23025c2c6eb17092fe61608ce8918f0b2c4634bf18b962fc24fcc5f913f12a462fc8a9096fb1d745be4bf38dde32c25d1c56717fd2d963728df889ff18e427f4ad58dea2fe254fc6f518210e762f2839c951715b466349a9927a336a475c97319b122b64eb8cd28b67012c2d9487f809a379203dc3e900f521f6026887e8f9b013443e4385809a0e121c1c04d07051e0609a89808efb1ae401980310b351c1e0ca818f00ea05ac40e41f393b6003456a410d8dc607cc4f3810d01ce043468e86e30e0e07cc4f386e713e6043468886e514160ae416c87c70f9a2eb44fe8e2d0cee26f2383c10d0dc607cc4f386e713e61b945058d110d9a1c1c4ec877d0c0217dc62489bc8e0f043437181f313ce)) (q (ReplayFast.packedGroup 6 0x24f672b8780923f159c5ff83311bbd0f0e2718c311046226448987331a5238a44b241438dae357c36781430786398c38948cd93a630c20a1c6d71abe050c4f086cd119a1b644f686a50d461c4471285c5136e0d244388825146e345a47fc0b7017a090a45ac28d0cdd050e36b86db0db222d40a188d112c5050e63a814291a317ac6db41438d9a1cd436b86d9116a23441c3814291a3357c60e89b6919b33b44ff48b59abe27b23eac56d0e4e33ea321c491142d178e0db8d888703159c2ee8e1d1b6e39846218381009616fa201ca6505b110060db814487ff023c1798867000e2d121fec36306750fce1af846a87a314e41e8853a878728242fe8a068773039c60642df8bd61b9454a42a78a0e1f5211ccbf115d21a02097c2c3062103161bb8c7c81871bd404cc2c3179d025e1838c16811f025c04782de812f0a9c4ed809913ae100420186cd0bc61b444e78db30ea5023e48f812f13820a9c4ed80c30ce6025c1e184010772100c4b98be319c22d4435e8d97135603141f980f3039a262c047832516fe08e43218b1887e7031415389db080610044b98b5112b2247c15c809913ae030c5f186eb139e173435e89ab077233846cb89af111a1dfc4408a3d1312271c46683f311fe0c1c4a982f104fa023c1fe80db028e2f0c69e83c1813e21e2047c0c30ce6234404b808f07860ee4320893d05460f021fec8d1012e023c1fe88b512790ff615389db0dda1aec4c4812f138202641ff83fd13f20dac25e8466818b0a9c4ed8be30dd6273c4418ae7018607d40628c4b139526be4d788ff054e276c200840312e62f8c5a886ed187625624d7c103111620044c489c7025e270415389db0186247c0798e21039a12542558159138a26bc027840f1b562d9a16fc2a713b6030c04c89d708a21be44e785d30dd62a344e5412f854e276c5f182df054e276c061809913ae025c35b86cd0dd61bbc37689cf138a173421986f9110628c44b98e6d0ebe271c61880db18c223fc48f81cd1b2e04bc0ae4c618132275c15389db0dda271406186cd0dd6273c2e686f9110628c4736875f1c16271a16fc44d054e276c04c82df17c639b4376875f09752a361ff840315190b7e15389db05be2d9e4e786eb17c50b7e04c89d701860b7c4e585d316ce1be44418ae70c52312c5f889af0962271c27182d71ab52d9e2f186d10da61b544e789c512b2047c5b342df85be0a9c4ed809913ae10042018c61060a25645a8897298c3271c271844d054e276c04c89d717c61ae437689c5096e031444a85f919f90b7e15389db0132275c3af818305bd2a362b385e10b710a9e061867301321cd41538767131324f4630891e906318a42e9818885bf0ff420081d90aa90a9e628893c818b081449e409981860ff420080991cce1c5c36b864d054e271c3b186771c6603144d789c511fe2a343748959021628d444982df1382129471c854f0bee13646ff89ca85bf399c15389c70cee26bc3b180c511fe38cc4e2809901861b5c3268a8d0dd225640858a3511261e6c1bb85cf0e2e262446684331c5a3564650883114de1ec445385a90b5e33cc2b1821105be288c02980e7028d2a3673382a7138e38cc4e28677135e1d8c04c80c31b4e2aac4e089cb0c522ff45208bf0854f030c04c83ff07fa1c5c32682a7138a350c6be89af114a18045738a8d138212a41d2834306be272c314855d0b8e160a546c7170186026432682a7138a35f44558847100622945188d43135e0ff421984e31ad6114c47f834317790a9e38b809901860ffc2008d9f0dce27045468ced13960a9c71289ae951b0ffc2008d9f13821c5c04c80c3011e128424e89af054e272c2fb88650c4224f410282a314b6167403d827290cb103c2e784e315190a9e31482a68133030c4c488cd07fe0fcc20089cf10ca1b942f589cb1ad236ec38889db0ec6271c04c89c51b3e128424e89c111fe26bc27181248133100c2f586e507fe16e46dd8763138e336c4ac8d6913b61b6c38b871110ca272c06186290ab62d941068989119a0fcc28380990e66139427184dd138212b425488ff135e0c0c08585d5081e0ae41788d7f0fa6192c573879517ea2e842c2843b146502662f584030dca0ffc2dc8d6913b636ec3b189c70a0e336c4ac86db0e2e1b1c35f855b16ca08640618989119a02641e18893113a2a144238c711afa359c18e864b12e60c4412d82b905460ab41928439036e334c29d4e6793b604345f14e659b2a0c4271ac09f072935e61bb847299b7087c2f58cda992712842424c3b821627125f1c3b90802100c670875296cf0ffc20084031875188e17c862315f12d860e6832496bb111419f4b07869218a422989d396ce1cca0f3c56103cd21962ee8b5c818b12cc43240c393a6031420183fd01861d842fe8694932f2eb4408c10308f1031620183fd0186274c06282b10d311de60c283168d371bd45e743c184e601d445a40c58b8a275c06189d307fa100c2f985e70bfe0ac44e589cf135e1a6c368875d0eca276c4e3877911022234441888b0f9e28c45738847018a0c245b088fe818b15741e083c307722f8c4e080c5174224f44758b0719ae265c4088b1f840635e24cbc3b907820f0c66b88eb13822eb42ae86d1131223341f980c102d6265c0818b1f05b207dc3b5876f000a324c26e84e517a6141c71a4c93950a) (ReplayFast.packedGroup 6 0x3316250871298af00544394c558396026a610c00d002a005c4194b2b965633aa5ecc5dd1b452ebe07880eb10cd21f62078a3a8c3f19a443e41ef83de187a581c7231a19273e5d789ce95ab191c280874e94b3240c36e890894432ebc17c82fb0446046c04d49c798ae1b5c36d896292bb315436d86d912b925a648786db11e50cc62f0833091bb17ac3008382909b243c36c89028a8325a436b86d913d90f0e48786d712110e0625a8df919c507a670e84ad0701050e36681e902860c2446e8344828707a436683c316061b4436a81430ebe21343a389630a321d343a788370d861c842a089c6909b0f0c0a18b030daa04c43668a590ebe1464426893112260a8c5104a598ebe1b3452c8c5e82872c0c0a18bd8923f087c56a82ff123d271e5f988850cda271c1578b5296070f0c0a181e914222c0c0e9892c9607252c1518cca94b3087c4268af905f214745f4484d843e21343a6487d8b8621f42dd49898bce19842de46a783ee1dd2350c6670ada170a1e1c6cd0d4e1b4436a83c31c2a258a2a0c00f000e21221e1c6a70daa1b4c2a08de70d9a1a841e1895e8d431a9c36a86d30a82379c35286a10d9a0f0c4ad80e71a7a13d42718c311b6607d4411893100ea22641518cc4878704c410f885d15f20be408180490d860b1c581897501ce25dc17f83c3123e0c946ff8a588d4f07a4366898903d2379c2a089e501ce27ec61086a50d421a9c2718c31125a20a4411878112961f3c44c8a691b2e0a8c16c886703ea01d466245419ae2150436886d512c61b3470ac92912fa26564ca804b10b935c60f485410d9a262650486df12ce237647488dd131224b410d868a8e8f1d1c36886d313d91d1e4f886dd141115066b886d50e8e379c2a08d1d922622f46d9894f126203dc151820300ea09a4129824d1a3a1a2c0ca4db3929e24c43928a691b2e217a2a0c1310d9a087c2a08af915aa217417c81030092049c48f86c316622c0c6ff870111062b9c351832512fe25ec0db862917860b5c2c248918d8e087c2df88911b6535c66f381e916cf23a4496878112961c945348d970546219c07b820300ea09a4129824d0d162d9c0ca47478d9a1d1c3698c5f1637087c42e89768e8f07a436689f10dc2259c10f89888b831c8458d4541843e11042488d7106fe17b42e08541090616fc545851f0e8e1b1c2b78d3706ba0032704c465072e11a26ffcdff1402175c4dc430185860c026ffc5d90ba626d26f6c21f1b6605026f5c21b0135379e0a181e914222f665fb8bd9043e1b3442e89829b7311042488e089b670b1c71d4ae995d2119a6c4c4970aad35960068015002e216a69ec0e718622b245c54d17883214da686c36b06ca0f2c67ec015002e0cea581c75d0cc22c0a67dc015002e00344244ce19116316e423853698431c944c04bf186ca18fc2ce4b6789de13dc4564a538cc2179434a4a1f82060522507c36108d5234639288d09383005c40c48db86d603dc23448d185861b2a466c2c511b5218627188cc8a8301240268488851328144f38a0f13fa27144de41e982861b340f4870f0512234450f8541184227dc36f80b912bd150636681e90e1e050c14488d1143e2f8c5ac8d650a821d343a786c318b511f60248b66851323440f4814314a61bdc29682890d9a1c3c05c878113821c946cb8a8d064e001c00882878546206a05ccd65064e02e423e86c3175e0be4143888488fb2c0c3a6886108fa2d9e0258af885131b343c08c3b16ce1c943a6874b064e0ca414482ab038619b41e4852694a723b44a6892f14a60ca257ecbf115fa21c2661c6cd1555316e5d78860943f27f4505849918b523463668db903d3050c64e8143024607a44688cc30eb2050c35286a113ce287c50288a11379330e0a181e911a21d640a181310d4a1a844f38a1f01ce138c6188823125e253444c8cc314b523463ac88d099b706840a441e98eb21bdc0a186cd11da07a43c0496998b6282a468c9690dbe1b8450588d113e532763b1875913f931d60818c61841a2be262dc6dd13e5316606a84d69887278436e89dc972b19842dd4b5996b22e5261dc9230dba24a261bc9b70dba26ca606ca070dba27ba5f1c9f70dba27a25e7c9eb0dba27fa5acc6df16b12e564b186e113d92d9e4a086dd128d2d6636e895c825311040948488968b0dac41f4b378a7a130c289464389e60bce2208642811f023c179429d811e0a72598c08f19392c660478e148737023c1cd4aeb811e2e52574c08f1a1926560478994952b023c61b4885811e221209fc08f027d2a360478aea94a7023c6f54a37811e379a4fcc08f1bd91a2e047868a93b7023c598480b811e202a006c08f00190056047801493af023c5ac47a5811e1e924e9c08f16890a6e047829a802f023c00b453f811e14fa3e8c08f0fa1273e0478b369397023c62c42b5811e0ad24e3c08f14a5026e047809a938b1a9435088a189c62c1a1aec06106ba22824e0c9130dbe24a24d7c7250592316a4c5c07904d2215401a819486d318fc10483690b39262642e878082871b3c3c086cf02861b6c4b386d71412087c366885c923f178448f495988c600dc23243c3811e32740938af882871b6c4ac81430db22574249895b01ce12644af86d712c61a9435083c292e728dc2c1495992b2023c36b86cf0d9a24a43c082c3175e26524acc21f0d9e))) (q (q (ReplayFast.packedGroup 6 0x1ca46cb416788561c9c00a41218bfe0ad4703821b04790366090816701b1381e2ff82b51c82026a51cca391c0d326603181628b77170c2dd83750b8a3262710ccf3030e114270ac335067216a26ffc4331af1183e40885d106ee1ce430786f89b4b03341894c0786ee323c6d285ae8c171bcc60341cf8c16073a6f6c03306dd345e2b5881a99870a343384a6781ce138c5ee88430376330c53348178eee2bb440b8d169a7309f42d5438d88b214f40a580a31a720e3420c80570f0e205a3fec7fd029137ae15d843f0559379e21b82ac854f042c1534de38f9e30a26e2c34f08b1102e270840b0a7936ce71289ec9b3b17ac10f823c9a7705bc1114bdd944a34ea3c2c76b0f0a015a39fcbdd0b391c7e38f85050e7d162e1ea858a99770d0c0fa8cba990f1b043948727190d2afe07a8abe972317ac5c84d8b8c9a28fc5428dc49a8307f410c823e9a7b38d429d4be18bae2dc247fc7750f2119fe5f08922811b019c3008c35075a0d6404640bd9b163762046c42f011a02f433f88fe94cb246c712892294531724514435183c20852074c0e906a234ac53284589a5703a46cd4d1d8bae1be2677c2991a21339e38b8d2a881b334c32c81cf10d610343bb42a7854e254a671c1f51c9903860708ce688970b2c2254ae38bd22fb2215c2cb02d610ac00a43ab95c600e41d54cc3814614f2175c04100860baa643cd0d08d13186019837092e71c5c6ac8cd88b170f642c54825904a1aa44b94ba5814a2e9262fc945069224e262bc7950e6e16aa62ac16b1b2e1b0406c4c43983e00e42334c3784062072617c39114091eae3d5888897ef17f45fb48118ba20ddc4084c1580ce30361af85f907552fde15a824282bf011c0af48118df220444404b1b9a862062408cbad10222c6a5f1c43108e52f86494892b1a86246a5edc9411272350c4a449c582d227125e7c35f0be20e925d2c0a90a752e5e0fe89d304752dce6a189e296cf086c11d4b59908e222a58dcbad147e11cc3578c610b59070602e80f10381230e19f88c28397018c0e58158838305640e08c5495d73504559c7510df9296623e8deb15f128de49684ad1241288619a83371326141c23949fb9afa169415649c5838206324b4c50908f1257e494837712352576020804508f11d1e2838d408193059406445578a0e37722a6c3f719dd152e03a8886828703cc0a143ff8bba338a0a1c0eb01e2221a05cc44319d5026601580390751016602c86f701721d1c36886d512c6050c48486cd013225f21e1c1f70ed502e602c86d502861b3405c854b0786317c479851909360ffc2a6875f03b230bc2ab83df174a10b22a6c5190cc21d6c3a7454b8172016436a81430d9a0f0c62f88f307fe152c4b2875d0cc20ac42f3854d0659152e02c86d507861b3405c8c5f028623cc1ff854b12be34744ae454b80b21b5405c83c3028623cc45e85e10ace321c0f48b7f12610f0e2a580b900b21b3c0a1821f15f2047c1e1454b80b21b4c3668b1a87ff127c1bf80670bda2dcc54583ad07ba342c28f8b9686631b1c10f83311bd90f0e47a88ef11e21c941618bab191a152c0b4868b0703274c19242f7806e1662111c00d002e315a110c0b70d3102e602c86cf0286243c36989f317ee047c3ff405982861b3405c88e9121a0164110874714121b5c36f8a1112ce047c17d8af90d861d346ce8525174e026a110c143017224344f48059065a0bdc05c82231422050c48688e90442047459842f7817201640a1890d11d21b344f886e112ce0cb417ac21f15d5088e05c8143121a1b341c04059828602e448686cd00b21d1c50486df05ee259a02cc1430172243447486cd07861d7c3ae89fb141a25a42268059140627144dd80670bda017c4b386e113e22acc1bf8c1516e62b8c08e80391662091202fc21f15d6090a02cc0b9028624344f480b907861d7c4b48143121a016402f822181721e04496891f044214945aa405f823a046411040598ace113405c8143121a1b344f886e112ce016425b805f02a236443c0405f817227c4370896702862434366805f022e046c110c3250f02252c1ff892c80bf0bec0ac805f1199016605c89f10dc2259c0a1890d11d21b341118117044201640b180f11259016608d805f00b23324510809b05ea19a42e149fd80ba019c60f4969817225a44f249e9839a24b24e3c7230a3e1d4a4b4c0b916ce0f0a110c8cd0442219a48fc7251b2d24161b5884d8412166a1e1c6cd028602e44868a1107031b6c4b386d913e20bde04c8980844723a417d8af9119a088c17b81e983aa071404d40b98d9a07a405c8bdb03d202e40a18dbb0702386c1e184a1096a2d645f18c43186e330c5e789c51c1e303205cc1431b76296469e83810d9a02e41e1c6cd0e1d0e0636683c317c21502144c5eb1ad107a60a186cd0ec61d640f483c30a82271c250811f146e38941c141e982861d643b0876303d2247c14484a1092624144854289909a0e0425a84ad05121b644ee8e5913d627144d9495d92c225544e2895a920b241c482890119ea271447d491f8d9a378a1c0c9fd0db227a20f4c1430eb21d843b186cd1c3a07a4250891f12d107a670e85dd0d9a257442681e90701368e4a5863d0c6a22b23a4c7230a3e1d221fec5e1093e0dfc0338bb5182a0eac10c811907f935c631f8637115934f647986df1211) (ReplayFast.packedGroup 6 0x282c38b8ba7140e27fc3148d751b653b664848ba7140e02ac3cf8a0a9d7b1bd46c84e67811e238c73384f709de212467d80751d792dae047818f1cea2daa6e6c3291dc61a2a5d3c92911c62a343ae8a0b0e2e2e9c4b1876114120c14339805911c625f44948947011e373442482bf040601d4310863d0c6a33bc5138cfb0d1627842778e749b9b24a44be8ed91b2d2e9e15888e3174e1d845048929128e3b644be8c8d07352e9e49488e315192d4e158875d16a61bbc5d381e91b9a205a656cea9048a081c656884890a301744284ea9842e3aa2776c07500f2212476d8d969dd71a2c18a824d02fa09ba6f5c0591bd53ba625687129dcf17c45af4d898e3613743994bcf805602fa410c42109462f3a0cdc107111a1dfc4408bad147a05146d7819b143114fe6c4853f104117be37385ee9dcb1bb43a54ee385420c9a770c125136d3a8618386fc84b7097c142825a88bb110c22e8ea09ceb01d473a4edf821a1d643a64edd862a064276cc8e3128e24a44be808f1db601e476e81f504063b6442489e101de05ac27b81929dbb01e41518bc919de09a41f5868b061a064276dc7290e4e33ea76cc929128e25f4394872719f601e44718ed9039a074c48489f709c61f2276cc183064a0644186829a96332c646a24ea18d8a1114750833e95d313ac5744ed78c5217542c14ed58da217441bb87da9da729c42c24ed180ce17b4120417989a205e2767c10b01ce0ae402c881f105228f45d687cf0efe38dc1788c8f05b2051c0a28daf04fa007c04f8a5f010e0ddc3dc83509cc7081c02d4b2f8bce224430541198892046424445fb8bf62cba046c2df095a2ce40464e51887610e4608868d1cc5363e728842513c5044e17882ed0342044a67ec14d0196363a1acc36106b233f2766c3cb002e003400a833b067e118a58fc0f706d611aa56fc0530376052256ac937020e0c823edc10b175a27d456a8478857f2b4458f42a789c61b6c38b850708660a9c0858adf111e0c7418d81bb106a20b43c587db146230c407282be9cfb1c9c73e4c0f981e1cca571c6e515c53b2e38c86270e653b2639283111d321d2a763c7270d953b1604788f096bb159c5ce8a17173607fc5ae4ec38a0e11e2760c36b188d3afe047807900ea230c4638d050f492c9e1d48405164d158e32485629d7b094c14d826e862b0c5434541098212166a75dc5d31c19122e2fb848a97db17d45f64eb984b20c4275bc4a10dce33b275ac5e7172b1bac5ca4eb3892637625cbc27d10f119161de83c90c892a2651f8a85190237cc690820d06ea140454447418e761d0413c8dd69713085c5cb4b038dde179c5c44a39805a28e20afc04902bd187e10e861e8b8311a42e08b030d953ac642485c910653abe2628468825706ac0954ead8346254a71dc6d306ee17442d64cdb8332336a4afc95f1245325631b8c94816b02d471d823c9cff343473f4989843e2622755c6011271257e4af84789d5307fc11e4ea78d7611a263ec3350666261463e899c8eaf1cd408687571b4d3a963238c52946707e45194ea3803e015a522c6ff148a025a750cb190b3537160fa8c2889c313846e24e9f8572253a74ec5230e9920863ad88209b131d6c21085191b11364e02c86fc89f70c4427d8d949457175c37f8a2b1b253a6e1fb83f9156529863238a608497042c1254e998c360a343364e9587963a5274bc43508a93a5600a819e9c9306c426885269c570fe46ee4daf83323922575cdaf1bfd0afe71582bf15d61e5246bc9c311ad35c66b8894a9bbb0fdc6ee89c295671b4c5598ddc954f134455348d79326235c54e4aeb8d460794178424b8da62baa0f3c24b03cd3a4e38b8d2c9d2309fc39e43178e4e0c5a50fc04f143d37b6398845887d30fa46f64e8f811e24c2746c08f10913a2e15f82ac9d13003c00388729b8f371c4404e8785da0bbc108820f18553a1631081f09d07251c047816710910c5e30a83169d031ae42c94e7f8c72164a73ec7291a19158e2b185a89cf71b9c5474e7980b20a9a73bc20d190139d607b81949ce710e423a4e7189261b9c0944e6f887211ca136cc6106e20f9c1364abf86be17e45878abf1b01283e07a8a0e9cdb0dac07a846a9cd700e419d4e6981de03dc4394e6789ee13bc0b34045808a010c2d64e638c5e160a5b5c16b1091067e00680171a6d065e0cb87ad0d5a0bba0ceca85147a067c0ce8b6b05dd022e1de808a80bf1bcc02f47c986121f2240bc6ef139d16ee6a9881687e31b4c2dd408b81160fc2206c3fb081908e62e78238901711f44054c078dba301a6c5c6d71b152f0619c8bc0946b1b7451a4707811e1c1a6fdc2071bf52a8602c8aa08383001c0e045578db2155a5cbc011172d31561658c5485eb1bcc17a48918d7a22421aec5ed06b91e8636887a09cc31d7419440d9858e03626ffc6dd1bfd1536022854c972712ac5c9470d8dba1c32198c6bd0661234637788d096531784594476d83aa1db2624c0491891254e02c8952926f016449b4b918dca2e424e3c6ed138d1d26376874886031bbc1804e598dde3642350c6eb0d411f363e68e609abb1d8c6ae4c6187d2318220bc6830d0e0f4c20b4e578c421a0a720c2bf05dd38ee14c809a969b17845a64bb78dea2eda71ac6210d29270600a800d138138a64e1843307ee0fec1fc8ca09c0f0ccc19c85828857)) (q (ReplayFast.packedGroup 6 0x220c5188007001e21d4048804d0092032446c84850a0214e40db883f06ca1bb41904365809a00440038049001e2a3c2448887086235ca190cb6f0a5213140c740c98112024c04887dd1582004407f8e8908fa042c30d86d5060e1bf44458847111a1dfc3e78881147a001c0078875057238dc178827d081a0d94011820f019210ec19081a5037214e2190c8c5119e00f443c832103761f7c0a28149003a1dba064c47d021628f415c82f1041e38dc13e8bad009a011c50e847506ee142428188cb0192303446f88bd81c6366a1b2c011000e003c43a80ff1d12186c206881d08fa0c1c36a86fd110228f471b810b05720bc413e8089012602443ee8ac108da222c4238bad118a233c01e88bd0cc223941b286ab08ea1424281871910f2334c0dd853c86cb0044003800f10ea03fc744861b081a20742368089012602443ee8ac108fa0c1c36a86fd117a1984472804d00961a844418a4911c20f2c399883f0c5213dc46f836508d523860088007001e110c41f84ef08c922f63758091009a012c3a985c30a4e13145a0440d88fa0c1c36a86fd110228f471b810b05720bc413e888b108e220c5738a85175a231401e85071d860c7453b853708ea06ec35584391afa191c2d388e3081a153466f864b07122f8447285db11bd1f7600880ff1d12186c23e86d5060e1bf44418a3101ce32da30dc47d0daa004407f8e89060e1bf4003800f10ea136447088d90fba036c4a3861b0d76119445e49639c6e11f24a3c4d90022001c0078ca51179186e0088007001e21d407f8e8908fa1b5418386fd11c223643ee80db09b2186c57288bc8c370044003800f10ea11f407f8e89060e1b5437e888111c2236408587dd01b60244293894711121efc5d6861a928f0044003800f1575186e26c809301220224026804b0022001c00784e315822d0423584650d9210c418884750a5e141c40e89090ea6239474c86470c3616fc68685c511be24a6314868092131d743a648e18022001c0078875109222f62718886909301340248485012602440448a8f0dda2dbc4cf882a8fbb22343bf87cf11022eb451e847d060e1b540088007001e042c0cd8147028a027c298847514321acc21d82f104fa2c2400f81e10fcd057e447810b17d5056e183810703722f0a07fc047009205840af800f000e056c0e680fe82b70044003800f107e011c02480f3039a056a3e5c0230b9a23923d3ca3311bd1db622183ca8e3b2aac46f447d88fa22f2064c0910112024c415804900960044003800f103a0c0445e88c5007a0c843ef87dd0ede1e9c06e810501911a1602c86f88c2b302c60b444f81ce01644048349110628c46f68a2a8047008c4fb892903a6258a1c0c579089e1e52046c067023e309457d81e8806f18043e6808c804700dc484802311c61f2c494897d128e07340478a95031a2714265816b13a621241c083eb19f6094c55c438191c6274c54a80230a5a399c137827309f2093401583df017e026a01bc02311c624a44be8947152a00dc1f5838113c213bc67d8e830c2a0a6c55c4381804600dc1f5862112fa251c4948a95070204c426c8ba70a5a238c2268183197e322c50484cb0c821d644db8315141627b40c687170e6622646918684806f008c4be894712522a541c0852d11c6399c4f0818314121d6438e876d1db613e42658315031a0c4c3638b13006e21323b6c023128e24a44be8e6713c2060c50483e509151c76505802309b22e9c50389cd133a23844ff43818046238c494897d128e0ca40bf83148047008c6fd88e3125225f44a38a951dba06540d489d3064d008e5d38a07004628241c089091bf627344ce88e10eb2282c494897d128e1db44f084e3152a1c744ffc9ff1b663b8254ac08f1dd91c7604788e30e3a065442483230d160824688476d811e238c5b58ebf06461a2c38e824d157221221c0cdfb11c624a44be8947039a063c0b4838080472a5416b8ba70eda285450389ff00b21be44418ae714922a5431489471b123a344f089291bf627344708e0d1da616144be802309ca2f045b580dd039a242254ace8d13c22e9c503876d142a24a44ff8dfb0c523b041848a9512113b0602c86f9111a1f3c4ff88e31ba2251c4be81f516d61a2c18a817d19dd3a365d38a070eda27fc50a8cd180b21be44418a4915ce28c42718629182a0b5c7694cad840633ba60ac4e30c5231fa5b1c77119a22a723b6c9290eda27846fd8c1506be261c23486c112fa251c4718b6b16c61a2a60ac76d13c21bdc6fd852d128e25f44718ebf0e3a2dac04781cd1d8221220aac1e902aa2bea586c4ab18291db6494844d1bf60164471876d0dfa220c586890901ce25f42718d5b0c42251c1518eeb16fd06be0c78325035e2cc2586c929152b07344b1cb7f128d1db637b852d11c60c24182890912c607343b68a9500ce12dc0ae811b16622d8254ac76d039a238c0ac8163023612dc59885f919591db647186f5023e1db45868afb03d22a540ac805d109137ee494894711c625f44fc8b7e99a328cc68d43c3949e0f0c69f4c9b94662fd23a0ccd90e821a0a612c49f193527e60bd8314936f27845d38a07128e238c77189f914151f2e4be8947125203ac0788e8c8d0b26dc668808f1db2036c3e5882308b230940fa834913fe26542fb82a3048a37ec342823c9dc719ec4118e0a9b67) (q (ReplayFast.packedGroup 6 0x4474483070dfa22343e7806b02662c240fa8007001e20fc0db801d11b21bdc0498091011201340248441012e123437683651055025e00e88d901921244465847d0daa004474483070dfa22343e7806b02662c240fa8139020a001c0078875107e06e40dd81b7111620044408a3d0096011c23d809701fe08fc171c2a3117103fe23e893703c22314467803d0b8a03fc46f8d9b1d0e1dd447187f90bce0df45dc88e481ff171423e804d00962314467814100463a1c01283950be6103c47240978192007446c847b0922232c220847d0daa004474483070dfa22343e78b0903ea0414003800f10ea024c048808905ce025c13c831b05022074415851f0e4a206c07f89ab0d8e0b8c46f88890f7e220c524804d0096011c462803d05460504195826b047e008c3ae86210b8a23946c4864e85c711f436a86fd111a1f3c58481f50dee013402580470ae20a8c195823f0e8a1d742e1860281ff11f436a86fd111a1f3c58481f511121efc4408a3f04a60f2c27b807903220c2c36580ff11be175c15188c11792395c47240ff8ab6159c5f880230b8a16aa04bc1f50126024404488c5119e00f4003877101fe28cc1908b6f0a52237c22f8461077a133c415819106260c3c03e86c704ce166a035c007001e004443a8e89107e06e40dd81b7003a236423e86d5060e1bf4441888d0f9e22045428a3d01921bdc04980910112013446288cf007a012417782f104fa1e2404387b30f72025c46584bf08820b8c09e8051161207d40f0835101fe23b44158365091a14041908b6f0a52117c260819100d607ec6df8653153a101c27283470c5e0f6a1b2c011000e003c35e86b70622341440d82a304a60cac1e588c10ecd03fe467803d01fd0b8e0088007001e21d4744847d060e1b5437e8881147a22343bf82ef05e2025c37b801d04fa032425f88d9088220fc0dc81bb036e024402688cf007a01240a380db01c603743f3820f11c61bc4246832101ff1cd443c40978022001c00788751d1206ec0dc827d003a236423e86d5060e1bf4446877f0f9e03241c38491110e233c01e87890f061e3c3d7847d060e319c0a38ea31611007623e86d500223a2418386fd111a1dfc4408a85175a28f40648007001e21d437b88cf007a11b408584bd06ca007406d819b028a06ec15c8e37172e0bc200ec011000e003c23e86d510ea3a2418386fd110228f45d68a85111a1dfc37b80c908da12f41b284bb0216007423a8097029206ec284847d02161b5418386fd110228f44b180ff09120bc207fc2b908f9025e008847d0daa3a2418386fd110228f471b8011000e003c43a847d0daa3a2418386fd11022eb408586f7019211b425e84bb003a11d42818501143a28f454280ff06ca20742268387012e238c1bd86eb0fea1fdc3a987e90c8e1984472838708fa1b5418386fd11121efc4418ae7009a012c46288cf0bda05042df88df0ab6174c692861b0b061a041e78352812f0044003800f10ea11f436a8e89060e1bf44408bad02161bdc064846d097a12ec00e84750a12140450e8a3d150a220c07f8365103a22243df888b108e2b9c04b839911be186c622855d070e11f4467827d05c6169c52f82ad03760284051853d0d0e136447285ff07820d0c39585828783013402383a91d4e1d34348875287330044744847d0daa0c1c37e8881147a042c37b80c908da12f425d8007001e21d45d6801d143a025c23a8509070e222c423804d008e233c1af839904fa169c30d85f914be0ea40dd80a1014614f459384d911ca33a42348633083a1db21ccc47d060e1b54622409788fa0c1c36a85a31889007623e86d50022001c007887501920c1c37e8881147a2eb454280ff111a1dfc1b2881d021611b444487bf1116211c21886b3012e0bc41e0850908de12240dd81450292007405080a30a7a13641cc8023041e1e1475887dd86be11a23c2c4d90d5e10c44418ae71102233c01e89f508d20d0c1af88df16e2160c1ec8c1087330324026804b0dd60e640a086470cc2237c47285d30d0d1226467827d007a21e21e0c47d0daa0c1c37e8881147a1acc04b810b05e209f421c843b0d5e10c40088007001e21d40648bad150a03fc446877f06ca20741c3846d1116211c23c83c10b46083c24284890fce186c07181468c3711f400e801f149d1226462803d1b5e336c00e8784890b06ec3fe440d8f4200942c143c184fa0e1c23e86d5060e1bf44418ae70192013402588c5119e238c1bd86eb0ff21fdc3dd83990cc2239410a814103c2237c2e98d250b090e6637580910ea6337c293839f1d5d0d9623e810b0a0e3b0c23a86b30d560bc46be85a70c8e238c2f68cde81ff11f4085804b0d7e1adc38a80ff11da35f42838ec30c8e11d41cc86b30046169c17840ff8022001c007840c81930044003800f10ea11f436a80ff1d120c1c37e8881175a0d9406483c1103a10363928aba8783013436080490d6e122446c83c108fa024c04880890a0e223c4158ac10e5226341e543c18022001c007872715750d9606d861b08fa1b5400880ff1d120c1c37e8883146222343bf8881147a001c00788cf007a03f415c840d0e6a0d9446c810b033638dc1788147028a09f41e043658dda0d92206c61b002203fc7448007001e21d4476840d10922362064c61b08fa1b5400880ff1d120c1c37e888b108e) (ReplayFast.packedGroup 6 0x23a4044809301220b8c560810107d60f9c75988d9077e0ee4471801d11d20a241cc43b98772237c2ea840f003a23a40088007001e350c1bb881d0eb20f2a1dcc01d11d20044003800f06a2008c6a1881d0bee0f3a1a8c01d11d2013402586e517b10b8e171831781fe2392171c1010022001c007887502720b8c46f83490baa18840c986ab1a1d0b8e080826d8c7e22e209cc1391161064e1a484e3160e2094229413982020f841f383bd003a23a40498091011203fc5de88e51196064c56084ad05be0c5c09c8022832704041f083e7003a23a45de88cb01fe23941df83bd0126013402583c102020f841f3801d11d22ef446580ff11ca0044003800f10ea0efc04986e30eb20c5c55583b90942237c33688d903261d2a080c011000e003c1a8887501fe0074474847d0112013402388c5119e00f417188d904da232c3008897095212d44438e8902020f3c15388ec879f00746b488e884db0d4417188d9003a23a40088007001e21d407f88e5077e103c1368e8907321b8c3ac8aab0772237c01183770baa0f2e00e88e90dc62aac46f86290772008c23e86e10096011c3ed884b10da312c0fa8dd30d110e66472801d11d2024c026804b11da19bc6a1839884db03fc47283bf077a00744748093009a012c13683c18cde04e41cccb6511c509b6171801d11d21b8c3ac826d0e390b8e00e88e905c61d641cc83b9803a36ec47443998022001c007801d11d20b8c3ac8093077e03fc336818115750b8e00e88e90dce0044003800f06a203fc47283bf077a024c048804d0096011c02488ed0cde14a44e58b651b3e12740118887119619341cc870905c6090a1ccc011000e003c1a8887501fe2394207801d11d22aac46f83958c5208e21a8c01d11d238cc07f88e511b20d441b2c01d11d2129427883bd01221d8c3ab870f0a5631041ee854e86a30074474847d119e00f40088007001e221c2198321095e12cc4658e890ec60c0c0738ecf17ca2f5446f8343155617dc74043218022003c0038887003a23a40238049160a19dc71c8e89119617ac2fb80230772237a18bc01d1c3223a2136c01d11d201240238b05077a024429388d90022001c00788751c36221c39a80ff11ca3b7c0c9c4330e2a22820c0c7251dc904e6476801d11d2024402680470022001c024800f160a21d42948d431926236207fc01d11d217f402580471569032676a8702803b0044003800f107e007400881d3001e001c5bf881a812f137c74b401d803a01ae003800f002220fc711881a803b11f415c801d11b211f436a80111d120c1c37e888b108e220c518888d0efe1f3c4408a3f147a0324003800f10ea1bdc0358097110e12fc0738bd7028a2c2400f80ff1b92138c28080e708fa013402388c5119e012429e8d7308b2101405184310d5e0d0c5ad83a900461714743873905ce16aa07fc47d0daa0c1c37e80e71106222c4238a3101fe14046e440ff91b20044003800f103a1bb402680491832123204bc09700d6001c007801110ea3a2441f801d11b2032424888cb088211f436a83070dfa22243df888b108e220c5248881150a1bdc0498091011220ac40d80ff027218846c482a30302064c472863d079602e4280853907a21cbc1904193809a01246f08501091a1bc437680231c0223b20c0c8cb11b211040088007001e21d402680490c6a094c31b88e504d209b46f08501091a311c35e8181062d04e60088007001e21d4744847d0daa0c1c37e888b108e007446c80c90922232c0488089012620ac07f8881150a064c27284dd0e5e0c84151813886430244044809310561244465847d009a012c46288cf007a02e4280847b0a3e14ec4768d05082231c46df8d670d8e0c743238a9d0b86194c011419381fe14e45fd850111ca02e41558139979209ac12983ca81ff136427784f717f60f2c472863504a60aac135409780d60044744801d11b2032424888cb08fa1b5418386fd0882222c4238007001e21d4049809101120134024883f103620ac04b84d909de13dc29c8bfb0796140447286350e4e094c24682ab0d7a1de41374097801e004400381f508fa1b5474483070dfa22343e7881b1612036c00e88d90192124437b8c47012e0814630409788fa1b540088e89060e1bf444687cf03ea2c2406d8007001e20fc0c9881b003a236406484910dee311c102834301220224049847d0daa1bf444687cf03ea20ac0078011000e206c58480db119611044418ae711be0dc42eb8ac71d762b442c388e315fe156c378830d06161b2a035c0111d1201ac0998007001e21d40dc81bb036e11f436a83070dfa22343e78881147a032437b804b008e2c240fa8097110e12fc07f824108fa231446785ed0bf2008c46f8d2b1d0d03fe23e86d500223a2418386fd111a1f3c5848105003a2364467803d000e003c17380ff02721dc418d881d0642398447243218096174c2e688df176a238a09cc5c503ea012c02388c5007a28cc46f823f176a0ac43e540ff88fa1b540088e89060e1bf444687cf1612007446c88831462220451f8007001e21d402588c5119e00f409c88ed01fe0c6c4718771176a1e9a09cc139149228c402580470022001c007875d11ca305446f8acf103504e6171832a81ff0e1c0fa847d118a233c01e88ed06361ddc3b887f914660de446f85ad0bf2266204bc47d0daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec2f9826b051a1a5a505c2c30dde2302504c5ff1c8909c6129863704e1281e2b3885c93ff1b4457848978ade086444b49f98daa3a824fbc5f9177d27b60ea8c9893c315b44edc06700bd140e28187108cef0d7c0338677161a07fc1038385062e1104076846692330c9448c818e867f15ac19f43ff85be19ac6fc84b507fd274e1af8d81153611a24e6c10d193a2aaa4e5c29b06a209840b4875682330dfc08c49c58922179a4dbce9d012526be35d86c903aa273a4cec1e902c1266618d865118d624da4c6c5c50b92199a4c4c08b12fb046c57c4965947e19342e683771af600424b1c1871589257e1928947862624660b4808a91f3046c04946e58dce127440286e491db087404948e980a630fa048c09112fd23961948327038a0d42048c09112552386045832491bf30a408580db190611d2467c4410b7e1b2a463cb610c45230e7488936811b024c5a38324800f001c0464155800e05520d7c007035d221600389f890e3001c6e64835800e2d4a3e8c0071dd514fe003853e88bb001c22e4757800e3b72384c00711c10c56003831486b3001c1ac468b800e39aa05ac0070169067e003819e8cef001c55f4121800e0482334c00717ed185e00388c285eb001c17a43fd800e0ff225cc007165507a600381e880bf001c02f429d800e0a721cdc007073511f60038884879f001c54643c7800e1a2a1e2c0071b090eee00386688773001c69b4395800e23e21b8c00716250d4600389d28683001c463433b800e0cea19fc00706810c8600383c4862f001c580430d800e0f1a171c007067d0ad600389188537001c14d4287800e0eea11cc0071639064e00387d08203001c5c040ff800e0ad204dc007173d024e003809a8123023c4a4408b800e2cc2044c1d3199501ae1cc85db0b31013610c84888097001c1ef83eb00ea05a40bf89d3131609cc126830d0616022c04d4049929e3a3c4894047922634a44b2403d8a161eb429c40238ec21c24375401d8922120a008c64d146a040c57c400f89c617541a4862903261aac3578c0e800f003c003801106a2007401e881d021a385a00ec3510022003c003806b004621d418b80470c02206420785f7106603fc23e82db01260244044804d003a1cd43268d4310b638bc1ca8ac0803b011c1a88011001e001c0358873004621d43008819062e03fc00e81010772216a00ec351008e004400780070bee20cc18b86290022001c007881d003a0d440238601004602240498091158221d440c8317081e17dc419823901fd00761a880470c02008c03584b90e12007432381810f0100f60088007001e0d440238601103203fc18b802310ea024402680490e6a350c01e885a808f004400780070096011c143824281ff03fc1a88093009a012c2c385bd0ce2118430b83cf0cdd04061a8804d0092124c73d403d8dce272a011c3510022003c0038101096621cc0448093012212945608763095e206424c885b086611f4467803d0606039c76788711066008c55585f71c5a2b4c41a81f51bc5040618b835102020044003800f0cee1d8c71c82e3103217dc2c3885b10660dc419087571b4e20746208bfd0c521c5c26c8c4e86a30074474402391be0d44011459f8b3e330a471c59f1d3123865ae802291b33374011461f8c3e008a465cae3004523165a680229183167c76448b99da2008a458cb2f004522865818022912f3ad40114891972a008a447c59f147121fe2cf8c7c90f7262401148498b3e257a415cdef00450fc61f880228c17182c01148259abe008a3ffcd9d00451ff66a080228fd32e44011467f8b3e19fa1ffc3ff00450bd617a802287fb0ff401147e794fe008a198c33100451f7e44880228fb7167c61d45418b3e15023eac7ff00451f2e52980228d431a8401147b39652008a02fc05f00450d761ae802285bf0b7c01147af935e008a17fc2ff00451e9e3ea80228f0b29a401141418282008a3bccbff00451db656d80228e57333c011471d9baa008a385ca9900451c0e2cf887e8de7309c01146f1970a008a375cd0100451b9667a8022873b0e7401146e19746008a348c70b004519c65b280228cdb36ec011466b9c3a008a334c9db0045199e65780228cc7340c01146619516008a32ecaf70045193e64f80228c673304011461b94ea008a301cc5d004517b65ce80228bd72ecc01145e9976a008a2f3cb210045087610e802284330864011437f86fe008a2f2c6630045178633480228bbf199c01145dd8cba008a2b7c56f0045087e10f80228bb7177401145c38dd6008a2dfc6f1004516f637280228b73179c01145a38bc2008a2c3c5eb004515b62f680228acf1bcc01145038bd2008a26fc5df0045133e2f280228983167c43d42258b3e089225dc5c3004512262de802288c316fc01144118b72008a1edc59f0cd50f2e2cf8a148783198401143a98ada008a1ccc56700450e162cf83848707167c33843658b3e180a144c59f070509b62ed802282732a5c011410181fe0a24465813902020074474847d119e00f40088007001e0d9425984a509323a2444388d90606039c7678be504da237a1b2c8e502720b8c46c836506410b8e00e8e3311d10a2609c810107c20f9c00e88e9009a011c25783a6827304041f083e7003a23a402680470272232c30083a882730044003800f10ea03fc4728139003a) (ReplayFast.packedGroup 6 0x1f6c42441978332065a2d8c6dd0b6121d61de8e7e833b1b6c0ce47098b461c2242cc6dd17a11b6636c8ec2904317fc4104119893e0462428c7351dbd1d9e1818e368ecb1d7464245fb8ec217ea05cc4ef017119f62f9867c8ec712ac507452d8a5a1d9a25bc52d096d12fe29684be83bb14b40ee44fd8a5a13f227cc52d09f112f629684bc885f14b421744298a5a10a2294c52d0a51149e29685268aa3154443a45558aaa21d22a9c55310e9153e2a788748ab3156443a41d783ae21d20edc1db10e9071e0e388748393072443a45158a2a21d2276c4ed10e913ae275887483b3076443a448f891e21d224dc49b10e9125e24b8874896312c443a45498a9221d2213c42710e9108e21188748843108443a451b8a3621d22a1c54310e9147628e88748a2f145c43a45198a3221d220fc41f10e913c627888748837106c43a44f389e621d23afc76510e915162a28874894f129c43a44b3896621d2332c76310e912963af88748933126443a44a3894a21d20e9c1d310e9064e25188748303064c0e9875d078e32143928b7d0d7a0c4c33281811c9120be01b81fb135a15b404489d506120c1447e89db12ad1fce37e8b591aa51ed600b8015001a20323d5c08913aa016437c86fd0ba612044e8477b98c61a023adc5bf06fe11820fdc75b0c4202244ea81fb0bb201643bd475b811227540fd85d9006e01643bd8629139224ec2e5c205118907ee0fd8875070e00dc4e885b90b9627643ad83c10de2396c3a745cb93a21204044885913a9120604489d5006e0c2418288fd12ae0bd445841fb8112275401b80590902172c4e882b103f61bf418288b112ad172e2ec86f903f707ec4404481811227541fb83f500b212041a187ab13a217642e547ab8112275401b87ab0bae2724385893a8f5712041a183f707ea1a143d5838e890300dc24089c90f6624ea3bdcb251a9d120604489d507f60fd402c85d70902274437c88890f7e24a2240c08913aa175c342888b108e1dea180c03707820fe41fb80590d660ae4239897112ae270c10f887b16a21204180477b9a6a06dc53a89d88d0b022434289d48ea3175c1a485cb871e200444586f88a7f22844ab44af89c6354a24ec4af10e90bf61fc83fb07ea1c5c6bf4089806e016404488fd0cda0bf424e89be85fb161c2de83f907ee1f346db89c30a7e11e4081810b12ae087c17e86c708c114fe53788a71d261d644ec449d8dee172c43a84e31aa61d6442089d903f72a147494089806e161c2de80590ea21c4201bc08913aa016424e853f13923adc2fb89c3006e1d842fd81fa806f27441fc83fb07ee35746b4887513b236fc6a188ab135a200c01b8557137d14fe1fd83f707ea01642ae853f13a218a42e38c3c8a7f02244ea849d00b217f43b085fb1dd226b429f89be8ea30fe41fb83f5095a128425989bf138621d42718433105d12763a888fd10ea02244ea83f907f60fdc02c88510f6a26b424e89bf095230746db8b39021a270c4ab8dbf021622ac4018ec2893b0fe41fd83f707ea016427180e71b62270c24e87130eb21dea3dac0590112275443a88510f6a1fcc4df485187f60fdc1fa85c50bfa17dc4e889c90c52157461e47f387f20fec1fb8db71ad2270c4ec8d431b7e274445587611c1e200c4ab810b08f11ed643a808913aa0fe41fd83f500b2138c29f89c90bee35a43bdc9d90e2e2aa23a8c0890b960f3c48e45cb8ec6275229fc3fb07ee0fd42ae85cb0692376a0fdc08913aa1dec4e189ad0bee2aac6ae810d10ea350c21289d081130fe41fb83f500b214fc35886af0aba1594428808910ea1d444d685d10b621bfc4e1888d11161f3c4008847071e0e4c010834307620fe41fa853709b2138c4df835708821fcc23487b501b607ec16c4751811221d442883f907ea01643a889bf09c6338437e475190a214fc2ae89c90ab60fec1fa835f0ea227442e68cab11121efc742868091a323444b847519dce18ec49d4677895619da2d8cd790ea22f42044c5b113b224ec15180891239214618488fd0b6227641828957106a27442e6853f0d5e016442889c3018625c2428c3f907ee31bc3a884728b6314fc2ae89c90d52016469688a7150216c4184830511fa255c428845113a121462f982b110a23aa4406811715f629a60f483248b63016429f86a90b6234b242cc0590c873a4c2d8c8a71502364a29fc0590a7e27242e48a69147e216444088a70b62274437d8309060a23f44ab88351d26276229fc53f13a216c602c85cd14d228fc2c8c88108a114fe1fd83f700b217cc29f8309060a23f44ab82b1106a276474988a90f6229a42d885d1041a31944d6453f80b2364c4408a3f150a29a42e889ad1d26364c445884711022eb42f9805913b229fc2c88643137e14fc7154a7f93b221d453bc3f907ea14ec0db8a75923a064c4b84821856231922c8c5f30962019c6c682b115b2164472246438c860d7c41084a309e237641c2464386be20842518b8d070a1104179864315d129a61fb83fb0b51294e20384e50a7928e66d78e529457326c3184a238e7a1cec18d8a2285370a6c134435183860f1c1a88d1084bf097c14d4a198eba0c9a50ac759065926de0f4821b17962bea4bcc723136d250e0d581a9162924962df837f1bd121d64928943054625e41928943011e0f1c18a816b02fa32b443a428d840a)) (q (ReplayFast.packedGroup 6 0x11e4028843b0a121dbc1ac45e98c8e10422eec09f037d00de01b8a2a878700dc1e14593806e2d8a09bc037026d15be01b8e508a7f00dc4244503806e34920ccc037033113a601b8a2e89bf00dc6eb44d5806e2f02269c0370fc106f601b81bc899b00dc3e044af806e2f4a240c0370d19049601b812481f700dc07d441d806e30421fec03710f106fe01b81be87f700dc69f43f9806e2a721fbc0370c610fd601b84e8876f00dc1db43e5806e1dca1dac0370fd90ece01b880e876300dc3bb43a5806e1e3a1cec0370f15021e01b8086872f00dc3c4436d806e2fd21acc0370ee10bfe01b88a285a700dc61541fb806e297a0cfce5513c9026e35b86c3139d02262838d20810b134c26a86ca8107144c040c037107620e43fb87ed06f2158a01bc0370112275417f89c90102274431485d30d09020617f89c9011227540cf89bf07ee0fd404089ad0bae0d241c787fb150a020c4ec86cf1d25020e1fa808913aa0bfc4e48081135a175c0cf89bf06920fdc1c787fb175a07ec2df8083010a107c1e0809a83f702244ea819f137e0fe44e186d31bb9026e0fd85190e92197c3da4081810607ec0cf89bf07f20fec20e8421095e21045d68a85010238ac6df839d14fe2762041c19f137e020c2dc809b05a626b41ac89d90e2e3a4c71488ab072e211c257435983f60ac431942d381360bfc4e4808913aa067c3a889be813716e417f89c903f602244ea819f137e0fdc1fa86a30d9e02044ec89ad0782175c1a48e351475020e1a180850b72020a042c19f137e0fe41fa84e3095e358c42186a514620d64169845881070bfc0fd819f01060db404d8ab1033e26fc1e086110109026e0fd819f137e1a543e585dd010b27643da87171c52145422385bf06fe125c241408385fe27240fd808913aa067c4df83e507ce1a5434f83c10bca276438b86cf1c521d444d684970ab2026c2a74081899e07ec04489d5076a0ecc1d880850106020436786d313b2235c1bf86f0872f0dfc24b83a486bb10841d242ff927620bc04489d509be0ed41d983b1010a020c040839711ae16fc1bf85e905fe08644ab86d506b2125c1fe89d90cc21464241844708920b8c1ae87b487fb02244ea86d51d26061c59f4397833e26fc0448e9b13a90d6604489d5033e26fc27187f283f702244ea805903f612944ec8e93114e2a0441786fc83f7016404489d5033e26fc2578841150a3a4c4ec884515022eb471584e30fe607ec4d683b507660ec4042808301021d744e885f108a235241fe82ff11fa0c1c4ab419f833e02244ea43018926209217ec5bd0a05067e02c893b072e0d840cf89c306021b1c1fc83f7006e15bc1d4880d06b20bf447e8309123a1bf4077816d1102265c55e42fd85fa0fe41fb84ab01da298c26c84cb1aa62af44cb8840872f0c0436280370ade0e5c47e84ab1726119c076880c872f164c4e485f113a20fe41fd83090dfa22044458a85108e36fc3bd89d8833f0c041cb864313a21244362846708c61b1c35f86b9006e283c1d4837f0bce133c2668ca30196067a1cbc49106021b1435c80370ade0ea41bf85e7072e3122180c59313920c042f889d0872f329c1ac43018a7e164c4e4803703f626b4267836105fa0fe41fd84810f5622044458a3d175a2a144238dbf1a6a27640db83c10c06224444b88a1060224743798397041a20344ab82f1138603bc0858b2d11f914fe32189d10a7e24ea321c5930be2272229fc53f11fa190c17e8d53108a2a0424086fc8a7f164c4e485f113a200dc29f45f18ba62c942f8453f8d22276429f888b108e1dea29fc6fd060e14fa3bdca7705f91a461fc83fb1b7e22ac453884715021a4460288fc8d230bf46a9864389b21a422c9c3f907f607ec01b89ad0732137c1af85930c42190c4ec87171b7e22944538a4915021ccc60284d911fa1a4671e891c8c8707ec4d680370bda07d41af839907f20fdc32184d905e624744e18e3d11fa0c2437e8881111a2eb43e788df08e6255c21888d08c871a440fd89ad06be00dc26f83990b26188417e83f907ee0fd46a98a9310821c543558bad119e190a348c1fb135a00dc2f681ed0d22203416589708d2307ec4d68037040e17b2321c47313850bf617e875f144517c61fd83f50c52174c34042fd8be2272432189d509461a446d685c513a218a438786cd05fa0432348c71313a9190e348896503f600dc3bd89ad13a2108424082b10c66190c4ec45f194461a4449d819306be17c45c684cd0f6a13c456184fe899b1314266846292cb0ed41d983b1010a020c04086cf0da625944ec4691806e1a423a7c8811a391a465118a6f14ea24ec34884cf084227542a784d909d61ed41ce85dd13861a543a786d30c42276438b8e5f1d2529fe1e087490f6902f622080bc94eb107c278854e94df064c49d4a2393a21dee1da83b3076202140418081011207ec01b89d5135a064c51186850ba6352438484f317751a161fd83f50ef61a12511c1fb135a00dc1da83b30762021404180810c4218a46a484df07322d7a507c44103f600dc4d685bf003b0dfc00e49db88421a7a4b2c51911ad1d461fb83f50ea124ee0fd89ac925315bc10c875a8d3b024c07f85e50d391d066a7874090f71b6c511460f8dae183a408c6d710210a9e36b8964826f04dc153484986063b3a011c759004506660cc81bc8fb7) (ReplayFast.packedGroup 6 0xa860a181d916fe24420e7c0db1851050e182867900a2050c0e689150daa141c15c86fd1102339c0988099150a36fc18e831b1116211c16d8a3d17621fb427284dd122207a412681b70a76073c49582a10c8e11b432e838509da155c48d8b0d124d050e39a86f706aa050a0e7c507082a1e2c26f8d7c828714b4194409980a204c418282db05721b5437e8881147a2ec444588471106339c54286790a0e36fc0a182e105ca24844ba85dd039a136404c4143860a1b5437e8881150a141c6df805105b60ae451e8bb11116211c6738bad080e1364271892112ea073404cc93f011e050a028c30505b60ae436a86fd110228f45d8888b108e220c573888d0efe339c5428bad0cf20c6c18e85071b7e191c02880991202042c24284710f6a11d423c8087080e0834357843906ea169c3dc886909ca122410a8cd903c2169204cc30505b60ae436a86fd110228f45d88ce70a0e138c1c482e080a30c1436a86fd11022a142838dbf05b60ae451e8bb11116211c6738bad0cf20c6c18e846d0dee01442d88099070e101c25e84d908d60d0c0e7888b108e200428385d9081e34f43ab4099860a16c433c80510daa1bf44408a850a0e36fc38b82db057228f45d8888b108e339c44188fb05ca177426c809908e6155c3ca890708621f7204cc6d50a0e0c1437e8881175a01442d888fb1116211c33c88830572339c16d8a3d17622a146df82e50bba136447a88ef013a0d441bd810318aa15b404c435186ea2f8c70440998c8e122404c853b036e063c0b488ec81331014478808f10e6026473a807506a10b965d6831b063a141c17281bd18e60f4420c437b8b621b5418286fd11022a142838dbf0c8e222c42382b919ce2eb451e88830cf21ed423a8479041a10e41ba85a709121684172837b11f617743fb84cf09ca0db4325890a8b431b5418286fd11022a142838dbf147a2eb423a843100a20b6c15c8bb11116211c673846d0dee0e1c2d084068b63014436a83050dfa220454285071b7e0b6c15c8a3d1762222c423888d0efe339c5d688830cf211b437b810b08e211d41c384070862168625e8df480a30c1436a86fd11022a142838dbf05b60ae451e8bb11116211c446877f0f9e339c441867901b62c242a6810b00a207843da454d91ea23bc7628e6880a32eb4283847508761214238814707f601443b5424b860e092a238cbad0a0e042c242847905cb141c5d682e5147e28f418d831d0a9a11cc2d085a708e10e2637e8ab3112a222c1c48c5a839f1b5428386790dfa22045d682e512ba11b4510888b108e1cdc18d840709b213742728465086216c40e782ac880f19e418d831d0a0e1b5451685390bba14dc30381bd080e042c73983f8853f0a7c0f445578daa141c33c86fd11022eb41728a3f147a220c23985c908e20b9c2d384788833141c1cb83b119b20fe440987f90ca610641bd853b0db2042c0de42e18e2e19e418d831d0a0e1b54219813709c61fbc5d68a8505c20b942ab89fb0fc11fbe27188410fdb17740de85388fc31bf4559888b0a9a211c2ee40cf819e36923edc20713ed17762ee85388f8308341738dc309111e2e66c81bd07a11d5e2838881175a25744458847037a3782383c6070cb116962e286590c0e16142d185b914010b9635982e508e911c623882f088e72a145d685070d5e1694239447188e2315a2d2c6a90b4a35f233cc3050cf11aae03384ab02c519e636a8e4318111776053853689db0c145c58881150a28fc5d6850708da0e1c2d887db0d561abc5a482e71c7512e63af81d9065911fe158875f064d10ae0a285dd028d0f8638b8c710e7a0bbc32581a307ca33521e4c76111b10aa610f8a0684e3027c1fe4029929a260c014892e84c70a8c2fb820504d608f4260866284bf199419341f385960c4c0b8809283170aa423f416784a618dc2b4827104d6166c154807a8053023c01483bf0792094c0b3881d00ea080c14d404b82fe0c52014c04b1396062c442802903e61ca40b7875700ea02fe1b883128053023c03c819102d605a440e8035131600a4139824d07c202fc049418b8096023c383831502fa05ac61b83508097012c18a825f07d607cc26384c50972097c1f581f3161613b4310804b062a1f044f3808f03161e2c48786790d5a07d414d82630649097e12f82a30855012e0b7804b03e5097e12f87cb8fa20c92025c08f02d6012c40e47c189ee13bc0f9442b811e2f24139826b00ea094c40e842b03e51ab627180e71cba1ab42018c2c8f6b016462247ab918e2eaa3bbc5f9161d182630486070eed11f637a8cb108f90ebe44189f8839717fc21083ae81b3045c07581cb01b2024a3c4c789139d1e3e2ec862914e23b5a3c5c0f101d620723c4c2c5058e20723bdc64d147e27d463a85ae8eef174442c83771b8d151e2ff82b10a8d1dce28388108ee3180424e871283930c9c19481c901151d4637a8a888c830ef41e486408e930c1c5cc46f18392076c0494187830e1cea369c1d306551a960e98da88d471d84212469d8bfe276a34ac6ed0a321d32032c065047d152e25986650e25050e0a1808f031e06540b5854a8d231c5c4b18cf28d1b1c9c39488d48d0b1344294465f8ebe076c0e4869c8c8721d400a816d09de379200ec5bf08820072319c3530c631fbc1b646039b06015a2f8c377081e20044018dab08ee))) (q (q (ReplayFast.packedGroup 6 0x17fc2fc89dd13c6277c061803b03ea017c6348dfd110500e61c28039006a080c49f84ab0ec605644f683a707be10ba008c03b045608d406186f700be053c00881570452081c01a8365029a20d408f89e703822772114c03b018608ac11a86f700be221c0f681ff176e0d944ee883513ce07063b984b882af045c57c4011807608ac0ab81c1002208a440e86ef10ba2aea114c0c300be1bdc01d81fd03fe0d9441a894c802307040ab805f05122e1c0a7803b0022216c0fe89408023055c02f803b045608d40618229045a12e400c80110b2108b601d823501861bdc02f81ff09720d92114c0c30ee6017a0e0c14f007600d40ac80c30dee017c01d820706ca20d4101894d00be030c01d820305122e1c3b9894082b307642538162829f00ec4d8815702b22064103814e82b300ec0ff814e82af045c076814c829f00ec11a814f0d76055c21c8c4282af00d407681c0829f00ec115885d12dd046e57d899c8187046c0a780c30076055c0ac81c1903207f449c41598236053c06186e9022e36444b741578076080c08d814f018624e20a7c6e90076017c03380070c0230745f684b5070a0eaa08dc92d0076046c1178bae823724b406189bb00ce053408d808b16c1053657d81e902b1030e0a680c30f01053601d8229022e0534118814d0076080c4a5414d845205340aa811b0116045c1c3803b00be12cc50a822d029e081c0ff801902ae216a0a7c229023605340aa822d00be022c50a8541096612b4081803b03ea053c14f81c106ee323c68c8b68845b022c3b0832c829f08a408d808b16c2248a0a6c22902360e1c01d81f500be053c11681d9135e07a40a6821b046e1ba46768669155e310c3ac82a713ba27bc00789ea854f0a7c1c881c0853f28146a18a00846f053c4f4822c829f08a408b8387007607d402f802b00c608dc0a78b35119a27c443389cf03fe1aec5018c1f07222792116c03b02c600d4114811b0116045c1c3805f053e0a9c433822d16790a9e01d8b35045624f214fc1631c4e00ec01a8229022e08c6433822f83fa252a116c86703fe0d92114c03b15f607a416a4217807608a457c41c196e6279a0b0c67f125d054603384b102c100ee01d81510651055e58d881c82a30a7c4db40d9865a2b34045405b855e0c9201dc03b00b6086c0f480d902c208b419240d980b6086c0f4815680db07a44f688f902b9016e4c482c480770364033803b131208ea01dc22f01b212d403381550436085c0e0811702360544433809300b60e7c01d806d1259070610b8159175e24b206cc15501b2055e08d88e081b30dec34d80d9045e055402f82fb16ae1ba450889bb13e2350c1aa8a0c81b308bc0aa837b00be12cc24d84a50ebe129c4dd854113e2284450689e506ee173c326877b103e055c106821b042e301c08182fb0d76070406d815900ba219c06c892c838327944dd8be5140624b45d78159038208c4569415793122be40ab823a845f05541928419094e12c43af84a5093605541bd805f01160abc4c4811b139e0834117822d02b20eec35c80db054e0bdc56942a780be1b441e586f91102220c51f8a31084610b45f282a71409106637b815506f6017c238843901160abc4c4811b102e11f410b822d02b212dc07a8289170e1062238c47105622822238c37b08720abc40b86f70a5910e60aa8324885b27bc4f98c8113d50a9e5d6805f0da20ddc1538c8f1256040c57d82fb15ea070435d80d9003110660768418884726e44da8c811379106642d88190ee62072084c1090c2d101e36587530886149a1ddc69b0dee2d5c57c852d041a129c4f389b113c6277438b860f1c410dee16282a305eb0b0c49942c5936e0c9202fc9e10ace087c17a88b100be1ffc11d85eb136e017403183bb0d8e1b2416382c5119a1f54419830d10320c8414381030236047c0a7815700b23594216809313fa347430f88871102220c3c4852b069210cc5d68a3108a61d1c1bd405f85ea017c03182370fbe0eea1e9c2a91265017e02f81d505ea0c9202fc2f50ace0eec36386c9058e0b143ea868b0236047c049861f064a047c081805f0b0e17140ec81cd029a05542338059125a1be44408bad125e24843a38922816f11ac52a80b702c50f462fc89d28213081c1b5810883af0f5c1e9838e838f075c0e3809285c71114171437b89b215421a8c42301250a8615c83050daa18520f2c193084215620efc143014f074c1c440a3828611fc15088ef02160c1c5c5888d0efe029c0a48143110228f44a9831d11660c6c21580dd01c60d443e780db175a220c51882e512421ed4106891511121efc573891708da1cd436a892b06f6028c0fd835903ca0e1c3b789271992077c10785a30282122435e86b716ea0c442e58c788147028405180530d0e246c32387390c9a15b43e041e586b21dbc0f2838b8c521612053c143054223bc08583071716220451e8953063a22cc446877f063610ac3e780db175a220c51882e512421ed410688890f7e1b540db81bf014a029c1c4892b06f61a2434386470e7219343e085a30c52249a1c4c75f1a5d0dee2e985cd0bb2249c48d835f032617b42338e1f088a1de21a8c2a111de042c1838b8b110228f44598953063a223418d81430efe0b5c21542e582160c1c36a843317aa039c6478b09028e0514012838b013e07ea170c50d08e9) (ReplayFast.packedGroup 6 0x2a143df807f128a174c314893305521c5c03588b703e31a443268d21034a08ba03fc22d129a01640358121046a1c5c44487bf11022a1451f893f05b624d445b823705ea07c42b386f50d2219346908941034a35f4286822f0c5a18941d983b50fca205418f807f04fa09e42d78377082d08be341868104f202a605484cc83e308dc02c8121129a08d44408a3f045e182c32682f9041a090c2d785ab0ab61b2c220894106ee24e41af81f0848713ec499423780d61734119c567043e08ca11ac06b0df62b142e98567043e2514119c33105f108c63058e7705f108be35b81da845b1bbc0edc1db126508a63ae87650de21552113c1811265085e1068c4d043d084e2478dd883db0de40e0c5a90b5a09fc10941ab840e206a0abc56d125105562b58776829b24fc0c1806a824301ac184812082770ea4763412b8e4a0c4c188816903d6149c09d406b922207b409581c1035604c44a5821700d624fc0ab814d02aa0a24738414d838205344a48217127201ac49f8157128a1754314894b0356103c3ac894d0e2e01642de88250b0e124c3e689410a0e35fc3c086470822122435f86c7075239920abc1c112961d644a6814d035617dc09f87cd1b6e2f6c2de83990fd210443758781103618646cb406b842e24e40e0894b0eb2253438b81ed126204ac181814d129206ac27180e7001e251411386ad156e055c0fa834300d5089e0d581c103da24c40958303042e24e4073814d1292003c4a2894b0bee089c5428759129a24d445b84e30f021c5c02c86210c5a1894543822903ea299c5ee879d108628e433a8862845323142ca859d0d7e223c6cb881a844f138c3e3881f112630a46c38cbb18fd085e4a581ed126204ac0d588b7042e24fc0ea8e251281085e4a58c1d09521af435d86b71c0a1e046cb8311128e206c12a839a841712a417e41ed92961ba43c081db932a24420eac53f1c1507061e789108357252c33281c10e263aac4a5866503821c4c2e281ab025617dc2c389450c5215743878aaf0d9a1b9c086893112821c5c3268bfd06ee30f46298857080a14045248a5d0a9d07060d5894b093a24e433281c10272173c24c894106ee128c49f8433025622dc2fb89cd1a2a1c5c326810b194228d460380e70606143c3cd8211085507060d589450c52252c24c8941094624fc219849d127219940958afd0cd906ae4a4894b0d4a24420abc64d0e2e1ccc449889b150a1efc6be8e011282348c49c415394c214da095c12b11e105363b0894a8257252c0a6812b129905360a9894b029a17dc4a286010bfa23742e2815703b21994194415981e624420abc9490c9a1b5c49c840f17b61b9c2508629001e1c5c49f8c231afd05364a5814d02a6055c00389310dbe04ac4a6871702b224fc77484ad1b6e1f343b0894102aa252428380670c5219342e38d7f080a0eb20acc12b129a15c42718159129217ec3b0893918be33144a084330a0e2bac229415989c61c5c00786291c9e24e4399820d00ce2264120884f19c504ae3ac812a82af25140a9894b1d6e25040a68157021a141c0ac8b431dd224e45ed893f1bfe0ac42718bad10822c420acceb712820434283838502aa1c1433b8067186a24fc1d6834309c610cc2028d6282af054c4a58eb7029a2fb455581558ec21d645ed894c82a7252c0a98945027205543b083fe82ab1d6409c41539296054c465893882a7252c16f893f0b0e053400783c9129105362a5894a82571b8c5558945168624e4523893f0eaa1c3c4a4800f0965048600388f0823f031c085843e81b30c6472c409b8fb2036404d411b864a0c9c29686f0822f17e470840d984360c941e3892c8137030c3c0808585862174036c623133d004e57c832d0256076c0d580090026082c11d812100d1017e04284d680731c94161831106262a9c01c403b85322d9a01cc8e30dde1d4c5a887211789004602e85b4800f00ec0038233042e054c19240078022001c08f8af8800f00444be808b04861714061800700be1b4401d809b0236045c01c806d01b2036c01a885b0df210cc4418a3118610366036809b0236045c01d8163039a0364103883e81b3026c0b181cd0186001c01c801100be00ec0fa814d104220d406c8922829b026c0b181b70076046c08b806d0d16030c003803900be0e14008897d0116090c2e286d10dee0d941d384050df2222c4238b3a80db00e404d805f070a00444be808b0486001c226803b001607ac0f681ff029a17fc0aa806d13da2fcc14883db077e0dcc21783a682ab00444be808b0076001c04d811b022e11345b08ca8829b00ec0ff81eb0186001c01c809b0236040c008897d0116090c2e2805f0da21bdc0fa8365106a053434786f91102220c5d68a3115ce053c0b180db02aa323c3a38c3282ab27ac5f389b2829f0a440f4414d802225f40458243007607fc02f80c30dee10941b240d992361dcc617403983b200e204dc155007300444be88e0802300ec10d81e905a1001e003803b0022089c4c4401195de29a2003c05f007608d400880070bfe0e1401c814d09562b2c04d83a701b2053c0ea8324829f10bc14383df188220da06cc05f000e0e1425583a71596076420d80d90a92310441b830d06423b3204dcacb0bf200ec11a85c506861a2c1e281eb0186017c01d81f5064a075404d831115e625ea0a6c011000e)) (q (ReplayFast.packedGroup 6 0x22dc009893100d61b54096894103b625242ec81590df222045d68a3f11062b9c087862911121efc5248131126a050c2078c891b121a0413d80550c5217643c781df1ac2139405240558c5201ac2ec801312621b5437c88890f7e103c340893511062924644827b1b12050c1a380550abe196c052c3b710d101561a3834d0c5201ac2ec801312621b5437c88890f7e103c3408c8904f6222c423880111022eb451e88b700aa02946f08ba5033204440de40a580d6004c49886d5126a22dc237822f014a14f4397823585720ab2117c509198e0e7438c8e8a833301ac00989310daa22dc6f08475174a1acc0cc830505dd0156207868104f60e4c53d80550f060e5c0888968821f157438683771dae083c2b18343069a11ac2b784a708ee31cc0878480845b168c33042298c42163c2c685e90d01089e2e1841083bf160c6b0855d0cb5076e09681d7928206be009893100d6044c48881df129904b624a844102b21192089c2271221009603580251222039c47880db126607340c1891881c31cbc3ca40778e321c6c1b6402580d6004c49886d5004a01dc2718d5b11062d2a03bc013126624440e9811300ee253425287250656365c34a808b025a14745aa4077822623c4012806b01c2252400989310daa0c1437e88831ab61cbc2738a31012e22243df8a49111a1dfc3e78881150a2eb451e8935116e05446d7831b08560b940818941035e02a44b98a7b00ee2f5a054c68301521a020d7c06b002624c436a85d90b9a174c49c8945092e186a0a8c30505721b5415083e0822701ac0098931060a03844a486d50dfa22343e78c2903ea00944418d5b0e5e139c518809711121efc5248ae711022a1451e891103a60ae41e784a5129a044c0a8838118d905460098931057201ac18281f502261b5449a88b7128a054449c81d703b6254c18e81ae83b70784035801312621b5449a88b705ce0f8456e810f1425075e17682f1034206be19282930d121a0c209897282a317e40338151100e0902089c06b002624c436a85d90b9a24e445c880702a1038603f838880ef02946aa4051832a063c0b789a9180201dc68b4025835e18b4312806b0c52014400989310daa24d445b812f0dfa08a444088830b9a28f4518809706da1e5c15c8a4f0e6232dc22c80e1004a044c10782fe835f252402888f1122207341aa415f8582379a0a6c949129a2b4450c412f802624c4182806a80a301ac0098931025e01440eb8096825f004c498806b060e188436a86050c4a1c64303812f12920d0c0af894d029a1bf45648d86829b25243ae8013126201ac18386d5029a28c444186ff0b8a06ba0a6c75d15ba11644a084d90299057e009893100d60c1c36a8b991102220c5428a310e76115c22c8d871266140421884d90ebe24440e98ceb0aaa107c4d4405180a22524568815f0ebe1b4c488415f83b624d402883f700d6004c498830702be2e644418a31111a1f3c6c3858118510146035801312620c1c0af8b991116211c4408a850e2e24d40ed83e5107a0ed436a88b70c5208a43488d2106360c741fd80511ade1442028c307173222343bf813100a2042c0cd842a82bf01ac4a6815f1292004c49883070c5208a42e686d50dfa220c518888d0f9e220451f8a3d126a076c1db87e3116e2c2439880df08aa1164357802514360bfc1078ad50f6908a6035801312621b5437e8883146222343e789450c42168c584873103ea1cfa0afc1db126a0db4310867305620fdc0af85b90ccd057e035801312620c1c158898d0eba057c2ff844f1271057e2ae806b002624c436a83070dfe22343bf8881147e2eb415887f70d2e1a7c32385a9089e004c498806b060e24e41bc842102be300a0edc013126201ac09081d794620eba0d7c1af12721084568869e835f17144a48013126201ac18386d517a22b44333412f802624c4035812f144a0eba0a6c6ed0a3208a43b28427083e25e44d4412f8c4e251431289490c4201ac009893119662c22090c4e71a6501fe0e989108027004c163807f0d6e0be417d81af01a20c3c4994013922201fc36186b705f20bec0908013089a053409741af8c3a3652097c325000e06bc04580fd005e347a090c21b078e244203fc91112660b0c097807f12be04bc1618323078e0a2c3d5407f864e0ca414283c6802701fc4a4822d129a04840358059045e001c56888b1046a24e42e887011102222c5d68a3f1002076c4a0837703ae1dcc67885710ebe083400941db8dea076a11acad1129222c400388f10c42016403585ff046e3014440888b12222a14423823512821bd44ca8932846f1d7c34e42358c421c5c6be85070c8e181c32b8699080a14dc29d83d909ba06ec3d68d4a83af01ac49a83770c12075c1fb850d1cdd08be03f893f045e24cc4888237046a251211bc06b0b920aa2117c22d129a1c5c035807f1292048402c893f116e2e0c440888315ce292449989110e660b0c68284d907a608bc32989950d721aec35b86f5025e365c4a08237128a1e842ae81f903ee0b342c182ad07aa107211bc23711b6206a11bc25903d634344d486390b3508be0358121170624cc4888881147e08bc11ac2c312922b442f9899506aa0e6c09f8ea90d721adc4cf817b04ae190c40d422f858601644a28ad1132a085c35b87aa80ff08b44a6812100d6016411a88811112) (q (ReplayFast.packedGroup 6 0x24c404a8143129a2444499891f004a24fc03e85f902aa04fc40d40a780d602bc4a08013126202540a1894d122224cc48f8025127e06bc4a485cd0ba6251403e85ec812b009449f80af032602540ae894502c624442798708812b01ac00989310daa067404a894d0df2220c573888d0efe22045d68a3d004a24fc0c980af128224d445b8305035e24444a4805111e21d9c085831d0636029c215894501b60fca04ac025127e064c2528181012a244404586d2833b009449f84f3122102be0ce8491015d06760578911126611040ce8d051c0a36e44d487271b2e0c4412c881a833b0b241658e051035066e66c87410a5e1a0208ec1b9063a04720ccc1b10a4d060637885530ab214741a841638b8a01ac2e685d1070a252449c835f03260d720aec57100d617142e985c90bae252449c875f056210840c9869d0cbe19142a381e482b311042478464828317cc5c6413d8c1a35b2099ca3d05721ed449b81a1073a0d643de876b1466079a08ec107033a142c0d340af804a24fa03ec1ff0355014603e81cd01e601440ae811d11c101f60e680f300a205740b180131972063c0c6832509ee02bc03e4051839a004c498806b0956129c24a893900a2136427784f713520c140358013126225040a1894d0e421b5437e888b1112211c3df893303020c944a48293128e103c2ec86870d7a054a03ec02700f904b60d88684822724440dc81bb00d6004c49886d50bae1be444487bf116e24cc03b894d03022524314840f1912043e340827b099901de45b893500d6004c4988025127e04b415c83070daa1bf444687cf117a175c4458847110629244408a85147a050c38b810f1d961ccc01e86290c5e25244cd85dd0a6e14e46b38c711b7e0ec41ce811310d61dac03b8707041e1ed2087c6fd11062b9c44084dd0e62043a096c5d705720c1c36a86fd11062924446877f11022a1451e800301ba2944082815b028a254c56f827d0762021c1fe87b90e2e08542ae82ad087a04ac272853107f2194c6df412b9d961ccc31783b282270ae418386d5101222343e788bd0bae014c09e83c2821f1c5c51684e509aa0ab42c286a70f2101de0098931057201ac18386d5101222343e788bd1116211c4418ae70efe220454285d7089a24d445b8105021e04cc095876f000a0b4c03b8113129a359c28284d5095d04ae0098931057201ac36a88b703ee15842c281130c4e1cb4398894d133614e2087c0131262041415c806b060e22f436a8935116e2c240a5811303ee28cc299894d05a601dc6b340b980a60b4a052c7b706b101fe009893100d6014447883070daa01544a28809110601fc4a48629126622243df8ae7111a1dfc4408bad147a175c2268935116e2444052894102160a843da827d014e253439284a50da63b5414985c319f1029e0858629060e1b54516831d08560b5c68d85850b160fd435782e0814b24440e98013126201ac02888f1060e1b5402a8945101201fc4a48629126622243df85d7070e1104247810f1352029c05285510a362382052c3e30a8602940c840a783a61564202868905261b4a03fc051070e1d7c49981d70026043c24789a9083e01fc2ac405592662444053894d0e4a015405c84410dda11a407b80ef103604462b582c90d9502e6053894d00aa004c498806b00a223c418383870daa1bdc4a080b908c611a425e80f701de206c3d78bd11102129476a40b988621aec035801312622504085838719920c1c36a86fd110228f45d687b508ee08341bb8140814f0154009893100d6014447883070daa24445cc8881147a2eb405c82131282042c0888c87130e11a4218847706ee1aec21886c5002624c44a0810b0e6a01ac18387b5041a0c441f880a7116904460098931021601ac1838b99111a1dfc45b80db033605140a3805305420c6c0df40b9802624c4035805111e20c1c02a8b9911121efc44687cf1222050c4a084411bb211a406d80f701de206c088856b059235142cc8621017226a431c89491c02168a05cc4410e5202e423d86ca8223004c6e2893080ab343402a86bd12663414488410f8886123c28a823914f22c8a052ca79047101561b5844300aa24cc73e86cb0ad6292c40d405586e224ca028c06b002624c436a812d1282076c4a485d90df20564445880100aa02942538143081e2534028834306d6116c1c783770732170c2e0834112650146087806b025a25040098931014a129c0a1894d00aa05644c384690d7611142218933122207340958050821f01ac0968941002624c405284a7028625340ed8949081e015436a85d90df2222c4008159070e33242b487210222261c23486bb021e24cc4d589a318f21d4c0d8840682230d0c1c783770459043e49982591355029602a806b002624c436a81db1292176437c88890f7e222c4008159070e04b466489411cda2d042358ca514c61194572834310361aec68680a50286103c4a6838f06ee177c350822903dd029640d81591b4224cc48881d9016e09642a889ab132214aa02ac06b002624c436a81db1292176437c88890f7e220c5738881150a28fc5d68a3d02b20e1c0968cc9128224d445b89450c52043c02a84a708d60d0c76b8d610d621aa405286470d021014204841310f625342f081c70aa21d142ac40a5894e2d04035801312621b5423286bb060a12ec0ec8b2c80ab) (ReplayFast.packedGroup 6 0x96600b82588347068c289402f805e03e209bc9231166245c09b436998f61a62127c24f01250d960fa827286bb22bc00388ba85670c24159809a86af1b541838a4486a31b944ee434d83760fea18cc319142d023e1f383eb08c5004e04780128403080400940118022004a09fc13f002500ee01d801282cf059c009434b920a004a0c5c18b00250d1e472801286831e8c009428d851a004a19ec5cb00250cc63d98012863f193c009431988ba004a18bc7fd00250c563c28012861b1f4400942ff8f4e004a17ecb1700250bde245801285eb2e2400942f1862a004a176ccef002502d605a801285cb325400942e18cfa004a16acbf100250b463858012853b0a7400942cf949a004a163ce4700250b166cc8012854b0a9400942c198a2004a15fce0300250abe405801285571e9400942a79752004a151c85500250a8663b8012853f209c009429b991a004a14ccb33002501c6038801280df01bc009424f849e004a133c26700250986130801284a7094c009428b8c6e004a132c265002501d603a801284a3094400942878546004a137c26f002501e603c801280e701cc00942858c7e004a135c26b002509ce139801284ff18d400942098c7a004a101c203002507f60fe80128097082400940199256006c103890b003228340db81d30246012c4f1412380b20c2437e888b108e220c518888d0efe039c27a84e317ae007c1c6404b809625fa00dcb7f0025006613f892b050a0f3c091801b00310a1637b8d8f0f0224ac025c01315a2012c192427f9256242c103ce230025048e56880130dee1e040b583150649006e073866509c6048c00d827f1126227c44c889d175a1dfc41188471ad611644f783431c4a26e41a48a010bee081c2cc8e630d8e11f4541838d036e2b44192427f8e2e1ccc31082bf002509ee18287a084d31254134424d849a004a134c4411bb2298c4ac833a84af09fc140893682af0694756411984d2004a033c5bf02320dfc033856d02ae2e3c18b40918d9e19342e681868033024400c40af8216095c29e8095107620e427284e3023e02ba138cd8909ca2eea131c8ef0216248a12ccb190025095e59b853a84ab0c4c18888e303332ddc0cc87528487157432686db1102222451f8a850f7e37cc50d809906f21fe43fb87c50a061a043418415052909060c98a16847318ec009423794da004a116c22d0d1108be31485d3081e079c116c27b0d0108163688a28830f061c37c408f8bf20814722404b811e012c1e38315110a09340b5817d05361a2c4c384690d820c42100c183144e272c31087ca802f080400940158e4a2142006c017001a005419e420d8aba349c69041c7840a004a094c4e3089a1c5c02c88ef0252071c481843300260f3c1028761121619ec411845508a60b3c1a186b50ab6304a0e3c9010252348c2f788fb1216071c43281bd837a004a094c1290dd2265409a4129920e1e7c487871709c6083448586290e662274423801305462c4448186e7025108363b088708253241c60d8e25121623ec0078901092604a40ffc8dd1b6d07be143832109f1079e2ec8a7d18c632220f2c3b30fca0c7a0acc88b108e220c5248881150a137433a8d88814313946ab409f881e0ed41fc87f506fa1d0c1c980a10042027c0ae8b3b022502f62b8848f08822a144028d210dea31042808159017a08e41ee8cfd0aa103964418a3101be19344408a85013222243df888b108e28fc2b185a91b1616bc35486af0aca09f401e845508a6334c072868107ae13a20efcd670bba0e720edc34b0025075e4268012838f188452d8012837f184420841bd8bee0a8c3d98205048a00b439541b18c42098c00941af89c61cca0d5c7591549069e392874a83430ddc40088e90dba38c4085820f042217c20aec629191105561558012829b21b43738441100905062ee8d670b7504fe36486c1088e11241888d990772094c1b4800c827b1934054412f86120c1447780071225044e199863106ad02be09e83b4812b025429e40998a0a372a04ac4c30a7501fe21a84e880fb0a0469c407783fe0552035c9dd0132256a02ac3450b6e2432028c469022611aa012c09b12cd004e04a8939004a24fc03b806b025e004c49886d500fe1bf444487bf1116211c4408a3f1266244402888f1116e015426c84f709de275c4d4815d0ad20dac05789490bb22fec0dc81bb00fa04fc2cd85a30c4232245388a57099902be03b8025127e24cc488805509ee13bc4d4815d06d6050203bc07f1222025449c8025127e01444788945015e01dc0a6405580fe24cc48880951272009449f805100d61bdc02a815d01ee0dac58f84690227110425e40af812a24e403f840f00d61764012893f025e004c49886d50dfa22243df888314922b9c446877f0f9e0ae4488805111e222dc4a288bd0c52044c6448d890d02058c13d815b0296014c266407f9222025449c8025127e13cc499807f015e057639389111b2e029c40d40af8e4e13cc0e980f7031e065467f81690066024c4c38256814f1c9c1648eb8812b01ac04a80af1282004c4988143004a24fc36a88b705720c140d786fd12222524440888d1106014451e87cf0efe2b9c52488f10ece042c3da827d014e05744a288bd0c5236240cec1630303056c0a28271028d058e16b80dd1da6161427284d482bb01ac05789410026))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c234892b001624b40078b8b11022a1401a85ed011224bc3ed86b90d8e095207ac01512421b14221844504b220fc1a582850516335a076ca2d125e24544cf830f0ea6099447185ec81131c5c0444017802a2484255835f01ea03b441f8915002e096412882b5063103ee00a892101860e64136813b10ea335a072c1fb029101ce1658311062609340ba817101260aac045807304e5030e2b380c281b308e437040c3805a244a04bc4411389004e1438012810f1c9425286f10e9a030c196401581b20054040c8ef03b2006a00ac0d9001624b40408087125e1c5c0078b8b110629246ac88890f7e28c4446877f0f9e22045428a3d002a245c45980e7012e2454154891302a22c2400d831b063a07d414381b70de2052c10e824d009e0a44135823f0c8e18842e280a881b3002c04380810ce614b41604087801624b40408015010e23bc18480e71716220c5188a4901b2138c6c38c151ab60d0c4938621063d0366005892d010e23bc48a8725002a170c252874d0d2a1404491824b0552244a043c015003607a448a82870bc2021a06bc7190c4a0622061c51d0115020604088ef006224aa040c00b125a24ac1588081017f37dc091408d8bca021e126865c810311fc4954057849a024a016c00b125a170c2df892f0146248a00ac00b125a003c5c5888b108e1b4448b88b3003606dc00a88ef005a1c5c02b86f109c6048c29c8bfb144e173420580e50c4a0e8a02bc02d001624b400d801511de039c0078b8b111a1dfc0db814502060a1c48a88890f7e1f3c4598275049a2bec4898b09020e07d41358621001224ac2e6813c805b002c496801b002a23bc073800f171622343bf81b7028a24544458847110628c44408a3f122e24bc392802d094a1bc434a829b04c6244a016c0e7012e1b4427181231c1614e45fd85cd081602040d14015836e0a1c48a800f001624b40ec81e9064e138c1268015125e1c9450c89ab058a24ac16585cd19a230e441f89271522246a00ac00b0e6a00c4296400f801604bc496400b80160a1c12f400b805a246c00586a31256245449386f70c52003c49080151226030c374871d0586015c49782311546380202bc6e90d461d640d581a711c6036200ac02d1236002c49386a31256003c49085d5122a015c497810d0eb2005470d866d154a069c28088ef0aba3a944914057805a246c00589270d4624ac00789210c521bdc38b805711de28dc16f867f029a380202bc2db00161a8c495802d1236249c007892100b2245448b88b3026202ac1438057124607fc73840578e2e18a42ea840f08da350c2838e79199216f42c381251afe0c7432380fb0ce2104404e821d0d7e1b1c046402d8c0200b42de871d0416244c4908e251ad22fbc497813711dd00b6351892b0016249c3148601070e29946b4892f0e2e193402b8d7d052622944548ae70f6239345218c808017071c01685f70cca1dc43368aab1a262ab435c84a318263334005888e805b021c016866b01ae06f2016c5f7038e021c4908915050e091415f805909c635a449786a312561c5c32680bf19da035c48d8161081e219455486210362140417b8a87005a20fc3818a9e81af17dc0e3808712420a1c1228d69125e1c5c1c380130742299447782f70c4235d205fc6bd0d6e1ba42608310810f17dc6b481c70d4636dc3e6802302c2165c60e40238b7a0e643358139004606fc33140578e2e2db200fc2cd05ae24ac01888ef06122e644458847111a1dfc4408a8515021c5c459891500b2048c0a2814b003e015c48d8a5300a602fc04384dd17bd02fe38b81430a0e0dcc71f4087820622cc48b8923010e0ab405f81051d7a011a05fc1e309aa1da2043c0c70f221e343cc87c50eea0ec41f28115052e091c0f0831b0caa0a0a02bc2d7125600c44778309173222343bf814b009e07d40aa85ff048900de1848b8b1116211c4008883149222343bf87cf11022a1451f862f0c4e1cb439886291166245c02c803d004e0af406e82d90aee15f42c082ad087610f4063812b076a05140a387870fea077c0dd853300ae2eec1c7837d0cae01f439e4027950a016401e8309004e1c7c28280990502077c2ee80870ed6134c4348133041e1962013c36d057601641848b991116211c4408a85007a0ed40ef80370f92266a004c91504fe082466b8729058a00241ca80be80130024339814f008e0d5448a827f0412335c3948239124e1a8c496803111de0c2410180d70de209341768311061e00bc01980270d7a1b2426584691b822484014844f0146246c49184970395035e13f820919ae19cc351892d006223bc1aa81b7024624842218173038a06b406b41c5922a267c13f820919ae1ca431086a3125a00c4477830909ae242426c8a2d005105ce01883550352035e0ee815501ad053e48a827f0412335c39482c502aa2eac0b9829b072a024c06bc3270d260a92018c3550d4624b448a81550ce607640f481c5049a0c3c01881770596034415580d713560c4414e8209005204b435b83e305f6011c0a18923197a123424f82890bca053c2d98698806324540f4824d061e0764351892d02aa19cc02c84d10e52132c0ba876505360b141908029008e1c5c1828143124609a44908a270c4209bc018826a85e305541aa81cd061a23d413f82091a760bc2186c1cd061a23d21b9cd6709a5) (ReplayFast.packedGroup 6 0x1dfc4408a3d002a248445989590066248c13184bd01460d5c3da836104fa261c06d818080671b2400a892112b2002c496800912561b0c143800f1716222c4238491123600cc66b842909ae148428080931bc201bc0db89a68067002c49680091256005c49385d3001e2e2c44487bf111a1dfc00a892111660d9c4c380db02b6351c01b402f801600244958017122a00b4489830f04a60a1c49689270ba6003c5c588890f7e222c423880111062924573888d0f9e220451e80151242245c45989a3062624bc36087150e52028c66b89230c520adc1e6807b09b22f1c48d802f0066362408e80a90073192c04f4033891e084c4b6808f18c20d92017c00b125a028c49180091256005c493800f1716220400a8921011202f2016c30f049a0a1c16189a30235007e0988009122a002c00f82a90586188c143821b023639640688038803f04c40048017122a0054490801f0d920b2c164830b107e00b4143820304d60464320802f006605dc233898703521514195402d922a0b24165883f061600544908287040609ac08c83ef005e00cc4c384cb09f9007e489891500b2007c35b802d06220934040800b125a00244958017124e174c0078b8b110228fc016855d14360ae4098888314922b9c446877f116618a46c48089125e1bb44918263033a0d5a044c00b125a00244958017124e174c0078b8b11121efc48b80a31c02090a040c0091256005c143800b125a249c2e9800f1716220451f855d143622243df88b30de20204314892f0d22193418e80a8803f04c453c8913003e00244958017122a249c005892d001e2e2c4418ae7110228fc00a8921050e022449780a3124611042478487151e13445538375055603346f984f10bce11ac1a18c6107ce0d9475d4089801212944608088803f244c004892b002e002c49689270ba6003c5c588890f7e220c5248ae7110228f4459801f125e18a46c4807b0122058c0ad4091801224ac00b89151356094c126800b125a249c3928629001e2e2c4418a491b12174c44487bf15ce245c45980a90c8e06643a98b770a4a2a9c66b809301820f3404e859280f7095c341827704f224da01bc5d3045e13340ae401f826229e448980091256005c005892d124e174c0078b8b11121efc4458801110228f44468015124222cc39a80a3023a04b44918441091a121c1ba84911236103c474862913321334344400982aa01ec48a801f122611fc1548007053e0d540428943043607741c180ad01760024139822b0d31007e0aa807b125e1c5c005892d0d9e19cc00b8927001e2e2c4418a4915ce22343e78881150a005449089171166028c15c89230882024401888ef117a047405884911236175c00480370e6636240b184d9161207d40fb801f04e606ec2988c6118e211a41fd82cf1be203e2058c00b125a003c5c588810122223403d892f006223bc08e8017124e1f3c15c88bd002a2484051892308821c5c367888314922a1448b88b3016200dc0dd87331b121364298895908ca359c07c835904e203042af8dea8163002c496800f17162204048888d00f624bc08e8017124e1f3c15c88bd002a2484051892308821c5c3398883149200dc00f87331c2630a2048c0151242002c496807b125e028c491844102aa245400b800f171622343e7875f091e0e243788009049a1a7413581f5039e310a03dc75d058100d61a188890f7e222c4008cf70451005e02c8035002e24ac3af81550472071c146807a810312941964017922a016401a80170c4202040e3828704d6093437882fc8103005c310800b0ce6016401a84a5038e0a1c135824d0235005e005892d0122173402c8035001e2e2c44487bf11022a144598017094a020200bc00b125a02442e68059001e2e2c44487bf11022a144598017010324bc38b81f0802f002c49680910ce6016401a800f0e4a1a5450589231226005c48d80c90101005e48980151242002c496800f171622343bf835f032603d423380db002e0bf447782630801024648a80b1002a248404886c9088a03d41a08b448123024449787170732030c02c8035001624b400a8921001e2e2c4418a4902221b2c16182cb122620fc051834b06d6248c3108a5d042502c604883990186016401a801512421b0c36089150e4e1ca473e80fb19ae13c410982411992168c37540918186016401a891501131294392876d010d00d61438089047202c401a891b001624b4044823912561764310800f171622243df840f0d02191c0f381c7002a24540b3828519ae220c5248d890ae2222c42388011166271c4918cc90122168c1cc82268123103c340822d0c9203146d5802114f6044c26684e514d6294a044c915050e071c00a892101120cf4139826b049a024403d88e301621c940398109107e0fb427e84c50efa1d4a058c00b0c5501ee143827305c217cc03d82370b2a02c43ae836881230a1c0e3891504d609cc00a8921067a02240b38035059e20fc17182cb019a032c4d1859f012224ac17085f300f602c434c4091925e1c5c144800b125a19cc04881610a02267c24640899a8a09441648e7d062100d60e380151242045c005892d001e0054490862104720a141458cd7006a136426284cb099203b201ac015124201dc00a892106be03d423482850516335c11c89150e5200d4067883e806b005449082f31246)) (q (ReplayFast.packedGroup 6 0x5ac18740ed8612016437e8883149218a46c485d3111a1f3c6e880e302d102be18480590dfa220c52486291b122b9c2e98e0711121efc4458847111a1dfc3e78881147a253c74f807b117a05a40fb80af05ae056a057ca3d015203b40dd841514f602bc0a440ed85a603b2091c0f710cd02263c080cf003605ec0ba808b01260404193824d0596048c187808910cd04b60968424801b00340168901050e23d4097c325017705ec0ba80ba801b015c086812f001a0b040968cd10031003602b85c50b9203ac0068354825f0b04091802d1219025616b8145020a0b4c3b78017082a025428140ff82f60692006c12f025a05ec07f800c832f001c4ad405b8212044402d40ed87fa03b41ce4195804a01540cf8c2882ff007c3554067930a019c4c9416980b21bf44418ae7111a1f3c0b18dd0821f043c344414d85f22fa457c413d91ce27c44b3819713c903ae0758056821b04f40e441018346067404940f1822232c2075c5d30031038602c82cd01c102ee05d8092819f0424162400d9b7a003202dc2c31b6a069c0ba805a811305ac044400980120c4c1f6807506e213e202bc97b0582015c191817502f6033c049405780ae03c40e180ea81e3015c16287290e4e308403c8173036605fa075c057035603ac0e2817d014e05bc61040eb80ae06ac0518c2104a606cc18740cf849a0c3c0b0816b010e0a8441940bb82120b14126819d061e0b2c0b8816b02ee261c345811880af002c4ef8057019e02ec05e897a819f002c02b89df14061a8c50082c101d6241c055878100360c8c0ba817b01260934187816b0232033c137406f80e202b4004816f02c213e4151806f020103ae4bd800b00ba0c940458169061e0944130800902fe03c407581ee820309440f740cf8c4207d4356405793be0404501818312f6002c0808a0313be138c02c8109019e241c5a783090f9206540fa862100360a1c0ba817b00ae09aa067c2c500ba033c0d4410192f604340918109029a072c0bd8101064d072e09183288017002c00d41c58352070e07780f7106506260b48188819f033c0788832835305f40568161035106fe30986110de506ce0b488e0836305bc0bf8267061d06b638b84dd0a0a05020d5c17300f202b20d4c0751065069e1898169012506960ba8092834704240c5419d821206720c5c169062505064408a851116211c01e8140801b046c097800d034501be03783eb07be2f3c139404b80960a140c541a3825e04b40a6419d849a0c42036c2c3043601b46da419988020c920cbc4330a7e35ca0cacdcf0df9064e45683051a1506462e489ff16f5003608d86bf022e0454006841082a71b3c57086fc812f025c0a9801c81770c2418280bb120d063e02e832e831b0ac4458418982fe09841874187894e007c00a8464804318a439980a11b12171c2ae8681082a14d40c3879b1096312c2c182d70042052a0c3c5c70d06157402c8a3d147e01ec7258295041e1f0c3de8249076900ce3268893113628fc54287bf143634840198cf281f32a145d680590216141c07c84750c8e353207ccbad147a042c2838e7901f21ed20c2c4a9088224946bb41538366054a0c0c109062500260c6800882ff0644004417d831e00220bdc1c3001101c6038800880eb01d400440f181e2002207bc0f7001105de0bd800882eb074400440eb81d60022077c0ef001101e603c800882e713dc004416f82de00220b8c17f001105b60c2800882d305a4004416b82fa00220b3c16d001105860b5800882bb1cd429641538e6a14a20a8c7350705053e39a866e80531d4c014414d8e9600a209ec4a5005104ee29180288273147c01441378a4a00a2099c5e1005104be1e08028825b1d7401441238eb200a208dc5c30051045e3918028822b1c8401441138dda00a2088c6ef005104263928028820700f40ef40fb8dae083207cc2e90f8103d62ae840c81e71b3c0c340ed85d6390206dc3330c65008e2ed80228043008430140d18e52112a059c007016503363518da2819707ac12d40c9838e304a062c5170051030e48686a31215010e4d286a31341010602080430f6a22ea033c4ab00cd02f602c87170402002205dc00712c102c66828008815b0654004403182620bc401840a389de002204fc36303ad02464ee810b12b5023e351808e809b20ac02685bf1991023e159834480571b1c0158cb48113022c1018118810f080c176408184f21a0a03ec05902ae065c6f0405d839a002201bc07d00670694054402f8d460062016c2070011007e0798008802f06ec53d814a802b13cc004400f855e2f32005c1d3001300240058915001e23bc1438347003607640f4852d049a1c944d5830f058a1af41658aa7107e1d4c02e8203051e08ea007c0091256005c005892d124e174c0078b8b11062b9c44687cf002a22f40fc86b10715005600f80091256005c48a800b125a249c2e9800f002a2484143830f133e09341298251005a244c01782cb107e00cc04382a7125e18a405182b7124613641094033801224ac00b8915061e094401782cb107e1b0c005802d1226094c126899f125a249c2e9800f171622243df888b108e220c5248ae7110228f448b88b30066136476586291b1201ec15b8ed3125e0b5c0ad80a919a6054a019c00b125a002449586c9057204c400b8059124e174c0078b8b111a) (ReplayFast.packedGroup 6 0x5ec0ba808b012609340a4826e810b02040be80ad0952058403a8c610c2e0214234401d811e003400e803d001602e448080c30dee0b040ae88f50a9a029c052807c8187002c0068717007a240402b890d01861ba43148c1d11f6350c700890310da124c3a840b9800e023e006801d0dae015c2ae808f005a22bc47980b90dee172402a82870df600dc441890b11ea153457380a700fa05ec0ba8093049a0c3c0b582c6814f0a1c13f872704a6029c135820310e60b2c18840b98016003438b8057115e157448680c3057218a42e380330e6613642a68d771206141c6a180fb11f610c42548464811f00f40168900804b0094005401d803a002c006808f000e02e405ec6f7058206340ae40b98ace003448686a30416087c2c380b30f9a025e23084890752053a047c01d05b600f4047401d807a015c02c80df003a234c457810d0172232451e874e803b037c37b803d00b200b4480805511e61534006800b0286240c143803d1202015c00e88fb0bae347447a803912160bfc03e808d82f605d4046809280fb02f40d580db02f900e644487bf1116211c4008883149222045428a3d001a1c5c00580570c52103c0ac807b014201f401c8680803b002c006801d012e12442b6817b02ea028c5a088ed0eb5038e00680570ba62de206fc00d00b2002c02b80250e2e00b448680c30b7a161c10586291b6e1f3447d89030fd2103c2ea85071afe191c208855b0d8a037c07b80ef10e5037e02b86290016003438b840f15261364234834318c23b5c05685e310a5036e0b78222817b05cc051822281730d741828040807b003438b844d0016015c012803d0d9e20c2055c18901150246056817d00f201d40b0816f115a029c433408f832e2402042c6c10589020665282c5015a11ac0be807502c20cea03fc0ef0245014e16282a10e521c9c03c88ac806f015c00686cf15ae22243df8881150a28fc2e986290e2e15743268691006e348201fc00d180a22343e7805706120ae445e888315ce220454286cf0aba172401f84dd09ca1cc40c881630b0607dc06d87eb0ca604146df8531178500fe15c800d0e2e015c3678c05110215741568883149228fc51e8309145a3b2c31781ad02820db41d1811f040a1ce4177403d804a00c400c8155003602fc01e88f302f605d447a806d012500f60068305017a23d2012c02d004a00bc01e803f12b6014c03f82a912e901fe02b85d500b218a4006864d1c0221b44ba8a3f042e0212029c6e9007a0a1c4d8860100a6087c0ce4053807a26c402c8057001a1c5c2e3864d1c4a27746be88a90f62085c0428974807f0094017800d005a00f448080ab131e234c02b8629050e1c5c01f85d5081e003c2c3812509ba139402980e301ba135403f864b06da28cc2c2884b01f237aa03fc6290d0221bc16b8d0680a7234c02b800d131e049427284dd0baa01fc23680810ca2192c1d983b50fea0df402983fb076206e40838aa080a7014c0dd8ce511d1020620780570baa0ae402c8629001a1c5c6bf86810a6221b443b8a850f9e1dfc39e88bd185205140a5831b03ee02e2007c40f00ae175415c80590c52003438b855d0c9a38040198d7f10da21dc43787331b12142c51f82ad0efe2b9c2988a1b18960b5c007403f85b60094017800d005a00f448080ab050e26c4300803f1c4a02444ee807f1cf2141c07c80e3063a0c6c3cd8841064a12140db80e480ff0b6c006809113ba03e43cd8198807f26c415c802f001a02ac4c788d300b2015c31487170aba171c3268033004221b454282ad1afa10c41a8403d80b2015c314800d0e2e04a40d780ab01ce224c44f889911361ab455b8861150a1dfc42787bf0afe0ccc1a78435086e00fc51c801719b2164c040873c804b003438b802d00ae2794012809b09c61b6c03f8629035e224c44e8a85108e00f44f2890d0c5206bc44e88471ade138c44c882301be226c3df884f112628f447389a5033e0ae402a84e109b6068c03d859280ff0064016890d004a279447389a500ae067c04780e9069201fa074c9e509c6015c016890d004a0ae4074800d11ce269438b819f0db6026c55b8d870c4e18bc40f88290f9e04740ca81f70aee34c4085407f89c6015c15c80e9001a1b6c38b807f03ee16042bc81af1ab6224c44f88990fa61e7442188a502be0474411838d14661dac0dd835907f6230a03fc00d0db6138c38b80570d5a2f7431385750fa6229403f831b118501fe2718057057203a400686db0e2e0d3c0d281f70b0206bc44982ad02be01fa0d2c4e30e2e299c5ee879d1086229451c85ba8347068c55b8d870afa100a0d1c57f0af61ab20cec7df05f105fe0498165849a0c3a0adc673025f05741a3403180620062087c6f3037e1d6c147814e821b01740bf410b87ca13a43d4816517f103ae0638bc2814b01b407f409594a2041410a8adf0149007604b8095003902be18d81fa812b028c268817c811306e40dd8535021d003e0a5814500a6042c08283a50f1900360068057021a022409680eb025a04c400c8095022202bc08482c3175604040ba800e815f0c2402c86fd111a1dfc45f801b01da06dc0bd817503ea024c52c8a1f0075025618480590dfa220c573812d003218a47038cd111121efc4458847111a1dfc4408a3d008202bc07681f903ee0a1c097832512b606dc03d80948293))) (q (q (ReplayFast.packedGroup 6 0x1fc19d8117058a09744b7840f006901360668018802b01640ae81e70526063a001c003009a037c00a81fd04060b8c0c340158122005206fc003025e013203fc045010e01fa06dc091012a028402780dd10cd0136063800301b60254050804f050e02bc043804d01ba0cea026c0a1009a0c5c684814e81bb03bc05780a1010e01fc1438095009e028c0b3817d02f605d40348093043a08fa06dc021015d000619f80008097012c000402b8056000204fc09f000103260648000806b00d400040d9992e0002066c0d90001008e0118000818f071c000401380260002061c1bd000103066b88000817b0c7c00040b9867a000205bc2d5000102be1988000815b04fc000407780ee0002053c3d1000102963ed80008143168c00040978fce000204ac399000102462f68000811b0964000408785ca0002042c2e100010206666800080ff34340004067961e000202fc4ff0001015e0ed8000809f2e6c000404985320002023c28b000101162cc800080870a14000403f86d6000201ec595000100e62cd8000806f167400040338ad20002017c2390001009e2f98000804b0d6c000402186be000200fc5f9000100762fa8000802f08cc000401583b2129c00f801502fa298c0408179016e1542006c117018a13ac221805e80070b44000c00d00ae000419a8017134a010c016801d0c52000c2e38df31482381a001c057007a263c19c8333066a002c001820b10fa261200ec9510572015c02c88f7001a00f44c7833906660cdc19a8ce70e2e18a442588930f2a1ccc2c18ed7105a13642e38985143a06144c940178002005c003800f12d5005e00687170d9e015c0008339066e0cd44a880170b920074703884b15ce28fc15688830b5a0b745c1401d80ae00043108629003225ac0478354802f254400686cf06720cdc00b82351101005e006800b02861b3c02b803d131e1d2468e806711ed0016192817b02990006000800501360074098800f0269000e10586e90d4600342e287cd0166087c04b4001807a0004002801d0262003c4ba4001800a008402b800d00160074602888314921c5c16d80250e6618bc3108ecb061215743678881147e1724022803700320554445884715ce22343bf87cf150a04c40078017162204ac1b683b512ee1eec3fb810308821bd42808001004e0aec060800301ba0ab416c81c1018e07d41ba814704e612340278075024e0bd455d40018aba00045d081ec804b015c006800b180a0c242ae86cf110228fc2e4804511062b9c446877f150a1c5c26e84e50e621e8407a816303ee038451c802501e631c46b3865303c900860108004804b002c006803d0a0e14c407588fe8043003405e800a802f002c00685050a7206dc00d400f814a006a002c00f001a1c5c00e800b0d9e015c6028309110222344418889147a2a143bf8a490f7e010400280470ba618a40718159014203b416b8a39002e066a002c00d001630144418ae7111a1dfc3e78881147a0c2438b86cf00ae00f40a1811d057222f4002855d0b9200dc01f82ad00421374272873104f6058c0fb88ff020a29445e18adf042214c41fc865301e5008615c800d0e2e015c367800b180a22042ae82ad007a00fc184888d0f9e22f408e888314921dfc51e8a2d1d96009c317810514a210f456f821107f10016005802f000a008426e84e50e62015c2eb8309001a002c602888d0f9e0ae445e8881023a050c3bf8a3d0e2e1b3c01e803303ee0b5c2b982ad11fe04144a98025028900ce02b8309001a002c602888d0f9e0ae445e814311062b9c44086cf007a2c2406e84d51bd6162425787f106a5008602b8309001a301444687cf057222f451680270afa03745844005805e015c184800d0016301444687cf057222f4440811d02861dfc51e86cf007a0084019802709ba1394398816909aa07dc5198004804f015c006800b180a0c244458847110629244408717145a3b2c31780268067002c0068003020a025418d895280430ae400680570612002c602888d0f9e22f4440811d11062b9c3bf8a3d00661374272873102c600840b4403380ae0c24006800b180a22343e782b9117a222c42388831492220451e87170d9e28b4765862f004e06b406e8105076a2f0c1a68952805f015c184800d0016301444687cf057222f4440811d0286220c5248ae70efe28f438b86cf0ba618a40ac80a1007203b416b802183ee0082002c005095d0086183800b001a00840828bc312a600960a381bb015d008601e805709aa1fac2c1400f801e253c1438049064a05ec0ba8093049a0c3c0b58161010e217a007c01d004a0164042800f005e00643c0815500a601fc010817b02ea023c04980cd049a05bc187402182aa0244053827f04a609bc0b6830e801f015c2ae83030b8e003c02087d70089003e006864d00ae171c314855d0606002c38b803d001e00cc399802110da21dc4378a3f150a1dfc5738c8119e6348462582e70a620b5c0a24085804a021401780190f02055417f831500fe0234053c0910356028c4564085804a02b409a808502f605d4049824d061e05dc0b5817102c20c540534085810a02e4055c0ab064902e62de845f0b0e1c42042c5bd00ae18a400e83030016003438b808509b21ccc4498a3d008204942c380f9060230744d940ad850e002c33987930019029e0438616811f) (ReplayFast.packedGroup 5 0x9c00c80030562003c0178085018e09cc01f826b00e21304034823e801f006c008800f000605ec045801d018e02d4260811902d6014409a400f8016004c0078011803e0a1c063823d04360052007c00f13020154007801100060a1c368838709c61bf44408883111628f451f8a31108e354400d80150082253c47a81b704ea075407380bf0a7209746ad84db0242035c6b7815715da020a00bc05b00da03fc194835502b9003e008844d001e0084027829f018222b40478025002e1afc084805f013e023401c815d10ce0cac0b0802a8043003c00f8287018e01140298087115a1ca40b781650006007c1128065047e07cc0308866801f003c02a8011018e0114001801f0da21bf44418a3100ba1ae435f8020802300444f2897512020c24022868d0066136427c84cb006e1b1c1894037818e007c052803d06e2188451681808067011434680330d720086363803700410116063801f0086016201bc16f062500ce063801f010e011401e802500ae2352010c6bf0d8e00cc74a401180ee007c01080c700ce02dc04380370d721afc3638e950146029c02b80f701de2aea001c04b0006030c008404b802216f42c3809501920a1c06387110742091200bc2c305362eac0c581a702c2022c037804b01f9004600b8010809f0b0c058402b81960c3a006c02f0019008e0c180aa8023002c0278023000600444f284e3005607a400d402b818e0a1c08d80a100060254486813d0f02042405c8315015a030406886cb10ce00ac122404f80221c5c00189e509c602e4310802f0e66057444c83471046067c0278d8680bb011401e83430c42138c6488a2680b3009401b401180220054011c11b0266008a027c343015d0136271801b1ab606dc02e80e7187223ea00ac0ff00350046008800301721b3c3108043008e064c53988d480230164310804f00061b3c017801100d61c5c51383050026006400a89548023028414380110099016602783bd0026000c0508287017a00441b7404f80aa013c26c80b90c4228b2027c0b900060154310804f00af05bc0d8805182ea05ec0bf404f8d9e1c5c5138974809b00bc00180950142031c0878080801b015c1f482728007003416f80028047087404b40038006046c00680950142013c063828700fe091411e8443022e018c10e82190d96024c0f4832101aa034c09d81b4801b00342c380c70f9a008a006c017001900d601f80f700a1009e0138018801b031c01a80030122046c04a80a1009e377c03f8219022e110c00684eb018a31641904035818e00d40018781019e036a01ac0c70006016402a86fd009a024408d80950142013c05c80af01ba)) (q (ReplayFast.packedGroup 4 0x173436886ff1106005400c801b050e003c3108047009a240447a80bb0a9a01f200dc8f50212000200cc0030b9a1b4437f8881147a010400d894f0212004c011800112b6010c02380191a15006e001840f050e031c00785cd0da21bfc445880110fe22243df8847110228f433981a1003a25dc089801f0c42010c0238681003623ac3238501022e00a200fc003022609cc135807100f2238c00f8029022a045c475401f827204dc12788ea803b000c20785cd0da20424000862103ce01ec3408647003614040ab8029099a1af404e81008037000c20785cd1bc2022429b4001858a0a1c063827300e601d4000833b00710056007896f050e003c0848013004626c400a8043008e270400cc0a300ad005616280c704e601cc03a8818802300340968018801b0054008844d001e003400c4011801e005400c8011001b0ac400640158ce605741604011801e00440038019004e0ac40598003018e0214024802f01b200fc034815104410046008800f12ea0a1c009800d0ce60574195400d818e0064013800c802300440ad803100230044339815d002a1e04143801306550056339815d00061b5c32680551956220454280990b9a28fc70a8a3d008222243df8dbf0a160bf40db80ff04ea02a43128cd30e62054a009c0c701fe01440b582ec8023) (q (ReplayFast.packedGroup 2 0x2434006800f051204240008013018205bc02b899f09b2028c2638009097e37a409e40058006004400a84511116211c00680170006103c0038111001e0a240638287064a06dc0ba80ff0a7a3784078821b0076136428086c9000a01a42418035097d005e00a8007002e003c4b74015805a004400680550006) (ReplayFast.packedGroup 0 0x1026a0a1c00983248003002c0168005013600144c08003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429777 : (runProg 6 (evenMask 217) (s2429777,get4 s2429777 0) p2429777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h62 h64 h84 h92 h95 h96 h122 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2429777 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z4154,Z897,Z897⟩,(R u101 (R u71 Z1999 71) 101),(R u84 Z2693 84)⟩,⟨⟨(R u7 Z306 7),Z3858,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),Z2214,(R Z2880 u64 64)⟩,⟨⟨(R Z492 u90 90),Z3951,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1393 u95 95),Z2382,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z683,(R Z4062 u29 29),Z683,Z683⟩,Z1813,Z2560,Z3341⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,Z2054,Z2753⟩,⟨⟨(R u7 Z340 7),Z3880,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1217 96),Z2259,(R u57 Z2919 57)⟩,⟨⟨Z531,(R Z3971 u14 14),Z531,Z531⟩,(R (R Z1577 u29 29) u32 32),Z2421,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),Z4095,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1859,Z2600,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1020 84) u92 92),(R u121 Z2093 121),(R Z2800 u126 126)⟩,⟨⟨Z387,(R Z3908 u29 29),Z387,Z387⟩,(R u57 Z1251 57),Z2276,(R u121 Z2940 121)⟩,⟨⟨Z560,(R Z4009 u22 22),Z560,Z560⟩,(R u101 (R u65 Z1704 65) 101),Z2468,(R Z3235 u64 64)⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,(R u101 Z1895 101),Z2645,Z3545⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3813,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1105,Z2158,Z2837⟩,⟨⟨(R u26 Z450 26),Z3929,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1347,Z2340,(R u57 Z3015 57)⟩,⟨⟨(R Z597 u92 92),Z4044,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1753,(R u57 Z2497 57),(R u96 Z3308 96)⟩,⟨⟨(R u1 Z814 1),Z4135,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 Z1934 101),(R u84 Z2677 84),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z4159,Z909,Z909⟩,Z2023,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z319 71),Z3862,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),Z2220,(R Z2885 u64 64)⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R u26 Z1410 26),Z2389,Z3095⟩,⟨⟨Z693,Z4082,Z693,Z693⟩,Z1819,(R Z2566 u58 58),Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z999 84),Z2058,(R u62 Z2764 62)⟩,⟨⟨(R u7 Z344 7),Z3884,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1222 96),Z2263,(R u57 Z2923 57)⟩,⟨⟨Z540,(R Z3975 u14 14),Z540,Z540⟩,(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),Z2432,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z733 71),Z4101,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1867,Z2615,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u121 Z2106 121),Z2807⟩,⟨⟨Z410,Z3915,Z410,Z410⟩,(R u121 Z1279 121),(R u101 Z2310 101),(R u121 Z2944 121)⟩,⟨⟨(R Z571 u44 44),(R Z4013 u22 22),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1726,Z2475,Z3258⟩,⟨⟨(R u96 Z794 96),Z4120,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u101 Z1901 101),Z2649,Z3564⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,(R Z1123 u94 94),(R Z2168 u122 122),Z2850⟩,⟨⟨(R u26 Z460 26),Z3934,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1359,(R Z2351 u14 14),(R u121 Z3029 121)⟩,⟨⟨Z628,Z4049,Z628,Z628⟩,Z1757,(R u121 Z2519 121),Z3317⟩,⟨⟨(R u65 Z840 65),Z4140,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1938 101),Z2681,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z4166,Z935,Z935⟩,Z2029,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1177 u95 95),Z2251,Z2893⟩,⟨⟨Z512,(R (R Z3961 u14 14) u22 22),Z512,Z512⟩,(R (R Z1495 u94 94) u95 95),Z2404,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z702 u94 94),Z4086,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1842 u44 44),Z2586,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1006 84),Z2064,(R Z2776 u22 22)⟩,⟨⟨(R u71 Z364 71),Z3896,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 (R u84 Z1226 84) 96),Z2267,(R u57 Z2927 57)⟩,⟨⟨Z546,(R Z4000 u22 22),Z546,Z546⟩,Z1659,Z2439,(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨(R u71 Z746 71),Z4105,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 Z1873 37),Z2620,Z3477⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,Z1054,Z2126,Z2815⟩,⟨⟨(R u65 Z424 65),Z3920,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 (R u26 Z1299 26) 30),(R u101 Z2317 101),(R u57 Z3001 57)⟩,⟨⟨Z576,Z4036,Z576,Z576⟩,Z1732,Z2483,(R Z3262 u95 95)⟩,⟨⟨(R u96 Z798 96),Z4124,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u37 Z1907 37),Z2655,Z3572⟩⟩,⟨⟨⟨Z287,Z3828,Z287,Z287⟩,(R Z1127 u94 94),Z2185,Z2858⟩,⟨⟨Z477,(R Z3941 u22 22),Z477,Z477⟩,Z1365,Z2366,(R u121 Z3039 121)⟩,⟨⟨Z637,(R Z4054 u29 29),Z637,Z637⟩,Z1761,Z2541,Z3323⟩,⟨⟨(R u65 Z853 65),Z4144,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1957,Z2685,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3701,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z947 84),Z2034,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z332 71),Z3876,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1209 84),Z2255,Z2908⟩,⟨⟨Z523,(R Z3967 u14 14),Z523,Z523⟩,(R Z1499 u95 95),Z2414,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u7 Z713 7),Z4091,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1852,(R Z2591 u122 122),Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1015 84),(R u57 Z2076 57),Z2791⟩,⟨⟨(R u71 Z368 71),(R Z3902 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2271,(R u121 Z2936 121)⟩,⟨⟨Z551,(R Z4005 u22 22),Z551,Z551⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2458 u44 44) u64 64),Z3231⟩,⟨⟨Z765,Z4110,Z765,Z765⟩,(R u101 Z1889 101),Z2641,Z3505⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,Z1067,(R (R Z2143 u44 44) u58 58),Z2829⟩,⟨⟨Z436,Z3924,Z436,Z436⟩,(R (R u26 Z1312 26) u58 58),Z2329,(R u57 Z3011 57)⟩,⟨⟨(R Z593 u92 92),Z4040,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1749,Z2487,(R u96 Z3297 96)⟩,⟨⟨(R u96 Z803 96),Z4130,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u37 Z1913 37),Z2664,Z3578⟩⟩,⟨⟨⟨Z293,Z3833,Z293,Z293⟩,(R u7 Z1137 7),(R Z2195 u44 44),Z2866⟩,⟨⟨(R Z487 u90 90),Z3947,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1389 u92 92) u95 95),(R Z2376 u126 126),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),(R Z4058 u29 29),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1787,Z2551,Z3331⟩,⟨⟨(R u26 Z884 26),Z4149,(R u26 Z884 26),(R u26 Z884 26)⟩,(R u37 (R u7 Z1973 7) 37),(R u84 Z2689 84),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z4155,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 (R u71 Z2000 71) 101),Z2694⟩,⟨⟨(R u7 Z315 7),Z3859,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1151,Z2217,(R Z2881 u64 64)⟩,⟨⟨Z493,Z3952,Z493,Z493⟩,(R u26 Z1397 26),Z2383,Z3083⟩,⟨⟨Z685,(R Z4064 u29 29),Z685,Z685⟩,Z1814,(R Z2562 u58 58),Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,Z2055,Z2754⟩,⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 (R u84 Z1219 84) 96),Z2260,(R u57 Z2920 57)⟩,⟨⟨Z532,(R Z3972 u14 14),Z532,Z532⟩,(R u96 Z1652 96),Z2424,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4096,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1862,Z2604,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1021 84) u92 92),(R u121 Z2096 121),(R Z2803 u126 126)⟩,⟨⟨(R u1 Z389 1),Z3912,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1274 121),(R u37 Z2278 37),(R u121 Z2941 121)⟩,⟨⟨(R Z568 u44 44),(R Z4010 u22 22),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1712,Z2469,(R Z3236 u64 64)⟩,⟨⟨(R u96 Z787 96),Z4116,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u101 Z1896 101),Z2646,Z3546⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3816,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1106,(R Z2164 u122 122),Z2839⟩,⟨⟨(R u26 Z454 26),Z3930,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1352,(R u62 Z2341 62),(R u121 Z3026 121)⟩,⟨⟨(R Z598 u92 92),Z4045,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1754,(R u57 Z2499 57),(R u96 Z3309 96)⟩,⟨⟨(R u1 Z821 1),Z4136,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 Z1935 101),Z2678,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4161,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2025,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z320 71),Z3863,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2221,Z2887⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,Z1490,Z2392,(R Z3099 u122 122)⟩,⟨⟨Z696,Z4083,Z696,Z696⟩,Z1822,(R Z2567 u58 58),Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1000 84),Z2059,Z2765⟩,⟨⟨(R u71 Z361 71),Z3885,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1223 96),Z2264,(R u57 Z2924 57)⟩,⟨⟨Z541,(R Z3976 u14 14),Z541,Z541⟩,(R u96 (R (R Z1656 u94 94) u95 95) 96),Z2434,(R u62 Z3166 62)⟩,⟨⟨(R u71 Z736 71),Z4102,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1868,Z2616,Z3467⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u121 Z2109 121),Z2808⟩,⟨⟨(R u65 Z415 65),Z3916,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1280 121),(R u101 Z2311 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z572 u44 44),(R Z4014 u22 22),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1727,Z2477,(R Z3259 u95 95)⟩,⟨⟨Z795,Z4121,Z795,Z795⟩,(R u101 (R Z1904 u69 69) 101),Z2650,Z3566⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,(R Z1124 u94 94),(R Z2169 u122 122),Z2853⟩,⟨⟨Z467,Z3937,Z467,Z467⟩,Z1362,Z2356,(R u121 Z3036 121)⟩,⟨⟨Z631,(R Z4051 u29 29),Z631,Z631⟩,Z1758,(R u121 Z2523 121),Z3319⟩,⟨⟨(R u65 Z843 65),Z4141,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1939 101),(R u84 Z2682 84),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z938 u20 20),Z2030,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z328 71),Z3873,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2252,Z2896⟩,⟨⟨Z515,(R Z3963 u14 14),Z515,Z515⟩,(R (R Z1496 u94 94) u95 95),Z2408,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z703 u94 94),Z4087,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1843 u44 44),(R Z2588 u122 122),Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1008 84),(R u57 Z2067 57),Z2780⟩,⟨⟨(R u71 Z365 71),(R Z3897 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1227 84),Z2268,(R u57 Z2928 57)⟩,⟨⟨Z547,(R (R Z4001 u22 22) u29 29),Z547,Z547⟩,(R u37 (R u1 Z1666 1) 37),Z2444,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4106,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 Z1879 37),Z2630,Z3488⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,Z1058,(R (R Z2138 u44 44) u58 58),Z2817⟩,⟨⟨(R u65 Z427 65),Z3921,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u30 (R u26 Z1300 26) 30),(R u101 Z2320 101),(R u57 Z3002 57)⟩,⟨⟨Z577,Z4037,Z577,Z577⟩,Z1734,Z2484,(R Z3263 u95 95)⟩,⟨⟨(R u96 Z800 96),Z4125,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 Z1908 37),Z2658,Z3574⟩⟩,⟨⟨⟨Z289,Z3829,Z289,Z289⟩,(R Z1128 u94 94),(R Z2191 u44 44),Z2859⟩,⟨⟨Z479,Z3943,Z479,Z479⟩,Z1366,Z2368,(R u121 Z3040 121)⟩,⟨⟨Z641,(R Z4055 u29 29),Z641,Z641⟩,Z1763,Z2545,Z3324⟩,⟨⟨Z859,Z4146,Z859,Z859⟩,Z1958,(R u84 Z2686 84),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3703,Z35,Z35⟩,(R u84 Z948 84),Z2048,(R u101 Z2742 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3877,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u96 Z1210 96),Z2256,Z2909⟩,⟨⟨Z525,(R Z3968 u14 14),Z525,Z525⟩,Z1571,Z2415,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u7 Z714 7),Z4092,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1853,(R Z2592 u122 122),Z3432⟩⟩,⟨⟨⟨Z87,Z3753,Z87,Z87⟩,(R (R u84 Z1017 84) u92 92),(R u57 Z2080 57),Z2792⟩,⟨⟨(R u71 Z369 71),Z3905,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2272,(R u121 Z2937 121)⟩,⟨⟨Z552,(R Z4006 u22 22),Z552,Z552⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u44 44) u64 64),(R Z3232 u64 64)⟩,⟨⟨Z776,Z4111,Z776,Z776⟩,(R u101 Z1890 101),Z2642,Z3506⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3789,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1072 u69 69),Z2145,Z2832⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,Z1341,Z2330,(R u57 Z3012 57)⟩,⟨⟨Z594,Z4041,Z594,Z594⟩,Z1750,Z2488,Z3298⟩,⟨⟨(R u96 Z804 96),Z4131,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1931,Z2674,Z3579⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3835,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1139 7),Z2202,Z2869⟩,⟨⟨(R Z489 u90 90),Z3948,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1390 u92 92) u95 95),(R Z2378 u126 126),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z679,(R Z4059 u29 29),Z679,Z679⟩,Z1788,Z2553,Z3333⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4150,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u37 (R u7 Z1974 7) 37),Z2690,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z903 84),Z4157,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2011,Z2700⟩,⟨⟨(R u7 Z316 7),Z3860,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1158 71),Z2218,(R Z2883 u64 64)⟩,⟨⟨Z496,Z3953,Z496,Z496⟩,(R u26 Z1398 26),Z2385,Z3084⟩,⟨⟨Z687,Z4079,Z687,Z687⟩,Z1817,(R Z2563 u58 58),Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,Z2056,(R u62 Z2755 62)⟩,⟨⟨(R u7 Z342 7),Z3882,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1220 84),Z2261,(R u57 Z2921 57)⟩,⟨⟨Z535,(R Z3973 u14 14),Z535,Z535⟩,(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),Z2427,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4097,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1865,Z2606,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1022 84) u92 92),(R u121 Z2100 121),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z396 1),Z3913,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1276 121),(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨⟨(R Z569 u44 44),(R Z4011 u22 22),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1723,Z2473,Z3245⟩,⟨⟨(R u96 Z790 96),Z4117,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u101 Z1898 101),Z2647,Z3551⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3820,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1109,(R Z2166 u122 122),Z2841⟩,⟨⟨Z455,Z3932,Z455,Z455⟩,Z1353,(R u62 Z2343 62),(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4046,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,Z1755,(R u57 Z2503 57),(R u96 Z3310 96)⟩,⟨⟨(R u1 Z827 1),Z4137,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u101 Z1936 101),Z2679,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z4162,Z917,Z917⟩,Z2026,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z321 71),Z3864,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2222,Z2888⟩,⟨⟨Z506,Z3957,Z506,Z506⟩,Z1493,Z2394,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z699 u94 94),Z4084,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1831,Z2573,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1002 84),Z2060,(R u62 Z2767 62)⟩,⟨⟨(R u71 Z362 71),Z3886,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1224,Z2265,(R u57 Z2925 57)⟩,⟨⟨Z543,(R Z3977 u14 14),Z543,Z543⟩,(R u96 (R (R Z1657 u92 92) u95 95) 96),Z2435,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1869,Z2618,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2117,Z2811⟩,⟨⟨(R u65 Z418 65),Z3918,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 (R u26 Z1293 26) 30),(R u101 Z2313 101),Z2999⟩,⟨⟨Z573,(R Z4016 u22 22),Z573,Z573⟩,Z1728,Z2479,(R Z3260 u95 95)⟩,⟨⟨(R u96 Z796 96),Z4122,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1905,Z2652,Z3569⟩⟩,⟨⟨⟨Z284,Z3826,Z284,Z284⟩,Z1125,Z2170,Z2855⟩,⟨⟨Z470,Z3938,Z470,Z470⟩,Z1363,Z2359,(R u121 Z3037 121)⟩,⟨⟨Z632,(R Z4052 u29 29),Z632,Z632⟩,Z1759,(R u121 Z2525 121),Z3321⟩,⟨⟨(R u65 Z845 65),Z4142,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 Z1940 101),(R u84 Z2683 84),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z940 u20 20),Z2031,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z330 71),Z3874,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1203 u20 20) u22 22) u32 32),Z2253,Z2906⟩,⟨⟨Z519,(R (R Z3964 u14 14) u29 29),Z519,Z519⟩,(R (R Z1497 u94 94) u95 95),Z2409,Z3105⟩,⟨⟨(R Z704 u94 94),Z4088,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1844 u44 44),(R Z2589 u122 122),Z3401⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1009 84),(R u57 Z2070 57),Z2783⟩,⟨⟨(R u71 Z366 71),(R Z3898 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1228 96),Z2269,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z548,(R Z4003 u22 22),Z548,Z548⟩,(R u37 (R u1 Z1672 1) 37),Z2450,Z3211⟩,⟨⟨(R Z754 u95 95),Z4108,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u37 Z1880 37),Z2632,Z3496⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3784,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1060,(R (R Z2140 u44 44) u58 58),Z2821⟩,⟨⟨(R u65 Z430 65),Z3922,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u26 Z1302 26),(R u101 Z2322 101),(R u57 Z3003 57)⟩,⟨⟨Z579,Z4038,Z579,Z579⟩,Z1735,Z2485,Z3295⟩,⟨⟨(R u96 Z801 96),Z4126,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u37 Z1910 37),Z2659,Z3575⟩⟩,⟨⟨⟨Z290,Z3830,Z290,Z290⟩,Z1129,(R Z2193 u44 44),Z2862⟩,⟨⟨Z481,(R Z3944 u29 29),Z481,Z481⟩,Z1381,Z2370,(R u121 Z3041 121)⟩,⟨⟨Z644,(R Z4056 u29 29),Z644,Z644⟩,Z1765,Z2547,Z3327⟩,⟨⟨Z864,Z4147,Z864,Z864⟩,(R u37 (R u7 Z1962 7) 37),Z2687,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3706,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z950 84),Z2049,(R u101 Z2746 101)⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,Z1212,Z2257,Z2910⟩,⟨⟨Z526,(R Z3969 u14 14),Z526,Z526⟩,Z1572,Z2418,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z716 7),Z4093,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1857,(R Z2593 u122 122),Z3433⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,(R (R u84 Z1018 84) u92 92),(R u57 Z2083 57),Z2795⟩,⟨⟨(R u71 Z370 71),Z3906,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2274,(R u121 Z2938 121)⟩,⟨⟨Z557,(R Z4007 u22 22),Z557,Z557⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u44 44) u64 64),(R Z3233 u64 64)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4113,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,(R u101 Z1891 101),Z2643,Z3519⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3791,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1075 u69 69),Z2152,Z2833⟩,⟨⟨(R u26 Z443 26),Z3927,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1343,(R u62 Z2332 62),(R u57 Z3013 57)⟩,⟨⟨(R Z595 u92 92),Z4042,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1751,(R u57 Z2490 57),(R u96 Z3299 96)⟩,⟨⟨Z806,Z4132,Z806,Z806⟩,(R u101 Z1932 101),Z2675,Z3608⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3837,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1146 7),Z2203,Z2871⟩,⟨⟨(R Z490 u90 90),Z3949,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1391 u92 92),(R Z2379 u126 126),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z680,(R Z4060 u29 29),Z680,Z680⟩,Z1791,Z2554,Z3337⟩,⟨⟨(R u84 Z891 84),Z4152,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u101 (R u71 Z1988 71) 101),(R u84 Z2691 84),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z4158,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2022,(R u37 Z2703 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3861,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1161 71),Z2219,(R Z2884 u64 64)⟩,⟨⟨Z499,Z3954,Z499,Z499⟩,Z1404,Z2388,Z3086⟩,⟨⟨Z691,Z4080,Z691,Z691⟩,Z1818,(R Z2565 u58 58),Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z997 84),Z2057,(R u62 Z2758 62)⟩,⟨⟨(R u7 Z343 7),Z3883,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1221 84),Z2262,(R u57 Z2922 57)⟩,⟨⟨Z538,(R Z3974 u14 14),Z538,Z538⟩,(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),Z2430,(R u121 Z3149 121)⟩,⟨⟨Z728,Z4098,Z728,Z728⟩,Z1866,Z2613,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1036,(R u121 Z2102 121),Z2806⟩,⟨⟨(R u1 Z402 1),Z3914,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1277 121),(R u101 Z2307 101),(R u121 Z2943 121)⟩,⟨⟨(R Z570 u44 44),(R Z4012 u22 22),(R Z570 u44 44),(R Z570 u44 44)⟩,Z1724,Z2474,Z3251⟩,⟨⟨Z791,Z4119,Z791,Z791⟩,(R u101 Z1899 101),Z2648,Z3563⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3823,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1112,(R Z2167 u122 122),Z2843⟩,⟨⟨(R u26 Z456 26),Z3933,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1358,(R u62 Z2346 62),(R u121 Z3028 121)⟩,⟨⟨Z626,Z4047,Z626,Z626⟩,Z1756,(R u121 Z2516 121),(R Z3311 u126 126)⟩,⟨⟨Z833,Z4139,Z833,Z833⟩,(R u101 Z1937 101),(R u84 Z2680 84),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4164,Z932,Z932⟩,Z2028,Z2722⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2250,Z2890⟩,⟨⟨Z509,Z3959,Z509,Z509⟩,(R (R Z1494 u94 94) u95 95),Z2401,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z701 u94 94),Z4085,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1839 u44 44),Z2579,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1003 84),Z2061,(R u62 Z2770 62)⟩,⟨⟨(R u71 Z363 71),Z3895,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u96 (R u84 Z1225 84) 96),Z2266,(R u57 Z2926 57)⟩,⟨⟨Z545,(R Z3979 u14 14),Z545,Z545⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2437,(R u62 (R u30 Z3168 30) 62)⟩,⟨⟨(R u71 Z742 71),Z4104,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1870,Z2619,Z3472⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,Z1053,Z2122,Z2813⟩,⟨⟨(R u65 Z421 65),Z3919,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u30 (R u26 Z1294 26) 30),(R u101 Z2316 101),(R u57 Z3000 57)⟩,⟨⟨Z574,(R Z4034 u29 29),Z574,Z574⟩,Z1729,Z2482,(R Z3261 u95 95)⟩,⟨⟨Z797,Z4123,Z797,Z797⟩,(R u37 Z1906 37),Z2653,Z3570⟩⟩,⟨⟨⟨Z285,Z3827,Z285,Z285⟩,(R Z1126 u94 94),Z2181,Z2856⟩,⟨⟨Z473,(R Z3939 u14 14),Z473,Z473⟩,Z1364,Z2362,(R u121 Z3038 121)⟩,⟨⟨Z635,(R Z4053 u29 29),Z635,Z635⟩,Z1760,(R u121 Z2529 121),Z3322⟩,⟨⟨(R u65 Z849 65),Z4143,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1941 101),Z2684,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z945 84),Z2033,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z331 71),Z3875,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1208 u20 20) u22 22) u32 32),Z2254,Z2907⟩,⟨⟨Z522,(R Z3966 u14 14),Z522,Z522⟩,(R Z1498 u94 94),Z2411,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1846,Z2590,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1012 84),(R u57 Z2074 57),Z2786⟩,⟨⟨(R u71 Z367 71),(R Z3901 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1235,Z2270,(R u121 Z2935 121)⟩,⟨⟨Z549,(R Z4004 u22 22),Z549,Z549⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2456 u44 44) u64 64),Z3226⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,(R u37 (R Z1888 u5 5) 37),Z2637,Z3501⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3786,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1064,(R (R Z2141 u44 44) u58 58),Z2824⟩,⟨⟨(R u65 Z431 65),Z3923,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u30 (R u26 Z1305 26) 30),Z2325,(R u57 Z3010 57)⟩,⟨⟨Z581,Z4039,Z581,Z581⟩,Z1737,Z2486,Z3296⟩,⟨⟨Z802,Z4127,Z802,Z802⟩,(R u37 Z1911 37),Z2661,Z3577⟩⟩,⟨⟨⟨Z291,Z3832,Z291,Z291⟩,(R u7 Z1135 7),(R Z2194 u44 44),Z2863⟩,⟨⟨Z484,Z3946,Z484,Z484⟩,(R (R Z1388 u92 92) u95 95),Z2373,Z3052⟩,⟨⟨(R Z647 u69 69),(R Z4057 u29 29),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1773,Z2548,Z3328⟩,⟨⟨(R u26 Z873 26),Z4148,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u37 (R u7 Z1971 7) 37),(R u84 Z2688 84),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z952 84),Z2051,Z2748⟩,⟨⟨(R u7 Z339 7),Z3879,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 (R u84 Z1213 84) 96),Z2258,Z2911⟩,⟨⟨Z529,(R Z3970 u14 14),Z529,Z529⟩,(R (R Z1574 u29 29) u32 32),Z2420,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z720 7),Z4094,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1858,Z2594,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1019 84),Z2086,Z2798⟩,⟨⟨Z386,(R Z3907 u29 29),Z386,Z386⟩,(R u57 Z1250 57),Z2275,(R u121 Z2939 121)⟩,⟨⟨Z558,(R Z4008 u22 22),Z558,Z558⟩,(R u101 (R u65 Z1703 65) 101),Z2465,(R Z3234 u64 64)⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4114,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,(R u101 Z1892 101),Z2644,Z3539⟩⟩,⟨⟨⟨Z182,Z3801,Z182,Z182⟩,Z1103,Z2156,Z2834⟩,⟨⟨Z444,Z3928,Z444,Z444⟩,Z1346,(R u62 Z2335 62),(R u57 Z3014 57)⟩,⟨⟨(R Z596 u92 92),Z4043,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1752,(R u57 Z2493 57),(R u96 Z3300 96)⟩,⟨⟨Z811,Z4134,Z811,Z811⟩,(R u101 Z1933 101),Z2676,Z3609⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3854,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2205,Z2875⟩,⟨⟨(R Z491 u90 90),Z3950,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1392 u92 92) u95 95),(R Z2381 u126 126),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z682,(R Z4061 u29 29),Z682,Z682⟩,Z1799,Z2557,Z3339⟩,⟨⟨(R u84 Z894 84),Z4153,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u101 (R u71 Z1997 71) 101),(R u84 Z2692 84),Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429777 ok2429777)
