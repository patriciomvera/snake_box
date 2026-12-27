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
private def s2429835 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10200743943) (lf 286725) (lf 286725)) (lf 129205167038635) (lf 9076798002144061571270) (lf 141303419347177)) (node (node (lf 1695889) (lf 16644276344) (lf 1695889) (lf 1695889)) (lf 11437512780695877238806) (lf 53332690034775) (lf 140754200477912)) (node (node (lf 118208171548823) (lf 17047249022) (lf 118208171548823) (lf 118208171548823)) (lf 1630279) (lf 13134550210374361710628) (lf 3375385)) (node (lf 1318945) (lf 909391) (lf 8255299691) (lf 3490135))) (node (node (node (lf 4630683653) (lf 1695879) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 123709622493385) (lf 811091)) (node (node (lf 11879456905) (lf 17047060606) (lf 11879456905) (lf 11879456905)) (lf 1126002723126591642) (lf 9371954918371161129118) (lf 1007709)) (node (node (lf 31337759285257) (lf 15302516836) (lf 31337759285257) (lf 31337759285257)) (lf 12101532530700077023240) (lf 108203214755541699262988326) (lf 3211569)) (node (lf 15100813457) (lf 132505178579089) (lf 7584194637) (lf 3391845))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (lf 11879686289) (lf 104576584825608357357961242) (lf 8121147495)) (node (node (lf 12013756563) (lf 1597626) (lf 12013756563) (lf 12013756563)) (lf 17181311136) (lf 141302345441489) (lf 17249067249)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 745551) (lf 57731273498697) (lf 3195205)) (node (lf 15369281699) (lf 102157552558725185994768402) (lf 62129856929895) (lf 3457393))) (node (node (node (lf 13490135177) (lf 136349643374616) (lf 13490135177) (lf 13490135177)) (lf 12282388627) (lf 6510321749) (lf 16577781975)) (node (node (lf 117108525670533) (lf 1695939) (lf 117108525670533) (lf 117108525670533)) (lf 55531042021381) (lf 15772459235) (lf 3416479)) (node (node (lf 990879889489035404) (lf 136354877866086) (lf 990879889489035404) (lf 990879889489035404)) (lf 6241755205) (lf 16712016103) (lf 3293515)) (node (lf 12282355879) (lf 1531274456545656852) (lf 1974385) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 1409031) (lf 1204357) (lf 1204357)) (lf 130303739125925) (lf 9076798002144061472918) (lf 9445818464107210014896)) (node (node (lf 1695903) (lf 1409091) (lf 1695903) (lf 1695903)) (lf 16577388711) (lf 69825498701855) (lf 1040507)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (lf 98531217821735768159698950) (lf 130307766132933) (lf 3490073)) (node (lf 1297089471455674384) (lf 1958095) (lf 16846266603) (lf 3211615))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 11745452199) (lf 119311307448473) (lf 2023651)) (node (node (lf 14027202705) (lf 109963377180726) (lf 14027202705) (lf 14027202705)) (lf 2089147) (lf 53332690051153) (lf 14093884496544902529118)) (node (node (lf 10330428900450345582600) (lf 16107823216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 128107132035269) (lf 131407143526567) (lf 3473717)) (node (lf 6644097059) (lf 132506252353681) (lf 132507057873069) (lf 3359079))) (node (node (node (lf 1630343) (lf 12483493912) (lf 1630343) (lf 1630343)) (lf 132503030833297) (lf 14832853147) (lf 8523800663)) (node (node (lf 46730922074131) (lf 14228602964) (lf 46730922074131) (lf 46730922074131)) (lf 811075) (lf 9445746397716005191840) (lf 17249018081)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 1679555) (lf 66528037642341) (lf 3227975)) (node (lf 15369281669) (lf 14698602707) (lf 69826572574767) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 1523868) (lf 95118293082253) (lf 95118293082253)) (lf 417829) (lf 123709890978005) (lf 2039929)) (node (node (lf 954848893111279748) (lf 14362894422) (lf 954848893111279748) (lf 954848893111279748)) (lf 117111747322053) (lf 8634112179769926238370) (lf 3383707)) (node (node (lf 6375596059) (lf 139654620758136) (lf 6375596059) (lf 6375596059)) (lf 14832771277) (lf 16175145189) (lf 3277139)) (node (lf 8486322024707295297670) (lf 990910679573217428) (lf 62129856716849) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 1523719) (lf 1335431) (lf 1335431)) (lf 1062946280693907620) (lf 136903762043093) (lf 9445818463007429755056)) (node (node (lf 3288473609) (lf 1695916) (lf 3288473609) (lf 3288473609)) (lf 66524279136281) (lf 105785658223678075989245982) (lf 8523833435)) (node (node (lf 7896026205551422750854) (lf 136352864600136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8486466157489704943750) (lf 1044961022799544484) (lf 3178785)) (node (lf 15100813471) (lf 62128917192781) (lf 16040943787) (lf 3375457))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 136904298930329) (lf 2056403)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (lf 2089135) (lf 1585320401457348688) (lf 1720444884563640414)) (node (node (lf 7969714099905612644488) (lf 17047347326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 119311039013001) (lf 9076870068535266394278) (lf 3408183)) (node (lf 11476983971) (lf 8855446076609906966672) (lf 132507057627309) (lf 3506535))) (node (node (node (lf 9740205138888510980100) (lf 10201194520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16174686353) (lf 14698569883) (lf 7986667575)) (node (node (lf 5704458261) (lf 15436562534) (lf 5704458261) (lf 5704458261)) (lf 1859779) (lf 1859683) (lf 3195139)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 1925327) (lf 132506789404901) (lf 3408201)) (node (lf 30239724199971) (lf 51132995625029) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 918828892453707908) (lf 1278031) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387139474911428628) (lf 123709890928797) (lf 1693419988264484920)) (node (node (lf 47832447000599) (lf 15302418532) (lf 47832447000599) (lf 47832447000599)) (lf 117111478853765) (lf 59930162520101) (lf 3211535)) (node (lf 1319071) (lf 15906480325) (lf 136905372803273) (lf 3424597)) (node (lf 127555161342116) (lf 1761367) (lf 13577312605488510795824) (lf 3539325)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693858444) (lf 123709622509721) (lf 974899)) (node (node (lf 5436219409) (lf 15302230116) (lf 5436219409) (lf 5436219409)) (lf 16845856939) (lf 123710025162911) (lf 16846250171)) (node (node (lf 18143619768329) (lf 14362001487) (lf 18143619768329) (lf 18143619768329)) (lf 44535120437257) (lf 61029808365607) (lf 3227943)) (node (lf 10805813393) (lf 62128917192721) (lf 7584194667) (lf 3514795))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (lf 11879702701) (lf 9150593986187843141784) (lf 1728691)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 17114259615) (lf 123710025212113) (lf 141304358969585)) (node (node (lf 972865490711117960) (lf 126458065109076) (lf 972865490711117960) (lf 972865490711117960)) (lf 8560262138234951729288) (lf 9076870067985174806694) (lf 3522871)) (node (lf 6778298403) (lf 5704933395) (lf 1080994218401956012) (lf 3285391))) (node (node (node (lf 13490004101) (lf 123155503644696) (lf 13490004101) (lf 13490004101)) (lf 3691405347) (lf 53332555817045) (lf 16712130743)) (node (node (lf 117108525670547) (lf 13422362691) (lf 117108525670547) (lf 117108525670547)) (lf 55531042054213) (lf 7181492323) (lf 3285391)) (node (node (lf 720662262378037388) (lf 131956697071716) (lf 720662262378037388) (lf 720662262378037388)) (lf 1053962173398220994) (lf 136905372803303) (lf 3162443)) (node (lf 10847144907794593103878) (lf 1531274456545771588) (lf 140203773452463) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 15033663584) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437512781245968695334) (lf 1008927827197329564) (lf 136905775456473)) (node (node (lf 84023517438318590189256710) (lf 16107724912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8412670172896167502018) (lf 57731139018789) (lf 3358995)) (node (lf 14966579355) (lf 1695823) (lf 9150666052579048063176) (lf 3359063)) (node (lf 127555161325704) (lf 12618104419007622332438) (lf 141303419363565) (lf 3441023))))) (node (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 8191327264458147414166) (lf 141303419347153)) (node (node (lf 1302663) (lf 17046929534) (lf 1302663) (lf 1302663)) (lf 12282388647) (lf 69825498701915) (lf 136905708339416)) (node (node (lf 118209782161559) (lf 13422420040) (lf 118209782161559) (lf 118209782161559)) (lf 56630687899719) (lf 13134568224772871192612) (lf 3408153)) (node (lf 53328528793625) (lf 1712335) (lf 109412288176133265261609002) (lf 3539287))) (node (node (node (lf 4630814725) (lf 14227767303) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 136904298930389) (lf 811059)) (node (node (lf 14026940553) (lf 12483739702) (lf 14026940553) (lf 14026940553)) (lf 1532087) (lf 9371954918370892693662) (lf 893021)) (node (node (lf 10330428900450345598996) (lf 15435874383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12101532530700077006856) (lf 108203214782563847118569510) (lf 3375413)) (node (lf 8264866511433774596240) (lf 132506252353737) (lf 7315693645) (lf 3424613))) (node (node (node (lf 1122439) (lf 10470227992) (lf 1122439) (lf 1122439)) (lf 16174686381) (lf 14967087323) (lf 8121147479)) (node (node (lf 7748434236364146507923) (lf 13423296584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 565315) (lf 141302345441441) (lf 17249067233)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 876623) (lf 66528037642343) (lf 3227973)) (node (lf 125905692565667) (lf 14430150867) (lf 69826572574827) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550824099) (lf 6510321741) (lf 16577781943)) (node (node (lf 954848893111279762) (lf 14227767363) (lf 954848893111279762) (lf 954848893111279762)) (lf 97926090784102505085681668) (lf 15369789603) (lf 3449251)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (lf 7315497029) (lf 15638257865) (lf 3342667)) (node (lf 15503581351) (lf 119311307530437) (lf 62129856946257) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 1409159) (lf 1335429) (lf 1335429)) (lf 130303739125901) (lf 9076798001593970114710) (lf 8892402629997261095088)) (node (node (lf 927837191354318982) (lf 1597612) (lf 927837191354318982) (lf 927837191354318982)) (lf 1107986125593821334) (lf 69825364451415) (lf 1007723)) (node (node (lf 6715326495144419672198) (lf 125357748158536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 127008023060679) (lf 1062977070778040516) (lf 3522841)) (node (lf 88521357631641) (lf 1712209) (lf 15906726059) (lf 3244383))) (node (node (node (lf 13221568645) (lf 15033171975) (lf 13221568645) (lf 13221568645)) (lf 1433771) (lf 136903762026649) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499311) (lf 53332690051105) (lf 1720444884832141422)) (node (node (lf 88520954929301) (lf 16643981391) (lf 88520954929301) (lf 88520954929301)) (lf 114912455598217) (lf 135805726941383) (lf 3506485)) (node (lf 11208532131) (lf 8855446076609906966728) (lf 130307900350637) (lf 3408231))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 1450129) (lf 14967070931) (lf 8523800631)) (node (node (lf 5704425491) (lf 14362820694) (lf 5704425491) (lf 5704425491)) (lf 1614019) (lf 9445746397716005126304) (lf 17248952545)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (lf 1794253) (lf 62129454227529) (lf 3260743)) (node (lf 125905692565637) (lf 14430134419) (lf 69826438324327) (lf 3424627))) (node (node (node (lf 95118293049477) (lf 1278019) (lf 95118293049477) (lf 95118293049477)) (lf 417813) (lf 123709890977949) (lf 206716307161192)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 125907840344261) (lf 1876069) (lf 3211529)) (node (lf 6375596055) (lf 15906513101) (lf 136904835899593) (lf 3342675)) (node (lf 11208532105) (lf 972894631594852500) (lf 62129722499121) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 1523847) (lf 1335443) (lf 1335443)) (lf 8707655931444491223180) (lf 119311441764505) (lf 1007735)) (node (node (lf 5435957257) (lf 14228488276) (lf 5435957257) (lf 5435957257)) (lf 8120639513) (lf 123710025195735) (lf 17114816747)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 1646665) (lf 1062975421309026468) (lf 3211553)) (node (lf 88521223381137) (lf 62128917192777) (lf 9224444023324234498218) (lf 3408225))) (node (node (node (lf 11074183301) (lf 15435874311) (lf 11074183301) (lf 11074183301)) (lf 1958063) (lf 136903761928345) (lf 2056371)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 2089119) (lf 1585320401457348640) (lf 141304358887647)) (node (node (lf 972865490711134356) (lf 117661971955796) (lf 972865490711134356) (lf 972865490711134356)) (lf 8560262142083443769540) (lf 8781695141208057757862) (lf 3424567)) (node (lf 15235113123) (lf 1728595) (lf 130307497500845) (lf 3359083))) (node (node (node (lf 9731907717) (lf 13892780056) (lf 9731907717) (lf 9731907717)) (lf 450611) (lf 16846119067) (lf 17114800375)) (node (node (lf 5704425477) (lf 16107651184) (lf 5704425477) (lf 5704425477)) (lf 1613893) (lf 6913040483) (lf 3227907)) (node (node (lf 121506572230805) (lf 136354475212896) (lf 121506572230805) (lf 121506572230805)) (lf 1794243) (lf 136904835916005) (lf 3424585)) (node (lf 56628540137507) (lf 51132995624981) (lf 132507192058031) (lf 3375481))) (node (node (node (lf 647185) (lf 1695900) (lf 647185) (lf 647185)) (lf 1499191) (lf 123709890863261) (lf 206716307046456)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 125907571875973) (lf 55531981545509) (lf 3244303)) (node (lf 14966595743) (lf 13758931085) (lf 16712081641) (lf 3473749)) (node (lf 1044931881714614408) (lf 52232641372183) (lf 13577312605488242360368) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 136903762043081) (lf 1007715)) (node (node (lf 9731940489) (lf 15436447846) (lf 9731940489) (lf 9731940489)) (lf 16845856923) (lf 140202699612375) (lf 16846119099)) (node (node (lf 31338296188951) (lf 14362992726) (lf 31338296188951) (lf 31338296188951)) (lf 12101532530700077023300) (lf 61029808136231) (lf 3326247)) (node (lf 15100813469) (lf 101553901283135817486237712) (lf 7315742821) (lf 3309923))) (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (lf 1450159) (lf 9150593986187708924056) (lf 1126035161941164210)) (node (node (lf 14161191059) (lf 136351656640566) (lf 14161191059) (lf 14161191059)) (lf 1144016572148727966) (lf 123710025179345) (lf 141304358969569)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 8560262142083443769480) (lf 1908841) (lf 3350935)) (node (lf 6778298373) (lf 6107619411) (lf 1067481769849749676) (lf 3375473))) (node (node (node (lf 10268844169) (lf 125354526933016) (lf 10268844169) (lf 10268844169)) (lf 3691405331) (lf 6510321755) (lf 17114783975)) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (lf 46734143692805) (lf 6913024035) (lf 3293443)) (node (node (lf 990879889489084564) (lf 136354743648356) (lf 990879889489084564) (lf 990879889489084564)) (lf 1679437) (lf 132506789404873) (lf 3195211)) (node (lf 11745419427) (lf 1531274456545771540) (lf 8855513644349823500462) (lf 3473785))) (node (node (node (lf 1187975) (lf 15302099044) (lf 1187975) (lf 1187975)) (lf 11437512781245968695318) (lf 995415378645057692) (lf 141303956185305)) (node (node (lf 100615582834835) (lf 16643981379) (lf 100615582834835) (lf 100615582834835)) (lf 7822338331541218279556) (lf 59930162274341) (lf 3211543)) (node (lf 1302679) (lf 663631) (lf 1925227) (lf 3408215)) (node (lf 163830319898658) (lf 12618104422856248573974) (lf 132507192107217) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1277959) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 9076798002144061571222) (lf 141303419314385)) (node (node (lf 1433735) (lf 12215222326) (lf 1433735) (lf 1433735)) (lf 12282388631) (lf 69825498701911) (lf 140754200363224)) (node (node (lf 118208171532435) (lf 13893173320) (lf 118208171532435) (lf 118208171532435)) (lf 98530627489893313900199942) (lf 13134568226422339960868) (lf 3424537)) (node (lf 53328528744465) (lf 1695943) (lf 16040960235) (lf 3359067))) (node (node (node (lf 9463472261) (lf 14228185172) (lf 9463472261) (lf 9463472261)) (lf 1450159) (lf 123709622493337) (lf 679987)) (node (node (lf 11879587985) (lf 12214362166) (lf 11879587985) (lf 11879587985)) (lf 1532079) (lf 9371950412022486253726) (lf 208915397443676)) (node (node (lf 10330428896601853558792) (lf 15436734566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 119310502125765) (lf 108203214782563297027211302) (lf 3391797)) (node (lf 1335331) (lf 123709085524113) (lf 13429734148749317144652) (lf 3457381))) (node (node (node (lf 1237127) (lf 11543969816) (lf 1237127) (lf 1237127)) (lf 11879686289) (lf 14832853203) (lf 8121147447)) (node (node (lf 1220629) (lf 1523791) (lf 1220629) (lf 1220629)) (lf 581699) (lf 9445746397716005191888) (lf 141303956250849)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 12175328519692063703106) (lf 62129454243913) (lf 3260741)) (node (lf 11611185285) (lf 14698586323) (lf 69826572574823) (lf 3539313))) (node (node (node (lf 86321394720901) (lf 1409180) (lf 86321394720901) (lf 86321394720901)) (lf 12550824083) (lf 6241820749) (lf 16577650871)) (node (node (lf 954846693886673028) (lf 14228676692) (lf 954846693886673028) (lf 954846693886673028)) (lf 97926681079912863791333380) (lf 15772475619) (lf 3514795)) (node (node (lf 6375612447) (lf 136355548954736) (lf 6375612447) (lf 6375612447)) (lf 7315628109) (lf 136905372803301) (lf 3342673)) (node (lf 15503646887) (lf 121510599237781) (lf 62129856946225) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 12214255623) (lf 1597573) (lf 1597573)) (lf 130303739076749) (lf 123709622509781) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 13423181896) (lf 1187857) (lf 1187857)) (lf 3825655833) (lf 69825364418591) (lf 1007707)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7896134315035445444742) (lf 1062977070778040484) (lf 3277083)) (node (lf 10805829789) (lf 53331750395977) (lf 16040943843) (lf 3277151))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 16040452267) (lf 136904298930377) (lf 2023603)) (node (node (lf 1204243) (lf 13893025846) (lf 1204243) (lf 1204243)) (lf 1499295) (lf 53332689952801) (lf 1720444884832141406)) (node (node (lf 119307280490633) (lf 16644694136) (lf 119307280490633) (lf 119307280490633)) (lf 119310502109321) (lf 135805726941351) (lf 3522869)) (node (lf 11476967587) (lf 8265082710607389065360) (lf 132507057823949) (lf 3424615))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 1974449) (lf 16846151899) (lf 7986798679)) (node (node (lf 1677893637) (lf 15033909344) (lf 1677893637) (lf 1677893637)) (lf 1630403) (lf 9445746397715736690848) (lf 1157564758855909600)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 1925325) (lf 66527500738633) (lf 3342663)) (node (lf 1026915284114751620) (lf 14698569875) (lf 132507192090855) (lf 3506547))) (node (node (node (lf 112711552966797) (lf 1597596) (lf 112711552966797) (lf 112711552966797)) (lf 466965) (lf 121510733455517) (lf 1693419988264484920)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 112713432342661) (lf 57731139264549) (lf 3326217)) (node (lf 10551960966121102983190) (lf 14027432077) (lf 16712016101) (lf 3375445)) (node (lf 15637815461) (lf 990909030104334484) (lf 13577312605488510992464) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 1105987) (lf 1597587) (lf 1597587)) (lf 1062946280693907596) (lf 123709622509769) (lf 974947)) (node (node (lf 3288604689) (lf 14362706006) (lf 3288604689) (lf 3288604689)) (lf 12550824107) (lf 140202833862875) (lf 17114816731)) (node (node (lf 18143619768341) (lf 14227767375) (lf 18143619768341) (lf 18143619768341)) (lf 44535120453701) (lf 1062977070777794724) (lf 3178789)) (node (lf 10805813401) (lf 53331750363153) (lf 1941613) (lf 3440993))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 9150593986187843240136) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 17114292383) (lf 1585320401457250336) (lf 17249067247)) (node (node (lf 972861642219094152) (lf 123159530176596) (lf 972861642219094152) (lf 972861642219094152)) (lf 7969930299079227113608) (lf 9076843046387410583718) (lf 3473719)) (node (lf 8338730055520019054755) (lf 5839167571) (lf 1080994218402152652) (lf 3244397))) (node (node (node (lf 10268778629) (lf 116558433779736) (lf 10268778629) (lf 10268778629)) (lf 417827) (lf 9224371956933029675162) (lf 16712130791)) (node (node (lf 86321931657363) (lf 16644522104) (lf 86321931657363) (lf 86321931657363)) (lf 46734412161093) (lf 7181475939) (lf 3252619)) (node (node (lf 121506572230797) (lf 139653010145376) (lf 121506572230797) (lf 121506572230797)) (lf 1925315) (lf 128108608659657) (lf 3457353)) (node (lf 56628540203047) (lf 46734814781461) (lf 140203773485287) (lf 3408249))) (node (node (node (lf 647199) (lf 14228357204) (lf 647199) (lf 647199)) (lf 30239992635415) (lf 121510330736797) (lf 141303956300009)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 125908377247941) (lf 59930430971973) (lf 3260687)) (node (lf 10671579287) (lf 15906611405) (lf 16175145161) (lf 3490133)) (node (lf 127554490237064) (lf 12618104422856248672326) (lf 13577312604388730732592) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 1695751) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 119311441666201) (lf 1007699)) (node (node (lf 14026940557) (lf 16107536496) (lf 14026940557) (lf 14026940557)) (lf 102816351084699) (lf 122610245099679) (lf 1144052309766652090)) (node (node (lf 18143619751945) (lf 15034081376) (lf 18143619751945) (lf 18143619751945)) (lf 12101424440460528091144) (lf 108203214782563847118798918) (lf 3195179)) (node (lf 10805780625) (lf 132505178579145) (lf 7584194661) (lf 3342691))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 16174686383) (lf 6376104027) (lf 2023543)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 2105521) (lf 141302345474265) (lf 17249067257)) (node (node (lf 155033153003538) (lf 136353669906516) (lf 155033153003538) (lf 155033153003538)) (lf 8560262142083443753096) (lf 62129454243941) (lf 3547567)) (node (lf 1315106069256880132) (lf 5839151123) (lf 1080994217999302828) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 6241869909) (lf 17114783959)) (node (node (lf 117108525703317) (lf 1695811) (lf 117108525703317) (lf 117108525703317)) (lf 55530236715013) (lf 106993846205060452603936802) (lf 3326211)) (node (node (lf 990879889489084556) (lf 139653278580836) (lf 990879889489084556) (lf 990879889489084556)) (lf 5436448837) (lf 16175145191) (lf 3244363)) (node (lf 12282290339) (lf 1531270608053633044) (lf 9372026984762365821102) (lf 3506553))) (node (node (node (lf 1302673) (lf 15436316774) (lf 1302673) (lf 1302673)) (lf 93696104703966975552176150) (lf 1008927826794610844) (lf 1153058410315186392)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 8412634141899923931268) (lf 13134568226422340206660) (lf 3227927)) (node (lf 14966579351) (lf 647239) (lf 7449976939) (lf 3424599)) (node (lf 102816082665643) (lf 135804653084887) (lf 132507192107185) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 1278087) (lf 1106053) (lf 1106053)) (lf 130304007577771) (lf 9076770979996205891734) (lf 9445818464107210014928)) (node (node (lf 1433759) (lf 1523884) (lf 1433759) (lf 1433759)) (lf 12282290327) (lf 53332690001951) (lf 2056315)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (lf 98531217785703672605851654) (lf 130307497681093) (lf 3473689)) (node (lf 1297054836638023696) (lf 1827023) (lf 15906726115) (lf 3277149))) (node (node (node (lf 10000343173) (lf 14362001415) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 136903762026697) (lf 13651140118577370775602)) (node (node (lf 14027071633) (lf 13087719478) (lf 14027071633) (lf 14027071633)) (lf 1532063) (lf 1843297) (lf 2089087)) (node (node (lf 10330428900450345598984) (lf 16107044943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 119310502125705) (lf 131407143526599) (lf 3424565)) (node (lf 2617548835) (lf 132505178546321) (lf 132507057873125) (lf 3506533))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 16174686381) (lf 16846135515) (lf 8523800679)) (node (node (lf 1677893651) (lf 1695930) (lf 1677893651) (lf 1677893651)) (lf 680003) (lf 8302034753247350751392) (lf 17249018097)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 1695949) (lf 66527500755017) (lf 3211591)) (node (lf 15369347237) (lf 14295916691) (lf 62129856897071) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 12215091254) (lf 95117487743109) (lf 95117487743109)) (lf 466995) (lf 12839366271999406669900) (lf 9372063017957162926262)) (node (node (lf 954848892909928580) (lf 14362001475) (lf 954848892909928580) (lf 954848892909928580)) (lf 97926681115943859833552900) (lf 15504007331) (lf 3547567)) (node (node (lf 2080595991) (lf 139654083887216) (lf 2080595991) (lf 2080595991)) (lf 14027432133) (lf 132506789388489) (lf 3227987)) (node (lf 127005875364007) (lf 990910679573217476) (lf 62129856913457) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (lf 792728653582860428) (lf 119311441764553) (lf 9445818464106941382832)) (node (node (lf 2214731785) (lf 1409103) (lf 2214731785) (lf 2214731785)) (lf 8120639543) (lf 105784551419033653416149022) (lf 8523833451)) (node (node (lf 7896026205551489900678) (lf 131954818023496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8486430125394151096454) (lf 8707908163813707907236) (lf 3522847)) (node (lf 10805829785) (lf 62127843418185) (lf 16846282987) (lf 3318163))) (node (node (node (lf 11074117765) (lf 15301640199) (lf 11074117765) (lf 11074117765)) (lf 1433767) (lf 123709622395033) (lf 2056419)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 2089143) (lf 53332555735073) (lf 1720444884832075870)) (node (node (lf 720660063086346376) (lf 17046683727) (lf 720660063086346376) (lf 720660063086346376)) (lf 128107668971721) (lf 9076870068535266394310) (lf 3359031)) (node (lf 12013838499) (lf 8855378520966094717072) (lf 132507057823917) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 16174686353) (lf 14967070875) (lf 7986798647)) (node (node (lf 46730922074117) (lf 15302344804) (lf 46730922074117) (lf 46730922074117)) (lf 1728707) (lf 9445746396616225063072) (lf 3162371)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 1794255) (lf 66528037642313) (lf 3375433)) (node (lf 1368103) (lf 1744981) (lf 140203907735787) (lf 3539315))) (node (node (node (lf 918820095555379332) (lf 13423050824) (lf 918820095555379332) (lf 918820095555379332)) (lf 303125) (lf 123709890928845) (lf 206716307161144)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 125908377215173) (lf 59930162520133) (lf 3162383)) (node (lf 10805829783) (lf 14832738501) (lf 15638241481) (lf 3391829)) (node (lf 96768164659336) (lf 990910679573102740) (lf 13577312605488510992432) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 1597575) (lf 1597603) (lf 1597603)) (lf 1062944631225090188) (lf 136904298930391) (lf 974931)) (node (node (lf 5436088337) (lf 15033794656) (lf 5436088337) (lf 5436088337)) (lf 12550758555) (lf 140202833862871) (lf 17114816699)) (node (node (lf 13745439023113) (lf 14228774996) (lf 13745439023113) (lf 13745439023113)) (lf 40136939708425) (lf 1892455) (lf 3211559)) (node (lf 123705863938201) (lf 62127843385361) (lf 62129722712165) (lf 3490145))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (lf 167129056133136) (lf 8265118743802991411352) (lf 1859763)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 17114259631) (lf 1585320401323032608) (lf 9445881521099734106334)) (node (node (lf 972865490711134344) (lf 125358553464916) (lf 972865490711134344) (lf 972865490711134344)) (lf 8560226109437932765320) (lf 9076870068535266164902) (lf 3506487)) (node (lf 1351717) (lf 6107603027) (lf 1080994218402152620) (lf 3309933))) (node (node (node (lf 110511187370117) (lf 117657945423896) (lf 110511187370117) (lf 110511187370117)) (lf 417811) (lf 1810525) (lf 16712130775)) (node (node (lf 117108257235091) (lf 17047175294) (lf 117108257235091) (lf 117108257235091)) (lf 55530505183301) (lf 6778806307) (lf 3260675)) (node (node (lf 121506572181645) (lf 126459138850916) (lf 121506572181645) (lf 121506572181645)) (lf 1925339) (lf 15638257893) (lf 3490121)) (node (lf 10846928735012479320070) (lf 51132995510293) (lf 131407411994799) (lf 3424633))) (node (node (node (lf 647215) (lf 14362574934) (lf 647215) (lf 647215)) (lf 11437233557518980268054) (lf 1008927827197329612) (lf 141303956299993)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 125908377182341) (lf 59930430971941) (lf 3326223)) (node (lf 1302683) (lf 14832738445) (lf 16712016073) (lf 3539285)) (node (lf 127555161342088) (lf 12618104422856248672278) (lf 132507192107241) (lf 3408255)))) (node (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 136903762043033) (lf 1007667)) (node (node (lf 10805715081) (lf 16644407416) (lf 10805715081) (lf 10805715081)) (lf 138001260044443) (lf 8265145767599913156766) (lf 1007725)) (node (node (lf 31338296188949) (lf 15301640271) (lf 31338296188949) (lf 31338296188949)) (lf 12101532526851584983048) (lf 108203214782563847118798886) (lf 3178801)) (node (lf 15100813465) (lf 132506252353741) (lf 62129722662989) (lf 3375461))) (node (node (node (lf 319495) (lf 17046683655) (lf 319495) (lf 319495)) (lf 1450157) (lf 6241869907) (lf 8523817079)) (node (node (lf 14161207443) (lf 1523779) (lf 14161207443) (lf 14161207443)) (lf 2105505) (lf 141302345474257) (lf 141304358904033)) (node (node (lf 155037179559963) (lf 139652204838996) (lf 155037179559963) (lf 155037179559963)) (lf 647245) (lf 66527500755045) (lf 3178821)) (node (lf 11611185315) (lf 6107586579) (lf 1957999) (lf 3441009))) (node (node (node (lf 13490069641) (lf 131951596797976) (lf 13490069641) (lf 13490069641)) (lf 12282388643) (lf 53332555767885) (lf 17114783927)) (node (node (lf 117108257235077) (lf 1597519) (lf 117108257235077) (lf 117108257235077)) (lf 55531042086981) (lf 15504023779) (lf 3350935)) (node (node (lf 990878240020267148) (lf 131956831289446) (lf 990878240020267148) (lf 990878240020267148)) (lf 6241787981) (lf 136904835915977) (lf 3260747)) (node (lf 15503515811) (lf 12544200348022960848916) (lf 9372022478413690945710) (lf 3539321))) (node (node (node (lf 1433745) (lf 16107405424) (lf 1433745) (lf 1433745)) (lf 11437512781245968597014) (lf 1826911) (lf 140754200477928)) (node (node (lf 100615985504407) (lf 17046683715) (lf 100615985504407) (lf 100615985504407)) (lf 8412670172895966150788) (lf 13134568226422340206628) (lf 3277079)) (node (lf 1826975) (lf 778319) (lf 7449960547) (lf 3473751)) (node (lf 102815948431523) (lf 119311441649815) (lf 141303419363505) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2429835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194413d4b1f8b3a257258ec56d0a212c6e0ee810c950b0914542471f846e1c7c03c47a58f4a13f258cc5bf0c19297635287a594ba1e92382c7d90e092c5e2b0867c8dcf1b9c38546f18de201e258ac3031627134c28e417982f2053a374c6e90ca203c44be4b118e5e1ba4587c7d30cdd2c3632183b50ce2289c1ed4b0b8aa21432584c393096d2c1e083828a960b191445e4b038eba0d12580c9c10edd2bfe26984fc95fb040c2034afb8aee2be6219868295ef12ac0914af585b2152c2824175817a05d2579c2d914692bc616c83e095df107c3404aed838e1432575c2d307c12ba6218868095cf19044b14ae581a20f723c3c5470ce11d7e3c386d9868a1b643af4ae380da08620bac175029d2b8633981230fba1c263cc870895bf0bcc2884add8c3613fa56dcac5039207d4286851106e200ac17d49d182060a2c0998137004e274256cc39306412b5e081828a95ab137c330830b0aaa14d2569c03d007e09f22b2c5650d8e19fa568c7f50ef12b3e1ba858b06b12b362b68acb839207d20b9c173014a022a564c1cb03860062563c4df05de15542884ac583920bdc2884ac38c7e19ba560c4930792100255fc58f0c752ae62d384e10a152ade55c8ab710fd2ae6339853b0a92150c2a7887b10fa21bc26f866f0c7a190c322887710ce0c2c0f28534956f19cc55b886f157219ba55ec4e703be14d255dc05705e20ce255cc53b0c7a18fc32086430c8a220c43e887710ce174418581e50a6d2ade339853b0a9a151c43d887d0cde137c31e863f0c8a220c4338ab58ba22ace0f28530956315d4308423d84a208f40454aaf8c7e19b23acc2e50eb21f8439f4aad8b8a12143574aab89a613fa554c3110ac60c32553c2cb05a2144a552c179089e1282551c3b507ed1ac618f809306351abe35886130d5d2a8630c861f0d59089e118822703ed2a7e3f587718fb21dc2547c23f151d2a762178196893312640454a9b84762a6611781f6952f0bbc2854a958b8a17b2549c30b08152a463ad834494bf0a3c52f49d184be2742547c1bf03dd2a360ff82a0832f065c09846df8dbe1d8a545c64515130a3c3374a49854a2922543c4850d592a1611c808a950715dc5384a818c6a0fa253fc6450cdd29f64f087e494f70ac4159808a835707dc0d581f894f3118425b4a0194021ea253bc5770cb21a0a53ac24314e7071c0fc4a7188661a12537c42f032e04da536c26504c600624bdc6450cda25ec52a4a6b89be1442534c7bf0dc71b8c3eb866a94cf290419c833b05d60ec23a5c7b90e9529961858661080d298e2e9860a944b28945294a618d06295e32a8657062128e652b8a3894bf295439286e18dc21f543374a5d8f861fb252dc2ef0a2129660ee825f0515295e19d833905d20ec24d3c64504a60a3c4d3827094ab094c147827094a7134c29f850094a3067c2188136949f0064526c2cb059a0ce2525c34711c20e0c1c282ff066d2926153808a948f1e943e18772948b1e8437087d50cd5089611281710115290e11d81e103ed29061c18385067525fe4bf87a0947f08ec0454a3d8f7a28ee3f487a094730cec19c836705fd28de3718794943b18d42718a1d07d528d61da83dc946716bc12383a30d961842512c7a10dc21f545124a318a9219b24f6c9ed0edd28be11f824d113926be4d787a0945b071c2b781f2945710a406b81348e3b1f8c38e4a29847e07ba513c98b0fa9289629f866c91cb239400c4a238a8619b2510c63507cd287e41289170115287606b801894370f1c06147a38fb21e8a50cc8c1102600624a6c19f1299285e217819f026d2856371877107c1284e12681f6942310cc20e8948941f09343074a0d8cb21a02505c56d0d0928262b6867e940f1aa4502c9e10f21280e32b84110d0128063fa87ba93ff048c4fec72f0fea1c024fdc079068a1bc43f1875a821b0a2c0bd810c93f318d41f1851093ef108c4fac47107d127ce32a85530cfd1e5e3cc879693e310ac34149ef8fce27b63f4879293d70f0c20349e993421ef24f3c6a913cb27843dd47ad8fb21eb239cc6e70e71278e2b6850c93c31fd43f949df8f5a1f643fc49dd8fb21f5a4edc4df13b3155c29849d78a3e265c3e949d582ea02f408549d388fe1aa24e8c2610031273e3fc87338fb21cca4e6c7f913971f643be49c98b5e092410c809d0c21271e239846b06b12716373872c93870f0c20049c18fd21c0a4dfc6e50e5526f606b83c707d12616157898493771f1c31349b98096049a4dbc4570d4926d6034821893671d344d8c0790dbe1bda4d7c6e10faa19b24d6c069015526ae0d881e893530f0c20549a78e5a19c437387de930b0acc126808b00b626124d2c41f12111b9637287749347086410a81ad040926863f487e6933f10ac340499d932a1f4a4cdc1cf036e07c24ccc79f132f1fd43d449958fea1cba4c9c5730cfd264600280790da21f8c37846d5800a1b54369498f8f861e924c6c6530cfd262e3f4876e931300141a286d30fa21d724c3c35708f526160fb81f9035607a2393c6e30e4d260e1d4824f0c1d1b7600286df0db926063f3897f8fd21f524bec72f04f525ee3ea89798fd21c9238fc6ef0fc21c7a4bbc297042925d62ae81e503ed25ce46188cf11920b641ec497186aa00624b7c65101e20fe22e3c1d50b8e147a4b6c2ef07cd25ae45a85491171) (q (ReplayFast.packedGroup 6 0x191414782530cde1f4c3eb87f50fb21cbc3f987eb110e2ee41548279112a22840e786890d561a942e2859d11362b5444c4bc183ce2f0237ac7b90de92f0611f8bc1178a010c5e083cf08f22ebc5da8bc5008a20b44078645051e2a2c4d687d302621fd420e87f31052204c1548841090a2e8a5e2c3cf175e2ed43348a7b0d9a0b025e0c3cf08f22ebc5c7807b00fe091402e806901560da423b844902b2035406d82e5003126b65e2866e85cb06fc0d58a8f041e158c4d541e788ae0b940f38bc1135a010c025852d079e2ed45e48a4914f62c1433787d30fbe1f543fa873d0fd21cbc3f9870b0ede228c42488cd117e204446288d704a609e413d80d116921a243558a5f07c206141108bcb834e008c59b4bc988ae079c5e0805f13592f0644288450c8a2a2c06887d70faa297c3ec87e9036e1fac3b783db07c2187416986a50b2a13ec44c85670a2926b617281e7079e2ed423c89ad17812f1e0db8724978b1f543f4876f0fae1f643f58457018a055c39283db036e187410c8bc38b2a1a925e0c2470aea2f04023880f100607cc32280d1036e297a4d6c247033226b25e0ca4914f62f04582c63f16092f06296866f0fa61fd4397884911460344129827914be073c0db81f283cf01841e782e503cd2ee615488a1090a2dda5dbc37508ed2ed61a3834f08ed292e32186451161273e46688d7090a232a4d6c3a71359079e5d78113171e11e4126857503ee07e40d581cf008e2d1420e82c115361b040f38a4b110a225c44a88a1051e094c13c8485139e2dda525c57514ea0714525801901aa04bc0bd80bd01160cf6034815885cb2ed419e82e49763201c524886897472ddc4208a4911ad29b65d18bb08a5302ac1bb806908f50cf61e786cb1772091c1d185750c22183c2d48529067a010c5248bbe8a5b0a3c1498846867b1b2c1d18247177215d43088a330b520cf4223c1c503f10cf61d185750c220dd41e7833d082a0bfc22383368a57034442142ff85960bfa223c60f059a01245d88311088a111c293852b0c7629b45df433d97460bfc19e452986ea01ec03f807d0342017c2ef80ab00d20834033847b03e60d4c2228447057614b42948a6d0c750b965da88a1110a0a3c129863f0d122244445888907461b2c2f0831308ae19bc3e987d70fea1f6443287f30fd6066c4e386a50af60b9444a8415099a1f1e23f86ac85cb19bc3ea87e90ede1f4c3fa87c7076a1f9c31383db06c613bc06985a505ca1d0c3da4bb58d962ed45db8864976b1b2c5dc86cb0746091c5da82a9177f23044e38868953b01140218807153a200a5dec55b0ba2183a5dbc3a31122202c2358bb71777094453d4bb79122222c5db4bb9848e15d45ca4bb78aea2ec25dac5cf0b5218325d3c415174d1f9e1da8b690cdd1a7e035815514da0a821eac645051e19b43ea87e90ede1f5c3ec87eb0fa61fd43e3825307aa25ec1f083db09f6187435243d584de1e843b783d50fce0f6434f84ef0c4d0f5631083d50a012ece2ca851494d7071c5354b9f80d22e6a287c1c709be143a573c3b507b527461c483850a6d175e0db84998ad214520f3c63d0c7e190c3228ae7126224044208863129622f42ad8baf083a2e7c18581030bae2744204805d03ce12625d8c60f0c220dd42c28358975f06540cf8478973f1074330830b175a11dc59dc44508861002573c63f15cd2b062a1866a8baf10bc330830b15822eb419d8b3b06b212e41d285d7173e10225d6c36f06d20cca4e9c5bf13a528fe160817b147d2eae06d813897530ab4155808a974f1b0c24b84cd074a29ea5d2c047009214da5d1c2cb059a0cca15cc24b147d0ade15b82b901152e860818136973f04040454b9d95a21f4a5cdc05b0155261e1a689868b4f15a42d38b9989c214325cbc043025d2e561c483830c1d2e4e30e83d897230ed41fc4b8f86920d4c23b4b8d86ae11da5c5c3930be92e2626f852e88fb159c285447988fa0d2c23c4acb80b22b2a5c3c81301152e16075847f08092e0e26f84e10bbd2e060df81ff041d2dfe0ff81b496fb06dc0df81c514aa00640628b7b828a056a240c3bb09020fd25bcc7eb0d492dde34486ac832701a40c9816096eb1f8436780048e871f443a14b73843a17ba5b8c6430a9219aa5b7c06103ed2db63eb87d90f7d2dae19a8aa906792b76219857700c20cf23f3c4610ede1e843f38b3d0d4a09bc56e4b69944e0f625b3c65b0ba214ba51bc31b07ea2b443a7477d946e1df25b2c40708120f242504b6392c6193c45e4b619296194445e4b5f882210125aec9970fc92d6e4df83da96b319543414b5785b2257221cc3ed07de0f0c21c4b558ec60d124e0c0d108c204a44e0872496a7109c3414b51884e2c9a5a7c62b07cd2d361ca83208dc31b843f34b4b880a0c9c2054b49852603440944b47836e07ba5a2c061032a04e40d580db1687035400c4b41876a0b641ee8a4709f92cfe219857700c20ce226dc54505b6136c290851d03a617044c444db89b2136c4c44b3d88c20f6a59dc30b158214bc272835896631dbc5988b398c3a0f6a59bc0ef01da264259ac25304e12bfe16c8afe96670e4c1914b318ede1f9c1f086a505a6165428947258e4a1dbc597c2710c4a0f6a596c6c91657105c3404b2988362c9e2bb8682964b1b1c4c94b1f8ae615b458f8966964727a42fa4b2181e2) (ReplayFast.packedGroup 6 0x94c5698a4904f61aac5bb808d0b9205ac03c86f70de61cec3e887630dfa0d141db848b07b6032c07c4529847e0aa41478645135a19bc3e987f50e5e0f3c5d78529058212f45ea4529851e19144d6866f0faa1fa43b787d70fb21fac1e78baf0fce14a24ecc9c704021a6434f82148a5314a452447e788ae1654352861d0d120f6448082d9138e16ac4ae4775879e2ebc3ba4409848e10240348a4907120e0c3064775848e1b2c160447983ce115c33483cf171e2ed423c8885112e22343228a8b0fae1f5452587d90fd222643f587950ede1dd421d884501a2297c59e83e1036e0ecc30e83b505a61a9444a85950a2a1f9c32e888d101615a42ab889d061e0e4c200847f09611f9e44b888515161f543f4876f108a03441f082d30c8a297c0db888d149622643eb87d90fd62cf430e86a50b2a14543e987f50fe622842b48557113a226c3dfc5c50d551dd63ba87798552221a3bac89715161f5c3ec87bf0f2a1f4c3fa87790e5e115c4468a4b1132094c147864511421f9c44a8775046a093444e854f072617cc2df85c5113609e426f8661039e27623bac89708ae2a2c1e78baf110e1f4c3fa872f111a292c44c8253051e19144058bb50cd21dd23f3c3b50fce121418a477585821b34524856904f2016c388c1cf03ed11e61e78479176a079c3888645160a203c3ba852d047e2ebc16086c114f601a45cd836907551dd638886450c8222dc45981e711522c1430b861308ae1dd459e80d1108e2d0c45147758ede1dd43f487990faa1fbc33986a50a76153c2ca88b9145e2e5e36085d10c112d0e40783cf08f22ed45c78669175e2d0a388c3cf176a2e3c23c86690e220a3c296880f175e228c5a1c23f05820aa452486cd00d2016c5cd8b810c0a180c0fc8977038a2d0c0ac4711847e1c4422b81e70cde1f5c3ec87eb118623344518a4b119e1f543f4876f0f2a1f4c3fa87f30e5e0f3c23c8bb5172e2124068872507b606dc30e86a50b2a0864034876f109203441f082d30e4a06dc1ed861d0d4a165428a856917912e5e0f3871108ae230c46688a31496233c4098b968ddf1bbc03c431589620c541fa4b97879e2ebc129866f0fa61fd43978bb50cd2071c1608bc114f609e436681cf0ad207c2525c54d07a91c4611f81e70cde1f543f4876f079e2ed433487110876292c0228049010620b440180d1167a0ecc1da88290806101c221865d09411c465258711101d292e1e78bb517822922388c66f0fa61fd439783cf08f226b41298baf176a0a9c1528bc104f6022c0758b968ddf1bbc3f08710947f16bc3acc1c70a2914a6034840992ee05620f3c4570626079c5dc84090a5a292c2948889111e222c448889d108a03443378a3f0fae1f544e387d90fd215ec3f5876f0e4a0f6c1f0861d076e008c352859d0eb1292e3228a4b0336219a294c52d08ae14a451fc66f0fae1f54421887f0fb21fa406887eb0ede1c941ed83e1036e187416986a50b2a16745d3887a8a5314b422b8529114e203c4568847138e034433787d70faa1f643f488a30fd61dbc3928b6b147d14a611f852896d7091452445298a5a115c29488171042200c4e380d10cde1f5c3ea87d90fd2204c3f5876f168b1c9451fc20107b606dc108861d178514a62968528942f01fc03e82ba8a53066c2358457079e14a451f8a17168a2daa5d8c66f0fae1f543ec87e90fd61dbc42488d311ae0344344872507c21a940db82d30b2a16744678ba78ade14525b5ca7b04a619bc3e987d50fea1fa439787f30ede09ec075884911a6235c0688b210d120f6c46586ab076629942e288d0968b094c20a866f0fa61fd439788491642232a51fc383070a24a442980d10cde1f5c3ea87d90fd21fac3b783db07c218741da82d30d4a246c2ce8415124215bc1994a1788d6066c2948a48930f07141074529874a017c2944409879e2ebc5258987110a219414783cf175e2d14448880b111610bc22b823b049601840458a17147e040425f889508122daa5a2c253051e202c445842f00c22d1450b853b153b03ac336897d8fa61fd44be4987879e2ebc52581e7130e2a72525c64514962c1440788ad174d261e2178baf051e2ec4453823f00c204e450b80b717a6261c073800b038a00b40fc81ef0ade158c0f4822904260dd42da4bd380c208fc0ab80db00320b941178a8e953b08fc54e4bc5870e0e0c2664bb1808a010c50b440985a61f9a201c4030c56102254ec3cf178a2a7423d8bb0953b044c5e989ad153911ee1a3834f08f52f4e33787d30fea1cbc1e78bc5085e2ebc4d68bd514922f4c4514bd5915a2f4e1298bd184f62f3e0758132978b10bc5d783a500ba02ac0348067142e04e405b80e69773079c189845717722f14444888f110a22744228645151603443eb87d514be1f643f487eb0ede0f6c1f0861d076e008c35284fb0b321d662d0875906892f165e28645160a2f3615488a2978b14b433787d50fd21dbc3eb87d90f2a1fac3e987f50fe61cbc1e78bb508ae2f045e48a49055200e440f8815105a20e440788031082094c13c827b01a22f125e4c76f1026212446988a3119a22fc40888c514f60344129827904f6235c5e2c72507c21a243558023034e1a942f185c914f2061459b4bc1879e11e403f8199048a01a44d68159089211dc1a6837512ee268a5dcc1e708ae2f044428897113a))) (q (q (ReplayFast.packedGroup 6 0x2b2410781b100b62a3a34fc12d175201a415582a302ea0574156819301aa053c1ab89a3055e0b04301c6690d9a180c5cd45298fe61cbc13d816b16ed0f5e06281b712f50b962308b1911ad08362308ace825b05d41728a7b160a1a7c1608a4b119a1b2c106812d018a056c0bb82bb045608440db81c711ae234c467859d0a9219b43ae87d507ae14a2096c69f05ca29ec1608a4b119a1b2c1068b3100d601b458286df011605fc0bb817b02b603540968a6f11821bdc00c81cf151d1b7e1158211036e071c45188d3119e15244bd420d966201b45828595041a1b7c062815b02ee0aec11781f103de14ec030866d0fa61f543fa87e90fe61e8446b88d311861a2435585c504de234457a8557119d1b7e58286df011605fc0bb817b02b604b40f78a6f039e1bde45182530dee267413c412d80c204b41d784c68dbf2c1410d822f03e214ec33687d30fea1cbc3f988a311ae22fc40888c511a6094c4bd82790d121aac3ae81a70b86171422e846503b20d1436f871a966305740b08b3102ee02e415d814f04560d2c1ab8353041e2b242da4a4b85822c1433484a708c21b3433788a311ae1f4c3ea82530d122c643fa87e90b2a1cbc3f9876f04f209ec5d186ab039e03ac4e785bf166201b45a280c50266107446183ad14962d0c3054b4588c20d541f081b709f607c45a1c569119d2cc60ae821502ee08ac15d42e58d3e01fc03e806903260aec0ae80d501b6053c1a5835706a6268c00c807f1736016c17282c10c061b0c1d5469f949201a40c989c702ba035406d822512ed0d56230869e844b2e6c5c081c70582180c1b5801906aa16d2052c0a504492c66344863f159f1b843524ac180d2271c0b0815d0066051407247e180461b3e00281bd0d9e1f8438a4aa78a8e19aa3adc221034e1174232848f0f161e243e887e30e321d6c1a285cb03b126ee3fa89ba951703ac0e7827c88f301a40c9821501aa036c23c4a5f93c21f4a4ecc0c5036e29524e3c15d03cf0a5c107417583ce05d4447437780b62e6c09c8377005a01c24d6c6a9130311fc200488f8546221a0bac1e702ea1f5a3f3c37506ee08523ebc2a310d11bde4698775118505d60f386f7047e05d23d4c8c7170d05d60cd817505260b0425f84bd8546231c4098849173e2ea20bac2a308d6115c463881311822ea403481751092034434f81b704322b3c10741758546231c4098ba900d20abc46b863f033611ac16084bd135a05640ba81328ebb1a24557872593021a92385c2a310251bde11f86f703ce0a8c40983cf05260a8c5da8669055e0aac5d4819900d20b04366870b10920f3c5da8ba903322e6a385c3690c0611dc1ab89a28def079c151881303ce0a8c1e78bb5055e2ea45e0863f11ad1b4e068869f8e4a1fa43ea866f0c32185c5ad82708ce71904560447983fe0062204c5af0a29079e0f3886503ce2214448888b08f2115c4e384090c8a0a3c33787d70fb21fac3e987f50fe61cbc44387d50fd215ec448880b111e2224404877911421a2435285a109b71a243b7825314921bdc13d82790d56023406882210e4a2f2c1f0440983ce1024443447b8a9a19c2204c1e708f222744488885051e1914405845705522284344866f0fa61f5c3fa87d90fe61fac3528595145e1b2c52486ab07522c6218bc05b025d079e23c81e708f614b418b88a9101e22b443388a316d619ca18bc45708f614b40f38479062e191433787d30fae1f54421886f0fea1f643f480d10e5e1fac3b7872507b60f840db861d05a60b64352887b0b2a1454204856910fd102622b80d10e4a06dc3b783e105a60b6443d85950a2a0b541ed83b70772008c438886b100a094c3228599068a1d742ab87d110fa1b4c00281d304f10c5e18b88c30c8a115c33787d50fd21dbc4638849177e034439283e1036e0b6446784e116610c5e3228457062e2414427881b11b603445b589c70cde080434c87d50d3e1fa45e3820e862f094c32284570cde1f4c3eb87df0faa1fd43ec873d0fd21cbc3d487eb0e161dbc5698409070e0e1442980d10e4a0f6c1f081b7076618741da83b9076e0b4c16c86a5123624842ca8515062e03ac205862916610c5e16c892105aa23741bc8645024a0c5c2b485571252136c4924409847e191433787d50fd21dbc3eb87d90fd6115c20488171006271c0688b448ec72f0c10844098c8a26b433787d50fd21dbc3eb87d90fd6115c204876311f221342a780d112f60f6c1f081b70c3a0b6435288f10b2a2a9a3b1c76313b110260cd86cb08121d8e15487e688f711e423d8763114525ae11f82c08eeb153c3354763879e2ebc43388ad101e229c4e382010d321a7c5b582c1149212fc5cd4673915a229c4e38699101e080434f89d9041e16542d485ab036e22e44b588b50ce625fc57a45298fd21e84282447b851e191423c81e70cde1f5c3ea87d90fd21fac3d0847b120a206c461886f0eea243c5b5890511b6271c34c881b04021a7c22b89d9041e16542d581b70d4a242c30d854909fd11ee23c823f0c8a0a3c23d88690cde1f4c3fa872f04a60f3c5d789ad058212f45e8447b88f608fc322828f100e010c02283cf175e26b4097447b8eea14a443f847b0dfb0aa4441447b88ae044c322828f0cde1f4c3fa872f0fe61f543f4876f079e11ec43588710fae1f643f586890d4a16642d086f78d12) (ReplayFast.packedGroup 6 0x25ea23cc65108f1006641c80188f9720b43e547c990061f223e1c83d0f851f0640787c08f9b209447247b990521ee23d9c8350f651ebe40387ae8f3b20c43ce479b90821e6a3ccc80b0f311e3e40d878e8edf0e143b7435990420d6239dc81f0e750b3602482cc8bf308cc2fc46f5870a1bd236fc0470dbd0c461c28310861b0e14186430f870a0c3a3c2c8210f090c261be8308860f0df4183430586fa0c12184c2c506110c1e1628306860b0b141824359902e0d6200bc01706b100360068358802b00541ac401991f200623e5c8ed00311f2642680188f8723f400c47c1914e00623dcc8e900311ece47a80188f5f21b400c479d91e200623cdc90100311e6644580188f1f236c00c478591c2006239dc8df00310d4e1a98018859b0b3400c42cf859e00621a4c34900310b2e165801885a30b4400c471b8e761c6a376c73b0dd90d163c78344800b1e3c00246d78f721b5a3a2c7b90e890f063e883c08e331f4438c47498fa21d223a0c7e315211b463f186d08e7b1f8c3a0416d8e7a05b23b0c7d90ec11d4e3ec87528e1f1fa438747818f321e023abc7990ead1dae3e187c08ed31f0c3d747558f861d522c1c7f50b0511063fa8440816b1fd405a46278f9a189a3b3c7cf0c4d1d863e586268e1f1f2431345838f66160a26ec79b09b91be63ce84dc88831e1422043c18ece0f02379c76b07811b6e3b483c0868b1d841a2416d8e1e05b205ac6f9016901e63798078800b1b6c00246d78dae00122fcc6b50b0a17e42ee49d5949a28e24e3cb9514d926ae01e8b369347003456d497b859a2982460c2d11439171e32785c68a1f155c28747f388522aea3d0c53f15551dbe1668aa88eb715a453a472f8ace28ca0ebc03f03ad076601f81d887830b1c1e044dd859213721cdc37b073512461bf8490891f0dfc24742e785860b9a171c2c305c5014601d805086130104184430780820c1a182c041060903e601e80f88e5b0e245c14173870e05ca37ac2cd14ad0bee16582fa80c7010c03143af87060eba1d6c38307590ec61c183b087570e0c1d54111808a0442085c0450215043e022810e8dbf08a44d545db8712176a0f4c04703d112861c384a085f30b2c17c42fd85960bf22eec3890bb913a616884e8894b0e1c252449f870e127a251c38709450c461668310861b0b3418645df8712177a187c2cd061d180e1c38aa487e701144ea414f870e0e0c1f9412d825a053c43445298b8a134c28f44db91a2151c46143d78d86125c264414f825a053c14783d58546219a0a7c12d10e60a8c096814f10ce0aa433787d30fea04b444183d510860f5c43f87d50fd21fcc397887110d620142948b190b42166426d452984a619bc3e987f50a5203443ef873d0e5a29543ea87e90ede1fcc397887110d6118436f44998cc20c2c2974479876a03c41fb43d781a219bc3ef873d0e5a29540db87d50fd21dbc3e987f50fe61cbc12982a9110614a41eb8b1907c2165416984fb093221ea1ebc68904a621c4435880508c211e21eac2a3025a053c33787d310ce1fd43978253149209e413d805b039e03ac0fb81ef025e14ec1eb41938dea01e20a7c64510cd04b60ba83cf025a0f54149852d10a6064c0a743d587aa180c46343d587aa04b40ba83cf0c06053e15582ad029e2ea2301c2a307a911e6590827916ee1d6c35543d587aa22b43228253025a214c33787d30fea05d406888dd06f2231c3ef873d0e5a295423c891d070e0e0c26586c3126214a436589290faa1fa43b787f30e5e1b7a23cc1b70cde1f543f4876f070a23841c38461167a0f841d9861d076a0b4c106891b0b2a13ec1088219124207fc0358019028a056c05b840b0c52144a1eac3d511460f5423c812d02ea180a38bc4df0a191b7e068868904a62b4c13c827b0d562ddc59081a701da08842e281d90eb61c5c1f087e300461b4636880048c070f3c36f8a7b05660ac40a7c06902ba058405c814f01ca0d5c00581c50c051b7e25382c10d962cc4034806b11ae1a24322866f0fa61fd43f986ab0702094c2948b770e5e09e40e78ad30fbe1cf439688bf109203445908a550eb606dc5d8806303dd0f56096817507a911e6096817507aa228c0ba812d07aa11e2301c205041d11e632282530cde1f4c3fa872f04f2073c1e782c108f229ec034815d02c2031405c88cd06aa03940db84bd80a607ba23cc64504a619bc3e987f50e5e09e40e787d50fd21dbc33486cd05ca212446680d116890b9617288cc87ab0f3c0c942258d1208320c9cac1149104b60ba8113025a0a3c0c98383097a22b20c9c2c1044a0f545d482ab055a01a40c9815d01aa036c0a7834b06ae0d4c4d180190dbe01a4157860287ab089414788a2844b0a3c1518a49114e01a40c98479138e035406d8224825b05d409683d50def22b434fc2a3118d0fce263891c87ab231c322838707060f54263866f0fba1e643ab87df0e7a1cb43e987f50fe61cbc26586cb125210bc482854f0d8624c434484191236094c4708b7d04f209ec5bb86ab039e0fcc2e281f103de24942ab804b12420b6418f43d58cd224741ea82c105521b321eac6450cde1f7c39e872d0fa61fd4397846104a623845be8279039e07c429d856907aa2482096c175025a0b0415182ab055a2ea4034819302ba035406d814f06960d5c1a989a300321a7c36fc6cb0b6a)) (q (ReplayFast.packedGroup 6 0x107c33d842b1186232c4648461076a1af436388d7139e234c3448649072612c450387910f2617144c588d11846137c56d4c258a8a0c0c19043158f2e0c541ec47518cb21a0c3a88c2493df1a944f784b08ea3196434188cd18ca234c2bb86bd1186235c34487508efb1df41fa4c658cb215cc3414c6388ae0fa406e8868962714f432385c5162514a629e8528962b19242e28b14988f16744674b2d8ada1a0a533c47f1385273630a861b0e4b1c943354751894e1af43a888d70c8e171407581031196273c1818bff139a0fea3a8c5770ea2065443447518a2e2cb446588c30606193429d8a67086210ac46688c9072611843a88321009604bc0628c2b055e273a3a8c8c908c20ed43a8898b0ada25ca533c303141a04dc36486bd0096233446b83930b8a1a241908a6717fd2cb620f8659118e204c5068b2d0d7a311c62e4c61983e0fea4ffc9ff102d317e203840102fa02dc0854c438f7e186c28e47338e6e1ccc3c087f918853176201817f16c9316e188841b061d31065548c410a1531662b0868298af04dc09c80b7022131561c984b493db27b41ec4c4d8d1e3132629c3b507e9314618d851d132e1d3a627c3c307cd313634889fa92f71214530897b05ae0c6a625c6210a39312606f83eb005604d2623c577061d3116590862507ed310e1fb861d14dd28e632a8a38988300dc17d4c3f8aee19fa61ec6551877158433f4c3988fe1ada61bc5c5152a2806500851c986b17145034c338a3a1ec43d687810ff20fd4074c61d17fd038e071800901d130c65d48c2f833230b612582c093fb09f44fe812498570ed41ed83f51853262c3bd4c278a82134c1da8c2705b2115c27e8a4707b1309e181864d076a134c16c8b4109fa1e7c3d38ad10eae0fe41fa831b063e11fc1c58117098a10c44244c258ac22342580cb010245308e1da83cf12e530862118680983f1e043d84c1d96b62ffa58bc655162d306e26f8534982f195c20889c2845308a460b4c19837609c25fccb2117f211e260bc1b10405305616c84d30c9a0c0c5a08a350eda1dcc4cb87550a3a178c18d4c13860a1d245814c1182de042a607c7690e6930361f38c0b87d2302601a82fc980f187c3554c0587760ef44c44c0384be098416540f393f62c0c24386d501e62a8a39ec25904b61b42375c2e30e7a1baa600c2ef0a2218d41f549e58d5227942f64bff8c9212143544adb8c922b444f083f515b61aa25fec3e116fa0b544fd4bfb89fa18841ec4bf98f021cda596c6591659281e50384b097ef0ed423086a50fd61dc45fac0d107b52e9e32b8ba6942b118450a86a497e70e640c28a7897e315fc4dd4bef88c20ed43248485167a0fdc08a84b297db1af44c64beb88c20e4c35283230ea61faa50aca150fd526d612289b497d30c041904be7919e2b544614be588fe2dda5f1c16302d612ca5f0c6210a41173e2e786930d6d135e58184d70da92f7e402886b13f51ede123812c85cb1b2c36082e4868b16941a287b697bb0edc1ec4bdb830603bc093475f8b861aaa233c75f08cd2f662328bd78b421a9204bc0970be92f561bd837f09612f4e16382c307b12f4626f85550a192f2e48f88ef105e27ea549c66115252f2627185128b2f167c2cb84fb16aa1b741dc80c907b91fa648b87e886bf24a400b800d002a00621aec35f06ba0f825e3c2cf05a218ea5e0c37b06fe12d21b1c36307c12efe1ed836107b92ee61db89ba88b30edc21e83da88830edc22c848308811bbe0b286ac83131bbc0c44bb587020dfc3544bb1858e0b244dd4b2b8cae2caa5d7c7610ff12e9e2b5841b0d052e7e2e286470d512e3e05c80e4970f12d42f486ae9707165c26a84fe96fb0edc22c83da88fb0bac23e4b5b93ca17ba5a2c04b02511fa600687e896870b041568a84966f2214598c6590cfd275600689d495eb194c32c88bc807700f401d812495572aac2034adb860216fc2974ad394761d42567c0eb02492b264568017001a00543e04ac187ee2b443804abb947613fa555c10909421002554c4df0aa61432552c52f0a6a08c42ee4a918d5227341fa438d872a0e345304a7586020c6a537c649150d29b620d855f0d051efe32387be8e1303c41da87230e562b4438486e508f22bdc1ed4a678ea61fe250ec00d143926ce00689b291d323a41384a61890612244fd40b5877203b405a4a33801a28ca52bc3b907b5292e52681288d67100c20386b3149529363aa8706949718d42974a398ab219fa519c015002e1e6250ec017002a28624eac017002a1eba3f4c0170fd11e363c6848e9367005c00a87c285b70b6c1f049858e6e1e041fc497b86fa26cc18449018caa195c4a248fd8aa6137c47cc5110a1a0dc417d45d58cb6175429748f580d2083a478c63107d123b60e78bcf04f923a64bc873091cb1a6c22a48e1852e0af410a48df88061014330830e84af0994131835284ab095412b86d491b7229c3f3821506e60fb2453c37506e20fb2445c053015521b6241848516aa1b6436d86dd09ae26ea426c26514351fd6224869b0fea20b613182a0904b04e409784130221205e129827a900f094c13c47f58d360d4c0a58265054114ce29986290a6d052e0a583528fd300543e647e385960fb238ac1fd03fe1e14045406f806201ba0decb750daa1c5458185a303791f6653389d48fa30ac44c247cf870a) (ReplayFast.packedGroup 6 0x14ec2b9896b05b218745f588d293ef195c0ed81130be2204c39bca0316a21a0c2b0830f0d7a311a2c1c4871656232a243c5f111461cdc312865103b603bc24388cd13ee32540938423085a1c0446488c315a230d41fb88d1091a160c61e44878306121c5608126992b17c445187370c4a19440ed80ef13ee049c3808ad107ee123446b8c8f8ca61aec34049f783021b2416047378be2228c32881db01de323c3808b210e6e1e040928127018a060c0b288cd10d22fe41fb88c9076627da649c6c90d09323e2f888a30dd2076a644c30307f51c1e09385f50ed61c1a642c17d021529b632a8a6c96571b24595477f8c9e03c4181877f07f21894310827d181e14823bfc64f0f061dfc39c876904fa188c29046b386161aca635c4610965311634486a70be2228c0ed80f10ca20fc446689cf14de1ffc3fe87390f023112631c62507f128163568a050965311e1e184110cae305c4f58c5f02fa0fa422184a0986b193c078830317212d6e5ad86aa94fb27845ff41db83b6230c4248577086629f446b86530d0529f63538a7c9847195c5944a7d9092076c46180610aee10cc2f88869032a04dc54d817b05751d5653e87be83b721240ed86bd0ea92b4e27e8ad306351d56329899f11920c4c40888bf118a19fc3408c8f187a15b420f84310eda1dcc46888cf11962334079cad1132e1d544c780f28d73194c35c899283b7235c61185f11146192c0ed876d13c232324b5c5730ada311c46941db91ae308c2f888a30c961a240ed88c912d61a1434186c70d9218ac32a865711a6233463188d1139e0e4c61a496b91ae308c29d85610ae615b446888d3119e16744b586c9119a0e4c61b88cb190a27a20edc5f11146235c611864b0d1221a40ca81db08ae118446686c9099e1a14264838b0a7615cc2b68c8b08fe234c467859d13c9076e0ed88cd0d9225aa0edc8d70d1221a40ca8c2318d60ed44658657165a233c16c88c710262bc406281330272040407e804b00b601540458a190476076c644853b0ae6234c2ce8bea991307c40df888698d70f3c18983d912e60b4c2b686830c5231ac2884c23862617c420f84310856232c46688c908c20ed46448c2307b215b41698887047e071c6388511045e137c27181e89913235c64485f11146192c3b68c9193c22dda647c67f0ada308c3404c8d91ae1a245bb86ab19161a1434186c90cae273a645c5610ae623442e288d29913107c21889ce990f065406e81329847107c218842b1196233461188c892d721a4443819512d527a634486a513d22a52642c46111920f0c6314c838caa154c3414c818ca61af44cf4c7d8ca61af4340477d8efa12c2611c461184517c62f888c7102621a44438b43180706645d444818be2120446787518cb22822240cc7d11a6300c2ce84811186106c219842d119621244668c7908c21dc43f586a50d120abc46b448198fa234c2ce8c0305b21d4420f84171092233406884810c3a28523a8cc7d11a616742f888cb076a12044668c3d0ea1120616c854b0626167427583cf08c225cc3b98771131e1fac27e861b0d4903ce16c854109a619341818aff0a021204358851d0a42168c2cd81bb037208840794c7d8be231ce32c8992984f28d41f088cb08c2105c4664c038cb217c434049e78ae61a123a8cc2711a1160e35d88d683f707ec2c145f18be21b2446645f18ea221244f385f101a223222f8c6c70be2234a1f1c3e3180618ea4f3c9e718e607944688c7d0be22322634c4b318aa230c2138c648be317c463981e511a219340f081dd094e0fc43a886bd11ae273c34485c50d521fdc3fd89a10ed631a42ca859d10d2221c467856d038e319c63fc2ef0a2931f62f8864d094e0fc41da8b3d0d8e1db446989e10d7a235c4e786890b8a1aa2632c45710d231941f783e905e20f1c50c4c7b8b92170c4fd4c79876a034459e4c7398e6279a63bc027006607d263ac02b006e07d2639c65918ea1a0c25385f107e21d4442488130d7a235c4e78c730fee1ff43fd898b0f021e5c3b48bef119221a421388c3061a0e4c62a84b10302115c63b863704c2097c29a8a1911a2268c2a28b15119d31de086828b01b202f40ad4c758be215cc2b688d3119e30dc35e88d698e719245bb4c378b3a192429d85610aee234446184d307260c0c61b4c718ada071c0f84c698d121a9422b8869110e08fc6328c6914320f1c1f48427118631be1c98c6d8a8a2a52634c1c500d60864107858b0409319606c80e1143114de2b085368be317c44f3c6c711a517c64f385f1119104862ce82d90a9628540908bea93cf232c35e88d70d121b24466865910261044341853b18ca230c1c9856d0ac2233c468830f0b3a171432389c3152a11fc4f34c658cb22ca22f8c8cb0cb217c459488c28be31b2446684610d7a235c344875110920c4c63288cf0be231a435245f18ea2212436488cd0d7a235c3448c65119e17c411a87e513c215b43df88d103ca07c4635c1c7110d31962ce82d91647034450a45f18d9223341c984610d7a235c34485f1119e16742a58b230d4917c636488cd0726118435e88d70d12196463586a50fda1dac2fa85f10ada3192635c3130ea231a62ca888710d2319e2b6823f038e07e44da85150056018a632c5450b7e234426f8ab295b716741c98aff14f21e5c3d347518d92196446687510866)))) (q (q (ReplayFast.packedGroup 6 0x2fc29b8531064e137c0fa81f7150a073205fc1e5187a1b1c13082330d6a0a2c05f8b75157e17721ffc1e507fe2c1e1308b0687ff158461e81e507fe2f4615e81f696eb139435a85dc96b7137c0e481c1059a14d21ffc5610d0607944e8804316520ffc145825f059a014c5d44b29808607942b089d10a6e14d4317863709ce0a2c5e3817b0466014c0454327864e0c324eac87313a927b64f684b095db195462c4ab3860619242428c330c36188454843cd879a02e422a4a9b96721a92539c3dd0c4213f22cbc4fb0b2e0edc1ee496b8c32188c4b5867094c72c0c36d868f137528b60e781ee89af135426b49f784962ea24e7c0fb145526be0818665082627aa39fcb750e7e0b8a4b5c97f09fd204e07f813682df04e40b781348e0f087c10e851e8ceb0b641ee459183721b5226dc1990b210cae2e684e509310b962e684e50a61081601288d50a76081431e86410c86191431f88d11196228c46b82e511a6174419584df119e1534461830b03ca14ca195c53b15650b960f282e483d707ac19b42e5804a23542a7854917cd081617288d3004a23542a488cf0a86234426d8887038e2b1c464823f0a762f442d5832b03c6077c102820f004a2354463881310d204b40348591831a022a195c1c7047e07c2172c4db0cea14ec01288d50656233c29f88d1110e09343e989e1004a235446388130b221c1c46682e5073a0e9c53d88d712d6232c330830b093214cc31a84e503c62874045849d0802102c207816f025a23224b5c7d30e5f1a243b142e5849a1c1c46689e1004a2354307860b0d82165446b82e516321a24464872f14de232a3b1c9e114dd1cbe24c840f09ce31922c8c5bf0ba2235c34486aa8657136c33a87dd0f2e14ec397824d110e16bc0e38763081208442c8822d0bbe081436081b10c220cac5164763849a16bc0e3860b08120cac3ad472f804a2354463881309be221c123872f0b5e233454b88c910d204b42308181031a066425b808b0716298a383c6cb0746183a26dc53b004a235446184db0a9a153c46788d3110e1c1626f85af15d919d6012866f11a917c604880930be9076e0ca82c0823b26bc3d0411780be0cda012c5f11146076c1468a9b13ee009429d85610ae625ac2bb86750cf6234446988c303b6044c2f888130d9223343828393119627a42c18461119100962f888a3004a012c383888704a608fc0fb81cf038e233c4fb86c711a629cc36488cd1536192c34481db0226204c08e89950ec609f432b8583022e2ca446488c305b2285208ec5f1114600940258707110e094c0df81b713ee1b2446686c711a62a6c35381db0226204c391879104e2047406888c90b06273c63447078e0e07e2539c59d110e233c11f8a7295b710443414763919a2a6c34486a703b617c445188cb139e03c43b149f793ee30f446849f79536009402588c7102621a44438c2f047e0b044fb8181031a2334045822f188a07dc63888cb0a7615cc2bb88cf1406234c4618adb11912a6e463881311ae1af45f54973878610441f447638c96265456889e107ee0fec5ff8625060216fc13e81cf0a3614cc4684025804a1c1e11f8886890f092c53d4025890e076c08985f11146204c3b188cd004a23242c188cb01e225cc46b86530d7a2fb435c8b51058214ec4b588d3118606041c9870692e7204c2f881db02261d8c01288c90b06311446540258ec6121c5ad85f111461af446b864b03b6044c4638813057e31144b988cb142e2a6c0458177184a073c01281f9036e23a612980d111d2201a012c1db0226308c0318027004a05644344c258cae30940fb4a9b8be21af450b865711ae25cc0ed8113045e2a6c612c1f100522ca40314b5b8ec6121c4638813058205c45ad8beb94f630bc4344b5b83b6044c2f888d70576311403f822f119625cc34281f103ee106c560c02900c525ce2f888a30c961a2429d857312d6322c5ad88d28ec727dc434448792e608d443489f7119a11842f888a30ec61af436388d711a61a2432584870eda1dc44f087eb0d4a17943554487846a21a44fb88cd12e6121c5608beb119d1d8e4b9823510d227dc4668461110e076c06888c710260b046178181031a29ec09489c10116235c38181b704561a244d0876297d7076c0688811117e23142308c79167a2df41f08af11196185c30e82df1186106c2bb86850d7a1b1c46b88d30b3a1a943f287ef13c21e5c5f98b2798f61aaa560c88703b625cc06888690be2228c1298235022615b463881c717da073c46b86890c9627f407888cb0cae2cac5d38b2d0aca23344618c67184e234c230859505a60e4c35285110fda137c3b58c6d11a127de364819b058125ce4648973119a108c64788c9119a108c2f888a311ae192c59588cb0d92324c61e853b0ae615b42bb88d111a6233c4618c8d13be2c524b9c4a7046a076c08985f11146204c2c188cb01e225cc32986bd0d722d4461e82c111a6230c46881810726049c5268c2492e7232c2538c4511ad1cde03f80628e0b2cb43408683119e1af436388d7186e234a2c1c65708221cda243c2350b0623344b984871196106c4618411119217c445181db01de060c09387050f2a118463584b709120e4c46b86b911a525ce0ed82350b0623340c184871196195c2f888a301de2cb446789f7119211840938703164e262c34188c312e6) (q (ReplayFast.packedGroup 6 0x89e2fd8611131a01fc1188226931b177c1a683ad0f63028c4c645fb8b0a17ec2ef87b100fe089e1138ac103e131b634486a898d31824307836b014e0eb24c1c24d18d207c40fb802900c601fc4c183a90bbe16143084c69849a1ec41d4822f03d2002c03181aa98cb0a3445b4c61851a22a2313c3f90f02189a61cc2c10562136a61bc5bf18713096327830301e2318428e4be185520092500ca010bd9127e35b817f093d2c6e1f583e906de0bf24e9c1f1005207da3e7c25f16351d8e1208053088d1ad65f083f881d32f4407487630aee2fb42f340e98d121d8c07489d317a20a3435a8c2311611ad614686b5023e30fa35ac80f0aee109c5a887cf0d0a18a431586550d8e1ad445b89df116a30762ce8c1c94fb309c53e81f693a72f443b18577184a30da3b1c5770ec6309442c49d1861612644e984008ec71d8c42f8c6910b6274443180e91846215c344859d183a217432a8b5118ca21543b683b50a4d307629e85c518391d8e4e888630aee1b1c34284270836215442b86890ec531a65d3885713a2218c401857718d218a431586f50d121d8c42a84270d6a1a123b1c3b50ec631b2634cba710ae2d4442a83b518d231b63b6852698d32e9c632c85713a21cbc4314c4588c2121434487eb0f2a1fe435284b10bc62ffa619c577184b10b464940e997a203a255fc1c7114129f602f8ba8935b1b1c4af45e98d8e251a2f2c30b067103a60748a7d0bca07144d685e894fb17a407481bf135b0a3444245e58bd22afc35e85e70d8e277c36485e5084e106c61245e7851a22f22f2c5e9157e1b1c4ef86c9186e1af407481b70bca30fc230828d01a21f0445e868914fa22c432b8ba7079622d42ce86a50fca1fac4f087710f462cf45ac86170c4222dc27f830b0bce26b22f2c5e9157e1b1c4ef86c9186e15dc11a8c2716a2160c3158beb16ea179422b83e907ce0b2c06c828d10cd1ad62bb82ef152e25b419c833306ea017c35a4abf8aee08d461385e90d0a109c216841b157e30cc0124c3f851a22ba61bc28d116530ce6198c2f122e2922619cc2f05522924498891b023e2472613c043008e07da55fc5771662219c14685e98bd2218c4e8c57717d917a62bb85e90d122afc42a842716a2195432b885d10ae309c3fb89d1192621624e8cbff0b8a2742613cabf10aa2d4432a885d0c52109c2bb88030f9e03a42f481b714761b1c42f8b5910b60bbc54b833306720dac05186b496b316745d24abf8bd227442bb85e901d22afc34486c910b2118442281c710b6167435287e513c22d643414be789121ab25d2c4d30a7a13fa5acc6550f7e217255fc42d0836216442b84610bca2746363885e8bd315dc342842710aa10b442c841b0bd2215a4c6c1f70bd706ac0f445e9890a08d423086890bca217c3b187910fca12c4352838b0b2a1842293c26d167903a611a857703e207e40e780e90a4e217c2f48685065a10b420d885910ae263443186490cfe30f4314885d0a2217144e8885a8bcb1a2424285e48bd303a4293885f1846215c55f8427085a215442c86bd10c61a2424284610bcb17ac5ff85e90bca27ba2f5c7f70ffa26843cb86a50bd612c255fc0e91846149c42f82350aee07c40e785770d7a1b2442c8b5910ae218c32486890aee217455f85c50d062ffc31487f714b614444c5885505a62e92594c59d0d122ca2294c6470a51149e2bb823503f207c436385770d0a0cc433f86530caa1ec2082c6bd0d8e259a074c57701d208d408281f10a4e15dc33f80470d8e24a41468ba911712b9e3638950823f1924344848508c229bc50287f7023e262c5734b878d8e24ea082cb8701d215dc33f86c90aee08d40fc81f10a4e04145a881cf03ba077c5f38c2597d60a344578a7d11652fae14688b097cf2d445d3828d0d1222bc45988b7116a118432385c50b3a147c5aecb5d0d49041636485e116a201640238577020a0b343e687cb05960d2453e83b10f72106c19941058d922d445e88be70d12073c14688af1166118453e88b108362e9c08288b503c6167445b8b298d4a191c59441058796011c0f4808b020a299253ec68918f22fdc3b685e514f92f9e14688ac97a30a8c0124b8781d215dc11a81f1008e149c61f86bd12620a345d488bc81d303a45bac28d15e903a632c8577046a07e40f880e916ea1b1c4ef4b758caa1964329868506621ec44efc28d11711ec6308860f0462046e2c285de81d3195c32a86590c7a18a42bb823503f207c40e789df065a10b4288828d116e22c445988b50b8a1214074851f02361ec43d687970ff22e1a4efc6570cb218a42bb8c9313be143452d8595051a2dd25d2c3b508c20f625bac8b1116622bc3448bf693bf195c32a86590c7a0a3445b88b11166277c45a4b298b8a1f944cb851e81d312142e2851f0f621eb43c087f901d20fda55fc68510c6215c42e885b19261b1c42c885f13bf17144e8c68917fe277c28fc4d30a7a147a35acc930d8e0ec22ffc06103f10f7e16382c307bd149e2bb83ff80be07e2193c0dd08520fba026c0cd009a04a217fc02b05fd073612f82cc821b07c405081f4817f0ffc05f85610d06043461e81e50466073429a8049064e2f420e6cc3d03ca15842938b75165217fc0fb410d83ca158429b8531174a0c3431b8433021902fe1ff85610d0607944e88009001e004c130828b02f6) (ReplayFast.packedGroup 6 0x1ba438040f7851a094c1da8ae50dd21db2079c65310c6210437a86570cb203dc0798913072a30cc4aa4395894e2cfc219806106760d9c1ca80c30bc20ec40538c98872b10cc030833b12620e542f080c2872b002459f836700c210cc1d88c9b014e05be05b813681e7194c079895d0036218c07b8313157e195432c8395132103ce32986571296006c49f865512c624bc41f88ff02de03cc364895482df194c00d893f0caa258c32b894b01ee218c497883f11fe1a14218895501e70b641da846107b21db4079877281ef194c431801b127e195c4a5865512c624bc41f88ff15ea18f429d86790aee15b42b9891312ba259c18184d313ea0b640dd81b9163e2bfc5a08ad30f3e05bc0658397132e03dc36a85c700f129360c0813293eb0c0c1da84d30a820b64280879f0f4e2b443ab86e507f20c7c1ee80eb0096031409a49918c5223e21cac00b044f0154566822383f2088c0f440c392ce04144f3401b8ca6030c00d8b7510c6044621581108037194c4fa822712ba030c00d8657129619544b1892f107e23fc57a863d160219e4213842b0846244c4318955060615043bf80f1039e07540e981f500960e546508701024a2f6c0638990872b0e540c28321149a049a580c65301862c0407088829603194c061811110c618ac1f582d305e200ac48986530caa258c57a86571296089c4ae85410efe074c0e780f113ea134c061801b125e20fc47f863d03ea15cc4b3816f071f167427e416f86061e7c3d38ad1164e1d5c1fc85c106360e3c60241118012195c32c862b01be0154624816f022127d632980c3038a2282113c0c30392030c17b8629163905ee314856b14b5043e10082a0818732743298b79044e0c4c4fa8c971602328c45086570cb2194c315862d037e1e6c0a280c302f6043a651cb01036e2bd43298657129632745bc8227062627d443180f10cb218f406285e704a609c43918ca1932a205a580cc970ca632745bc8227062627d4431865512c625742a0865712962bd432c862d0c522c0406c85e70f361dfc0e781b503fe228264bc65311ad2c063298c9d16f2089c18989f510c619544b1895d0a82195c4a58af50cb218ac58d86790bce325a4fac62b0856037458d42278ca632744fa80d90f36089c0df88a0844f194c4898577084e324c57a86530cae252c64e89f501ba218c078891301d2031442086f50caa196431e82530aee109c4988c8d044e17843ec804b13fa073c0f8823f114127d63298913084e327431583eb07d20dbc2368c9513ea22840128201047e2c024fac653193a18ac489842713ea195432c81b7044e194c5bc895d193a18ac21389f50caa258c42086f50cae252c4988af50c7a17845ac8c9b0f3e218c0748995193f03c440b4b798ca62de44504c9d8ca6220a64dc57700c204e43ec80a70675089e4b38105049a15cc34284270856089a362c5730d8a1a1264cc07d00b6044409b42dd85ba06ec2804c978efe073c0864c959262005c00a879a96f3071c32a8659047e31c436f8b018ca62104498820f004a220c474c069149112065808181090222f412988411262034408980e90aee118401288a1047e0b040828a4900be32340fb81b7038e073c138895d11d21c9c2ce861316f12c0624088bd022603a45808c94968b2d140fc4b0181a231e40788b00992b308c4a5448185461202645c367075d312e49e83c31291080e269854109fd06b615282a1035a080a593c54506062b444cb8c4b07f104860908b271915323e0f2866312f5323612583fe8ceb034433a44bd838a12f2645c29318c129f64fb8a7c98c30a8c46a4c4193a607c40df87c2982712142418c12959715bc5654a7d83ca158c53e497b8aae306a3a9c54b07261a242ce86a513de1fac3f687ef09121d4c3b587970bda12dc2e185c9030a25ea383c707008a2084024808316c9165e0dc85968477290c0f0823b18c200a40f8458f94762d6205fc659017d0f8e26f852f154a0d342c28c40861b137c21b830d0a5e2a942c785850a160bdc1f14c6580920c32630c07f00c6290a086c10d00c607d261fc79718a930261f383e9006a02dc1684beb8c721002593cbd10241014e125805303f11c1e32c898d078610442b68561061e305c55585f98696110c4b98c0907cd0486089858301d204846304583851a0a4c45d416580c601fc0f44121851a203c0898c8b191a1a241c98313094e048461f85830cfe2fac1868649156612145378c650ffa1e5c25884b510ce0594293c59d0e0e22d20b2c8ab114a118c406818508b6060c63d868907260c4c08989e50a9622d444284df18ce17e42974121851a229440688ab0d120e4c09080d108c222d42938c650e0e1a9450a87e50fd61fbc16a89e10ee21e5c59e8b7d17e629e430b86ad02ca2c9a383c5951552071c442452788c21a241c986470b8a15143df89e9140e1fdc3fe87fb0b3216844c587970ed21dac2938bf30be618843838a60991b044c253856d0ac231945598beb051a203c45a8583187e048634481209917195432b8c6515662faa63bc59d0d492ace2a285c515652b6e005802718ee00d40fc85110446137c0f44ac189ce077c298498d8cae2b6a3e7c0130f9d260e17e83ec820f0f2c083840a8f630b5c16e89888bf715cc5f080e90d8e093461e8c731306089e11386090c1e0dac1d6807f0f61))) (q (q (ReplayFast.packedGroup 6 0x2c6269834f06a20d1c16b891701620b7444888ff0406275438a80890f0b07145ed4715868e0d3c1a889d511fe245c4f08ad109a6190446e881d06f202b40a2884d01d61c5413881b90daa1b5c3c2845b08c6298c2428c888f0b2784344881d1632168c2cd86e28e2b1a241c2838704a622b40838a6f1235080e1a78351068e080c04480d913a9080e0e2802d04310226410808901021e1438a81bf042102c605886a304de080a058c9e10d12134c320881d1632168c2cd82dd04d626ec05886e390da2dda16bc46105b22bc41378a528487067c5e2420988c2297456641b5925222440da892d048615cc65a41b58d3e22b41478929041222441a786e30b5e248454689250a7e190426982430b2a0d441c18347071219b408e87d30faa06dc51d820f09fa0b4c16b860f0aea2414566891704d223fc4ea82a900d624c40da8689163226ec22b8aa787660fb20dac0d902a21e1413181b50c5e0a8216bc1b71252224412182d70dc724a437188910b5e24845538b45115a07946098924968b2a24371c6410c8a1b8a553c1cf069e0d441a388ff054622b414787d3132a201a371c92503ca22b2370c2931585047629f811c8c030e141c48655171115661778332887f195c57742098412224216bc60103e108a65538904841308a449488c70b2a0d3c1a8834703fe0824103820b0b5e248416b8b950d821b2c3638931123a24b434486470a7e1c9448b86e30fd61a9422b89d5195e0604653885305262b0c3ef87d50dce28ec3d0826f16890b5e49488c7045216542d78559054622b4327853b1242134c10588dd103a0de415489310d1215d42b98905125a094c33687d30faa26ec51d89a10f422b3427e82dd0d4a06e413782d7195210fc0c08ca710a62b8407680f107821b5c53145bb84b603b413e45598ae624b4151828f115908a64948351068e249411485bb040e15642ae8b950b7a079445686c7051e24b22acc929124a08a41a883470b76081c3708559196b1b1c5ca46e1925224941148921125a1b842ae89a983ca16f2114c3510b5e154411485bc8dc322b432289251252231c2ca8351068e13ac2dd81ff0412081c10586e10aba0e241c1860f0d8224c43448645070a0d3c1a88387068e1a9422b86cb123a083448b89d5195e060465381f910a6012c56187df0dce049c07580f1123619844d44caf82ba05840a280e10f0932a622b834f06a20d1c14b815d13a9329e1a78351068e06544ea4a8d8aba16f2474c4e311d1278e6178a4891d307044f1482d931a2d4c6324619926e034442d427f84fe00440ff88e9170202940df8ca7042e050c657427f8022002c54681ff11d2005c654882c84ef09fc30c827699671f9c23b4cb181a2118435287f10fd627143b88b2e995f0dd40ae4981932e27845898b9f060226025c2cb850d5932b60688860995716743ae4b1583be2c52654c143194f00445428b80994b256c2ce8964994711c42634ca192ce32763448a6e992f16ac64b4c9b84a62c82474c01111d1325e2d9801682a70f9c0a983ea992b16742824c7b85d211d41f34c5b85e203841f54c49883e10cc6324b8d869a2e32546c1490d36095c546496b92d609c22cbc0d11832165c13840c98192295a5bfc69109061aa42f184b096af203c4568b7f16ad3056307836b0c112d5e4518885048e2d5c40788ad149201a40ae8977029216c42d48ac8982714fc3354c098d8e2d6a392c4610e49301616c8a7297fb11841f04bdb80d608625ddcbbb05812d5e5ab8bdb16b52f7e218868496af203c45686c7117605d44578b571146221412385a9040223a410a4bdb901e22b45bfc1991492228a5bcc98b13422a6a5bac98b165d2d6e12682c0905b1a644164b5788ea11b45644b4183fa083a032c19900ca058234ecbc712e20d4c34e4b1f8d92108c5064b1584c6139c0df8b7e96170f0c4e18c5f02fa2c6c004810a960f08042d485cd0b251b1621886c48cfb15cc33e48e582922392436cbb110d90f8e32a83e296030b1458040b5819202d22dec385071214ca2dbc5b7069a16f2436c37f10d90f7e1ef8bfc93a319844e849f58c9a27d23d8c2c30f610e361bf838c95230e0463d49ff851a27fa530c649152129061bf8a608fb329043ec4b0186fe304a57fc63518111c162a887048e7f0b0c39f46b38cb61aca57ec2c718092bd62a28c14959721c45ef4aab8cca2aaa4d1cacb13452b9e2ab8b5a8f9f00443e744bd8a7a2c5205ac25b0169090612084bc959b150457f4abf8cca2bf2519c4df161514de32a853688831a44220447d8b5a11f250ec665160d041e332810693fb1b24573432b8ab60caa2eac4e50ba926ce4488a3291ff231c50e483f925a26ca3b7c04918b501be1b9806e8ecf01243b746f580921bd2188c04906210c3e024830e8e13009446a40f782c2056c03581450f3503ce498800d1929006e329801b127e03cc06880f316ea194c07b801b127e195c4a580f315ea19544b1825304e21c8c3848ad112aa30d461989128dd32c841cac7390ecd03de0798653003624fc32b894b15ea0e5407b85770ada2d5c489439581e6194c00d893f01a22bd41468253036e195c4a580f110821bd431e862901ee0b4c288895d05b2244c1ca89fd00960ce4216848112a90e5632980f3003624fc0688af5051a094c32b894b01e2073c0fa804b024a) (ReplayFast.packedGroup 6 0x252a060c0c108a9292649c864d1265278e2e885309347268c4f14a3d921a193448449f792be19344a349f1929e19344a049e9928619344ab49a38c9e268a4f1c8b70ca225124d4c8950c9a226a4d1c64d116124c61e18b0b080d24b617b87ae925332142004925896e10f4248438387860e0a040c08113c509fe040827e9243020453e42b981020ae248ec081192d246e0408c38922f02045dd4905810227da46ec0811861231e0408c02890f020424348ad8102317226dc08109b522460408b42801b0204006401581020052439c0811509214e0408b6a802f020400b484d81022ea2052c08101490ade04082b69043020453d481d81022e8a3e8c08116c908f6040823c8e670204524470781021f42045c08101151bde30b86130bcb118413342ed80b20bb42f2452780da083c3f3803302c10d1e31f83470e110e3e620889e868f18fc1a3864b054622ea1c4c557071d0d1e3258527068e19244588411115e034420b88b30c8e22dc30b861307111a7e4c784fc8a4f18fc261c2a30e110e3e26f8ae7134604321c4c461167a1dc43f588670d4a2d5c29388b8868f191c576863f07120d1c4d686848487090c59e43898c8e2bb41c489390c7a130c32489450c2e18543418c230a76243416c86750ee6263c1c74559814602a40fb43898c8e192c32483890ab216f445b4559963e15622dec5611319156631e86a70c8e19241c4855906261c1a2accaed16a22432261cb2d12ad0e265768944870f113431d438589ca1a645834383881e25b21a8c181187d0c3626f8553190626344168b53061a011c29a434f937e09c2179c2f305950d1e4b0857312bd07ae0688af483b7158432a89f0829f121439940b1959a28f42f6408985222c82040c34f0102022448b80b10bc21a9c0ed86cd029e130c040892d10421a7a0a7c081016202242f086a703b61b340f589170162178404086a703b61b34253892d02ea053a044c08901620204496863f06a20d1c1c283830ade15621a8c0890162178404086a703b61b34496863f08420d1e482854f071219ac49287d3132a16f2044c0b10bc2020435381db0d9a24b44108351068e24842da859d0a920e1c42982930eba115c4488873118e08fc0cd812d122e0e244928b15195e01ac04480d916f50e1e05885e101021a9c0ed86cd125a20840cf8387122e1a7e44885e3847e04b21c3c0b10bc2020435381db0d9a067c1c18387084a328c43942098b3a152439241eb833621ca0edc081125a076c14786f683b70204496863f0cde1f4c4f087dd0f2e1a240ed80b1010224b4439863f1042224411f812d0302066c48e86ab041a178c53c41db922e076c48d81eb12421a240588081125a1a7c456828f103a19844928209125120764568253010224b414783c30c7e0e141c38a5d153a102a34fc1db123607ac4908081125a18fc34480b10cca297433587d3132a27842de869e83d71bdc0588081125a15240ed891b078618fc344828f0cda1f4c4ca89e103d61a7e3df892483d70e141c38661081603ac40b41db810224b431f8389124a07ac3e98995112221cc11f81db0d3e214c2968c9f115916f6040892d0c7e155c4d485bd115a073c147880683d702c4040892d070a0e0c3358b710a76153c49085bd120a0bbc0f58ac6871302c4040892d0d1208a633982098fa606d64f087be810302c41c1838704520d3c34486470b8a020448e86c918662cac0da89051236214c1048659115a03c459387e50712245c2118c93098a15b422b8c7712410e261a78081123a30cc48286c9036a214c595891b045202c41048659115a1a2461a89cb0ff21efa104c34f01022474595891b1866241436482290162308450489171242167425e8999159902060588229070a0e0c34485c50102246c5598bff120a1fdc2bb8a3b0412245c213833305a60bbc490859d09a614f427e42098d1202c411485c50102246c5ff87fd0f2e1e043fb898b156624141c183b508c22fbc1ec885305a62b72040c689045202c41c28387182e195c48b8081165a24841048c23120902061c28387182e245c34482290162020420f841b120a0824490856d06f2165444881c7047e319c28a806f04310de61c9854508c227a2104c59d041108a605888dd103a0e141bc8387124a08a432a856112422fb461e868312621b2448e83891236305c20f841b122e214c48284610ea50e261c485610caa0e142978c3d0d92247442688ad17da24c432586890d0608a449080b10b3a134429b81cf11ba20741bc8485151a1a94231846108b6245c215842710a6241414680f10a960e4c129827d13ca1cc42e18a3b0e1e2c0c16e84ff077a1642546c56117da24c461e86c9123a121442688ad0c9632443f2434f869e24c252ec0b1070a0e2429d854317122492529c30307e924a62a18aae909b07942b085bc8e2b107c201434f86a20d3c1a382a911fd180630e8b9e85af0f1c167426785b216741ec8243953e1a92114c5530c0106d62188242816324a40588389070606d436385730c0d080e56880eb07f502c61c48383036a24a4058824d0c1505560aa82a0816314ec49681b512520e0c1c485690aba15d41268921124a2414306864109a61b043658931123a08a43e987df0faa27144c58a3b01620a3c14988ad10a627843448385070e099c64e89bb12360ecc33281030815)) (q (ReplayFast.packedGroup 6 0x193632886e88163151405845238c9a148a621c6471885135e16484d6964f193459340f784fe03da56dc1c915b527fe18689fe95d319245744ba380222e8a4e9c62d13a50bb62b182ec823b190408e49178d82245a529c64d14a5224632f889094d7155c5354317833a0c5a57fc04515fd205e1868816900f0c344034abd8caa2af2359c65d0d6520b637a882c97bf1b245ef450586e6141239ec73d04f51c5e2ab8716983f09fc60f4cbb82c201ac3e14cb988ca168c3524ad78cca2b5a644c5950c0d2a1600a800d150931d648c83b506fa0e041bf8a60983f056c0b0814500d600625d5c2c3059213f25c8c14502b611ac239810f821e1a6400a405780ae2eaa1ffc575047a0ffc0454223844631d257ac05b0271294e1da8a528a470c0c5c88c1f0a45270601882fa8ecb16bc308431d863a0c8c2a383088ddb03442308aeb0f26061464489c0873726c4520876515e90d762d08a9086330f8425b812901260d7418c839b00a21bb43b24cb784aa0f044dd43b9877226ea648c0f1192132d64e28b34995f0b7c1f0439188be0e4425b4b7598462512575c97916e91a46575851486cb1a4424186ac86c30d841b24ca985a606dc5d948c181be230255ec5611579089e0058226988717144cb89e11885329e0df81df03e5089e2b6822698171b743794bc3978621da054c0610aee2cfc19d82e9015115666058c4e81530ec403f80a90bd61562651c86f184621da4dfc0d305c2327c4df83e0993f034c60c4c978a9a19aa5a0c38106fe1aba11cc23916812e164ca89e1170a205a5d8c689176105360a682a09923053c40b4c4d836e2e9252bca91189a1aaa0bbc0cb14ad05360bb814c980f157c57c410f84ca05140878014843b087410f8c0704f1322604984b697d718b45f54773807a00fc13b450580620bf21b2c3650a091a7e3b9861b0d3d321644c82d91119146e28d86ae98f72c6c01b83ea98ef07143cd4c6193ea25725e7c0c5179d30fe2b98c3e8c0318041fb4a2b9456037c1664b898a8e0c0c5c44c5980c20bbc2b78338987f08f40fb4c39808604d25c4c66b17121f4a5e6cab30f1d2f0e43e887f156621ba5ddc895111a2acc44e418b8286062a057c3bd015e0fe25d1c1bf10e607ba5cec0db17392e264f08b88973b03543e54b958f2e1f725c4cad107ea187435647118a761c423f1c2cf0fc52d8e5ce866e96c322042158874968b252421589328317062c0ac4b05860621ba19ec00f028a0cf40454aef8fa619aa574c48518a529b603587cc949303745244a5d8942102a18ac3b50fee1ff44c5878106290f8e2a983e29493035406d87cc947b0f144724347927e1924499430d861a2d141868645068e2f34157834693ef221c3d48241143127c600680171871268e051860a868f0c3431f8347160a218c42089a313d30aac30949a3861a18fc1a388630c86252c5828103108218f40f28905143a0a2c426825f00b60c5c5dd879a9283079448281f6918f01540308b1a861b231c18648ad85ee1d9e0e58512861b0c344b4864b163d1bde02d81368c2706740c7808a861b18f4186894115d20c344a08347187a1d9c64088ad083e10cc4d189f1149228f430989e90dee31cc4fb4941868e30f461f82af0ecd22b631e86808ecf18f45ca8aef14b916f62b08bec861b0d1c31e86c90d7a0c345ca8a5d16c6107c08188ad18460c3a186c3470d7a1b1c364830d128216f420f841114da217a2decba30ece10cc21585bd0c9224cc2f489430dee2422536c85b10b2215453686f7109d250631e8c588ecf25543248940861b0d1c35e86c70d9218f42a98c83061a107c5d3898d17860f8c0248766861b320c2a9863d16c22e8c1868b8898bb227c2d885a9107d1ace34a849b0d6d0bce2ab841d0616018456a86b30672077c07e82f2988316cc2d5883e987f211c327885c9877107c3424bc58b3a2f1261cc0150f9130c609981390202016c0454c1b801a005400b879c9827154c60d4c0381b603543e14bdb87262b4a5e2c54b0f492d8e5b186470c9622da5b0cb610c9619244584bc390c6192c4234bbb806607ba5d4c5610aee0c3a5d1c8630c92215a52eca5d0c8e19244a24b9590c6191c42e4b89886631241f1430d990610ac1864b6b852631842c14b65855e22da3b3c1e5143a24841c443d7881a066c23883d68a6314e43b3853096a706e436e4b458c82191445b8b43854623421a3cb430c8a0d1c1578bcc93a718dc0f2853513a607325a1c8c7068d2c7e26188ba890312044ac854d121d12062a7854912150d1e1a3848112d22c1415188d696170f0c2078c7a839b09840e64b07801a005400b87b895eb0e6c25842f585ee0bd41ac8ae7802a005c1654acd802a005c00687b2953f0bd42d98514953b17442ad8606951b0bc41f748918d2e2242542c0170f1d224612e863a8487118412145bd92ba24fc4b389550dee244a240c5bd09020d1c5f0889094fb08fc3cc48c785521c22448c84112c622843278883117a231c4484a47959a291c33a46138c7a28222dec63d187612061a38a7b068e04145e885bd14fa1af41a386170c2624fc240895d0bca244a53ec34717a216f435e83470226185c309893f090203442308b3d0ee2220c45087eb1786319a2dec6bd0b79297652e89628b7b22f4327865112c616f44a54a7b8d921af44aa4a5d8c9a) (ReplayFast.packedGroup 6 0xf5e3228049008a26544f08b21105210341eb840317ca21022e0c0b902f10eb6186866a847315c4125873282cb0344186847b05b21f544c589c112fd038e071894f163605944b080e3129e20d449c887d03362e0a0f3c4f307a21c3a0b2c3ad01c61b244a740e382ca038c42e8c3f052625820c5c06113d2079a054c577105a02a20b2c16510ba038e0718835121a21f4468889b032a09fc2e08159031611240a288730f6608e41ba8acd0402261a11cc83510e6170407184a71562085410c847703fa00a41b480ab01150596071883510fa234444d85c10ece0dd40b2893908da2b3466b858b10a6261a0b2c0e30ece0dd42ca88d1113621f42e083ad0226115c11c84a7106a0f3c0ba8bb7171a258422485b50d7a2b6c67d8963128a056434486a50fd62e9c0b2476781c6234444d887d0b820eb42538835156224e40ba89610d7a20cc4798a1708ee11241518cfb02b21d9c15082bd0dbe31c23b3c63704ae00d43b348f381c6226c43e88d1156224e40ba896106de1d62419c96301c6115c11c895f124623cc4198956875b20d41d6887c81c7038c41a887d11a2226c2e08cfb02c1255e4ab8b751821170641a85c098b30c3433587d5134228ec4c584610b3a316413789ac98b311842ce8a9a96cb01e45b289fa974310a462c4b838bc6226a5b2c59117052d0e2c88b028d5f2a4435741e7883a2e82071cb43121a038c41a88d11136079c2e08a2a83cf038c05c814302a20394439803303cd2cbe42982c095b724e411c895f18f2332c3628b6512c52436468889b10fa035406d8cde82cb243413f8c3f018a1c9c3b883e1165e06dc16c8957054615b411f81f915b605940f84ccb988a1dc463c4b7592c61a2411c895f12ae16745fb8b74987f217411c8c3f12bd2d0e4688b43113530fe0908be112c52d0e43e80e101b2337a558c27f106a32fc23a846d0f662b340358cfc916f33ec2f5c2c104a21cca11cc87d106a08e41d6c08111a10cc612685730d0a30242f5817110421ccc045822f046630fc3078331075917ae03f807d013e17ac61f42398d82258c3448b43116e1b1c4b0828f0bc20c3441a88d110fa226c13f8ab10f661e140e2806b0b2a16c42d48239041a2b3426d893908da2bf2558c89b10fa234441a8cfb054a0a9c2f1833d01b224e208dc3a700fe15d4307811b156132de1868cb6997710ac3424c878d1a116c3524c69805202aa613ccef1319159632b856498231d4c48642e185c21b525e4c2910cdd2e4648282c09637226c43e88d1033611c413f8afd0f6603645c84afd80d6332a515ccfb02b9285e34d86991599247648e8bc8939b16742a584fc935b273427f47b180c2158c0fa413580c2104c3328103135e2964515813482f3113c0bc46c58eda17e64ca8c9a80a7072402945e9879603f420345718582067439941118ae229c2061c6c5085632040ed8111135a1b1c36489fd018617a467c898d0786195c6118ba913d6100408083bd8bf21282061c42b1902030c32381db07e2327418887fd0f0202a41de890e8153076c2158a7701510ef61818cff01d6321c43f411188562a0c4cf86850c5604442b9856d1636037443f43bb877a0eec57e87b119751b165c3893b150609342b986c5184e30421d6cc150c1e285c1d64c118582184c1198c68825704ac05b8c1095cf0bc41748ae68c03192456889e10c010b6e0278185024d02860508336819f033c16d4785945e1e12667c699199d1e963d286a4980f19546034d058d16166c3524d038d3218ea680c27f10890b5e26f8ac712da2b140e082d699ff12141fd45c180d21cca26cc5c109b133f61008853042933ee15284da992b152464a47598ada1d6257cc56b15f133e620f8657165933de2ae89e38cb6278a67ac411189d2e8e0ee8ba28ecb15a43b24ab58cbe157455a42238056088a61cc045187133ce0b5881699e3190c18185470a412e662d58b9899df2ea460b4ced8b3a24da2d6c2f50b5933ae2bb888c995f11b44d9499d88da0d7a367c1a70d9d1aee353801b0d7630822c8c1bb0b210226338899d0111113622684a495630e9c558445f88be32ba674c2531145318e3288c62980b0c34337497f8a9a19c44bf8c0496c70df41bf8b6287430d641d04cc9876e0f6a1d0c015154109261d082491991339e1bf8c52985330a452948279232209a620cc41113d314e1be8c5312312d8e3218b6318a5209e473882713f533963448bb499c708843554cd58d3233524e0c6a307c10dce1b989c099c309fc4424cdf84fe1eca5eec45d17b9337600780070f91336e13c827b03aa074c4d54cd984fe1c2266bc89b04fe043c3d94cd58b160a82669c6290a1533464578c73127516b62d6850a999f1a6c17a44d989b21472631c0f1132a2b446314ccd861a3242665c0e102c133262d88610998f036407087ca998b14141f74c6398c62c82555c4110cae24c2546c4110786305c555834b08861562109c50505fa0dc410948c185de15bc52d88c11801037e06f8a8c998700dc1654cc181b203843e44cbf88ea11b40874cbd8a8e14fc4854041808200fc2904cbb8b4613f25c2c145052e039401988f49543003400b8bc682c7058c377861f04f505a66018cba82cf27844ca816902ce2a8413d4b4189de1c3a113c1c9044d1b4e14986d287372f541cd4a579682295a374c30d1709))))) (q (q (q (ReplayFast.packedGroup 6 0x127a022c011000e003c10987cb012600e441e870b00f60124021804510520c7c40d85770fb210cc66e80e906463334420432380722fb441e431f842601144148039107a0044003800f0f96024c1a68be1053f20e401c883d010a012402388410bba2acc14f431d8bba046414fc5371069055601c8c3d107901160088007001e055401c883d0cae0044003800f0426024c41c834d069602140418049008e010c02288410bba12843e88537182e106c07187cd1036171414f867b0e9a07da14fc011000e003c10987cb012620e41c98039107a282441880b18b3a02c2109c039107a2cac04988391052084c14ec039107a108c237834b01061b2435d8681094a2d3c1b384c4842700e441e870b0022001c00787cd076a07ac216843110363374364828d01a21b145798ae510620b4c504856d19a507ae008800f000e1f3401c883d008601145288c331926337440d85610ada038c0f58830832f00e463e883c82bf0044003800f02ab0aa450c4151876a1a1c2f24119908200e441e80830092010c0088007008a003c52887cb09422acc38a8828812700e441e8573008e010c50940398022001c00787af0e160a3c129809300f602140418039143e191433787d3002204641eb8cdc8233109406e811880731c2c322828f0cde1f7c4e28039018a29540db800f000e00440a8413b88ba332201cc70b0c8a0a3c33787df138a05540688a55036e024c0cd88330faa1f4c0088007001e05d40ad81610f3204ec0a4806d016a0d641008039047e084201cc57b102a207c01c85950b562de4418846508ba2d0a0aac0930336010c022812f100504660218045032d03e61b683ae81270044007800702321f34049811308061f2c3858645010a020c03d8815103e00e4230828f0cde1f4c3ea87dd132a27844c587570f2e05dc3d482a9102e201c420881d17c632743448b19090620a407c86ab083a1bec37f82210afa206c3a0874b03260e3416a84b7011e0c720a8c799008e010c51441198e16024c0088007001e09cc04180430f5e03740ca8824822b03145a38a5481271c2c12987b310521c2c322801119ba0a4433787dd0f2e1f544c587df0dce27143e989950806001c00787cb0cd2045408c87cd087603445a48a55003a31ac230847f0e16205440f8045096e2fd404983b31526336c071411982320454003800f00221f2c66e87af0f6620a4201840f10360f0c3858645052219bc3ed876b0fba1e5c3e989e10cd20214041807b0f521e640aa815f0b2a08fc0a88213107216c414e8358842701240228c5508fe102c330865d01c631bc4204151903620a41e18011000e003c3e58049008a16a410085ab1072083c1098c5508fe102c21c862d02a233520afc011000e003c3e58cdd0e161914148866f0fba1e5c3d988290806103c40d808300f602143d481550fa6278414e823f02bd0a76041807b010a1ea451e847f093620720afcae3042208041ac415588ae11b423a8b0906b220e42d48201048e084208cc115002233743d988290806103c40d870b0c8a0a4433783c30fba1e5c003800f0f960214041807b009201143d787990f52046422b846d08ea12cc584835908fe20e42d486990402102c123862d02aa085208cc00f0022001c0db870b0c8a3374148866f0fbe27143cc8a55018a1ecc4148403081e19a421c8119038e141208cc70b0c8a004466e82910cde1f7c4e281b714aa0314003800f0f5e057c3cc87b31052100c20786690872071c169808300f6021438586450cde1f7c4e281b70f52003c00880070f322954062881b07861f5451d883105fa15345128c95145e140441a88db09a2198414f829d0c7504560088cdd101e0454003800f0f9606143858645052219bc3ef89c50fa626542018669008e010c52a81b702321f3421d81f50e16205440f85630ade038c4188c9f19b50466385864500223374148866f0fbe2714407811514aa0464003800f0f961ecc41487dd0eae1f4c4f089950806012402283c3081e206c1fe840b0cc2197407188410a8e06143858815103e201c66d802306460c7c256851a87fb1ecc4148403081e206c385864500223374148866f0fbe2714407811514aa06dc08c80ed000e003c3e581850fba1d5c3e98995008e010c1fe86dd03e61d3611f880a8dbb1c2c40381a7102a207c01c853b10ba20c460c8cdb0dba20d43a6855d06122b6441c485d8a761c2c0248047102a207c4bd80e319b6008c1918569072620e2407c01119ba1c2c322829112fa19ba3d9c0111135180e08e802309f9100e20180e7000e003c072870b0c8a00440738cdd052219bc42e87b31051100e407870b0c8a00440738cdd052219bc3ee87970faa262c003800f0f96020c024804511a220a4201847f096606043d788f30cba180a479c0490022001c022800f13d6101c3e683b317e9180e30184a10886056a468c01101ce226e42e8cdc90fb033460c485d8e1617e614886450cde17e43e9480f8e16191400880e719ba0a4433787d3132a203c4148c9b0e1520ce0088007001e2862407c011000e003c3e587b308c21f323d9c049008a100c23f87d313c227ac32e8b77108111e623c80f115ed04c614880ef03062b82073c043008a04dc61c800f000e04c40ca80e682630044003800f0f5e010c02280dd032a04c23b3ca37186e3142385c70b101d) (q (ReplayFast.packedGroup 6 0x51443f4153806200640af814c8063098c13280188013259c2ca883110520d5c2c482a3117200c4150862d0c720a9c41e8009051e21fc58c845700c9042e22b8b18801322e400483cf12ca20e408989df0216054c4a889fd1841054e4b3864b094e12846488b5f128d00c6418882902a60bdc01b80310b6e08fc10741538b2a0a8c45c883d12ce1a24325887f00ca115c23889510d4a1f943f589e113ba210431c8153109a2a244b2484d882232844a348418b0e162464e8947078621044b286570c7521063258a88907b038443f483992ca20d6061885e9067338c40348318b1620a643f882906ea2672414c0e100cb01940f547b78552234a003c0070f6d20960038b908473001c11c418b800e062a410c00713d1207e0038b2e903b001c45b45eb800e17aa198c0070661206e0038a2a902b001c67e42d7800e0b5a407c00719f5202e0038ae68feb001c6614571800e15c22f1c0070bc51f8e0038aa08f4b001c46043ff800e0ffa3c1c0070fc50bce00382f28c27001c3094767800e30c2331c0070cc5020600380808cc3001c3304733800e246a34ec0070d391c2e00389168d77001c4824679800e2372243c007090d136e00384da8ceb001c5e3414b800e052a12bc00704ad163600388728597001c16542d1800e0b421a9c00706a514be0038a4e8a2f001c4b842cf800e0b3a1d3c0070fe90d2600388528647001c1a4431d800e237a096c00702590ae6003884c814b001c05242b7800e0ada11ec0071041084e003823c82e7001c0b941eb800e1cca0cbc0070a5d022e003808a82bf09fc44e4151800e0ae208cc8a706bd045e1ac85510a21039e0ef841c81c733b449d40b1800e0dd4035814310e625da049c8a319c2219a042c86716ae22e2041c4890dde12ca03dc6c70cf61762024c40f0801011e07887b8808b199455f810308322972021c575074e045a01cc3030a8e310a008c929080d003e230854b05b2167408c861d0c421e92003c0390022003c0038047008a1f2c0cb80430aee1e3c1c9856d0f3a024c3858273010a020c03d804901c61a9c2e28ab30f72311c0588a1e81c70044003800f02be1e6a023c011000e003c02287cb032e00e402185770f1e0e4c049856d0f3a134c29d870b0c9e0214041807b01ce107c215867b0cf21ee450f8ab306060b640a883b50ece1e6a021c011001e001c023804314fa07da049c09300720214024804709d214cc29b84030b1a0c8c2ee4045807200440078007008a10c43e4807b010a020c2118a1f0d9210b43c784170f720ed4385828d01a21b1433a879d01c628242b68c3513221e0c0db8cb4808b065c01c80450022001c0078c330d92324c18e878f0ada13a43dc879d05fa07ac35d8c210f362d3c25e859d0d12115c5ae4039807220f2071c8310426038a198c5170661046e28b811a85af0b5c07148039472038a3eccc0701c51c5e38b80e28f631ec407147d1956a038a3d9ccf701c51ea64f180e28447145c111476f962e038a3a6cac101c51d2e57680e28e2b323c0714707994e038a382cabd01c51bfe28b8bc2844f145c11343e387c6038a179c2f301c51bee4ed80e28dbf145c4d446dd93a6038a34fca9d01c5199e53580e28cc7250407145318a62038a176c2ed01c5076e0ed80e287130e2407146619242038a1c2c38501c5196e58a80e28cab274407145e591fa038a05fc0bf01c5177e38280e28bb7145c3b744998932038a2eccaa501c50cae19580e285cb0b9407145d59466038a29bc53701c5174e61e80e28ba3320c07145cd972e038a2decaa901c515e62ea80e28a1f143c0714563977a038a2b0cb6701c5157e56380e28abb2b54071455b94ca038a0f1c1e301c5077e0ef80e286170c2c07145578ba6038a2aac5d901c5154e2e680e289cf139c07141e583ca038a2a8c55301c514e632d80e28a6b198407145338caa038a297c5170e0d146e2ae80e28a03155c07144e98ac2038a272c56301c5137e33180e2895b157c071449f8aaa038a24dc55b01c510ee28b86de83d3145c0f444398a72038a20ec53301c5100e29a80e287fb14bc07143d78ba2038a1c6c51709d10db627280e286b3137c07143118a2e0c4219bc5170bbd0c7e28b8578861f145c187429f92ea038a14ec55101c505564f980e281d3145c333404581260a7c40d80e9008a00e441e870b0022001c007829d0862108c20b8cdd0f9a20a414680d10d8a2bcc0aa8830853b20e4074831d10520a740f5431d80722cac41e429f81d201141b58371007220f40248043085a0cd2074c04506d60dc401c883d0092010c074881b0aee0cda074c011000e003c3e58093107200e441e807b010a020c0748a1f008a0dd41b88cf510520d3418e8835007220f42de829e863b00e441e8011000e003c5598be10f35084e01c883d0092011c32a8c1281d303a40cbc093107103a60228011000e003c3e580e9032e20c416c854b0b2a046430e8b22832f01140aac5b3101503a6074880282330b6423082670d3e0f62074c04506d60dc41a58039107a0214041807b01262b7441c881b01d2287c21581db032e046407140e9808a0dac1b88039107a2b7440d809310720d341a580850092011c18e804506d60dc401c883d15ba206c04988390022001c00787cb069a0d2c04286530d7a065c5048155083e20c42ed882902a2) (ReplayFast.packedGroup 6 0x14d4024c30b0091029e26480a7098924061d1861091fb125c413477d86fa0dec3be48f38a4a240a475c4e703be22ca46fc64b0d55162e28d858a91bb193c66d46c58c8e2e2208fc11f1999192614686c480f71af403d45ad869616b20b3c64b02cd053e324814e85af140416b48978aea225a018c19d0061236e1468c9a82231b1c08846cd88da28f2266c569147d037e21480de894f129c3664435894e10d20d1c4a7034511de2538476886f129c21b43b1894e0ec21d5c4a70755128625384a08947129c251435d899a0d72263c4c706b9132e265835c899313241ae44c5898a0d72267c4cf06b906860d0835c832306441ae449389260d72235c46b06b911a6234835c833f067c1ae440d881a0d7220cc41906b9105620a835c885f10bc1ae44bf897e0d7225dc4bb06b90ea61d4835c898313041ae43a5874a0d721d1c3a306b912e625c835c892b12541ae4497892e0d721cfc39f06b911be237835c88e711cc1ae46bf8d7e0d72238c47106b91b2e365835c884b10941ae443188620d72364c6c906b91b0e361835c882f105c1ae442388460d720cdc19b06b91086210835c8cc702a4292890309ca0cc44958293051e214433188aa91a319bc5ca8bd4919b005c00a800d0e752306198892b061a19ac33785490f5a249a45bcb6d0bd922ce29a830b08051c5e0e387168f5b0cc449580a905260a3c42888ab0d762162292c331125602a4186889b0f5a249c12685250dc219bc428828f10b222aa3d6c54f0cd6149629287d28f03094c3d643ad86620eb4495477d8a9a0b6418d87570fba19aa3a8c46117a910b6216835c87f70dfc1c0837b0d122792198c0a9061a0cc442885d307f61d4448a43fb89d214cc1bf837d105a263448c877d07f603ac07888ab03ca0a2c31b84028efb272c3fc8ce50d7a24ba3a8c66911660d742308bd50d7a1e44497852593c23392198c0a909d214cc186877d0d0502a6292892b061a22dc3a8891f19f215b448c80a90d8e044419840a9924e0dfc1c0837d17be2fb41ae892f18da2acc3fe89030f0202a457489148ea30e041be837b061a134c3a889270b3a14f450047518a4a24ac45b830d0ae61b1c0888cbb12061d4448a477d86fe0df41bd842b083e10c448a891906ba11841da877c916f22dc428835d0a4a24ac1bf838106fa0c3446d88cd1206230448a842716a2263453b801b123222ac63680f10ffa1e0467f48c186fe0e041be837b061a11840688c2b1232106c34286bd11812336186852512560d7446d88cd11a2245246dc38106fa0dec29d85730ada249c48f859d09a62802468c37f07020df44c68bed123224bc5598c6d124e1ff43638c730f0222ac07883fa919b0d74292892b06fe0e041bd830d08c21d4448f856d17da23064978689140d22de29288b310e2020438448b38d9224aa3a8c38106fa0dec269854105b23142198c525125610fc48c89030ada28243a88bdf00360d745598331124d224644888c48f4b10a43d245258a4a226a3d6c2af11551496292828f11560a8c4624525861a149430d87ad176921e667287ad8ff227746024525861a149448f853f10f2265c3d687d30ff219b414788ab055e339449745258a4a249c186854310f2265c453c7d30ce514961c0837d061a15a44538293051e2144455824d055e24bc67287fb0ed221e42928547039e2dbc48148a7861a30143e989e119ca226e49782a91189225e1268b6e90f30df41c0851c90e72d0c1a2485d8692083a1f1c3e31892174242cc24b053d214e29a830b18bd0d7643c8897047e2334407835d058108b60e385af0ad208441168608909b15d42ff4217840216ac10b48418c8229123d9c4e703be1eca41ec645179120e62b78ade9063067457a470b8e16067411e482b849a15c232ac4e50ca91f2e272866380c2198a256c4ad0d051e9617780610f4a2e840e081c9062214bc1e180d707d51c9e0ed85d1189210cc1f1445985de30044fc83ec888b006c53d8a08874f006c504435d90f207ac0cc82a7054a09fc034835d02b20cf414b87cb038a23d21aec83108ae21e413f82a912aa1a240f58199011a0a8c4598b9d198e216449a8b8d04a604b4146895313fa1b1c1d3829505320d744da859506ea2edc2da86a5088a1f944ca89e116421efc48083590c750d761468253018a1a2432588eb105606dc13887230e561c9c4ca89e10dca1fac13d8b770d561a940b5845906b90e9e47a8cb300660e9a418c87903d601a413f819902c2206c5ce8cc7170920a628d841c8d6b103c2ad462d8c2604da2dcc5c90b6f2dcc4034135826a0c3c4d7458b83ca137c36e829f0516012c56743bd8a7614fc2e6424b80b60ae2105c1cf04f1057e52f8a22829b078c0454101940604040af898d1752104432b8b2d14061b2454641018822195c1e1898d140605345968ba91262305c080820b0d920ef2105ca0302bf1a9c0824153809e2d320a6c657082226345d489ea829709fc407801901b2307a08ccad1132e1ad205cc0b911a500c61258b9a80131edc00488d28027004c0ff827f029900260048031003202e60af887e806300c40a98013078e02e408c835f0b721a6c150820b029611b443f414b903621fa08cc3c7114e036443f40b98032052c05c811887ef2cd407880c5154e0fda2c4c3c30a6a18ea0a9c03119aa162c2c4835702a6))) (q (q (ReplayFast.packedGroup 6 0x3ca2abc81b0aba03cc23a85568abb11b42abc175127d14962b78a5a8a171f5441e44d98a36079417244d7931628ec5fd424f81b603543cd411b849e046a1bfc08d06fd12b624286c4893f15dc216868489370ae40d0882489270d2c1ab85b489230a44561419183220684045447d94be1aa221bc3a906b9030e21b85e1018510de42a86b9127e1b1c2b985fb0d0a10dc216841b1266333436385e119a110de36385730d0a21d45928657086e119e0cd8c0888a716c42d487e888a315d4480444b80be07ca109c2130c1d0fee21886c90d090fde40f81a103d50fd6524827f02b605840a28a6c82bf1a240af87be87d71a6434d87e880bb040c0cf813700ba0ae21efc01b0c75012629a83c300910f2617183bb8e860bc2028c6eb00a10eb62df83fc8313023c0c4407380e621ca1cec07316c90e1e03983ba870301cc4c4437f80e623721bec07309ad0dee039859686df01cc38f434580e6298a1a1c0730ea50d0603983de831301cc0c4433f80e627ea198c07306890cae0398466864f01cc36c432580e61d0218dc07316a90be603989b0832701cc0c942f380e61bc2178c073160501e60398078837b01cc0de42ed80e626aa16bccad12790ade156804484fb0e7c26742758e2a079450e8c6484db1f4c55741738c4609d467840a9874a0cd2052c06903d50286225838680ef1144229863a80eb1244039878b0f121d243a0830509b101ce054833112560bb448f8073124e16742a483ac80e70bb448f83311256029448a837d06f601cc481854d05b20c6c3a789e100ea24bc31f8ce480eb0dec198892b05da247c03989030a9a029448a82d906fa0c6c3a78ad102e614d403a8077073e0f5c0504173866224ac052891506fe24643218c52814309f424b86b30b9e2332039c07504fa029448a837f07020e741d1875100ee1e441698ad113c201cc6738c6d0656245c4974075814a245403a851b014205cc481826d125e1a246728c750ffa0bc43cb875084db09f4126856282e70284176891f066224ac052877d1229028628d807505da247c13e83311256029448a837d06f6185431f8073125e240c1eb854d05b23224569407585a601dc28d807480ef029448a837f06f611843a889ed0f26185c4c582d704da0f8203ac2ed04fa029403a82f90142283c052891507ae161403b40a184fa029448a86070d3e154c03bc92f119a1a2463a8493079214d41858415080101d6176891f04fa0cc449580a5122a0dbc1b886070c220f5c2ab892f0d1218fc63a877d120610542678173098901ce24d827d066224ac1a18341067e01dc03a80730c7e190c322892f104e22ac1eb830b06561acc46682b7073a028460a42f18616105419942ed91e6198c198892b093e0d0c1a0833f00ee01d403982f1104e14d4185855d0cc2077c455864505ae1054179892f0af2125c20083c907960b3c17688cc85e70cc4495864519ca297c53f42f1814a24541988b6312550b5e198892b014a245423088d084fb0cc4495830d04fa1b0c4978ce50ff22774331866e84fb0c34198892b014a24543a8879113c23394497879513ba2b44673846111a21494481834306820cfc03b807500e61b0449382d70ce62f2c179866110a20a4445540a5814a0cc4495420388221d2a0d7c5330959029618688f3064e0bc413e8919035e18dc1bf837d0152139c1b6873b10160294428829310e219bc06c81470fa6080c50d40a5814a0dfc1be842901ae26f422b844917aa286c101879084fb06bc13e83f5124e103c31a83eb07ce18dc3178629015224141b6830b0ab6126c4908bad016e1f8a13ec40f035e18d431480a909ce0db4185855b064a2bfa0d7c1af123e09f416b8926864b2cec405427d87ee06bc48f80a90a4a240c24d82f1014a0dfc1c087ad11821f4c3ee899513c21e5c6368bc1125e06041eb85610f521ecc3e8878110e2126419281cf0e7622ac13e891901b203c4476885087ef0c9c47943f5835e247c16bc54914d20b5a193c89b06fe0e0463687fd0ff21e5c4ee83270dc22142193c0a517aa115c19341af86fe0e0429280a912060d6424f82ef0a1616540d7892f0d1231b43fb87f91342277435286e108ae2144193c32710e106be29289030152157c0db82ef06b20dfc1be81af08ae0e0c4388919064e2144149866f0fa61f7c56889c507ee0fd445583b3112106be0d7852512060bbc054849f06b2142c2ca80a506fe0df41bd8bd513de1e44343861d15a216241fd41af8a4a240c054855f035e11f439d8265118911f62928903015207242af43fb87ea2462052c0a50d9622da16bc38106f616742a485ec814b11f448f80a51256108c16b89e70a76249c2ce86810c7a0fec00d42d78d0a24aa052c0a511fa149405482d71206249c1d187ad049a158c43c892e88fb22dc05288f308420bbc2b38ab9124223342378a2108f92486221844b07cd23f61a18341067e01dc03a80730c7e190c47e892e814b02a4052491b932e24363e98c96814b22dc48688f309360e8c262835d08d202944e3491787ae1acc466455987861562486c42111e522de49382d786860d0419f807700ea01cc1988525015224ac4818421121a0eb42a48bcb05ae11c456543ad87020dec45b83ac921b149448180a906860d0419f807700ea01cc2ca859d1796127c1ac8a96920b0f0c29280a91206) (ReplayFast.packedGroup 6 0xb401980fb038e1e62017c039055a05440fb853b098607343208043005e03ec2ab82af01aa0a8c03880a1085e19ac3e98283119502860388039008600bc07d82a30aae0ab4157815103ee14ec26181cd0c8219ac46987d313c2232c55684da80e300e401b83cf098619a40384043807200dc1e784c30cd2010c038c897086a0912021c02d038206fc01c82ad02a207dc29d84c3039a1904334831f085e0abc151866b0fa6278446588a1155a234a017c82100720ab40a881f7098600dc1e781cd0cd200b42ae82b9039200bc197843507520c7a01cc287007100be017888a8073078430981dd039e130c01b83cf0cd200b40e68557026e00cc15c82af0fae035412787f5059a145c1a98323059e00e415b835f048a010c21a40398c82144a01bc03700e200e405087cd01f6155c06a8874814300dc050802c807301c40168039014300cc2ab80ff02a20a1c0fb40718d7606aa01cc071084a00e406b81cd026a1ee4050824d00320abc13040a1807201c421281f7039e035c0e681350f721e3c261811901d6155c15780a080e300e406b81cd026a290c30984c30ac6204c0758151035607dc3c787b9039e046201cc1cd026a0c4406b8a430c2610a43f988130a5e05440d54037839a130c320802d0a7600e40c58575006e037c21489cf00e2158c07582e9055e097c3dc80190f3612141c6866a84bf097c01642e9839a062c1888429015101c64e7802d0fea0ca417481bf10420a6406e807100620ae206fc039031615d42b78933127624dc261802d036e07345b8858f0fa900de188803700660714449842901be159c418833506d20ec201cc03903db0a8c464403981ae15e401c81ed0abb0a8c50c41ed805a06fc15788a0807315e406b81cd061e26bc2ae802d00721ee40df889480731a9c06b81cd061e26bc2618589033e10942b3881301ba07b41a984a506ee006401c88a686ef067c3658437057107b60cf802d03da130c33481cd037e070418f86cb05720ea41bb84ce8b13130c25681cc8af3157401680330ace00b415781c511420734261802d038a0c3c4d784ad1129159e0cf84250271035e07d80d70aad158e155862c8abb0a8c46145578556184c09745318dfe220a293ca11134a2442289c5430b8a08a4335861b13ad1306030842f026d00b60168821104909865e6879a82330c0c2a3864102322bba016c02d04c2078430984c1049604da260c28704c30af4130438d8c021f4a144c6cb12c90a166018880805b00b4261404580b628b2016c821039a190402284190d861b2c21784c1057a0ae4151805b173607bc0fc81dd050e14ec097802d0cd61f4c4658283049e0354344822900310a0e5828883188621fa022c5130a4e073433488210506093438582b9055a0a8c02d81ef03f2077414382890ad218140978b9b005a0114050c30f135e0a12022c30f086a1a7405d8107008a0d5c1c680a08a4f144c126884c8a2719a415784a689b7093c441428581ae1ee43c784ad0f350a0e1258285050607ba142c23f04ba221a0e6c1e50d760734130c24b03dd073612581cd04bf06fc44741cd83ca073456b82af09be0a2c07d82b900fe1aec42c82a304be0714443425f8a2e0b442ee8530839b0ae40ce807d0c72098412f8285020604bc1578033039a0d4c022428584be098431b82b9033a01fc35d885903ca137c29882af050a177409780330a2d017603087cb00ba0c44054c0a9057111661f78c8b014604e2226c56f08b106ce1e382ce836310841d184ce81d311c4365819b049a0a9c0f583a90996129422683570292056c0ae80d901c201a404d835304ae06b415081b3036202840f980e90a3503ce0798843052203c455b849b8fa6265440b44938b3a13fa079c28f156e1f4c434899510ca08fc0f5880701e6016c3884473906207aa202c68f0afe1c3a1fbc19508ae0fd6449827f07e90f7e42488431a0233021b5c1c910710d3652684b2852b0a3c14a429980c210a409c42958c8a1cbc58742458d96126a103c1eb16ee1aac13c808d0afa088452041898246062409241578d122ddc355827b0b8605ac193878c822b1b1c40140279142235c0138882821f08fc2b681c7042207c421d85bc81ef1b241fb40f3851e191402d866d0fa61f7c4ca89c5102e201c07581cf022a0c5a052c2010b56138410b82110a260914037402784fe009c1a683570402043c3cd806b038a2172013c157069203dc407802701e60524052881a804f09fc036815d028a050c3cd80330a4e009c10c81fd06d602ac04540f782ae203c07b41578ace203c0ab80a502b1055e14a837501e60a8c45e846b0b2a159c4078563127e115c13f80c502ae093c2ab8863061a094c4b485e705322de42b08731036e2174103820b18e10a666048492852b0a544da81ea852b159c4078563127e115c13f81b70692157426d81eb054e0a8c4b48069117a08540ac829505320314019879b01aa02ec05b88630bce2cd4391872b132a1b9446d894b07be03cc2398369094202ac5a5891315e2071c4ae43df88ae110c202840b0836176c4898af112ba0d641ef4567829203cc13f814501621e6a2b1c47508da03ca2b0c46101a232c430f834f16711576153858d03d6006c4b4827f09b60d341ab8201021e31dc47a44db84fe07ac03482a509b60a9c2c68557052e05140a4879b0a4e)) (q (ReplayFast.packedGroup 6 0x6a08cc01b111e221408c816503c204ea08cc88f110a006c14885950c8a15ec2cc868b0afa075c44e82d303ea228408c866f144e2ff208cc89d0d82223c442801b0522191408c898b0faa19c429d81dc823328d41f0889508ae04620fac88f110a006c148864515861f4c3ea89e113161aa41ee83e117fa221c23f83b308ae1b2c432819b11ca132c1cf89b282cb092c44e8a2f02ca1b2c432819b058105960fa888904960cc400d888f110a0a440b28ac30faa262c3ef89c517fa13ec59a424b8496006a0b2c01b1142059444e824b911e2214148859d047a191433787d513161f7c4e287d3132a22244048a550d4603241f08023037a074c403423d8036223c44286450cde1f544c587df138a22642ca850114aa1a8c0db869082cb07d444482f10b2a1784126833102ca146c2e641658036223c4428291049a0ef4360823d0aea0594446423d89a6006c44788850c8a0a4433887df0dce1f4c4cb8ad1049a1d2430486110b7e14740b2888f110a006c148888d060a0e8c23c8b0c83eb223c442801b039a07864c5850a83bb077444683a3145e18420eec53b113a223c442801b052219143c38a2f0b99075e44788850036075c4bc850a8233125c08c83a90479075e2cd88990b3222742ca801b111e22142eb8a54839b11941b1418b8336219208dc11b113904d6365845080ef0f0c2078076813302641b741198d820ac40c884ca822f103462740df860a035e28e85210442075a054c4e511d50286271852480ef0c2c2ad80df138501c61b68d028037130c4428071051a006c06b8113113e062c03b88930142045c054830f1555045e00d84c3110a01c414680771126227c06b86bd11421d2c20881188143006c44f86bd1142130c44280d700e215b409a40778316223400d889f0d7a228434484c3110a01c41468077113a035c23080d1001e22640e68561142a02840db82d3022d073606b801b09862214038828d031622340688077113a003c44c889f0ada07344f089950d7a228444488090e121a24129830d0b42081a0e6c4610e461db43f28b3517fa32a454d41af85a62eca0c5c89f09862214038828d01ae062c4498111184622520c5c89f0aee006c35e88a10986221406b8071026b263408ccccd1129040e21381ae81bf05f4250401b8036227c06f889d132615cc32b81031129006e06f889d01ae01c4089889f1126046444a8c73132617ec4428ccd0035046644f80df113a195c208867c8223192463c410381ae01c444f8b370cfe047c00d40df81be223444f85770d0a109c20d8893112a219406b80710cf230bc442823d023e228206fc5e101ae227c18980df1132003c4498a030ba62eec07fc7791141037e44f83130bc2035c0aa83a71412195c5dd40d7913e1b2406f868519d6227c36480df0d0a14ec06b80710ada13a444c859d09a61a04506863d0cae006c44288950d12171425e8303140230943d5838b08fe26844db84c481bf035c44f842d111a1b2406f81550a8a105c44a83030846224c1da8071101215b42228b370d1217140788a61164e148c068828d091a1c040ea818881bf035c44c859d113e105c44a842311260ed4216888d0d9201c452385d281af227444f846710c902862e286890d4a1f943f689e10ed62ffc6378895174e2232038c071108901de363889e80e3227c03b8071114101de050889f00ee15b444c85770ae62ea429d80d70d9208e444340d7913a1714323888d07262eec32b841f0b3a003c344889314ce279203bc89f00ee028406b802d110a193c03888a10d12037c4498cbb0856263441686c7112a02a444e848500c216742e2853d13ca0e2c19d40df80e22284275846101be227408886c7111a321461d8895076a121461483d881bf1184344800f0b3a2ca444686a5039e01843f581f50f463132038c6bd00e1035e44c80a1113e33e436f889500ee035c00d8689090a037c5418cbb111a224c07dc461062a29ba06fccf9112a006c2428311015219dc3d28061167e224c19d82d308c20ed41c589ec81af028444f8cf900ee2be450480a98d8e1af45dd88a08143227c050889902aa02a4363872681531af40aa40a1913e02843ec888c8143227c0ed889309d201dc0078115113901de1fd889e80e3194c5048899150622344cf88930d721a0444e800f0861017605980f1078101562b78c7e80871cac39486e5131e29ca01cc07708a900de5248874805f0154223402d849600b40e68039055a00bc0c581030cca2b5c50e830f0aae158c52c8639081600cc20c82af06a61282017c039055a05440fb853b098600dc0e68641005a00bc2b180fb0086097c02e80c500661ee433583b50faa262c59e405d84be00bc2b180fb005a04e40ca805d03921eba02ec02f027206542618037008600e40e6802d036e01c444b82af00ba21da038c02f02720604016856301f6097c3fa84c3006e010c0e6831100720ab40a881f70a761904334831f066a0e2c33587dd0f2e29e202ec86f095a3182021c02f00720ab40a881f7098619a401681cd033e010c0e0805d063e0abc1bb86cb094a110c15c83a9099d0176016802f008606fc44a84c3006e00e4156815103ee067c09c80c50a760734320866b0faa262c51a82d300b9010e016802f033e04e4019856301f607341888037036e1fd43dc80430f3a27d4054878e8087) (ReplayFast.packedGroup 6 0xc7e363881d00490c5642d8b251846217c427800f10aa1044498831197522632182c32306a611da174c54f0eea2db45c542498fba1e5c3ea89a10fa6278422d8b7f190d081e344863f0b921aaa0d4c46317ad023e1c98325067e1d1c18486b10642024400f808f049229e40d4412b89d610341e189e113022e7c3328b4f08fe081c2ac831d06ce04ac26342e198861f4a15bc409000909d613a81e507110a1e2ca8c67000909b62c283fc84cf15b411f8667038e07e401585e484c31654087800484bf1184352425b85b21a242ce82670d4a18845e242498b3a2e2a123c247000907d63dd8657078626020e0c249000906be35e84870e6506b6149828f108600b443341a985860eec17341a583ea0c920bbc4b7087a12d20b2c3b70701046e18684610cde0d543ea81b713162de40d78bfc8143070405040e9898601da065c933052a22ba053c02d051e22ba03bc5830a5a218200dc1e303dd00160b288650036223c44286451012001444980cb108a094c44380a70cde1f4c3ea899513c201dc27582a903d62c84403827b1142023407680ef0d122ddc355848304420be437989bb080a14640d486f880ef01dc44680a7000a224c43280cb108a05dc44c40a782ca006c44788850c8a2c3c4328005112611c4443801b111e2214322866913c2046c44e86cb0ef2228407481eb16ee103423f80a68237221c15488a10d12006c4ca888f110a094c0b28865000a224c0658845034a08a4590823d112901de00d8077112a223c442800511261914147866f10ca1f4c06589950235069e13780c7135a13fc231837c8237236c422407780ee103c0d3407780ee069a07fc28f0dd209b203bc8650036032c4228887055207ac45080770fa61b8203bc8a10d12219444788850036032c422829100ee191411e815f023501de07f800511260f0c432888700ee098c1328c5b0f3101de12f889d000a224c432888700ee0d5c34d86cd029212740d682a507fd01de12d825f113a00144498865019621141308899111e221400d829104a620f43ef89c510fa221c3e989950d4e222403b828386fe07aa130c57510ca0f0c177896d16162ae4657425f803619a4353825b0bc2129a12dc6c30d96228444e825b09ca097c00d425b84b6006c365889d0d86228412fc88f110a0a3c00d888f110a19140af425b8616221c0f583a500be0cea12cca910d5e12a42f6416d830605b2127c621070d01de29a8076847b0f0c29a86e8840f0f0c20683e883eb16045f8416d81de059c244816c834b223c442801b084a10340d28844834f001444940cb832a0374065813301d6006c44788850c8a0a3c337888f110a006c147849a81971094209801b111e22140658894825f0a3c322812f01d62c4440b4177910e069c0bb41e78bda087c1b741a79012222400d888f110a00140f382530522191433787df138a21f42a687d513421f4c4f082950d12069c68286a50b461b8a0d3c66f0faa28ec3e9845b0d46069a0f3c2910c8a19bc3e9899503af03b440b41bd9a0a1a942d1831a834f1a2458c846306fa26ec27f8b530de506962fc889481a7138c131863a81970a5407f406584a626ea011c5950a12141c1d685ec800b019400d888f110a0a3c322866f0faa26843e989e1004621940688845018a00141ad84650ef2221c450819502ea1a2458c815b197216540a488991366138434c86ab0b7e0a5c2c9400581fe222401180cb01a6202436a818b0f6a001400d888f110a0a3c322866f0faa26844c587d313c2094c0d286a5034e0e042d283b716822f720d3c01b111e2214322857d0d5506960c582530c8a0692002c01b111e221414786450cde1f544d087d313c2008c06580d304a62224404877911421a245ec80650daa00140d2c3d308ba1c3c178857f0d55001601180cb1012034c4448065000a1de4450801b111e221414786450cde1f544d0868917b2094c352859d0b320e041db870f02be1372032c02310ca03140688845032a006c0ba815b110e05140d280650f31065e350870e83171a2c34682f081eb1a2410340238036223c4428645004603d42308b790faa2a2207ac88701ea05de15488a081eb03d44228023003605dc44e888f110a1914147866f0faa2de4232898b02761f4c4f089951112055a04cc5ef013217b20abc28f04a619142fc815681eb006c4478885051e05dc44e86450cde1f7c4e28b35036e008c3ea8b790d4211944c5813b14761f4c4f0899510ca066c443825301021b0c450818b01ea079c53940f5911e2214129801b051e191413c8817034e006c44788850c8a22244048157146a03d43f0418b8036223c44286450a9e150c44687b1151613020bbc18b02331b2c5ad4097812a025a011c1190b32006c2ce888f110a1914444880902ca19bc11e87d30faa150c4ca898b0276094c4d386a307c205dc011827903a606f208cc88f110a006c14781d70b3622642be868b113a0464422801b111e2214322856903ea065c4508ac30fa6092e4f086aa83eb075c2cd823c83c3096c1dc41d78232006c44788850c8a059433787d5131604ec44481cd0662202417881d70fa6265444e884503c2082c44b41e18232006c44788850c8a059433787d5131604ec44481cd066213ac4228a2f113a32145fe81dd8d96067c16041d78c4a096412d82e107b905964478885051e)))) (q (q (q (ReplayFast.packedGroup 6 0x55c43340b1861a002c44081ad11061a240bd820910f617840838869094e02c40d785010ae214ac08d41c38d161664392417b82f6047a0d6c2a910d105ee0bd884302d221fa0bdc00b110221fc126817b003300640c0812c82f721fc3eb88670016220441e87d313c20934058851b035a05ec43441ad8c7e1a242df86aa82f71b2c30783a903d5055600588810a6a03cc43b40b1801622040838ab70fba1e5c32080bb030202c4421811f0d1205540c88461003212cc584820d0a860e441708599160105561528868823f1bf44344107801606b444040bf845e07a2015c6f50bb61a0a005c86901ee21a41ea88690dfa00ac437800b10f601fc43f800f10ea16743348689017e210c5b081db0dfe07d463740bf84e6002c03f887f005621bc43d800f10ea044c0908ccd10ee0c44555402b8aee00ac29980bf0206219c43a8c2317da2bec441811f108500ae03f887f001621ec2ce85770626328c5f688830d1217140e18bff046a1fdc3fd8a3b0ed22e944cd852880170a1c015856d0d92127c2e98a091662282c3148423163a23e400582228057055401585d104da099a015c56d050e055443a8869035e07e4186846117da220c03f887f0d1217140bd8b2d04da21bc298839306f2281c2ca826108fe0dfc474802b0f5e176c083426d8ada0a1c0aa8875035e07e45f688830d120c4c002832d1946210c1bf859517ed05ee2b68bed050e01fc32b8531191a07aa0aac56d17da0a1c03f898d105a01ec298817b16a101ee29983590ba2055403d826d0b79070e3448c1c80e72784186836505e20954186829315861f4c4f086ad00e61b4c436416980fe22042f0886901620a8c042828f156e1f4c4f08995013e0c34154880704f6009c0e780eb01e62ddc003887708fe21d41e18413112e0c72058c869054a184a006c00d0386001a006c07f10c21c240ca827f02d2300c18f87c300d605640a480b1001a04041c3431f828a056403481ea82d309fc6018b7b02d1070e0ca880f1091068e0e1835a82e309342c5411589be136204fc253010901fe3638c73022a0f6412386c705820f0418f81710346027c03f857303550f66363802503d606842f5411f823e21da1e9c72d0c150f0633487090d8e20aa0fbc3c105e106ae0d581f6877b2004016880c811319141488088877706bc16043b99846242a1b8c6c70011071e1b8837507cd00160e3800486470c8c002402f805e00121d8c453000903de07b8004814b029400243af915a001210bc2170009004e0098004845b08b400243ad8e2e00121d3c66700090e7e2878004871b1c1c002438b8cb600121c2c3850009001e00380048713207c00240b1816200121c3c81500090dfe3ac800486ef2e8c00243678eca00121b1cb9900090d7e266800482d305a40024355953e001219ec5df000909fe13f800484830904002423f8ec6001210ccc71000908564da800484232384002420b8fce0012096c12d000908065c0800483ff2a3c00241cb8eb60012034c0690009019e03380048393080400241c58b560012035c06b000906fe0ff8004835f08fc002414b842a0012036c06d000904ce2d98004821f0844002410584320012080c5a90009030e2d88004810307140024053837e001200ec1cb0009002643f80090102234a004c0530f6e129c0cd801d127611c40028afd0012234a00ec05312ca1edc4698081094e066c05d4019861a0a4c33787dd0f2e1f544c587df0dce03441aa84611692007418c40098012006465f814a803309fc3c280188177178c00240b999b20012029c10f10fe19a438480c3010202ec02980b88187030c080894717a222e409981050d92043c4ef8ccc821f043c43f41338cd21c24040887e8203308c080410f906a02ec334885f0e1202040028a2f04fe00640f580db005e19ec41840fd88620d742648369075d02ee05d8081004903d60ca80d5083e03f409940bb945e00140d789670d121b24230830d0cd223dc41b8709101e130c0f582a7054a22e419e8253018a035405d885f13be04444a381c90d4a165408789b512b206dc65c8aeb0e621fdc07a41c98cae094c18687e50fe2265437489c50cf609c40db820a80a7034418686c908c204141af87e50fd61fbc4ca8ad10ee21e5c5f78bf507c2251c3128c23121e0b644ac856d0392014c15c88b913be28bc105435f8d121a942ca87850009063e147811c810f021c0c7876683fb07f400242218442201a107c20f00090d5e31f85c50a860ca20d2c68f0ebd02e605c801882ef03c41ab84b702ee1e2c3c4846308c201740d24137990e118c56540b7826e02dc09c435b923a00121abc92509690d26210896c866b16bc002433184ae18ea197c9c90009087e2fa821f0bd90ca623e866a838f15bc0e385fe86470d24407812c8187030c49d4321876a03c44c28b2085a30b942a9853518ca10720e1c1c30009005e00b800d002a0b320cec4e705a105be2bb8433167e0184175833b0762067464c816f10610c562698baf173d082e10581f0850f071c00241ab835607a2135c461079e1a24334830d10860c541438857076a1c240028081038e1b1c42f8c450ee20f6c1ec826b05a61d842688b1c850f215418a8ba70aca213c42f828706f2099e1338004862b2f4442d81af10c61a24230831f10be167435287e513c229bc42b86570629) (ReplayFast.packedGroup 6 0x7e00f80508027098c0094135849a04d20b7c24d06cd05a6016823a81f301fc62e409d813a03e200ecc810039058e31f891b0979058631584b9097630320abc28716390506488807f121d04ee41d807f106d04de24a8026825f218403f885e807f23ec03f88f6807b00f401f8277101900ae14b802a823f093428d802e817f07e40f780bf09d1045e35f8026820f125c01340dd8d1218fc36583a903421f1c26586ab08ae16fc58c859501b903fe191800a81fb00b445a40fb849a077207ac16100150036089800d02d1039e236800a81bb0ea4128860c817301fc5b5406f8e9a039c030c53518c900ae0a88081041d007603f8009003a00ac01380570d12167412f87e513c21efc013802b003a015c344800f0b3a097c3f280b913c20c3401384e9035e00bc06e843300c22dbc1c681e300de14ba06eca87121102e620f874a81630c34679816318a9015e33486c901610076015801d083e0c342188433004e015c4858943090a1a2407d405780fe00ac21983cf07c60f3c219802d044e15b40d78287043223e427180be803b007402b807d8d92127a02bc02b003a01f406e80fd1286002c06e866901ea065402b80b90f3903f61868027076a121462287711396002c59e8aa3032a2f3a06ec07f15f22e9c32c86f502dd01f603f89590ad60dc4538401d80fe002403e801d0d921dba03ec027003a1a2401585c501ba1b2421f807f0d9200b44a6890b12860ed41818a6108fe01f206ec02b079e2cb432c856d044e0a1c4c8407d81fa0d7403e80a318ad00763a5802b004e0c3c06e80b7003a33e4485401d8b8a195c2f4864708c21a24334811306f20e4c2ca85a10b32281c23f8489090610045f5863101fe29e400e88ef064a1c4c3848187011a07aa00ec6690e12002c0f5827f042a007433a40dd80fe002403f80dd06f22acc4a18ab311960a8c13040ff8d1206d43c840f3832a002a06ec64708c2243c4848c45076a1214556877113962cf43fe8aa3018a1e5c075834c8057009c334807f0d1200ac219842b083e3124218890712762d141a38393090a2acc29983e3126e038c2a589ef13ca115c2df800b032a00b427487050a6e0ff452481e3035e00bc1fa815b057605040ce402b8056034e33480f70e1102de03f8008805700ac33480b184721c22015c0270cd201fc0588b870e1200b405b87270ada33e4015893302de2acc48340b7970e00b4457882300fe1a2449b80e3016e1f943f6899713c21dac3a585c50a7a134c5cf85c70912026205bc6890d4a0fdc00540b18cd2002c38480dd08e5029606e800a813f06142f88128812307ac02d812e80df184c05b4055805a09d2026c471001500ce0cd800b80aa002c4408107156e1f4c4ca80b110ea21a40198843005a219c11c82a903d60afc40b84a701d60132019c05510fe00cc005888110f615240838ab70faa28ec3ef89c500de21f40dd8623092501be02a887f006621a4005888110f615240838ab70fa62654058887510d60aa4151806f1106219c0798253050621dc09d83c3081a1a2407f406f8016220402a887f006621a4186887b0a92041c55b87db0ed61f4c4f089950fbe02c443a886b100a0aa415181eb1106219c04680f302da06941b282530506201c40b887701d603b41e186b510de0e4c037859f067e07441c0408f8b86023a038c2210b6d01be2dc836f0be901560058881035a220c434863f016221d415181eb00de219c23f80f310ee0154365840d034210da02ac86903d60234083800b11022adc3e989950546219c0d688830c7e01bc67988050d122784355822100f20be440b85e1013e00cc43d87d5134202c44358365037a05a43518843026e0174202404d884a1bda011c2d30fb61dac3ee875714ea008a019c30d0066013443f86cb048e0cd4143822d00a90136434800b1102013418681070552057c441406f801622040838ab70fa627841548b7711050136434804d016221d40378639078a0f1c0ab8013125901be0d688830d120d6409d830d0066002c44080b110ea041c55b87d51342034c31d825d04ca219c3d780f3075e0bdc43b8595136e045a026c1ad06b204ec1868033016221d4319863110d21a6434d8ccf00e2275423781170692319428085d8806702c443a84eb006621bc1438869014a06bc0378335026627541e2869b035a013409d83a706b20bdc198406f90d206bc143803310de13ac1d6810f03fa0154154804d90fe0e4c00588810a8e041c55b87db0ed61f743ab87d513421f7c37387d313c202c443588051106129c3448a9504920d5c2e282070ae206a42cc85f31482210c178818501221d0c02682e7166501560d7810506be15a4037832f0a1a027436083d280670a1c058887500aa002c44081070b2a00cc22b811e806702c443a80a1016221d4177815707da0e0c09981c513aa0cd4434869b00661ebc1e682a9054e128a019c0b110ea0e0c43b82ef07da21fc0058881020e2adc3e989e10066157c55686fc82af02c443a8635078a0f1c0d187af075e04cc0e289d4823f2c6408f4071816221d409d8359053a01c42d689d48277137c09d4155866a175209dc15510cd046e1e186b4800b06bc00240b180162204058811b1086067c05d411b8162002c440817b035a220c3448107156e1f544d08bd913161f4c4f0899510d6034409d88690546)) (q (ReplayFast.packedGroup 6 0x8c412841c990c206c6079821483271b2c019804d036104fe19383810e1a04fc05a418785360b020bbc0b315c104c620984728093046c02480e7089e056a091c183030a12bc0e440998252048c02780f101da064c36d4007800e02fc0bf813d04420a4c186866f010e00243e98995007a088c04c412785260c3433787d51342167464385490fbe27144b580cd03cd0266149830d0cde1f544d0859d190e28ec2a48bab0fb61dac3ee87970fbe1b9c4e287d3132a228c674807110fa079c0dc809904de04c204cc9950132061c0c283990be205dc093418785da061a103c0e10f85021e10382470475001e0bf8007010e081c11c82638446212211cc23904c3088c4644239835e03cc052821503760eac11680691735001e05f817f027a001c043820718b20022003c1010472001a09cc1af055d021e0d7823a8037104c63d88c7010e04e40a8801b0c25062e0c6818a847f00b4457423b858208e60cc822c830f061c179422f963e01dc16b8b34842b029414c41ab953206aa105c06b0f85079e186866f0faa28ec3ef89c5034e25aa0e4c1e70be906b60a4883e83430aa45c780f4804f252445d80271279040608080be832f01a415485c101e905fe11d817f045904f61118708820f11bc13e41018a92002207ec0f3020d033e1868269032d030e0d681dc817f085405f8279018603f44ad807f003a2564090885a8187233c15882bf056209e405f8215019e0994123813d01b203843ce8263037e0a0c34d8101018601b40a5413d817e06ec08080e7047104061238c1b01cb0724080814b00d207aa067c2a3116a02fc11780bf01ce02fc00e885b04f208541538ccd04c2309c4a140bf926e02fc07f88ce817f09e44ad82b10e120afc05f406780d203d40058149028a11dc105806705c902fe05f861910b601fc4ac8937042a23bc41782bd03d60a8c03488b50222250c0d083b908c20484344830d01ca172435587ff0fee1ce44c58aeb100e032406786ce81cb118434482d5011a0a5c09e84e9015a08fc07242d583061224502413d88c2064c386813d05aa16642d08341067e11043b642d58d1211841218b79142a0edc3fb82d514ad0a5e1c9868908c217143df8379140e1fdc2cc848913160d020d0c0f50016112414b820b08ed02fe46780f305460af40f580690402016c05f80810f3a03540d042e5837e0c12158c8cf07120a6e0cc81ea84f3088c4674215842a24dc0268033119e08be0f5822f05360aa210ac03301760852083c04d084a0294083422f80d20aa407a8149028a0384009879c842b233c07b895a83f7161c2c28498812303cc04841dd84c60a0a0e8c149055207aa0bec689090605f20ddc26d00da03d20c4c1890dde2b820d0c1450015064641281990571062e0cc808a82ff0684616417d8fa627843564175890200244ad854b1221019e033837506d231a408240db80d6036c07a417387860c7208bc04d081a00cc085ccc501e9041e0fd850501e902be5d6817c80c3146c414806105c90086117802103221654085402184ea0082013c3b50c922fd2010c0270bfa16142fb80210746045c0c88375138e10840ba87e8804f008408b85750746283a010c33506ea0744010858504ea306a010c37503a207740268937121605fc0c888ef105e045c117859508ae009c4a18643161a0ed4083867100420b543e987d5132a2b444cb89a105ce294c181847f07f202bc0dd88b502e609e40e986d503161a920bfc11703220dd429d8cbd02fd074608b819106ea074429d8cbd042a05fe158817e83a304040e8837504ea2a120e8c04d032208bc18686710faa0bfc16c81d085ff165422b84d703a309d41d841078c860ed45b48670804f041c0e8802685cf045c0bf419184ea03e2008c40d0a6a004208cc19102310aee15d883e85c3016c11642bb851e2b22117c24500fe03ec03b422d845e08b404542138aea0e8c3658a0e82ff146c0fe8027097205fc10941bb822e06ea15ac51b03ca07c2159c53f10821e820eec1f503ba306a0ddc1bb004d0ac60fe862f03ea077400b83fc82fb0ccc17f833a8237046c0be804881fb0a4c14780fd10b50abe07982c0855301a40ae429d80d203d211bc425014a01341f441fb814a01341f7401f8b3a1a940d48c870a7a134c2f68399095e07ec380879f16b213f4137801f025107ee29e85ef09a60c344ca899700e2147c11b81d30e421c740fd8324850706fc00981490541071e1e181c70ab109fe21383c310a625ca13bc40702fb05f413042398292056a115c2ed102d017e02f83a500d202aa0acc1ad054208ac21d823901160544225400b82b2002a0aec15d0015056e0ad800a84eb11ac005418d831a002a034c069001501ae035800a81b7036c00540e181c2002a0ccc1990015035606a800a81b30364005406d80da002a136c475001505260a4800a8287050c0054147828e002a0a2c1450015099635384a684c31a9c250425d8d4e0cda128c6a70bb9009e35b802684771b0c0134239856a009a117c2b3004d08b61588026844f155401342238552009a110c2af004d08561eb8026840f1b0401341fd8a72009a0fac695004d0776349802683a3197401341bb8cbe009a0d6c697004d062601d81888347191c18a419b89a6180a0cac63f0651061e3b9873c82f71944190407b85860f22028c55100f5) (ReplayFast.packedGroup 6 0x8409a40d5819a004442a80dd054622bc06a80070066238c05f8aaf0eba1f4c3ef87db08ae26544e286e70ed6038c49d8083071603c406280ee81e303d40ad806b028a1f32077c25310fa29540dc809681c706bc01981eb075201a444581a0812f01c411585f1012e04a206ec011019a232206ac007019a004431f80bf0b2a038c09a890708f61f4c46489e101ba07aa066c0330175032611f8854817304641198212808b06bc0f58045100d02a605f81b9000e06941c040138c620f1400940a38d920a2203ec699002501ee47881dd0171004600881b10022108403e807b009a00cc38481af009e027405c407b819202a403d8293109101ee03d80bf0b3a15240088421000e1d7422b8083014502a6064807b079e14b442488110152228a064c2a300f602fc2ce8549000e18fc0088421079e14b4518875d0fa6115c4ca8033007a020c1c580b907be02a404440b981ea0fbc0ad806b028a0b2a054c253017e16742a480070c7e28c43ea8a3b17561f4c4f089950eba09ec5bb81a50bf203b4077843d091e0cac3c5859106c1004607e8011035e0134019870901ee013c04e815b01ea0514105409d81b2081a027c1dd04021a6c34c806d107d0046334801100ee0a4c023c2a310910046003807b017e16742a4875d08ae00cc02782a301060e2c00880f502b601ac0a28782802302fc00386890c7e28c43ed876b0fbe1b9c3e989e1132a15242ce80c507be03640708089059a0b3c0388011008e0622044c0d901c21f02041c0070c7e057a027c00700f618fc05f803314621f4c2ce85490eba115c42488c30106013c20688cb013a33a404488a2813b137c0f287cf05560ab415c89f700d2036407a404f80f6001c344863f017e28c43e9859d0a921d7422b88c30106212440880330faa28ec5d587db0ed61f743ab87df0dce27144f089950bc2028c67488a310fa01c405c8505013a01ac1f78b4f098e031406c847f031225ac0ce8a19032a03bc0dc81df0b7e02a421c804f072e2fa205cc63f01ea057406280d907e606240bc80f102e6232a051c03303ca0ae40348241032e03d426380d9014607fc50c4083800e1a2405f81630256232a03dc00901f6002405b8083163e130c0c9813b0d96050403d851b009a00cc384838503d60aa40e081ac80f721842c1830f017201ec4a440b9817e15042698253000e192c34480f106061dfc31381d311b6318c39a87230f3e1da443e851d0b96093a03dc3c3081a1b2c03d40838012020c026803310920f7c14e81ea8107001c1498ac30fa6020c122808481072784003863f0d9601340198b770bf211fc26484cb081a0ea40f588ca80f701340198117020e1324267816118bd017600386e10fbe271405f829304a621f43ea8a3b0fa6278431f84d30a7e017422d84630d460acc0d384fd037201ec39f85cb01da31b42558ae080bb094c0038689017e18fc37087d309a626ec3ea89a1132a0a4c58c8d050b4605f4178805d04f500de0048079048e00da03cc00f001a0024123801901fe212201dcb3b04ee1002007c00f00f202dc01d8083115e00ec0f6408380f202dc003800f0076215409088e3104602fc2ce86890172152c1c980990686116c2318083019a031c1be80c90b860bc42c884ff0f3e333465b40c98b3a17b43de826f1575020e41180bf000e238c1a1846308b6152c04183f1019217242e1831b064a1d1c18480d505f2060c07789fe81ab013c0c28a4b02a503261c980bf0a960c342ce80070d1217b412587ba81330e4c05f854b04a60c342ce80070d12134c2e28c6f0eaa27943dd87c50f7a1a946438489132e26ec3738a3b0956171c5ac826f013102e603c80b7000e003c01d88550242241c6118083800e3334499403b861a02fc2ce80070d1209ac12f812101a21f943f887ed0ac2285412189e10dce1dac27c82c305be0edc01d8be7013e2a443554079800e1a2400780bf127a2c7c26184610c9601e42ce825f0fca1fbc4f08797010624f4430859d04be1fbc3cb8bf308c21fac3b880c90fda1dac3d187e5132a20ec47d82d704a601dc22f8b7d01aa01c41ce40798012003c4308b1f127a20ec47d80bf05ae02e40b282d900f1059649e8461017e003c4308b1f04a626fc003883b11f61a2416b864b098628545fe859b0b461db43bb89c502da08bc0dc84f1177204fa03cc461017e094c4df80070c961a240b284fb09e6097c5bc87e50fe21fac39887030f261fdc0f0816d0ee20c642c88185106601e20b2c0070c96118434480bf0ac22bac2cd84ef0e621fdc4198461017e094c4df80070c961a2416f8231037213ec12f87e5137607840b2423188c21a243768aeb0f261fdc5f3839a81ab035450a8bfd09ee0d3a06ac4f909ea1582033c0d10ffe1fdc4e2898b14760dec539400f835e08c405b823909d200bc00788c901e606bc1c581eb0f9a0354033400f817e16740038689001e097c3f289e1000e29bc293874a847308c405b81af047200de07988c903d601a40338201006d08e605f859d000e1a243aa825e846324f4003800d042b17840ecc265027100360068008829f053c14040a985e601e4368871903b216ea02cc4e5082a0c2c054865506720f2c02c82ce80370f3c4a48c4b003505ee1da8007017e2c845fc817b0c9a1cc4245830709aa262c3a38bbf064907ee24c81fb1166))) (q (q (ReplayFast.packedGroup 6 0x2654344863f004200ac0dc84ed1376075c605402b817e0a4c00380110dc21f7c4e2825310fa0a543ea8a3b0fa618fc0108a55018e0df465b8503068a1d14171401f817e0a4c00386e10fbe2714129887d1632006c27b80c714a9005e00a80bf0526001c00886e10fbe2714129887d0fa60a544ca863f0042075c00d845b08c61a8c0f3837d0372164400b401b817e001c00886e105261f544d087d30d122c6468285a300e5005605f8293000e004437087df138a094c43e87d3052a1f544d08a3b132a1a2431f85490b3a09240d48049024e06e400a40178dae0d1200ac29103ae008405f837d0e7e13f2009c1eb054e00aa007c00f061a005404288bb002e228c0d78085030e024c04482bf017e167400386890026115c3aa86a4802f02fc2ce8011000e1a2429981030e9613a44548411105a0e4c2a588b10e0a121404489e50b7e0ff4268863500350056005800f061a005400b80b700121c24123804f013a0a6c12380e50051005e05f84d3051a14f400b803d181e010200bc0070b8a02fc14680110d12008404c8755002e007a00ac00f002a02dc0048709070a0e2c04e829b005301b40dd80e7107d00560078015004a0a6c00581130052038406c8031006a00ec1c587b88077104413f8cf50a0a071c165815d037e050c0a8814a806b0a340088ccd000d00c629983e509d21a0a014c533017e1674005828d0022001c344801308ae1a943f28995007a0d0c666820316a2242200ac709035e00442f0800704ca061a009c07b02b603d4213814500d614143c1801307d9002e0058015008d005e0da87ba802b00b4005c015002e002c42380290cd201dc041885f10920f7c02281af01c900a600880070d1202fc430812f04a616743aa86a508ae0f7c4b98857090a2acc0d1884f0766109c1f4400b802a005c00e800b0052004401a80068053001c34480bf0a7e03cc05281bb0c8e134c14782530cda1f4c4dd83b30052036c0d88982805302fc00880070cda1f544d087d313c2265414a802108ae1d7468285a304f60d9405981f68017005c00e8011000e04e41328709014a0074079806d03d6039c03480f90422002a00bc02110aa003c3348030801f003c0084015802a137c0088007002e00b401d8669035e07940c88265053e0ad408a851b0052014c02186dd05720afc3e4828b017a0aa201dc4df000e218403f810303ca13a40b4882d004f100c20e836d04a1005e00a82730042032200ac021017e0c3400a8017104620040d88027103226544864017802a19a4010830d002e215403b884707be001c008829510ae008442a80bf0076213c2a68c971092012442f8385008b0a6c02181bb008a056a024c7db0ed61f743cb87570faa26843e989e1132a001c3448011017e16741c9824900e206a4058808f0bd900ee00880070092046c20784e5031a06640738a81029a22ca00bc0150cd2001c1868011002e00d610a8084802f001c00882950cd200c405f828f002e06c409c890904ca325c2f080351195005e14780f3014a06ec008800708260f0c29a80490216115c073803b002e00dc004855300c2078c3b34037800e02fc2a48caa806300440038215006d00560038021061a004405f800f00621a2400a8861025e14cc27481030b3a2634416884f10ae1c141c9854b090a27942df83fd09a218d400d80e101b21f2200dc0bf0b3a00440038689072627bc22b83ed05a614144e680f506a21e9a00ac011001e001c00e80a5039204e4132801b014a03cc0dd811f05fa06bc00e82530022001c00a81cf029e03ac18b805783d61c2200ac51b071e0b441e3801501ce0fb2022c14913e1010e13680e713e100d607980a5037600d403d815b082605244a38385160d00d607980a50376001c344801101ce00d41c28017160e104c1e18535007500d63e98007128e104c11e4031915e22ec00e8846804f0ef4147803c8043001c34483cf002202fc00780790c7e0822008c0270022008449e80f71191009e0698021006203a40134031804200c43844027804e015c010802700fa00c60cf8389035e07ac034804f00620a1425f806c804f00cc0228021163e00440108007012201f43658ca50146192c13988610d12010c02c80270d4a1f944f08755082a00840038011035e013c01984e5061600d403684bf015d01660108007002200cc03e845700da010c048825310c203443658ca50146192c13988fb0d1202fc02c87010e461db43cf87bb045e327c03384f9146a2b944a483b3082a14f442940678372094c0688a73012e0f44279839480b30084003803300fa115c036809101461a244f080590b8a237a02cc9e100860c4c010800700fa06bc027825310c20344325827311f61a2401a817b129100d620a830b0a6a317c31a86390c620f2c02c80350ce9010e010800700220244129886101a21b2c65280a304e620ec47d8689017e24440ba82d900ce096c021845d08ca08bc64f80a70eda1e7c53940a7817e06e4003864b014e13540f080a8814f0e0409f8167016901f6010870880db03d40ad806d00d605140a4883f00fa1f0a048c033077500ae03482a900560682022c6c90775008600880cd004201140538854808b0a4c010c011019a001c010823f01f6040455787d30fbe23244ca89c50122276402240218022033405f80dd01aa1534080890701c6) (ReplayFast.packedGroup 6 0x2e4004864102be00ea003c005000e003e00b8091191a0ae2003c00f11aa01dc0078007000206bc320831308c219bc3e987d50fba26544cb898b0f2e2f4c05d8043007a228c4248181043604440688019096608145bc8b7d039a070c5f98cf3148201d2007c2a3001e00460d78091009e0a94000801703d2112c0f5400f854601dc00381af0122004c00080170c8219bc3ea898b004218a43178637001e05240154007800e2324003893d0546232400088550526005c0d7809100260fac008845708ee112400e863700570a840f5843b089500760008091002e01ac01a82570b2a2c640ac40138122005c01c801c80230a6c009400f8c5e18dc01583a0800f01cc00b8091008e01ec02a86290c5e18dc1d080e700e2012407080d91431000600080070112003a000c00f0a6613a40308001035e0244341832d03f1003e008800f0062020c03e400f8062003c13a80490e11002e013800a807706bc02f822c8063003c01980310176001c4644031801e00cc003807d035e00e401f802f025a1fa2017c2750091003e017800f027900be0078689000e24f4230807d0b2a009c35282650fd604e43b882d7008a2ff2010c03b006a0b4c2ca84611726083200ec01d0061003e007802f008607f41138020808b0b4c03c4043831602ea017c00f000e0982007c00f000e01f431f8595007200fc15d82250fd1003e0258595008a001c31f8027005e032c344820d051e0014004800f115100be03381af005e010a025c045069600140038067035e01fc01782fa808b01dc022845700fa165458c404580fa001c03b8595008a012614d81d0808b18fc344820d1191010e013800700c2019c04881fb0095002e02283730209001e00581db000d00860f18064800f001c0058067012206bc17081f88017002c2748091105a0142005c0110015006e01080088017024400d800700ba07f403080670086043402481df03ea0f140058469026e03041a9401b8122006c0038709018601ba011c09b041d006e0488007061a01dc337801b00ba07f40308067008601f403c808b00920b2c0fa81dd040a230c1c980228037024c004400f861a09941748235055d001e003801b0132003c0298081036608da007c05d001d026600381d90035012601d8055009101be02e806100ce010c04587c280370244003801b00c2019c02181af00f20154037808b059501be033806f071a1cdc128408b81b201e40338055009206bc030804301ce051c0ad818d0332018c04581e303e5006e00d80788003055c00040238046000204bc5a70001024e0aa800080a301440004091850e0002002c0050001023e10c80008113099c00040839882000203fc39f000101f61d6800080f70d540004079874e0002039c0a1000101c6226800080db085c000406b86d60002033c5010001019637d800080c30d64000405d8abe000202cc16f000101561b18000809b0d7c000404b91f20002024c2f50001011e52d8000808b0adc0004043958a0002020c1cb000100fe0e280008077144400040398266000201bc2f7000100d6286800080631454000402b89c20002013c335000100862b48000803f15b4000401d85d6000200dc2ef0001005e2b78000802b15ac00040118002137c3308054801f067c21280a5009a056c4de807b02f21164263400b83ea04dc23483c50071001e19e80018042001c05f8001058a238c00788fb007e007400a859d001614f458989991755002e05f802111c60b2416182c50022002c0818bdb11b100564528253017e0c3442580070042238c16482c3058e0b145d886890b3a1e7c3f2870f0d4a13f44e6877b08ae14f446c896f04fe239a007c001001e0a8c45f400f8002001c34488bf0002001c00888a5052a239c01088e3001e212c0528130801f000445280070c7e0b24163849100ca1f4a000c0010986003a005c1030cb201fc003853b105a05a40f28026800701a40824001804200040f6800e8003003c00b80bf000e004400586e10faa26843448273003e1a942d185951a0a0a4c269863f0fa6265c29f8041010600241238a3b0fbe1b9c4e289e10546005453781bd05e2232c38d87490d5a0f0c332847f0002006c12a80ad0006031c4dd827101ae02cc0db8301024a0414205804b00d604241bb8a188003134c00082dd01bd007e05f800700221b8414984d30c7e1f4c4cb853f00821f5451d89e108b61a8c08e819b034e06e4067801f16ed005e0058293001e00ac01b80090546005c08a826d01ce23fa015c00b001e115c00b401f8022001c0108485095605dc6054017800e004437087df0dce0a4c334819104ca05c415c82bf018a0a7200ac01106ca001a007c00f000e1a2400580110c7e02fc37082930fa61f7c3ea87db132a278437389a10ed600f400a80850a92167401b82490352049c1378be7013e096200ac00700221b843ea8a3b0fbe1b9c4e287d3132a0a4c344863f017e008414a816d04a621f400a84d30a7e020c02e89bb002e116c23186a3031e069c0dc8c0b01da16ec57082db03aa12ac19f85cb0329005e12980070d1202fc31f80110dc21f4c26989bb0042017414987df138a21f40b687d513421b9c4ca8b191a0a006c2d180ed0b760efc16d81d5067d00560088015002e007c22d84630d4602fc2a68293000e004437087df138a094c43e87d3052a)) (q (ReplayFast.packedGroup 4 0x190433887d3132a00f43ed876b0fba1e5c3ef86e70bc20014116808d033201a40828595007217d410f801307560dbc055818302d626e2009c0010726150c62a81230961004600282231185003e00081af012208b402d806903de10ec107400b801a021c0044007800e002a006c001001a0014488800f002a0de42ca8709000706bc048800303d5003600685e104ca04e4008400d801e0034008c01100260052008c001001e191c03b866f0fa61f743ed899513c21e5c3b580150b8a150c01e8011072617cc00b801901fe228a00cc0010c8e02c410e836e802f025453c4015801e0f3c005c00500160022008c00501fe230a007c005001e0024008800b849a002a007c00f00271784132819080230014007802d0012006c1268169000202440268041004e025c01b806304ba268a007c00f000224f40028689035e08a4005c0910012006c005400f801e0854007800900360044000824d0356016c02b401180220a3c04240118012093400d808515861f4c4ca8807039e02440f8400f801e00443848091035e0a6c027809d03d600a4034806c80230004323807702bd003e00d8009000f00041268005004e01340488105006e043c034843b00c607ca002c005002a024464681eb004900160028007098600443844007800e003c03b80010066) (ReplayFast.packedGroup 2 0x62f4400180250002007c0d78091011e07e421d802303d5000e00380050e12000c0178082800f00140bf800b00120014003400b8d1208a400040078d9601641d4801b02720ae40034005800a23540068222800b00140068220800b0034007800b001a01dc008826300020e4c0d780910a86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429835 : (runProg 6 (evenMask 217) (s2429835,get4 s2429835 0) p2429835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2429835 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1058,Z2217,Z2896⟩,⟨⟨(R u71 Z322 71),(R Z3977 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1367 u31 31),Z2383,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z526,Z4102,Z526,Z526⟩,Z1765,(R Z2565 u58 58),Z3432⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R u37 Z2714 37),Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),Z2260,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),(R Z4016 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1498 u94 94),Z2432,(R u62 (R u30 Z3168 30) 62)⟩,⟨⟨Z560,Z4121,Z560,Z560⟩,(R Z1843 u44 44),Z2618,Z3546⟩,⟨(R u96 Z804 96),Z2053,(R u62 Z2767 62),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1220 84),Z2299,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),(R Z4052 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2478,(R u96 Z3299 96)⟩,⟨⟨Z626,Z4140,Z626,Z626⟩,(R u37 Z1879 37),Z2650,Z3633⟩,⟨(R u84 Z894 84),Z2086,Z2807,Z3829⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3957,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 Z1277 121),(R u62 Z2341 62),(R u121 Z3039 121)⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,Z1732,(R u121 Z2519 121),Z3331⟩,⟨⟨(R Z704 u94 94),Z4159,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u37 Z1910 37),(R u84 Z2682 84),Z3668⟩,⟨(R u84 Z948 84),(R (R Z2143 u44 44) u58 58),Z2859,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3901 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1109,Z2221,Z2907⟩,⟨⟨(R u71 Z331 71),(R Z4003 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u95 Z1385 95),Z2392,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z538,Z4106,Z538,Z538⟩,Z1791,Z2579,Z3437⟩,⟨(R (R Z782 u14 14) u32 32),(R u101 (R u71 Z2000 71) 101),(R u101 Z2734 101),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1167 71),Z2264,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z370 71),Z4038,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 (R u95 Z1583 95) 96),Z2437,(R Z3232 u64 64)⟩,⟨⟨(R Z572 u44 44),Z4125,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1856,Z2633,Z3568⟩,⟨(R u1 Z827 1),Z2057,Z2783,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3944 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1224,(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨⟨Z444,(R Z4056 u29 29),Z444,Z444⟩,(R u37 (R u1 Z1678 1) 37),Z2484,(R u96 Z3309 96)⟩,⟨⟨Z635,Z4144,Z635,Z635⟩,(R u101 Z1890 101),Z2658,Z3645⟩,⟨(R u84 Z906 84),(R u121 Z2102 121),Z2815,Z3835⟩⟩,⟨⟨⟨Z287,(R (R Z3964 u14 14) u29 29),Z287,Z287⟩,(R u30 (R u26 Z1293 26) 30),Z2356,Z3052⟩,⟨⟨(R Z492 u90 90),Z4088,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1749,Z2537,Z3341⟩,⟨⟨(R u7 Z720 7),Z4166,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 Z1933 101),(R u84 Z2686 84),Z3703⟩,⟨Z969,(R Z2166 u122 122),Z2869,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3907 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1124 u94 94),Z2252,Z2911⟩,⟨⟨(R u7 Z340 7),(R Z4007 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1404,Z2408,(R u57 Z3117 57)⟩,⟨⟨Z545,Z4111,Z545,Z545⟩,Z1817,(R Z2591 u122 122),Z3469⟩,⟨(R u96 Z794 96),Z2025,(R u101 Z2742 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1174 71),Z2268,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z396 1),Z4042,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u96 (R u95 Z1588 95) 96),(R (R Z2456 u44 44) u64 64),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z594,Z4131,Z594,Z594⟩,Z1862,Z2642,Z3574⟩,⟨(R u65 Z849 65),Z2061,Z2795,Z3791⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3949,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u96 Z1228 96),(R u101 Z2320 101),(R u57 Z3015 57)⟩,⟨⟨(R u26 Z456 26),(R Z4060 u29 29),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3319⟩,⟨⟨Z683,Z4149,Z683,Z683⟩,(R u101 Z1896 101),Z2674,Z3653⟩,⟨Z928,Z2122,Z2837,Z3854⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3969 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u26 Z1312 26) u58 58),Z2368,(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z503,Z4092,Z503,Z503⟩,Z1753,Z2548,Z3384⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 Z1937 101),Z2690,Z3710⟩,⟨(R (R u84 Z1018 84) u92 92),Z2170,(R Z2883 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1128 u94 94),Z2256,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z344 7),(R Z4011 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u95 Z1488 95),Z2415,(R u121 Z3149 121)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1831,Z2607,Z3501⟩,⟨(R u96 Z798 96),Z2031,(R u62 Z2755 62),Z3763⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,(R u84 Z1209 84),Z2274,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z418 65),Z4046,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u95 Z1598 95),Z2463,Z3295⟩,⟨⟨(R Z598 u92 92),Z4135,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1868,Z2646,Z3579⟩,⟨(R u26 Z873 26),(R u57 Z2074 57),(R Z2803 u126 126),Z3823⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3953,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1250 57),Z2330,(R u121 Z3029 121)⟩,⟨⟨Z473,Z4079,Z473,Z473⟩,Z1726,(R u57 Z2499 57),Z3324⟩,⟨⟨(R Z699 u94 94),Z4154,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u101 (R Z1904 u69 69) 101),Z2678,Z3661⟩,⟨(R Z940 u20 20),(R (R Z2138 u44 44) u58 58),Z2850,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3973 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1363 u31 31),(R Z2378 u126 126),Z3086⟩,⟨⟨Z515,Z4096,Z515,Z515⟩,Z1759,Z2557,Z3401⟩,⟨(R u71 Z746 71),Z1958,Z2694,Z3716⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2194 u44 44),Z2887,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1072 u69 69),Z2218,Z2899⟩,⟨⟨(R u71 Z327 71),(R Z3979 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u95 Z1378 95),Z2385,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,Z1773,(R Z2566 u58 58),Z3433⟩,⟨Z765,(R u101 (R u71 Z1988 71) 101),Z2722,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1161 71),Z2261,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),(R Z4034 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 (R u95 Z1580 95) 96),Z2433,(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨(R Z569 u44 44),Z4122,(R Z569 u44 44),(R Z569 u44 44)⟩,(R Z1844 u44 44),Z2619,Z3563⟩,⟨Z806,Z2054,(R u62 Z2770 62),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3939 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1221 84),(R u101 Z2304 101),(R u57 Z3002 57)⟩,⟨⟨Z436,(R Z4053 u29 29),Z436,Z436⟩,(R u37 (R u1 Z1666 1) 37),Z2480,(R u96 Z3300 96)⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,(R u37 Z1880 37),Z2652,Z3635⟩,⟨Z897,(R u121 Z2093 121),Z2808,Z3830⟩⟩,⟨⟨⟨Z189,Z3959,Z189,Z189⟩,(R u121 Z1279 121),(R u62 Z2343 62),(R u121 Z3040 121)⟩,⟨⟨(R Z489 u90 90),Z4085,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1734,(R u121 Z2523 121),Z3333⟩,⟨⟨(R u7 Z710 7),Z4161,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 Z1911 37),(R u84 Z2683 84),Z3670⟩,⟨(R u84 Z950 84),Z2145,Z2862,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3902 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1112,Z2222,Z2908⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4004 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1391 u92 92),Z2394,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z540,Z4108,Z540,Z540⟩,Z1799,(R Z2588 u122 122),Z3439⟩,⟨Z785,Z2011,(R u101 Z2736 101),Z3753⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3925,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u95 (R u71 Z1169 71) 95),Z2265,(R u121 Z2937 121)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R u96 (R u95 Z1584 95) 96),Z2439,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z573,Z4126,Z573,Z573⟩,Z1857,Z2637,Z3569⟩,⟨(R u65 Z840 65),Z2058,Z2786,Z3786⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,(R u96 (R u84 Z1225 84) 96),(R u101 Z2313 101),(R u57 Z3012 57)⟩,⟨⟨(R u26 Z450 26),(R Z4057 u29 29),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u101 (R u65 Z1692 65) 101),Z2485,(R u96 Z3310 96)⟩,⟨⟨Z644,Z4146,Z644,Z644⟩,(R u101 Z1891 101),Z2659,Z3647⟩,⟨Z909,(R u121 Z2106 121),Z2817,Z3837⟩⟩,⟨⟨⟨Z290,(R Z3966 u14 14),Z290,Z290⟩,(R u30 (R u26 Z1294 26) 30),Z2359,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,Z1750,Z2541,Z3352⟩,⟨(R u7 Z723 7),(R u101 Z1934 101),Z2687,Z3706⟩,⟨(R u84 Z999 84),(R Z2167 u122 122),Z2875,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3908 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1125,Z2253,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),(R Z4008 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u26 Z1410 26),Z2409,(R u121 Z3142 121)⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,Z1818,(R Z2592 u122 122),Z3470⟩,⟨Z795,Z2028,Z2748,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u95 (R u71 Z1175 71) 95),Z2269,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z402 1),Z4043,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u96 (R u95 Z1589 95) 96),(R (R Z2458 u44 44) u64 64),Z3245⟩,⟨⟨(R Z595 u92 92),Z4132,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1865,Z2643,Z3575⟩,⟨(R u65 Z856 65),Z2064,Z2798,Z3801⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3950,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2322 101),(R u121 Z3026 121)⟩,⟨⟨(R u26 Z460 26),(R Z4061 u29 29),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1712,(R u57 Z2490 57),Z3321⟩,⟨⟨Z685,Z4150,Z685,Z685⟩,(R u101 Z1898 101),Z2675,Z3654⟩,⟨Z932,Z2124,Z2839,Z3858⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3970 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1341,Z2370,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z506,Z4093,Z506,Z506⟩,Z1754,Z2551,Z3385⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),(R u84 Z2691 84),Z3712⟩,⟨(R u84 Z1019 84),Z2188,(R Z2884 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z1129,Z2257,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z361 71),(R Z4012 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u95 Z1489 95),Z2420,(R u121 Z3150 121)⟩,⟨⟨Z552,Z4117,Z552,Z552⟩,(R Z1839 u44 44),Z2613,Z3506⟩,⟨(R u96 Z800 96),Z2034,(R u62 Z2758 62),Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u96 (R u84 Z1213 84) 96),Z2275,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z422 65),Z4047,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u95 Z1605 95),Z2466,Z3296⟩,⟨⟨Z599,Z4136,Z599,Z599⟩,Z1869,Z2647,Z3613⟩,⟨(R u26 Z884 26),(R u57 Z2076 57),(R Z2804 u126 126),Z3826⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3954,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1251 57),(R u62 Z2332 62),(R u121 Z3036 121)⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,Z1727,(R u57 Z2503 57),Z3325⟩,⟨⟨(R Z701 u94 94),Z4155,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1905,Z2679,Z3663⟩,⟨(R u84 Z944 84),(R (R Z2140 u44 44) u58 58),Z2855,Z3862⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3974 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1364 u31 31),(R Z2380 u126 126),Z3095⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z1760,Z2560,Z3424⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 (R u7 Z1962 7) 37),Z2700,Z3718⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2195 u44 44),Z2888,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3897 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),Z2219,Z2902⟩,⟨⟨(R u71 Z328 71),(R Z4000 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u95 Z1379 95),Z2388,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z532,Z4104,Z532,Z532⟩,Z1787,(R Z2567 u58 58),Z3434⟩,⟨Z776,(R u101 (R u71 Z1997 71) 101),(R u101 Z2729 101),Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3922,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u95 (R u71 Z1163 71) 95),Z2262,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4036,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 (R u95 Z1581 95) 96),Z2434,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R Z570 u44 44),Z4123,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1846,Z2620,Z3564⟩,⟨Z811,Z2055,(R Z2776 u22 22),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3941 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 Z1222 96),(R u101 Z2307 101),(R u57 Z3003 57)⟩,⟨⟨Z440,(R Z4054 u29 29),Z440,Z440⟩,(R u37 (R u1 Z1672 1) 37),Z2482,Z3307⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,(R u37 (R Z1888 u5 5) 37),Z2653,Z3637⟩,⟨(R u84 Z902 84),(R u121 Z2096 121),Z2811,Z3832⟩⟩,⟨⟨⟨Z284,(R (R Z3961 u14 14) u22 22),Z284,Z284⟩,(R u121 Z1280 121),(R u62 Z2346 62),(R u121 Z3041 121)⟩,⟨⟨(R Z490 u90 90),Z4086,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1735,(R u121 Z2525 121),Z3337⟩,⟨⟨(R u7 Z714 7),Z4162,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 Z1913 37),Z2684,Z3696⟩,⟨(R u84 Z952 84),Z2156,Z2863,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1121,Z2250,Z2909⟩,⟨⟨Z334,(R Z4005 u22 22),Z334,Z334⟩,(R u26 Z1397 26),Z2401,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,Z1813,(R Z2589 u122 122),Z3446⟩,⟨(R u96 Z787 96),Z2022,(R u101 Z2738 101),Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1171 71),Z2266,(R u121 Z2938 121)⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,(R u96 (R u95 Z1585 95) 96),Z2444,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z587,Z4127,Z587,Z587⟩,Z1859,Z2638,Z3570⟩,⟨(R u65 Z843 65),Z2059,Z2791,Z3787⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,(R u96 (R u84 Z1226 84) 96),(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨⟨(R u26 Z454 26),(R Z4058 u29 29),(R u26 Z454 26),(R u26 Z454 26)⟩,(R u101 (R u65 Z1698 65) 101),Z2486,(R Z3311 u126 126)⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 Z1892 101),Z2661,Z3651⟩,⟨(R Z915 u90 90),(R u121 Z2109 121),Z2833,Z3840⟩⟩,⟨⟨⟨Z293,(R Z3967 u14 14),Z293,Z293⟩,(R u30 (R u26 Z1300 26) 30),Z2362,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,Z1751,Z2545,Z3359⟩,⟨(R Z728 u31 31),(R u101 Z1935 101),(R u84 Z2688 84),Z3707⟩,⟨(R u84 Z1009 84),(R Z2168 u122 122),(R Z2880 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1126 u94 94),Z2254,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z342 7),(R Z4009 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u95 Z1484 95),Z2411,(R u121 Z3143 121)⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,Z1819,(R Z2593 u122 122),Z3488⟩,⟨(R u96 Z796 96),Z2029,Z2753,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2270,(R u121 Z2942 121)⟩,⟨⟨Z410,Z4044,Z410,Z410⟩,(R u95 Z1595 95),(R (R Z2460 u44 44) u64 64),(R u95 Z3246 95)⟩,⟨⟨(R Z596 u92 92),Z4133,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1866,Z2644,Z3577⟩,⟨Z859,(R u57 Z2067 57),(R Z2800 u126 126),Z3813⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3951,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u57 (R u26 Z1244 26) 57),Z2325,(R u121 Z3027 121)⟩,⟨⟨Z467,(R Z4062 u29 29),Z467,Z467⟩,Z1723,(R u57 Z2493 57),Z3322⟩,⟨⟨Z687,Z4152,Z687,Z687⟩,(R u101 Z1899 101),Z2676,Z3656⟩,⟨Z935,Z2126,Z2843,Z3859⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3971 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1355,Z2373,Z3083⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,Z1755,Z2553,Z3386⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),(R u84 Z2692 84),Z3713⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2191 u44 44),(R Z2885 u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1135 7),Z2258,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z364 71),(R Z4013 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1490,Z2421,(R Z3155 u126 126)⟩,⟨⟨Z557,Z4119,Z557,Z557⟩,(R Z1840 u44 44),Z2615,Z3519⟩,⟨(R u96 Z801 96),Z2049,(R u62 Z2764 62),Z3774⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u96 Z1217 96),(R u37 Z2278 37),Z2999⟩,⟨⟨(R u65 Z424 65),Z4049,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 (R u95 Z1641 95) 96),Z2473,(R u96 Z3297 96)⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z4137,(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,Z1870,Z2648,Z3620⟩,⟨(R (R Z887 u20 20) u22 22),(R u57 Z2080 57),(R Z2805 u126 126),Z3827⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u121 Z1274 121),(R u62 Z2335 62),(R u121 Z3037 121)⟩,⟨⟨Z479,Z4082,Z479,Z479⟩,Z1728,Z2511,Z3327⟩,⟨⟨(R Z702 u94 94),Z4157,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 Z1906 37),(R u84 Z2680 84),Z3665⟩,⟨(R u84 Z945 84),(R (R Z2141 u44 44) u58 58),Z2856,Z3863⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3975 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1365,(R Z2381 u126 126),(R Z3099 u122 122)⟩,⟨⟨Z523,Z4098,Z523,Z523⟩,Z1761,(R Z2562 u58 58),Z3425⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R u37 Z2703 37),Z3719⟩,⟨Z1051,Z2202,Z2889,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3898 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1106,Z2220,Z2906⟩,⟨⟨(R u71 Z330 71),(R (R Z4001 u22 22) u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u95 Z1384 95),Z2389,Z3105⟩,⟨⟨Z535,Z4105,Z535,Z535⟩,Z1788,Z2573,Z3436⟩,⟨(R (R Z779 u14 14) u32 32),(R u101 (R u71 Z1999 71) 101),(R u101 Z2732 101),Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1165 71),Z2263,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z369 71),Z4037,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 (R u95 Z1582 95) 96),Z2435,Z3211⟩,⟨⟨(R Z571 u44 44),Z4124,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1853,Z2632,Z3566⟩,⟨(R u1 Z814 1),Z2056,Z2780,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1223 96),(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨(R u26 Z443 26),(R Z4055 u29 29),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u37 (R u1 Z1677 1) 37),Z2483,(R u96 Z3308 96)⟩,⟨⟨Z632,Z4143,Z632,Z632⟩,(R u101 Z1889 101),Z2655,Z3644⟩,⟨(R u84 Z903 84),(R u121 Z2100 121),Z2813,Z3833⟩⟩,⟨⟨⟨Z285,(R Z3963 u14 14),Z285,Z285⟩,(R u30 (R u26 Z1289 26) 30),(R Z2351 u14 14),Z3050⟩,⟨⟨(R Z491 u90 90),Z4087,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1737,(R u121 Z2529 121),Z3339⟩,⟨⟨(R u7 Z716 7),Z4164,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 Z1932 101),Z2685,Z3701⟩,⟨Z961,(R Z2164 u122 122),Z2866,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1123 u94 94),Z2251,Z2910⟩,⟨⟨(R u7 Z339 7),(R Z4006 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u26 Z1398 26),Z2404,(R u57 Z3116 57)⟩,⟨⟨Z544,Z4110,Z544,Z544⟩,Z1814,Z2590,Z3467⟩,⟨(R u96 Z790 96),Z2023,(R u101 Z2740 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u95 (R u71 Z1172 71) 95),Z2267,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4041,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 (R u95 Z1586 95) 96),Z2450,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4130,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1861,Z2641,Z3572⟩,⟨(R u65 Z845 65),Z2060,Z2792,Z3789⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,(R u84 Z1227 84),(R u101 Z2317 101),(R u57 Z3014 57)⟩,⟨⟨Z455,(R Z4059 u29 29),Z455,Z455⟩,(R u101 (R u65 Z1703 65) 101),Z2487,Z3317⟩,⟨⟨(R Z651 u69 69),Z4148,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 Z1895 101),Z2664,Z3652⟩,⟨Z917,Z2117,Z2834,Z3841⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3968 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u30 (R u26 Z1305 26) 30),Z2366,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,Z1752,Z2547,Z3382⟩,⟨(R u71 Z736 71),(R u101 Z1936 101),(R u84 Z2689 84),Z3708⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2169 u122 122),(R Z2881 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1127 u94 94),Z2255,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z343 7),(R Z4010 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u95 Z1487 95),Z2414,(R u121 Z3144 121)⟩,⟨⟨Z548,Z4115,Z548,Z548⟩,Z1822,Z2594,Z3500⟩,⟨Z797,Z2030,Z2754,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1203 u20 20) u22 22) u32 32),Z2271,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z415 65),Z4045,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u95 Z1597 95),(R (R Z2461 u44 44) u64 64),Z3258⟩,⟨⟨(R Z597 u92 92),Z4134,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1867,Z2645,Z3578⟩,⟨Z864,(R u57 Z2070 57),(R Z2801 u126 126),Z3816⟩⟩,⟨⟨⟨Z182,Z3952,Z182,Z182⟩,(R u57 (R u26 Z1245 26) 57),Z2329,(R u121 Z3028 121)⟩,⟨⟨Z470,(R Z4064 u29 29),Z470,Z470⟩,Z1724,(R u57 Z2497 57),Z3323⟩,⟨⟨Z696,Z4153,Z696,Z696⟩,(R u101 Z1901 101),(R u84 Z2677 84),Z3658⟩,⟨(R Z938 u20 20),Z2135,Z2845,Z3860⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3972 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1362 u31 31),(R Z2376 u126 126),Z3084⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1758,Z2554,Z3390⟩,⟨(R u95 (R u71 Z745 71) 95),(R u101 Z1940 101),(R u84 Z2693 84),Z3715⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2193 u44 44),Z2886,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),Z2259,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),(R Z4014 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1493,Z2430,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z558,Z4120,Z558,Z558⟩,(R Z1842 u44 44),Z2616,Z3545⟩,⟨(R u96 Z803 96),Z2051,Z2765,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 (R u84 Z1219 84) 96),(R u37 Z2281 37),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z428 65),(R Z4051 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u96 (R u95 Z1642 95) 96),Z2475,Z3298⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4139,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R u37 Z1873 37),Z2649,Z3632⟩,⟨(R u84 Z891 84),(R u57 Z2083 57),Z2806,Z3828⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3956,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u121 Z1276 121),Z2340,(R u121 Z3038 121)⟩,⟨⟨Z481,Z4083,Z481,Z481⟩,Z1729,(R u121 Z2516 121),Z3328⟩,⟨⟨(R Z703 u94 94),Z4158,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u37 Z1907 37),Z2681,Z3666⟩,⟨(R u84 Z947 84),(R Z2142 u58 58),Z2858,Z3864⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3976 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1366 u31 31),Z2382,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,Z1763,(R Z2563 u58 58),Z3427⟩,⟨(R u95 (R u71 Z751 71) 95),(R u37 (R u7 Z1973 7) 37),(R u37 Z2712 37),Z3721⟩,⟨Z1054,Z2205,Z2894,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429835 ok2429835)
