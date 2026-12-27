import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2475657 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244381) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 8560262138234951729288) (lf 495453140528185382)) (node (node (lf 647199) (lf 100067101294636) (lf 647199) (lf 647199)) (lf 7449485359) (lf 12470404365078758055954) (lf 1957999)) (node (node (lf 47832446984211) (lf 16912449615) (lf 47832446984211) (lf 47832446984211)) (lf 135801968320663) (lf 6241869907) (lf 16577650871)) (node (lf 6375612447) (lf 17248559289) (lf 9371954918371161129118) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (lf 1324114368627269666) (lf 1925339) (lf 15638257893)) (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 119311307530389) (lf 17248936173)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1581229) (lf 68725987057755) (lf 2056411)) (node (lf 35736342749209) (lf 11953868503918762827780) (lf 141302345474257) (lf 3227925))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 15637880999) (lf 15906611405) (lf 16040960235)) (node (node (lf 3422740499) (lf 125357211287616) (lf 3422740499) (lf 3422740499)) (lf 12953460881) (lf 47834326425623) (lf 1007715)) (node (lf 119307280507017) (lf 69823350956063) (lf 139103322218709) (lf 69826438225983)) (node (lf 88521223381137) (lf 8412670172895966150788) (lf 15504023779) (lf 3309863))) (node (node (node (lf 13490135177) (lf 138548666662936) (lf 13490135177) (lf 13490135177)) (lf 11745452195) (lf 12396576851988690042896) (lf 13429788191944845393964)) (node (node (lf 10182981044251920580612) (lf 117661166649416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 3355738132) (lf 119311441764553) (lf 2056419)) (node (lf 120407060603027) (lf 17114325151) (lf 69825498701911) (lf 17249067233)) (node (lf 3422904355) (lf 360328107062231048) (lf 125909316706469) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 745551) (lf 9076870068535266394278)) (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 14698602707) (lf 13503584176538449985582)) (node (node (lf 10256777044239291965458) (lf 117661971955796) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 9076626847213796245654) (lf 14967087323) (lf 8389615723)) (node (lf 10805829787) (lf 1614019) (lf 53332690051105) (lf 3227913))) (node (node (node (lf 10000343173) (lf 1278087) (lf 10000343173) (lf 10000343173)) (lf 12282355879) (lf 6241787981) (lf 15638241481)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 11879702701) (lf 134704738771141) (lf 16040927441)) (node (node (lf 13745439023113) (lf 138553766936676) (lf 13745439023113) (lf 13745439023113)) (lf 2072749) (lf 68725987057741) (lf 8389607532)) (node (lf 53328528744465) (lf 117111747322053) (lf 9445746397716005191888) (lf 3277079))) (node (node (node (lf 40133852274697) (lf 94568200896536) (lf 40133852274697) (lf 40133852274697)) (lf 15637815461) (lf 663631) (lf 16040943787)) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 47834259308566) (lf 811059)) (node (lf 119309428007049) (lf 11732696719070564040734) (lf 139103322218653) (lf 69826371108926)) (node (lf 123705863938193) (lf 1468229558850879559) (lf 15504007331) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 12886179904) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 14027432081) (lf 139104127639781)) (node (node (lf 86321931657349) (lf 138551887888456) (lf 86321931657349) (lf 86321931657349)) (lf 34638307680279) (lf 119311441666201) (lf 1859763)) (node (lf 14698143899) (lf 35738356162593) (lf 52232909938719) (lf 17249050817)) (node (lf 15235063971) (lf 114912455614661) (lf 8707908163813707907236) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 15369281669) (lf 1695949) (lf 9076870067985174806694)) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 51132995624981) (lf 17114718439)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 14967070931) (lf 17114833147)) (node (lf 10671579287) (lf 1613893) (lf 53332488618016) (lf 3244301))) (node (node (node (lf 11074117765) (lf 1597575) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 7315628109) (lf 1925227)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 8117540287063797563540) (lf 17248886993)) (node (node (lf 13745371906056) (lf 139654889193596) (lf 13745371906056) (lf 13745371906056)) (lf 16980123805) (lf 12839492372788973043788) (lf 17249050861)) (node (lf 10625756950164884619280) (lf 117111478853765) (lf 9445746397715736690848) (lf 3244321))) (node (node (node (lf 9731907717) (lf 109961363914776) (lf 9731907717) (lf 9731907717)) (lf 1044931881714614408) (lf 1712335) (lf 68726792478821)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 122609976533143) (lf 2056437)) (node (lf 7969822186296669536392) (lf 106115691372703) (lf 139103053652125) (lf 9445881521099734106302)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 59930162520101) (lf 3326257))) (node (node (node (lf 112710479093893) (lf 1695900) (lf 112710479093893) (lf 112710479093893)) (lf 486415151055323148) (lf 15101206673) (lf 15906676909)) (node (node (lf 702645114753925252) (lf 14362001487) (lf 702645114753925252) (lf 702645114753925252)) (lf 34088551858198) (lf 123709622395033) (lf 16980549845)) (node (lf 14832378013) (lf 35738289045536) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 15235113123) (lf 119310502125705) (lf 1892455) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (lf 30239724199971) (lf 1794255) (lf 7047274569)) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 50583239802900) (lf 140203773485231)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 1564851) (lf 16846119067) (lf 17114816747)) (node (lf 14966579351) (lf 46734143692805) (lf 123710025212065) (lf 3260687))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (lf 15637733541) (lf 15906513101) (lf 7315742763)) (node (node (lf 1204243) (lf 13893107776) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 9003002018649834291348) (lf 1071986469257216176)) (node (lf 84122774184073) (lf 35738356211759) (lf 139103053766869) (lf 2089087)) (node (lf 123705863954589) (lf 125907840311429) (lf 7181475939) (lf 3309861))) (node (node (node (lf 13490004101) (lf 117657945423896) (lf 13490004101) (lf 13490004101)) (lf 1342130966160039970) (lf 1712209) (lf 68726792429613)) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (lf 3422855189) (lf 9076770979996205891734) (lf 2056439)) (node (lf 87421711769747) (lf 12819292335) (lf 1826911) (lf 9408965512754617893054)) (node (lf 2617548835) (lf 57729259986953) (lf 486445941139456036) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 15302099044) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 6107603027) (lf 139104127590605)) (node (node (lf 47830433718291) (lf 15301640271) (lf 47830433718291) (lf 47830433718291)) (lf 100617327796375) (lf 1008925627905540248) (lf 17114783959)) (node (lf 8117288054694580748428) (lf 12953575585) (lf 140202833862815) (lf 3252619)) (node (lf 55528357404707) (lf 128107668971721) (lf 61029808136231) (lf 3195219))))) (node (node (node (node (node (lf 141839281831940) (lf 3277149) (lf 141839281831940) (lf 141839281831940)) (lf 6778298373) (lf 8560262142083443769480) (lf 495452590436827174)) (node (node (lf 647215) (lf 105564659515436) (lf 647215) (lf 647215)) (lf 4228243499) (lf 14430150867) (lf 69826438324327)) (node (node (lf 47832447049751) (lf 16913129596) (lf 47832447049751) (lf 47832447049751)) (lf 7010591510958326464662) (lf 8255152219) (lf 1144050110474928310)) (node (lf 4228112407) (lf 12953460897) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 11745419427) (lf 1053962173398220994) (lf 15638257865)) (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 1369121227842879504) (lf 121510330785989) (lf 16040960209)) (node (node (lf 7896026205551422750854) (lf 138553498501216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1581213) (lf 68725718605909) (lf 2072701)) (node (lf 53328528793625) (lf 11953940561512800755716) (lf 123709890896033) (lf 3326229))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 15637733513) (lf 14832738445) (lf 16846266603)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 52232641372183) (lf 1007699)) (node (lf 101715094446217) (lf 69823216672815) (lf 123709890928797) (lf 69827176546398)) (node (lf 106113677893785) (lf 1630279) (lf 15772459235) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15772016811) (lf 12396644407632502292496) (lf 15906726117)) (node (node (lf 86321931657363) (lf 123158724870216) (lf 86321931657363) (lf 86321931657363)) (lf 294932) (lf 119311441764505) (lf 2056403)) (node (lf 14698127515) (lf 140200551833775) (lf 53332690001951) (lf 17249067201)) (node (lf 11208532131) (lf 468414498119122952) (lf 130307497435301) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 876623) (lf 8781695141208057757862)) (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 14430134419) (lf 16040943847)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (lf 9076653869361651826838) (lf 14832853203) (lf 8389615707)) (node (lf 10805829783) (lf 1630403) (lf 53332622934096) (lf 3326217))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (lf 15503581351) (lf 7315529805) (lf 1908965)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 12953460911) (lf 119311307415701) (lf 16040927409)) (node (node (lf 18143619768329) (lf 139653278580836) (lf 18143619768329) (lf 18143619768329)) (lf 2072733) (lf 68725718556749) (lf 8389607516)) (node (lf 53330676293657) (lf 125907840344261) (lf 8302034753247350751392) (lf 3326231))) (node (node (node (lf 1188963496839159812) (lf 100065759117336) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15637717129) (lf 647239) (lf 15772442795)) (node (node (lf 14161191059) (lf 1597519) (lf 14161191059) (lf 14161191059)) (lf 3691405347) (lf 51682885550102) (lf 679987)) (node (lf 6789122479188201341064) (lf 12953575607) (lf 139103053717709) (lf 140204310388927)) (node (lf 123708011454621) (lf 127008023060679) (lf 15772442787) (lf 3244337))) (node (node (node (lf 95118293082253) (lf 1597596) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416805) (lf 15101206729) (lf 130307900350637)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 123709622493385) (lf 1728691)) (node (lf 14698111123) (lf 35738289045536) (lf 69825364418591) (lf 17248821441)) (node (lf 11476983971) (lf 119310502125765) (lf 9003056068993060733092) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 1679555) (lf 1908841)) (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 46734814781461) (lf 16040911023)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 12416639129) (lf 16846151899) (lf 16980599019)) (node (lf 12819095707) (lf 46734412161093) (lf 123710025212121) (lf 3162383))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 13221601413) (lf 13221601413)) (lf 11879637157) (lf 7315496973) (lf 7449976939)) (node (node (lf 14027071633) (lf 13087801408) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 9003002018649834406036) (lf 17248886961)) (node (lf 17593863946248) (lf 16979959965) (lf 123709890978005) (lf 17249050845)) (node (lf 10625756967207516225552) (lf 125907571875973) (lf 9445746396616225063072) (lf 3277089))) (node (node (node (lf 110510650499205) (lf 10201194520) (lf 110510650499205) (lf 110510650499205)) (lf 1044936279761125512) (lf 1695943) (lf 59930565189677)) (node (node (lf 7748434236364146507923) (lf 15302418532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 9076798002144061571270) (lf 2007267)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 9298167940976811344028) (lf 9445881521099733975230)) (node (lf 123708011454609) (lf 1646665) (lf 57731139018789) (lf 3211583))) (node (node (node (lf 112711552835717) (lf 14228357204) (lf 112711552835717) (lf 112711552835717)) (lf 486415151055273996) (lf 8265082710607389065360) (lf 16980484301)) (node (node (lf 954848892909928580) (lf 14362992726) (lf 954848892909928580) (lf 954848892909928580)) (lf 30239925518358) (lf 1008925627905638600) (lf 16443547861)) (node (lf 10537312397) (lf 35738289045536) (lf 123710025195735) (lf 3195139)) (node (lf 8338730055520019054755) (lf 119311039013061) (lf 61029942616135) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 56628540137507) (lf 1925327) (lf 7047258185)) (node (node (lf 2214731785) (lf 105565330604086) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 46734747664404) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 1466539) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 14966841503) (lf 55530236715013) (lf 123710025179345) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416589991) (lf 14832738501) (lf 7449960547)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 1761367) (lf 1153052362329948336)) (node (lf 88520954929289) (lf 35738356211743) (lf 121510733455517) (lf 69827243663455)) (node (lf 106113677910169) (lf 125908377182341) (lf 6778806307) (lf 3211559))) (node (node (node (lf 10268844169) (lf 123155503644696) (lf 10268844169) (lf 10268844169)) (lf 96218878664867) (lf 53331750395977) (lf 59930162339885)) (node (node (lf 1677893637) (lf 13422420040) (lf 1677893637) (lf 1677893637)) (lf 409636) (lf 9076798002144061472918) (lf 2023651)) (node (lf 10671595675) (lf 12819292319) (lf 53332690034775) (lf 17249067261)) (node (lf 6644080675) (lf 57729796874309) (lf 468429893160960036) (lf 3178821))) (node (node (node (lf 253969) (lf 15436316774) (lf 253969) (lf 253969)) (lf 1433647) (lf 5704933395) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 1008925627771322520) (lf 17114783927)) (node (lf 1302559) (lf 17248559295) (lf 140202699612375) (lf 3260675)) (node (lf 6778298403) (lf 8560262142083443769540) (lf 495453140528414790) (lf 3293523))))) (node (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (lf 10773348923200854310916) (lf 8560262142083443753096) (lf 131407277777095)) (node (node (lf 1216014783430770704) (lf 13087637548) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4228243495) (lf 14698586323) (lf 69826438291503)) (node (node (lf 10256632915856673923090) (lf 17046683727) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 9076653869361651925158) (lf 6376087635) (lf 2056315)) (node (lf 6375596055) (lf 17248559281) (lf 1843297) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 12282290339) (lf 1679437) (lf 1908967)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681342992) (lf 121510330785941) (lf 16040960177)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 2072769) (lf 53332555767885) (lf 68727732019293)) (node (lf 53330676293663) (lf 11953940565910847266820) (lf 141302345441489) (lf 3211543))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 12416589989) (lf 8707854109071898083468) (lf 15906726059)) (node (node (lf 3025491222364862709779) (lf 138551351017536) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 450611) (lf 51682885648454) (lf 1007667)) (node (lf 101715631349897) (lf 69823216672799) (lf 139103322218701) (lf 69827176546366)) (node (lf 123705863938201) (lf 56630687899719) (lf 15369789603) (lf 3195179))) (node (node (node (lf 1207006482650996740) (lf 11544002604) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 15771984035) (lf 14027432137) (lf 16980484331)) (node (node (lf 117108257235091) (lf 125357748158536) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 123709622509769) (lf 2056371)) (node (lf 10671579283) (lf 140200551833759) (lf 69825498701855) (lf 141304358772929)) (node (lf 11476967587) (lf 468418346611163144) (lf 9003074085041039229124) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 876635) (lf 9076843046387410583718)) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 14698569875) (lf 17114718443)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 9076653868811560468630) (lf 16846135515) (lf 8523833451)) (node (lf 12819112095) (lf 1728707) (lf 53332622934048) (lf 3178765))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (lf 15503646887) (lf 6241755205) (lf 15638241481)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 1450159) (lf 134704738771093) (lf 17248936145)) (node (node (lf 18143619751945) (lf 138553901154406) (lf 18143619751945) (lf 18143619751945)) (lf 12953428125) (lf 12839366271999406669900) (lf 68727664902236)) (node (lf 53330676293649) (lf 112713432342661) (lf 9445746397716005191840) (lf 3195163))) (node (node (node (lf 1188989885118226436) (lf 105563317338136) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 828759099600830600) (lf 778319) (lf 9224444023324234498218)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 122610110881991) (lf 67076786634802)) (node (lf 7969714099905612644488) (lf 17114341567) (lf 121510330736797) (lf 140203773386943)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 8634112179769926238370) (lf 3260721))) (node (node (node (lf 112710479126669) (lf 13423050824) (lf 112710479126669) (lf 112710479126669)) (lf 216197523944275980) (lf 123709085524113) (lf 16980484325)) (node (node (lf 117108257235077) (lf 14227767375) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 123709622493337) (lf 9224480056518695862450)) (node (lf 981871590655615122) (lf 4362584112) (lf 105784551419033653416149022) (lf 1157564759124213952)) (node (lf 12013854883) (lf 110514274869385) (lf 9003074083391570215076) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (lf 1026915284114751620) (lf 1794253) (lf 7047274597)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 51132995510293) (lf 17114718383)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 12953526425) (lf 14967070875) (lf 16980599003)) (node (lf 14966579355) (lf 55530505183301) (lf 123710025212113) (lf 3211535))) (node (node (node (lf 11074183301) (lf 1105999) (lf 11074183301) (lf 11074183301)) (lf 12416508069) (lf 14027432133) (lf 7315742819)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 1450157) (lf 9002984002601856041108) (lf 1153052362330144976)) (node (lf 17593863929864) (lf 138551351410844) (lf 139103322218715) (lf 16980549869)) (node (lf 88521357631641) (lf 125908377247941) (lf 1859683) (lf 3178789))) (node (node (node (lf 10268778629) (lf 13892780056) (lf 10268778629) (lf 10268778629)) (lf 1044936280432230536) (lf 1827023) (lf 68726792478765)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 1466531) (lf 8191327264458147414166) (lf 2007251)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 9298167940976811278492) (lf 9445881521099197104318)) (node (lf 8265006124671624773776) (lf 44535120453701) (lf 59930162274341) (lf 3244351))) (node (node (node (lf 112711552966797) (lf 14362574934) (lf 112711552966797) (lf 112711552966797)) (lf 11611234469) (lf 1728595) (lf 16980484269)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 34088551759894) (lf 1008925627905638552) (lf 138554908639444)) (node (lf 14832345237) (lf 4362469408) (lf 140202833862875) (lf 3219847)) (node (lf 1351717) (lf 128107668906181) (lf 57731273252903) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 1794243) (lf 15638257893)) (node (node (lf 3288473609) (lf 13087719478) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 50583239688212) (lf 9372022478413690945710)) (node (node (lf 6715326495144419672198) (lf 139652339056726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466523) (lf 1810525) (lf 2089211)) (node (lf 8191210140627843104918) (lf 55530505150469) (lf 141302345490641) (lf 3326223))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (lf 11879637129) (lf 15906480325) (lf 8255299691)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 1581233) (lf 52232641470535) (lf 1153052362061512880)) (node (lf 119307817394327) (lf 69823350956087) (lf 139103053766813) (lf 69827243663423)) (node (lf 123705863954585) (lf 7822338331541218279556) (lf 7181492323) (lf 3227943))) (node (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 11611234467) (lf 53331750395921) (lf 68726792233005)) (node (node (lf 5704458261) (lf 13893173320) (lf 5704458261) (lf 5704458261)) (lf 409620) (lf 9076798001593970114710) (lf 2023635)) (node (lf 120407194837147) (lf 17114325175) (lf 69825498701915) (lf 141304359002337)) (node (lf 2886000675) (lf 44535120437257) (lf 486444291670442020) (lf 3227973))) (node (node (node (lf 647185) (lf 16912711804) (lf 647185) (lf 647185)) (lf 3288719399) (lf 6107619411) (lf 130307497500845)) (node (node (lf 47830836387863) (lf 15435874383) (lf 47830836387863) (lf 47830836387863)) (lf 135802505322663) (lf 1794139) (lf 16577781975)) (node (lf 2214846487) (lf 141300197744817) (lf 140202699579551) (lf 3285391)) (node (lf 3020201989) (lf 7969930299079227113608) (lf 495453140528414758) (lf 3178845))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 647245) (lf 9076870068535266394310)) (node (node (lf 1187975) (lf 109962706092076) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 14295916691) (lf 13503516619794991923246)) (node (node (lf 10256777031044749778962) (lf 17047347326) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 9076653869361651925142) (lf 8255168603) (lf 8523849851)) (node (lf 6375858207) (lf 9445602264933327044768) (lf 53332690051153) (lf 3211529))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 15503515811) (lf 5436448837) (lf 15638257865)) (node (node (lf 2951695242168969035784) (lf 117659958689846) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702701) (lf 117112149942421) (lf 17248936169)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 1417373) (lf 68725987057749) (lf 68727664902236)) (node (lf 35736342700049) (lf 11953940565911115702276) (lf 123709622460577) (lf 3227927))) (node (node (node (lf 40133852209157) (lf 10470227992) (lf 40133852209157) (lf 40133852209157)) (lf 11879620745) (lf 1695823) (lf 16846282987)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 51682885648406) (lf 811091)) (node (lf 119309428072601) (lf 11732696719620923834398) (lf 123709890863261) (lf 69827176415294)) (node (lf 106113677893777) (lf 1468220762757857351) (lf 15772475619) (lf 3326251))) (node (node (node (lf 86321394720901) (lf 12215091254) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 15101206733) (lf 15906726061)) (node (node (lf 117108525670547) (lf 126457259802696) (lf 117108525670547) (lf 117108525670547)) (lf 34638307680295) (lf 123709622509721) (lf 1859795)) (node (lf 120407194820755) (lf 1581121) (lf 69825364451415) (lf 17249050849)) (node (lf 12013838499) (lf 468418346611146760) (lf 9003074085041039229092) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 1486246157188972620) (lf 9076870068535266164902)) (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 1744981) (lf 16040943791)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 12953526455) (lf 14832853147) (lf 8523833435)) (node (lf 14966595743) (lf 1859779) (lf 53332622835744) (lf 3195149))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 7315497029) (lf 1908937)) (node (node (lf 14026940553) (lf 138550679928886) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 9003002018649834406084) (lf 17248936113)) (node (node (lf 17593863946260) (lf 139653412798566) (lf 17593863946260) (lf 17593863946260)) (lf 16980123821) (lf 12839492374438441861196) (lf 8389492828)) (node (lf 10625612834976808763408) (lf 125908377215173) (lf 9445746397716005126304) (lf 3178785))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 1044936280432230564) (lf 909391) (lf 1941613)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 1499315) (lf 122610110881943) (lf 2023669)) (node (lf 7969822190145161576596) (lf 106115691372719) (lf 139103053717661) (lf 9445881521099734106334)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 1876069) (lf 3309873))) (node (node (node (lf 95118293049477) (lf 1278031) (lf 95118293049477) (lf 95118293049477)) (lf 486415151055323172) (lf 14027399313) (lf 15906676941)) (node (node (lf 117108525670533) (lf 14228774996) (lf 117108525670533) (lf 117108525670533)) (lf 34088551858214) (lf 119311307448473) (lf 16980549861)) (node (lf 10805813397) (lf 4362584096) (lf 105785658228184424664121374) (lf 3162371)) (node (lf 15235080355) (lf 128107668906183) (lf 9003074085041038983332) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3211631) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1925325) (lf 57731273498697)) (node (node (lf 2214731789) (lf 138550008840236) (lf 2214731789) (lf 2214731789)) (lf 16040452263) (lf 50583239802948) (lf 140203773485287)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 105565532897432) (lf 14698569883) (lf 2072827)) (node (lf 12819095703) (lf 55531042054213) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 13221666949) (lf 1695879) (lf 13221666949) (lf 13221666949)) (lf 11208532105) (lf 14832771277) (lf 8255283307)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460909) (lf 9003002017000365523092) (lf 1153052362330144944)) (node (lf 88520954929301) (lf 1564735) (lf 123709890977949) (lf 9445872513900345131228)) (node (lf 106113677910173) (lf 117111747289221) (lf 6913040483) (lf 3227941))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (lf 1044936280432214152) (lf 1958095) (lf 68726792429645)) (node (node (lf 1677893651) (lf 16913031292) (lf 1677893651) (lf 1677893651)) (lf 1466515) (lf 9076798002144061571222) (lf 2007219)) (node (lf 155037179559963) (lf 140200686117023) (lf 9298167940976408625308) (lf 9445881518900173848766)) (node (lf 1335331) (lf 40136939708425) (lf 486445941139456068) (lf 3277119))) (node (node (node (lf 918820095555379332) (lf 15033663584) (lf 918820095555379332) (lf 918820095555379332)) (lf 11611185293) (lf 5839167571) (lf 15906480301)) (node (node (lf 30238247673875) (lf 15034081376) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841255) (lf 977398781112287384) (lf 17114783975)) (node (lf 14832345229) (lf 12953575601) (lf 140202833862871) (lf 3227907)) (node (lf 3020202019) (lf 119310502109321) (lf 61029808365639) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 1324087980348203042) (lf 1925315) (lf 128108608659657)) (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (lf 35737416622125) (lf 119311307530437) (lf 16040960233)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004372394033306) (lf 53332555817045) (lf 2056427)) (node (lf 1318945) (lf 55531042021381) (lf 123709890961617) (lf 3178773))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 12416508041) (lf 13758931085) (lf 7449960491)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 1450129) (lf 52232641470487) (lf 1153051262549885104)) (node (lf 101715094462601) (lf 69823350956079) (lf 123709890928845) (lf 69827243532351)) (node (lf 123708011454623) (lf 8412634141899923931268) (lf 6913024035) (lf 3260711))) (node (node (node (lf 13490069641) (lf 126454038577176) (lf 13490069641) (lf 13490069641)) (lf 15772000427) (lf 53331750363153) (lf 13429720636300764741676)) (node (node (lf 5704425477) (lf 116561655005256) (lf 5704425477) (lf 5704425477)) (lf 3355738132) (lf 123709622509781) (lf 2023603)) (node (lf 10537361555) (lf 17114325167) (lf 53332690034719) (lf 141304359002305)) (node (lf 3422871587) (lf 468418346611163204) (lf 130307497681093) (lf 3342661))) (node (node (node (lf 385055) (lf 17046929534) (lf 385055) (lf 385055)) (lf 4228259887) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 135802505322647) (lf 6376104027) (lf 16577781943)) (node (lf 4228128799) (lf 12953526433) (lf 8265145767599913156766) (lf 3293443)) (node (lf 6778363941) (lf 8560226109437932765320) (lf 468430992672604198) (lf 3195229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc2499c3af095d 0xcec49ac4c70d96 0x108a49bc1030ac6 0x132249cc53d0aa2) (w 0x107c00b493b81fe 0x24f60f28267083f 0x24fe312822d04a9 0x250630a822d11cd)) (q (w 0x250e0e481b90125 0x251638c871b0845 0x147425b80eb10d9 0x6446f858b077e) (w 0x1b340018477097e 0x23943ba85b70ee6 0x214428862b0f2a 0x86c07f81010206))) (q (q (w 0x236c17782f1043a 0xe742eb49479192 0x1fa4001840f0cae 0x1e5447287750ee6) (w 0x86c08080850c56 0xbbc1788937043a 0x1c24385834d116a 0xca447489470d82)) (q (w 0x11a4238861311c6 0xae435d86b708b2 0x238419b88db012a 0x208c3e4439d913e) (w 0x11a604282a30f26 0xdbc10e89478142 0x1ada4a4c2ef06da 0x236c4a4494b856a)))) (q (q (q (w 0x24c0bd8357116a 0x20cc46e82c5073a 0x1d5419b86f90dba 0x1b3c37d889f04d2) (w 0x5ee3a786f711ce 0xe764a4810305e1 0x5ee3aa835f02f5 0x236c39486c50739)) (q (w 0x25361a688b4873b 0xe724a7c0af04a1 0x25343278269066e 0x1bdc47386f911c2) (w 0x19d447486fb113e 0x5ee3aa874f02f6 0xe7600187830f01 0xbc420781010fe2))) (q (q (w 0x1b14384870b085a 0x1ca4397820103f2 0x16dc30a85d90bae 0x58c43647818cb2) (w 0x1cbc211851d0a36 0x1adc327866f0cc6 0x23241b6829d0c56 0x1e0447286dd11ba)) (q (w 0x1bdc473817b110e 0x1be447086fb113e 0x236c3a78755066e 0x11c415f86bc82f7) (w 0x254614e836c8f03 0x95412b81e30461 0x2556327872892a7 0x5ee3aa817b1299))))) (q (q (q (q (w 0x1faa4a6c0d505b9 0xc20787771042 0x2566195886c92af 0x5ee0bd895b91d2) (w 0x257629a85450845 0x21b24afc2c505bd 0x3d417849399272 0x258e16282dc92c3)) (q (w 0x221c4b2c1ff11c9 0x24e24b3c6750cda 0xb6a49cc8dd1192 0xb1449c873712ce) (w 0x1a341ae8939913e 0x1de43bb496782f6 0xd7444f47778006 0x1d4a4b4c2c50ef3))) (q (q (w 0x20943ca496792ce 0x25ae00180850ee6 0xafc12b80af0d7d 0x1234376496d8c56) (w 0x259c37d893892df 0x24a49cc17b0d1a 0x21404a896786c2 0xc3b987750f2a)) (q (w 0x237446d85d90406 0x204433047759066 0x125c3b784310ee2 0x7fc10185d50006) (w 0x86c3ba863705b6 0x1b340808103043a 0x1c8c23b82f105de 0xb1430a85b7066e)))) (q (q (q (w 0x23844b084dc8cc3 0xf3c34a82c50cc2 0x1b5441988dd1192 0x239c19b86f111be) (w 0x1bbc472817b0d22 0x198649c86cf0ea6 0x1dd6443833310d9 0x1b3c3a986610ef1)) (q (w 0x11c42d746619272 0x25860d5836e9273 0x25c6299853f0845 0x1bec4b9c35d0ea5) (w 0xafc02d825492eb 0x25e633885e692ef 0x254a4bdc3910935 0xd5c15e809300b6))) (q (q (w 0x5744364953862a 0x16bc23384230a36 0x57646e88c912e2 0x1a8c21185370b5d) (w 0x16dc47285e70cde 0x237c23b886d0d9a 0x57646e88c902ba 0x85c15e8315049d)) (q (w 0x12cc2db84f90bfa 0x149c2f388df11ca 0x1ca4395864f0a3a 0x1cb24b8c1f511c6) (w 0x1afc4bec51d0c9e 0x24c16084711272 0x57641988dd02ba 0x25fe0df81d30125)))))) (q (q (q (q (q (w 0x7d406a897102ba 0x20cc46e82db05ba 0xc5a0aec8e10d02 0x93c25981498292) (w 0x85c15a88df04a2 0x1b342fe88870922 0x179c47285b703fe 0x1ca4395864f0a3a)) (q (w 0xb6c0fa868102ba 0x227c16282dd01aa 0x6740ad886c92e3 0x2bc18b813f0126) (w 0xad435f824f04a2 0x179c47281ff110e 0x7d441988dd0c9e 0x237c29388e2827f))) (q (q (w 0x260628e84b30b5a 0x1a9444385e712c9 0x7d436d86cf056a 0x1cbc0a4898092cb) (w 0xb7406a82db027e 0x21b209fc89f058a 0x93c128813f0646 0x1b042fe821712ca)) (q (w 0x1b6c367868112e2 0x227c16282db03ea 0x25941bf824e827f 0x7d436085fd042e) (w 0xb1434082db02ba 0x9420a4c6db0d9e 0x1b042fe815d842e 0x2ac35f864f0e52)))) (q (q (q (w 0x7ac118437f8166 0x93c0a2831692e3 0x62418f897104a2 0x7d414e837f0126) (w 0x52445a82db06ea 0x1be43a5813f033e 0x1a0441988dd0dbe 0x1a44473868d0d2a)) (q (w 0xb1433088e902f6 0x214209fc975113e 0x7d4093825100b6 0xb741b78217057e) (w 0x22d417782f105b6 0xcdc1b0834d0126 0x516162883311ba 0x5143a986dd027d))) (q (q (w 0x25d444f817b0d2a 0x221c193886c827f 0x52616d81ff028b 0x5221bfc1ff05b5) (w 0x227c31588e5058a 0x26060fa82da8293 0x260e443832d10d9 0x5224c2c1cd0125)) (q (w 0x252209fc13f12ea 0x526178836f02fa 0x1e0e04287830f39 0x193c3cec51d0e5d) (w 0x17f436482f29293 0x1e4c4118784930f 0xe1a4c4c085009a 0x254a4c5c2bd0376))))) (q (q (q (q (w 0x26141c3495386a6 0xaf418a89531316 0x2616309883311ba 0x86c01182a112d5) (w 0xdbc05d817d043a 0xbbc16d82dd06da 0x526162814905e2 0x5224c6c1cf0125)) (q (w 0x239c46d8753066e 0x261445a8313113e 0x5ec34a8691027e 0x146c0b18334931f) (w 0x19c4211872f0a3a 0x17ac2f3843d0c9e 0x1b6c36e82db03ea 0xb14472898f0d9e))) (q (q (w 0x2324189889f0c2a 0x23a4473868d11ba 0x4fc4c286130cc2 0x19860bd86950d22) (w 0x108c0498169063d 0x93c21e805b12e2 0x25942f585e704ae 0x237446482db03ea)) (q (w 0x1b7c36d86cf1066 0x1bec3a5889f058a 0x5a6348868d0d2a 0x1d2e16d81f504ad) (w 0xcdc46d81490ef1 0x198430981690ea6 0x239434a8985116a 0x5ec34888e70c2a)))) (q (q (q (w 0x121c259413f827e 0x120c269414981ca 0x5ee169801682d3 0x472330c5610b19) (w 0x18223bcc191019a 0x179a4b2c5c10c42 0x120c26c49858c56 0x264619e836c931f)) (q (w 0x12ca4c9c5410965 0x127c2f549958a86 0x20943f449978dce 0x2666042840f0f2a) (w 0x1efa4cdc19502d9 0xaf435e47bf9036 0x267e31588e4933b 0x34a4d0c2bd0d6d))) (q (q (w 0x39400b49a3890e 0x20e44778092934b 0x26a637384ae934f 0x26ae2db86150bb5) (w 0x5a4d6c46b0805 0x20943e248cd919a 0x13bc07281508f8b 0xad415e8882935f)) (q (w 0x1eb641287ac9363 0x1afa4d9c6f909ad 0x126a4dac46b0ed6 0x269425a49b788ee) (w 0x269637986e70b8a 0x100c20084350781 0x26e624284b28783 0x95c12a81e30429))))))) (q (q (q (q (q (q (w 0x26ee1558092842b 0x26f6155822904a9 0x24a4dfc34f0605 0x2706146818d831a) (w 0x270e11282d10605 0xd3c4e2c6df0615 0xbba4dfc229137e 0xe2c20049c7858a)) (q (w 0x272e00b89c98712 0x273611282d10611 0x17aa4e7c22304a1 0x1caa4e8c6f3075e) (w 0x89400b49d38d86 0x1c1c32c872893ab 0xf2c37e84d893af 0x276e38e831e93b3))) (q (q (w 0x1cda4eec6910ea1 0x7417149df8e22 0x278e116825293c3 0x279621e843b0e6d) (w 0x179a4f3c66d0bcd 0x17042f249e98cf6 0x27b6104825293d7 0x27be15a820f04ad)) (q (w 0xc1a4f8c2290125 0x78c12b49f38696 0xd5c04949f584aa 0x18bc4fa49f786aa) (w 0x11ac27885b293f3 0x27f62a481c513f7 0x9624ffc6e70965 0x96613682730c72)))) (q (q (q (w 0x9ce11483590605 0x1d1a31cc35d060d 0x1c744984a018ac2 0x7140a64a038e2e) (w 0x1bc424184b2940b 0xdd2503c0eb0a9e 0x1b8c26b4a09813a 0x5ee168817a9417)) (q (w 0x28362bb86f90ea5 0x6c1714a0f8eba 0x259e1af89669423 0xc1a509c15b0339) (w 0x1fa42074a158df6 0x28660af89a2942f 0x179250dc0e7096d 0x1b143954a1d875e))) (q (q (w 0x1a5415686bc943f 0x288e36287469443 0x289616e86cb0935 0x27c1ef4a2781ba) (w 0x11dc2634a2987c6 0x65428a85809457 0x18cc31d85d6945b 0x28c63838728945f)) (q (w 0x28ce1e886270799 0x176251ac8250ee5 0x1f9c2074a378b6e 0xc541c347718ee2) (w 0x26ee16089ba9473 0x277251dc62f0d7d 0x1b843a849dd8e22 0x1a441168608947b))))) (q (q (q (q (w 0x15c1d88400947f 0x290e07684b49483 0x1792522c22d0c19 0x29263318a478b86) (w 0xdba525c2ad0125 0x12242694a4d833e 0x171c3034a4f8ae6 0x199435a4a518d16)) (q (w 0x19b439b4a538d1a 0x441334a558dde 0x1bec0ce831f0242 0x16bc3a9850f0dbe) (w 0x4862ba81bf06ae 0x17aa52bc11309ad 0x296637982110776 0x17041d7861f0bd5))) (q (q (w 0x297624284b694b7 0x1e7a52fc3b5095d 0xc070876f1046 0x63c05880928f3f) (w 0x298e108825294c3 0x29963cc881b0fad 0x28e2533c0850692 0x108a51cc1cd0576)) (q (w 0xb8a534c4410c8a 0x14e452e4a6b81ba 0x1764360872894bb 0x29be310824e94db) (w 0x1bf41e5861f0c19 0x4541844a718b82 0x26360de898c94e7 0x17ac21e802d0779)))) (q (q (q (w 0x296410882530bce 0x29de1d985ea94eb 0x1b842e1895d0e6d 0x1df43f6495d8dde) (w 0x1fb6401877d881e 0xc1253cc3b50bd9 0x4ec1264a7b844a 0x454189830694fb)) (q (w 0x2a0606e849a94ff 0x1272541c6210bcd 0xcdc1824a858722 0x2a2608a8306950f) (w 0x26da545c3970939 0x1b1c24d49b7872e 0x6ac0974a8d8bb6 0x2a4608a84d8951f))) (q (q (w 0x125a549c5b70bad 0x1fac2074a9588ee 0x2a5e08c83088fd7 0xc1254cc4770931) (w 0x43c0694a9b845a 0x1fcc4118792953b 0x12da54fc461010a 0x16dc2fd4aa1929a)) (q (w 0x1e563ca80849547 0xbc2552c3c50bfd 0x1b2c24c4aa781fe 0x2a4a555c2df1553) (w 0x3dc4b54a93872e 0xb1416d4aad81f6 0x2ac63618498955f 0x255a559c5270931)))))) (q (q (q (q (q (w 0x12e255ac5bd0b7e 0x4d2258c4b10daa 0xfc426e44b981ba 0xa540c643f189ae) (w 0x146a0c6c309060e 0x8fc1864ab78a72 0x153c2594ab9860e 0x2af616282f29577)) (q (w 0x103a55fc64f0e5d 0x120c27c47f18fe2 0xb72560c4b70962 0x12242c04aa99552) (w 0x26fa561c4d909b6 0x19cc39b49bf861e 0x181a562c6d90d9e 0x1e22563c6f70d22))) (q (q (w 0x18412a47899042 0x2b2e13e82ee9593 0xa3eec8210fb9 0x1d1a566c8230ede) (w 0x156c2624acf8e0e 0x1b4c5224ad188fa 0x17c12a4a458d9e 0x7ca56ac2bf15a7)) (q (w 0x8442f34ad784ba 0x19241334ad98dde 0x17042e1869c95b7 0x3d42ac84d695bb) (w 0x226c38e897495bf 0x287c16e4ae1918e 0x2b9606e8aa895c7 0xaf41c34ae78a3a)))) (q (q (q (w 0x2bae2e08ac695d3 0x1caa576c0f509ad 0x10dc35f4aef8e0e 0x298e02c8a6295e3) (w 0x154e2ab84150aa5 0xb6a2abc6290bc9 0x1a6c3044af3943e 0x11dc264469b8456)) (q (w 0x17bc36985e895eb 0x1cac36184968bd3 0x2bde0ff8af28bdf 0xd341c34af99182) (w 0x70c18a82bd15f7 0x1d8c391848f0aa6 0x154c57b885c8aa7 0x154e28e8ae715f2))) (q (q (w 0x2be622b84510d79 0x7d41c88abf0bd1 0x154c3158af30bde 0x1b3c3a745538a3a) (w 0x170c35a85e70b2a 0x7d4460862b0cc6 0xb143b08aaf06fe 0x14dc211868d128a)) (q (w 0x154c45c88b30a8e 0x2bea55fc89b10d2 0x14dc4234afb862a 0x27dc3aa868d0846) (w 0x2bec4278827128a 0x11c42d184670b2a 0x168e15e876108a2 0x1afc22081210845))))) (q (q (q (q (w 0x1d4c37c84f70c5e 0x1d844bf85b1057a 0x1a5434680930e3a 0x1d5c36c87548243) (w 0x4863b081210eab 0x1aec1208a690535 0xe1c04986951442 0x4842cc85090af2)) (q (w 0x2172090c2bd0ec2 0x1d5e31582db03fe 0x1af4220868d0845 0x1d8428487570d7e) (w 0x942534c855109e 0x17c13389710412 0x1b7c37c84f7063e 0x108c33f87530a1e))) (q (q (w 0x1d5c35f8441128a 0x1d542d886910d1a 0x9a4090808b03a6 0x209c42782bd0ec2) (w 0xd3442582c510aa 0x1c8c42582c514d2 0x4862d182bd091e 0x2bea2d1c05b016d)) (q (w 0x2afc15e812103a2 0x4862a98ae70ec2 0x54a3abc3c50991 0x2a6445e4a69822a) (w 0x5540a980d5022a 0xd8c1b28092957f 0xc1408689d495f7 0x1540bd8afb060e)))) (q (q (q (w 0x5ee18986fb00b6 0x1b940498111060d 0x2bec3aa87530d2a 0xbec12649d58df6) (w 0x1e401780310296 0x1d3c34684230a6e 0x168c22189450ea6 0x167c2c989d5057e)) (q (w 0xc4c37d851d157e 0x22cc45c882f02f6 0x16640e789d482f7 0x22e4189826902f6) (w 0xd4c574417b905e 0x5ee189817b03a2 0x16642bc89bb070d 0x167c38e87528b3f))) (q (q (w 0x209c42a8353061e 0x1bec3b0817b109a 0x4862a98ae70242 0x5ee1c4838b07f5) (w 0x24a2a9c32310cd 0xfea2cfc351069e 0x131a21bc43b086e 0x1424269494581ea)) (q (w 0xd4079450b8a16 0x1104320842293ab 0xc1255fc6bd0d7e 0x4540a74ae78452) (w 0x2bfe191887e95fb 0x7d4580c62b0bd1 0xc1408889f09607 0x147457749f1860e)))))))) (q (q (q (q (q (q (q (w 0x231a583caff160b 0x14740908b0715de 0x1b1c24985da8243 0x2c1e19388688927) (w 0x15dc2728a0b0ea5 0x1a543aa4a0b8df2 0x16640e9897f13ee 0x1a3433386ba8b33)) (q (w 0x2c2602f80b692ff 0x2c2e31186910d79 0x2afa586c0dd108d 0x28f4563417b82f6) (w 0xbb42644abf8d22 0x1e6640d8798961f 0x29961a38a650109 0x135626a86dd09b5))) (q (q (w 0x136e22a84510b61 0x17a2588c6970ea1 0x1eba589c671041e 0x6bc58ac7931046) (w 0x156426a41af810a 0xf542624b179076 0x2c540424b198b16 0x1d8c34886b6962b)) (q (w 0x2c7619188829637 0x2662249c493092d 0x2c1a58fc56b0ace 0x3745714b218642) (w 0x2c9631586be9647 0x2c72593c05b0295 0x2c8443281211642 0x19c42f441218242)))) (q (q (q (w 0x2cae34687509653 0x2cb637386e30c99 0x1352597c06102a9 0x1bec1864b31822a) (w 0x2cce01f8041108a 0x2cd628685090ea5 0xc1a59bc6e50ea5 0x1e259cc7010236)) (q (w 0x168c0aa8443005e 0x206c3d94b3b80b6 0x209440b47b38f9a 0x1f3620786870fd2) (w 0xae615c82a90125 0x15dc23584e50b51 0x208c408865e8fd3 0x1ed23f3c40f0fce))) (q (q (w 0xc102876f1046 0x2cf608c83068edf 0x176259fc7070e4d 0x1b843044b418d92) (w 0x270605889c09687 0xf7a555c5271555 0x149c3934b45872e 0x2d2634085fc968f)) (q (w 0xa5a3c707168d 0x1b3c2f647738ee6 0x1c743ac4b4b8db6 0x28d43d24b4d8df6) (w 0x1e640424a358006 0x2d3e07f84c68f33 0xf2c3034b5188ee 0x15dc2d64b538dfa))))) (q (q (q (q (w 0x2d5e2db85fc96ab 0x2d661a98763070d 0x1de25adc46d0125 0x11545164779807e) (w 0x2b6e1498ada945b 0x1a721e7c38b079d 0xe2c1e6469d88ae 0xf461c583d0879b)) (q (w 0x160a2bfc4550afd 0xe3c2e6458388aa 0xefe1c483be8b9b 0x8c22c0c4550b01) (w 0xa3c4b842318082 0x47601f811c92e3 0x47a091c03f0245 0x1144239411f807e))) (q (q (w 0x18e01e806288e7 0x29721dec3890779 0x11545304a5d8de2 0x296e3798a5a94c3) (w 0x2b725a6c35d1699 0x11242314add88ae 0x15be226856e88c7 0x15c22b6c44d0ad9)) (q (w 0x113c3434571889a 0x118622484608d0f 0x2502344c44f0d11 0xc3c4de49418c36) (w 0x27be31589ee937b 0x28ca139c2cf04e5 0x185451b4a338716 0x294e3ad8a52946f)))) (q (q (q (w 0x2ada520c4ef1481 0x1bdc34d4ab7890a 0x2b563178ad48d37 0x25724c5c3151315) (w 0x27241e0495d871e 0x26961c789a48783 0x16623e6c44f0f99 0x2c53a45998ed6)) (q (w 0x5ee57c817a9393 0xa4f8c31313e1 0x1dfc001477b8ef6 0x1dfe3cb80848007) (w 0x2123c9c7930109 0x1fbc20740858f36 0x1e5e3fc8480881f 0x2052240c7fb0901))) (q (q (w 0x208c3c9479b9046 0x1e3e412878e8f27 0x1dca3f7c8250ffd 0x209450b4773904a) (w 0x1e5e41287968ff3 0x1e823f1c8210fc5 0x20843d347a19042 0x1ede41087b68f4f)) (q (w 0x1dea3dec8210f79 0x2034001477b9036 0x21640680848007 0x1202207c80d081d) (w 0x1f643c54481901a 0x1e8e3ec87a28f17 0x1f0a3d5c7d90f55 0x1f643e347c38fb2)))))) (q (q (q (q (q (w 0x1f463ec87d08f8f 0x5a1c7c38f002d 0x104c00b43898712 0xe361c680168827) (w 0x5a1c5c38b002d 0x232c00b441d883a 0x1fee46480168fb3 0x5a3ffc885002d)) (q (w 0x234c00b480d91b2 0x206e4358016902b 0x5a410c8d5002d 0x22cc00b4823919e) (w 0x21ae44e8016904b 0x5a427c84f002d 0x234400b488591ae 0x4e0098422802f))) (q (q (w 0x108a005c00b0845 0x20c42114015802a 0xf1e22583c68847 0xf3a1e4c44b0791) (w 0x114c1e643cf88a6 0xf4622983d0879b 0xe2a418c04112e1 0x20d43ec438b8086)) (q (w 0x108e41b84228fb3 0x2ada41bc4531465 0x20cc3fd489d8e2a 0x1ffe41587fe8ff7) (w 0x2052406c8451019 0x20a440d4815907e 0x208642088209037 0x2332411c83b1045)))) (q (q (q (w 0x20bc41248299072 0x20e6416886a904b 0x2212427c827109d 0x20f400b486b9086) (w 0x22161aa8952802f 0x1ed43f586570409 0x12da459cacd0eee 0x1bac16a88c98712)) (q (w 0x4c41448cb8dae 0x233e0b5841c919b 0x182e30586db0c1d 0x12da307c2c505e1) (w 0x12d2468c6d70dd6 0x34a469c6d10dc6 0xb5c243810b02ca 0x235e16b89a291ab))) (q (q (w 0x2da46cc6f30bd9 0xb243bb495380a2 0x39454e4971858e 0x24ce3798932942f) (w 0x28ce02e846f016d 0x29d616b82d50839 0x276e167835d13b5 0x2a7637985c30dd9)) (q (w 0x135426b86fd079d 0x2d76390851a956f 0x52c139805b0125 0x2d7e072810d11aa) (w 0x24c02d82b30499 0xc24182811106b2 0x81c11281f30db6 0x27fa5b0c2cf04ba))))) (q (q (q (q (w 0x1f644b549ff8da6 0x1a5c2e3864c96c7 0x2d9e3c1880e96cb 0x60427f856d0142) (w 0x2b3c1b7836d0e56 0x8fc0a74b698e0e 0x85c17980f5029a 0x11c43b086be847f)) (q (w 0x11c43b085b296d7 0x9440a1824e96db 0x1b4437184b28287 0x644066812296df) (w 0x1bdc34b860696e3 0x179c21e83bc96e7 0x15643a94b758bd6 0x233600a88cc96ef))) (q (q (w 0x2de600a80131035 0x2dee00980150ffd 0x2df6042881d0d0d 0x20925bfc0dd05b9) (w 0x2e0600a80130016 0x20525c1c47b0931 0x2c5bd4b858026 0x2e1e445867316f7)) (q (w 0x2e262ae85651331 0xf225c5c5b70bfd 0x1fc25c6c77f0fc6 0x20e25c7c51f0a4a) (w 0x228c00a800b0026 0x2e4e0d588769723 0x1fca5cac0f50261 0x1dfa5cbc4610ee2)))) (q (q (q (w 0x4225ccc33f0682 0x119c35f4b9b8aca 0x2de60058b78973b 0x23325c0c8b91701) (w 0x11409a48cd8016 0xeac30f85e4973f 0x155e1d585569743 0x1d0a5d1c4590b1d)) (q (w 0x6ca5d2c44f089a 0x6043a341b3962a 0x28d40844ba782fe 0x2eae2b081089753) (w 0x11e623c84ff0931 0x2eb60d08185025d 0x231a2b6c8070ad9 0x23d25d7c7690eb6))) (q (q (w 0x1dcc3dd4bb18ece 0x200c2974bb3804e 0x10b424d4bb58efa 0x11342c74bb78932) (w 0xe3c3764bb98892 0x109c24e4bbb871a 0x2edc5da4bbd8852 0x2efe0c1812e976b)) (q (w 0x1e525e0c9710fd5 0xdd25e1c3450686 0x3d41834bc58356 0x2f263368878978f) (w 0x16ba5e5c66d1125 0x85c2fe4bcd88d6 0x540058b84979f 0x16ba5c2c8fb0ce6))))))) (q (q (q (q (q (q (w 0x19b45c24bd188ce 0x233647788cc970b 0x21aa5e9c5590e8d 0x240c00a800b0026) (w 0x2f5e03a844497ab 0x1925ecc1a106dd 0x10ce137826d0866 0x1dfa5edc5c50bd9)) (q (w 0x1bec3a94bdd834e 0x2f8624486ec97bf 0x26624bdc0d512f5 0x187c2f34be39112) (w 0x11342c54be58b82 0xd4c50a4be78892 0x1fb63f6852c942b 0x2fa648f87611255))) (q (q (w 0x1bfc2e4822f0c11 0x1fac2dd877697d7 0x1a3438c874e8b77 0x2fbe36385fe97db) (w 0x1f325f8c6830bf5 0x6142c64bf38502 0x11ec24d4bf582fa 0x2fde293872a88f7)) (q (w 0x1b325fcc6d50bc9 0x148c395463b8c76 0x175c363849697f7 0x2ff62b08742892f) (w 0x1d1a5ffc6810bf5 0x300e3838c01867a 0x12d234cc6990ea1 0x2caa602c6d30dce)))) (q (q (q (w 0x1c7c3b0835d0df6 0x30262bb8168980f 0x1bcc1d78c050bd5 0xb2c16687729817) (w 0x3f407c896a981b 0x1fac2b4877e981f 0xb4416983889823 0x305613281f29827)) (q (w 0x305e23e847f12ad 0x2dba60cc6c50e89 0x2d6a469c8d30876 0x2d6e2d685b30af2) (w 0x12cc60dc037077d 0x12ca60fc4af183b 0x1b5c610c54301d6 0x1012611c4ed0dd6))) (q (q (w 0x1f8c3f54c2588d6 0x27ce16789f2984f 0x30a6162833d05e1 0x99a525c2bf1495) (w 0x80c16f41eb83d6 0x7ae14781ea9857 0xa3e06a819f02a9 0xcec616c1a506dd)) (q (w 0xc7c191816c985f 0x30c627784b482db 0x29524f3c62b13cd 0x156455b4c338e2e) (w 0x17043064c3581ea 0x82c109841e986f 0x2ffe5ff874e9873 0x30ee1d1839d0fbd))))) (q (q (q (q (w 0x2dfa61ec3c50bf5 0xe41de4c3f858a 0x310e36584c69883 0x290a622c0ff154e) (w 0x14e42594c478762 0x12d401681509893 0x171c3764c4b81da 0x313e36385fa989b)) (q (w 0x12ba628c70f1331 0xe6c4b84c538906 0x315e51182ee98ab 0x314262cc4770989) (w 0x1e340324c518e1a 0x31042f2478d8f26 0x1bac0cd8b389883 0x2b0e26a84d91586))) (q (q (w 0x134c0cc80c70239 0x28f43084c5b89b2 0x28f637b86910ec2 0x299a59bcb37060d) (w 0x1b3262ec5610ac6 0x1b043934c5f8c7a 0x318e05d810498c3 0x94a632c2170c01)) (q (w 0x2aca633c029006a 0xd044cc4c6988ee 0x3541714c6b867e 0x2cc1fe4c6d83ea) (w 0x31c610b860298df 0x2cda639cc610bad 0xb6a59bc18b031e 0x35c16e4b419682)))) (q (q (q (w 0x1e543bf877312e2 0x31de06d897098eb 0x12ca63cc2e305b6 0x175a63dc0d50a3a) (w 0x15645ff4c7d8d82 0x158c2ad899897ff 0x48e0cc812298ff 0x2662640c1ad06e9)) (q (w 0xdd46178339035a 0x14843f54c8386da 0x1cac3948431190b 0x3226385872a990f) (w 0x1b7425a4c8b8a42 0x323e07584b0991b 0x1322644cc891905 0x1b2c1794c918d96))) (q (q (w 0x324e07f83c50992 0x31ee16e8c7b0e55 0x132a64ac8070add 0x14a44cc4c97878a) (w 0x149c4e98ab29933 0x266432e82a293a7 0x1cac39787090e16 0x1ca264dc7930f92)) (q (w 0xa8c64ec7090caa 0x148429487f1193f 0x1e0c3c987c91936 0xb6a64dc3390676) (w 0x7dc63a4ca183b2 0x329602f83fe9947 0x1312653c62f0d79 0x26c2c74ca997de)))))) (q (q (q (q (q (w 0x66c3a84cab813e 0x32b634886f70e9e 0x32be29085291905 0x1cbc384865d1911) (w 0x322664e8caf0e56 0x1d3a50ec6f31439 0x1ca2657c5770ec2 0x18745754c7d98fa)) (q (w 0x32c600f83a695d7 0x18220dbc1b70125 0x2d4a659c68b0b8e 0x6da65ac68b0b8e) (w 0x1bbc2f241b7838e 0x32de30e85c1038f 0x1dda65cc1ff0545 0x1b242ed4cbb83f6))) (q (q (w 0x277265fc2db197b 0x2b1a4eec75b0dee 0xe5c5124cc18c4a 0x1bfc18983049987) (w 0x9f42fe4cc5845a 0x61c3bf4cc78502 0x9fc2c8858d014a 0x5440c58a4a9993)) (q (w 0xc4c116825502aa 0x5540c581509997 0x333e189893e999b 0x3346189811102a5) (w 0x278a669c09d14cd 0x1f6c1d049e38626 0x1b143944cd5959a 0x7fc32c82db19af)))) (q (q (q (w 0x1c04271898e99b3 0x4344d74cdb822a 0x24c088830a99bb 0xc5415d82ab0b3e) (w 0x16e62dc85ba8617 0x2d022ddc2c506fd 0x338632c8cdf83fe 0x338e38486510e51)) (q (w 0x3396009800b01e1 0x123624680c90a35 0x137426984e70239 0xe2c41185770df2) (w 0x108c0098015071a 0x1c6c37c8be099cf 0x1c5c3908bd497c3 0xc0e4e2830299d3))) (q (q (w 0x1832438c87116f1 0x170410882090716 0x2a5e1698a96938b 0x2de612780ad04a5) (w 0x54a675c2d10715 0xc22676c14f0052 0x1d4a677c2d1045e 0x264a678c5750e36)) (q (w 0x11c09a499389be 0x13bc2584cf381b6 0xfbc3084cf581d6 0x64408f43ef8c12) (w 0x33de02f8256823f 0x1d3a67cc06104ad 0x1d1a67dc45708aa 0x2f0e5e187950aca))))) (q (q (q (q (w 0x1d4267ec5591289 0x34061aa8cff8d2a 0xc141c38229036d 0xf2c20041b786a6) (w 0x341610882569a07 0x1a143a24d0780b2 0x33408f4d09867e 0x342e0fb8776823f)) (q (w 0x12da686cbef0991 0x12da687c487018e 0x344652c80ef0dce 0x95a53dc2d114f5) (w 0xacc0288d13841a 0x93c01582548567 0x8a41b183049a2b 0x346608f89da9a2f))) (q (q (w 0x346e01f80410611 0x12d4259843b077d 0x153429d800a9a3b 0xeec68885c31a3f) (w 0xd743a84d1194b2 0x2cc2394d218e3a 0x348e35b86bd0872 0x1372692c7070e85)) (q (w 0x65c1824d278336 0x1b0c2624d298612 0x255a695c5611402 0x2182696c3950736) (w 0x338c6434d2f93ae 0x185c2db8aa49a63 0x34ce22f858e954b 0x34d622f81ad0b21)))) (q (q (q (w 0x34de245811909b9 0x18225c5c6171715 0x95a69cc5c9044e 0x34f615d8d3b80a2) (w 0xe3a5e7cbcf0609 0x12bc2598037018e 0x8a41ac83049a7f 0x18c1294d41859e)) (q (w 0x2ce40494d4396f2 0x18c4de4d458b3e 0x10c1e64d478116 0x351c015824e879b) (w 0x351e4de82290556 0x291a61bc621186d 0x18b45314a478c5a 0xd2c167830494c7))) (q (q (w 0x8b437f8c369a93 0x1b6c36785e69a97 0x313e62784c89a9b 0x353e18f819102d9) (w 0x35462db86170bb1 0x3826a9c5271645 0x1b3c6104d558046 0x4c4064c218dba)) (q (w 0x176a6abc907002a 0x526acc39b0406 0x2dd26adc5330a7e 0x176a6aec6cf0db6) (w 0x357e2db8617072e 0x355a6b0c4f11849 0xf3a6abc9070016 0x10c1e843cf8086))))))))) (q (q (q (q (q (q (q (q (w 0x20de021883687a3 0x2352674c71f19d1 0x222c5bd48d581ca 0x2dce2e38b7296f7) (w 0x2f2a5b2c71916c9 0x19b465b4bcb8cea 0x32d63118cb4996f 0x2a5a69bc7011a6d)) (q (w 0x13b46104a978e02 0x2e1e33a8b869843 0x155a50bc48b142d 0x17045d045578cde) (w 0x305616a8c149743 0x2a0a4f3c6ef13cd 0x1c045484a838b82 0x32be37c8cae9523))) (q (q (w 0x340268bc6fb1a2d 0x1bc44c94d018ec6 0x341e3168d069327 0x232a30bc6171525) (w 0x1c2c5fd48cb85ae 0x2afe37b8abe9527 0x351a59bc365166d 0x1bcc6884bfb861e)) (q (w 0x271631089c49a23 0x6324e4ca631391 0xc4c5b0418d9a36 0x2d863738d3e94c7) (w 0x2d7a5c4c44d1711 0x136c5ad4b5f8626 0x2c7e2268b1e89b7 0x31fa5adc44d1821)))) (q (q (q (w 0x113462e4c11889a 0x31fe3128cca98bb 0x6da664cbb91991 0x149c57741b78df6) (w 0x114c22b860a9997 0x104021860a9a7f 0x172e2e58c149a8f 0x2cda4c9c4831325)) (q (w 0x3c5314b378df6 0x2d863698b6094c7 0x6da5afc00d16bd 0xc5459341b7861e) (w 0x1bc429c8736964f 0x1b9c5fc4c158e2e 0x358e0b18b5c97f3 0x191638f8645063d))) (q (q (w 0x97c333868b0c99 0x19dc3338bd49acb 0x35a634a86b69acf 0x3472469c8d319d1) (w 0x2b5a68fc4b31a3e 0x2b5e16a85c9040e 0x2f5258acb150361 0x34c26b5c66f0cc6)) (q (w 0x31de17182db18ee 0x195c6b6c5290e5d 0x35c633185e69adf 0x2072595c7191655) (w 0xa243a14d73810a 0x7fc1714d758e8e 0x35e631582509aef 0x12dc560862917f1))))) (q (q (q (q (w 0xf3c26e4ac18de6 0x1af421c86b69af7 0x35f61dd88d08873 0x12626bfc6e51a01) (w 0x19f400a4d8181ba 0x36161628aa69b07 0x28026c1c66b1b05 0x19f453c4d878e0e)) (q (w 0x15342224a798416 0x2b5e1138ad69b13 0x37c06c8a3518c5 0x362e06c8772946b) (w 0xf3256fcadf0e8d 0x48445d4d8d8aee 0x1ec63d881b09b1f 0x36466948d410125))) (q (q (w 0x241a6c9c33d1b09 0x189469f4d959462 0x18941168d3e9b2f 0x193c3b18d949a7f) (w 0x18ac15e8af89b2b 0x23da6cacd951b33 0x115c3aa87611912 0xdb26cdc44708aa)) (q (w 0x26444838d9b066e 0x23dc6178c989b37 0x3274483870b0ec2 0x1af4518872f0e52) (w 0x366c14e829f0542 0x18ac223845108ae 0x366e0ff8a369933 0x365c6cec8ff0c9e)))) (q (q (q (w 0x1c443ad8cfa9b2f 0x106c6cb8b8499f7 0x1d544834d978832 0x115c1b68a31066e) (w 0xa843ca4d9f88aa 0x228a6d0c7f9053e 0x28c44838b4d1932 0x22e4327845508ae)) (q (w 0x367a64cc9031b2a 0x19fa6cacaf9053a 0x222c20d84111932 0xbba64cc88b1b2e) (w 0x26426cbc2c5067a 0x8b457c88a3053a 0x7fc51b88ff0c4a 0x33ec37b8d9c95f3))) (q (q (w 0x173c33f8af9120e 0x222c327841b0822 0x35ac3158d9495f3 0x106c57c88fb170a) (w 0x2be664c864f0832 0x1af447d86251b39 0x2be445c82bd1b32 0x2be6445845108ae)) (q (w 0x240c5c2c64f1461 0x33ee3b189070ed2 0xce46cac2a11331 0x228c1778c2f1906) (w 0x1d8447b8b4d0a52 0x1cbc48386c50e16 0x115c5188729193a 0x222c327844708aa)))))) (q (q (q (q (q (w 0x1cc44814d999172 0x2be467d82171b32 0x2ec17947319932 0x3266380816895f3) (w 0x106c208832710e1 0x1cc63988cfb8832 0x17fa6ccc4e302d1 0x18ac47d44c18982)) (q (w 0x36760d6878291f7 0x114c22a84df1931 0x36c4f0813488a7 0x222c66c88fa93c3) (w 0xa8464048fb99f6 0xc1a64ccb991903 0x2a3a6cfc30d0482 0xcac4384a8f81ba))) (q (q (w 0x104620c841b0822 0x2a2220cc8fb1206 0x434184441b8e02 0xe145a6876c91f7) (w 0x3222544c45508ae 0x222c47b829d088e 0x368e15e88b89913 0x2a244518cfb1912)) (q (w 0x1cc420c86b50d72 0x1044481845708a2 0x14740cf85aa9513 0x114422a8aef06ea) (w 0x241c45c829d08ab 0x18641f24c899206 0x28c69f88ff078a 0xcfc45189990136)))) (q (q (q (w 0x2e9c1b68991193a 0x2bbc1ba852b0a46 0xad44458707088e 0x114439886b9053a) (w 0x23cc46e88ef08ae 0x322427684e709e2 0x1dac3b088b9120e 0x106435a86b91512)) (q (w 0x240c22b84510e62 0xf1434348ff8822 0x23cc46e8743098a 0x13ac206850109fe) (w 0x1614477852d08a6 0x1e0c2918805103e 0xcfc451865d1332 0xdb44c88a31193a))) (q (q (w 0x2bbc1ba81a70342 0x1c1c67d888b08aa 0x1dac3b088b9120e 0x1ad435c829d088e) (w 0x115c22887310832 0x23fc42a84111206 0x368c14e8bc48823 0x106435c841111ee)) (q (w 0x215422b84510e62 0x3d4265441191fe 0x111e2b08a2a8833 0x1312228c1d912d5) (w 0x36c1ce4453878a 0x3d4181445581ae 0xb3c53f4457842e 0xe5c54047318e02))))) (q (q (q (q (w 0x21561678308900b 0x152c438488b81ea 0x2f52451c54f0a72 0x244443e854d0a76) (w 0x1634214858e9173 0x23be1d784b091bb 0x23ce5e58671112d 0x14dc47bc4891ac5)) (q (w 0x240e270893291ff 0x241e2e3871f1ac9 0x952289c5130dd9 0x350a4b5c0af016a) (w 0x26462e089c51392 0x12bc25989e51835 0x12bc01b84b294ff 0x264631089909513))) (q (q (w 0x306e31383cb1489 0x29ba644c1fb1165 0xe442584a6f938a 0xeb46814cfb8bba) (w 0x10444a1405980b2 0x24e2088092875b 0x2632442c4111109 0x10444ae49438822)) (q (w 0x263620889ba92bb 0xae20c6c4110319 0x10444f842b98822 0x166620885989377) (w 0x259a4f8c41113ed 0x104457d49678822 0x270620889c093ef 0x522cfc4110b3d)))) (q (q (q (w 0x104453140158822 0x2bee2088b5e94c7 0x2a009c4110025 0x1044525400b8822) (w 0x2d7e2088c7e9497 0x6da561c4111585 0x104468841b78822 0x340e2088d4498ff)) (q (w 0x3392673c41119cd 0x10441854ce58822 0x34462088d5a8617 0x347a69fc4111b05) (w 0x10446c84d1f8822 0x240e24189028823 0x17044bc4d458a86 0x203c2b84979841e))) (q (q (w 0x359616b80169ab7 0x2e026c1c389095d 0x1c645ea4d918a96 0x369634886089b47) (w 0x369e10b83370605 0x4ba6d4c27f18e9 0x60c0994dab81aa 0x24942a4887e9b5b)) (q (w 0x242c2a488729b5f 0xfc02083029b63 0x136e1d684da9b67 0x24a6dac3cf09a5) (w 0x1d442be8db78d2a 0x13626dcc9f70ea6 0x29526ddc03f0086 0xb3c3764dbd8eb6))))))) (q (q (q (q (q (q (w 0x370600a87fa9b7f 0x12c26dfc71d1b7d 0x3d40994dc38762 0x24241e58aea9b8b) (w 0x1a4431186b49b8f 0x371e6e3890e9b93 0x32ba31cc2cf0c71 0x19f42f44dcb8d22)) (q (w 0x17143764dcd876a 0x152c33c89de9b9f 0x2c41046798de6 0xe226e8c013002a) (w 0x108c6e9c013002a 0x17aa6eac3bb076a 0x5400b4dd78712 0x208a6ecc0130016))) (q (q (w 0x376e0058013002a 0x12d26eec4e50b61 0xe2c0b44ce599ca 0x137c688800b0026) (w 0xb4c6754d118a7e 0x377e6ea85ea99d7 0x8a40494de18e36 0x123c45188b89bc7)) (q (w 0x8b46758c369bcb 0xd74167830c9bcf 0x37ae21683de9bd3 0x170452c8de70dd9) (w 0xfac25b4ded8c42 0x1141f14def8966 0x37ce38c8a9c9be3 0x8b43068d1519d5)))) (q (q (q (w 0x2d0c6574df58dd2 0x1894348860a9687 0x34462998d109bef 0x20de30888370c11) (w 0x2d0e34886251685 0x20926fcc57b0ea5 0x18cc5f94dfb81c6 0x270401a824c97e7)) (q (w 0x37f602a8ced02a2 0x52a6ffc6211391 0xc246fa8c671382 0x154189822d0606) (w 0x38060e0815498cf 0x3802701c05d0125 0x13c0aa4e0180ba 0x1a042ac8754809f))) (q (q (w 0x2a746ea4e05866e 0x27b611289ec9c0f 0x382668d89f71375 0x2ce604989f71671) (w 0x3722705c71b1ba9 0x19b465b83cd07d2 0x2d435b43e995d6 0x323a707c6b51c1b)) (q (w 0x292c49f4c8f8a9e 0x339e0058ce69c23 0x2d92709c53b1ba9 0x5440a4b6584be) (w 0x24a70ac00b0026 0x4c4274e178382 0x281e2718a069c33 0x27a6377820f13d1))))) (q (q (q (q (w 0xdba47bc57b11ed 0x8ac0494e1b866e 0x279405a84729c3b 0x32dc5a986b50d6e) (w 0x1d3a05ac5c10c3a 0x252a4f2c71b0af6 0x6ec049494b8c4a 0x84c46c4e1f839a)) (q (w 0x15ec3ac4e218776 0x1d62712c71b1c47 0x15f40494e2789a2 0x2c4638c8b109c53) (w 0xc2a6fcc71b1bf1 0x11bc5854e2b845a 0x290e1dd8a429c5b 0x38be189822d0605))) (q (q (w 0x319c61b8ceb0611 0x290a633c313045a 0x19b405a4a438de6 0xfa63ad83e8816b) (w 0x386600580151c31 0x379a05ac6ef0169 0x1b5c374822d1bfe 0x37fe71487529bcf)) (q (w 0x38a61f18a290095 0x24a718c15f01a5 0x1d54371829514ae 0x1d846e58b430f02) (w 0x139c2bb86910c4a 0xac01c83fe94af 0x38d63898c4c9c67 0x4640698a2d1a6d)))) (q (q (q (w 0x7040c64e378916 0x38ee1dc803a9c73 0x2866167810d1431 0x20a271ec4851ac5) (w 0x208a71fc0e301d2 0x21aa720c0e301d2 0x38e2721c0e301d2 0x1f343a14e39827a)) (q (w 0x5047084e459aea 0x332c43e4e479a52 0xef401c8a829c93 0x1632725ccb70cda) (w 0x124c5454e4d834a 0x1bfc6774493872e 0x33be0758e3e9517 0x3912727c28514cd))) (q (q (w 0x10ec7254e518c66 0x392e16481048877 0x1c3c1e48427184d 0x34ac54a858b0e1a) (w 0x2e32613c5611402 0x158462c4b8d8896 0x41406082dc9ca7 0xd046164e5598c6)) (q (w 0x14a431987cc985b 0x55c0624e578a42 0xdb41618a86818b 0x9540fa829d05b6) (w 0x1bfc030862713c6 0x391a0abc313045a 0xc4c16788551a36 0x20da723c6ff045a)))))) (q (q (q (q (q (w 0xcdc34083050dd2 0x8b437f8a010e86 0x222c2634e598ac2 0x1bfc445ce590d86) (w 0x396e45e8561045a 0x397648d84471221 0x380a72fc299106d 0x6b43cc4e03807a)) (q (w 0x30b43a4836f0d0a 0x398615083748d0b 0x1ea43d38c990d09 0x21ec4328c2d1caa) (w 0x32661e2886c8d0b 0x17dc3664e6390f6 0x1e9472a4e6597fa 0xa243004e678ff2))) (q (q (w 0x2e9c05181ae9cd3 0x39ae6ba858d0b16 0x24a736c58906dd 0x15402d838d1a4e) (w 0x38dc11282950296 0x346c18383091c72 0xa5608a87010626 0x24c1148e1b0605)) (q (w 0x52c0cf81c1036a 0xa52693c00500aa 0x13cc1e78e6f859e 0xd6c2c04e71891e) (w 0x8941c6841d09ba 0x1c0468d83070612 0x39ce07180e9059e 0x4541e783131ce2)))) (q (q (q (w 0x52a738c48f09e6 0x206c02a8e75949a 0x391c1e78e371ce2 0xc1c1848225066e) (w 0x123c27981150e02 0x1372738c2cf0626 0x2f4e23a86c317a6 0xb741b785891445)) (q (w 0xcdc1e78bd30932 0x13cc08a8701060e 0x391c1898e7101aa 0xc0a5e9c2cf091e) (w 0x1a126f1cdb31bc6 0x158443784c70652 0xcac342c87508ee 0x13a472382e5024a))) (q (q (w 0x35040494e7197a6 0x39e622389189cef 0xa5271bc2d31c6d 0x332c721429581d2) (w 0x273471c814b1cf7 0x332c4214e398626 0xd6c56a80929cfb 0x385a73fc2251386)) (q (w 0x3a060a58e17836a 0xcdc317895104a9 0xc4c73d82251386 0x18bc12a4e8380c2) (w 0x7046f182fd1382 0x39f4741814b036a 0xb3c03083131c72 0x38e6665891a85fb))))) (q (q (q (q (w 0xbf473ec0f51455 0x13a47248e390ac2 0x39ba17ece7117a6 0x1c0427189cd1c7e) (w 0x7040a54bd38626 0xe344644e6f80b6 0x39c61e283e29193 0x21ca741c3c51a55)) (q (w 0x3a0c4114e8589c6 0x24c1ad89c30ff6 0x9cc01e805500b6 0x3a0e1898e750626) (w 0x184c0258e7108c1 0x1e4c12b87850fe6 0x131a058c0950162 0x1fc43d4847d1caa))) (q (q (w 0x29431887990f06 0x62444e83750016 0x21d405881d5031e 0x12dc1c883b70072) (w 0x16342c788dd0a3a 0x1540a5819f1772 0xc1c36e881b0032 0xcdc1a0833f1386)) (q (w 0xc4c17281251d06 0x325a058c2cf0de2 0x1fdc3d38461020a 0xcfc43a87831732) (w 0x163c46e836f0682 0x67c0498bb9012a 0x3405c8afb11aa 0xb720c7c2e5024a)))) (q (q (q (w 0x1864654489d9446 0x1fec4118217078a 0x227419b89c30606 0x63c05880d501da) (w 0x3a14279831304e6 0x21ea058c2fd0656 0x391c0588ca98656 0x158474288748163)) (q (w 0xbf4058832b1d0f 0x3a2619588728163 0x2c617e80b109de 0x3a2e43a8e630995) (w 0xcac745856110e9 0x26ec0188a329d1b 0x9544fa83011052 0xcdc3178a4b04ae))) (q (q (w 0x131c3618747059e 0x3a3427789090ac2 0x434088813d0282 0x2c407a803f022a) (w 0x2c617e83131c8e 0x7aa519cbd31d09 0xc7c1938055083e 0x6d40ad86d90296)) (q (w 0x36cc1818de3060e 0xb3c1898e6f1386 0x24c567884297a7 0x28645e9833706b6) (w 0xc4c0758e6f04e6 0xdd40528b989d0b 0x52c0cf8bb90b1e 0xcdc4e1881b00aa)))))))) (q (q (q (q (q (q (q (w 0x23a2741c3131d06 0x131434183c5190e 0x1b143658bfd174a 0x1e9c74180d505ba) (w 0x63c61688751caa 0xc4c13982e5024a 0x3a0e7428e8b10f6 0xdbc19b8a1917a5)) (q (w 0x246c0758aef0b12 0x13cc74185611d0e 0xbf472383cf1466 0x2e8c35a4a338162) (w 0x193c4cc862f035a 0x30b451886810d06 0x14a42908d251a12 0x24442b0870715de))) (q (q (w 0x13bc484890f11da 0x6b46994ba389d2 0x14a429086831332 0x2bbc6928d09185a) (w 0x23c448d88e10e0e 0xb743d08d549a67 0x23a43418c8705b6 0x11fc22583c50e86)) (q (w 0x131c26586cb0d86 0x35d472b47a19a66 0x1c1c5778d251462 0x327a3d0c7a1125a) (w 0x11340428b890f9e 0xc9c4474b898aca 0x34245c482a1193f 0x10c42c4887506ea)))) (q (q (q (w 0x2464383872915de 0x4543d085611236 0x1db45d18a3301ea 0xbf472381250162) (w 0x2f4c1ad80928163 0x3ac73782731432 0xa546fd42fd8626 0xd6c04989cd1cde)) (q (w 0xb3c68d82730e62 0xf3c43483130e02 0x24a519ce4709d2 0x3a47404b89836a) (w 0xcac4624ba380aa 0x3a02699cacf17a7 0x20bc5d1882501c6 0xcdc4e183030452))) (q (q (w 0x28cc27980611a66 0x28ce0588313091e 0x20bc51982fd1175 0x369c2ff4a338162) (w 0x131436186c70e8e 0x2c451988689aab 0x369e51588bc9467 0x22ec2778c971169)) (q (w 0x3d408a88bd1b4e 0x2c472388c31466 0xe3414a88689467 0xf3c26e8d370dd6) (w 0x1c0408a84e9139a 0x28cc2ac8561117a 0xc4c72380b1105e 0x28ce567887c8163))))) (q (q (q (q (w 0x246a6d3ce4910e5 0x386c3984dfb95de 0x5c02a814b033e 0xc4c38089cd1c6e) (w 0x3a0607180169caf 0x395c1678877052a 0x1c0427489cd079e 0x20f417e42958626)) (q (w 0x1dcc3dd821e9caf 0x3a1e1ad89c29d0b 0xcdc3a08c650605 0x13cc72b887698cb) (w 0x2e267378b889d1b 0x1840a5827310ee 0x3a3e41e83131d1a 0xc4c139883d1cfd))) (q (q (w 0x3a060748e809cff 0x3a3473f8e9190ee 0x93214ac2951d1e 0x17fc10b8a4b1302) (w 0xf1426486cb0d8e 0x245441e88e30c32 0x247c2db8cc69d1b 0xa740508d07162a)) (q (w 0x3a3e47a836f06da 0x3a12749ca4b1a0d 0x1b342fe82c70592 0x1cfc749891f0b6e) (w 0x64747833f0e82 0xa7c58a473f907a 0x3a3e1b7836d0142 0x338474ac32b1245)))) (q (q (q (w 0x93274bc209123e 0x224474b8e999496 0x1cfc00b822514c6 0x20f418982e5024a) (w 0x3a4c00b473f917e 0x184c30a891f13da 0x21dc189873f107a 0x242c23b8a2b0ad6)) (q (w 0x50448a8e8d09de 0x3d408a810d0222 0x391c4908313052a 0x932058c0b1117e) (w 0x386c6f142958452 0x52c048819f1d1b 0x39bc40680551746 0x4544e688451c6e))) (q (q (w 0x21fc73983130e02 0x13a41e781150626 0x67c0da8e8c9c6f 0x39ce1898e6f0296) (w 0xbe4719846f1375 0x292c12a825705f6 0x3a3608880610626 0x27e274bc8450c5e)) (q (w 0x29ec19b836d053a 0x4341898e97101a 0x27e646380611ce6 0x21143178a4b04a9) (w 0x81c15c824c9d2f 0x27e41808e969d37 0x231c1898e730222 0xcac49849f980c2)))))) (q (q (q (q (q (w 0x27e406a8ab31ce7 0x123c23b84f310fe 0x391c71b891d07a2 0x27e605888c7124a) (w 0x2ace23f80bb0991 0x21fc489884505f9 0x26044228e9885fb 0x1b2c36385ff042e)) (q (w 0x3d408881410992 0x23ac1e286190626 0xbf4497891309de 0x391c71b891d13f2) (w 0x1a22058c0b1118e 0x33ac54849f9902e 0x228c4394a918dd6 0x38de052858e9147))) (q (q (w 0x1a0c4cc81ad06ea 0x14846848d25185a 0x1c1c2b08aef0a52 0x1c5c37886ec9c8f) (w 0x3a762178cd49d2f 0x2ac0c64e9f858e 0x1c0408a8151029e 0x33ae02b8cea8157)) (q (w 0x3a861d7862907f5 0x346c5dd81ef1d2d 0x1c0408a848310aa 0x7be38b86f1059e) (w 0x2ac0a88ceb079d 0x33ae38081151586 0x2c6623b8b191529 0x3a8e4878ccb1259)))) (q (q (q (w 0x1c1c4418c9d1c89 0x60c2634ea5918a 0x364629c8d909d4f 0x100a561c1151585) (w 0x10646aa4ea988de 0x21cc7318e529aab 0x3ab600583bc9d57 0x3abe30c83c51aa9)) (q (w 0x38c0a84eb18ac2 0x10442a4eb3821a 0x33347494eb5807e 0x18b44f689cb01d2) (w 0x3a4e18980611d66 0x2b0c4e680e90715 0x3ade189811519d6 0x34aa755ceab10e9))) (q (q (w 0x3d418383371cc6 0xc4c16785611d16 0xf3c5618d2b90ea 0x1bb275cc3130162) (w 0x101407985e10196 0x27040598d0704ae 0xb3c38b8731031a 0xc4c030811502a6)) (q (w 0x298468340f38c5a 0x1bac548822909ae 0x4540a983070606 0x7ba530c31300c2) (w 0x27040798d07135e 0x4540a98eb514c2 0x33ac43c831300c2 0x632079c3130162))))) (q (q (q (q (w 0x304c08681530166 0x100c20083b31396 0x184189862d13da 0x3cc1e888790167) (w 0x3ad4058832b1d72 0xcac69540f38626 0xc4c05883cf1586 0x16dc30a85fe83df)) (q (w 0x2b0c1e18a6190f6 0x2c442a821701e6 0x3ce189832b022a 0x54c183819f1c35) (w 0x28ac16780f51a57 0x386e43a856110e6 0x3a3475cc9f51395 0x63c088862f1496))) (q (q (w 0x15841678d411a56 0x21ec030831310ea 0x18bc754418f87a2 0x386c75a818e9a57) (w 0x7bc030832b01e6 0x237a079c0b10626 0x5bc0a9418f878a 0x3ac55d416f82a2)) (q (w 0x2aee01e815083df 0xb94092868510e5 0x1a1619580f30e02 0x3552746c70110e9) (w 0x15844368e630c32 0x398e43d83131d1a 0x3aa61d7862d0801 0x1a14731806110f2)))) (q (q (q (w 0x3cc38083d10162 0x1847544e638656 0xcac74680f29d77 0x270c19b889c9d1b) (w 0x312c0a8881b01aa 0x312e0308313135e 0x18bc5258a411d71 0xfc08681111d73)) (q (w 0xf1443680611896 0x158418986151aaa 0x1a1474683d110f6 0x3cc38086dd0162) (w 0x3ae2079ce630656 0x38c75b468580c2 0x2982625c31319d6 0x2b0c18483c3042e))) (q (q (w 0x18470d4a61822a 0xcac43c8a611d56 0x1b3c36b83130162 0x3ce07986ef0de2) (w 0x38bc4e68dfd0715 0xc4c08a8ac3152e 0x3842530c22d0dfe 0xb3c2088d2900b6)) (q (w 0x3ad411686ff0626 0x3ce07983130dfe 0x3ad4530822d1115 0x158405883130dfe) (w 0xdbc1678a869117 0x386e2e48e5e950f 0x278a445c88b10e9 0x8b437f8621138a))))))) (q (q (q (q (q (q (w 0x131c3618e589cbf 0x312c4344e598ac2 0x2092731c0b10e02 0x3acc4e6815101d2) (w 0x1bc40f74e8d8626 0x131c45d84751d57 0x18474680f51456 0x378c19b8d329d1b)) (q (w 0x1840a981c1036a 0xc4c2b08eaf116a 0x7bc45d8e7d1a67 0x22d474686cf0dba) (w 0x21a418985611d5e 0x2c44618e63117a 0x396e5308e5a9cc7 0x2c4079882f1cc6))) (q (q (w 0x3b41c540f38626 0x1846d389af935e 0x2b0c62589cd079e 0x2c4380811519d6) (w 0x38e44844ac38626 0x38e673d8e3e99d7 0x332c46f4e3f82a2 0x273471f4e6391d2)) (q (w 0x112c7234e3f8626 0x3d472ece5d0996 0x3abc73180611c7e 0x33ac2b083131d46) (w 0x1bac60984b49c7f 0x39bc02a818d0dae 0x3ac1898151029e 0x5540e08e769827)))) (q (q (q (w 0x304c08880eb0626 0x39ec02d8e769cf7 0x3ad471f8c130222 0x3cc56183130162) (w 0xc4c058816e9c7f 0x39e47578e6282df 0x398e67585610f42 0x3d42b08e5d1d45)) (q (w 0x3cc5618ceb02de 0x53c4e18e3882df 0x9cc04981b506b6 0x16c0308e6301ea) (w 0x2c4092816f007a 0x5be0798ac30626 0x12cc189817102a9 0x38e636e86cf01d6))) (q (q (w 0x37ee74185611bf5 0xc041c482090b95 0x34746ea8dfb021a 0x38e401e805500c2) (w 0x12cc25a851d0a76 0x1b3c36e816f01d6 0x3cc56180b11c7e 0x1b3c36e8d8282df)) (q (w 0x36cc18389c30a3a 0x28cc16183370b1a 0x3b4072819f05ba 0xc4c0a8815301aa) (w 0x237404a8a9e8603 0x5540cf81d50b1e 0x1b2c22582dd01aa 0x3a2c26384cb07a6))))) (q (q (q (q (w 0xc4c18080f50222 0x28cc19f83411b4e 0x1e82180c8750ac2 0xc040308e8301ea) (w 0x392409288750ac2 0x2c4561816f1b4e 0x332c435416f81e6 0xc246fe82d31052)) (q (w 0x1bfc1898e2f1516 0x3d472c4301845a 0xc061898ceb0602 0x27fc6928681106d) (w 0x2bbc543851d0b12 0x396411686ff1236 0xc4c0758c1301ea 0x298444583010dfe))) (q (q (w 0x2c40b786ff1d6a 0x312a0b7c0f30626 0x1a1445d43018e02 0x43408888b51996) (w 0x22f42b08d331d5e 0xc4c058830107a2 0x231443488c3105e 0x3cc0b7882f1cb6)) (q (w 0x3a02079c3130162 0x3d403081511cfe 0xc4c7578a2b11c6 0x270c1ac809282df) (w 0x54c74081c1036a 0x1e8641e831302a2 0x395405187a70f61 0x1e8402283e506de)))) (q (q (q (w 0xf1426480f518ca 0xb9409288e30c32 0x5bc2b584770626 0x2c407988bf1216) (w 0xc4c759873e8f63 0x185403087a10222 0x1cfc749891e8e7f 0x5bc2b587b10e7f)) (q (w 0x248441e890b08ee 0x2c418080f3122a 0xcdc70089ba8f63 0x15ac1e28e8f11c6) (w 0x11d436e84c70992 0x7bc44880f50dd6 0x1bc419980eb1cae 0x23d418981250f62))) (q (q (w 0x245449088bf107a 0x7be07980b10602 0x1ec66328a4d02a5 0x1d0416e828f06dd) (w 0x3d42648c4f0d96 0x3abc1e286190f62 0x3cc0f78876851f 0xdbc051879883df)) (q (w 0x39541f28c650f52 0xa3c57a804501ea 0xb940928619078a 0x1cfc47147b18ad6) (w 0x11dc0b7856b0f62 0x2c443b8301122a 0x342441e88f50626 0x5be3838921117e)))))) (q (q (q (q (q (w 0x18641e28df1051d 0xa3c34288e2851f 0x12c408681110722 0x3ac72b891507a2) (w 0x248441e83130602 0x242c43b8aef0a3a 0x248c45f80b102de 0x5a0b7c0f303de)) (q (w 0x1bfc545830905a6 0x24c70d8a7a83df 0x7bc0868111002e 0x20f4189805500b6) (w 0x38420f7c22d0dfe 0x20f418987a10222 0x20f453081ef10ee 0x3ce05880f302de))) (q (q (w 0x15840b7c3131d5d 0x11641fe88ea83df 0x13242c883c307aa 0x5440aa80f5033e) (w 0x2a5424c80d50722 0x149c739428f88ee 0x2474189828f0e7f 0x2c4492887f0602)) (q (w 0x9ec3cc428f81e6 0x318c0a787a91712 0x161c22f849901aa 0x2bd41f2856301ea) (w 0x23ac30c83c5098a 0x11dc147804500c2 0x4944978301123a 0x211448280b105ca)))) (q (q (q (w 0x3cc492887f0626 0x3cc4228b5e851f 0x55c47544998162 0x24ac24c80d5136e) (w 0x21fc1898eb31cbe 0xa3c530891d118e 0x126607980b1108a 0x24ac1cb873f1529)) (q (w 0x18447583cd186e 0x8b4530891d0932 0x2c443f828f0dfe 0xa3e0798925108a) (w 0x244a24ccd5f1255 0x1e7a147c0f3051e 0x1e7a2c3c2c70592 0x17fc39fc02303b2))) (q (q (w 0x1b1c23f82dd05b6 0xbf407a84c90d96 0xbf60928619078a 0x1847598ccd0d09) (w 0x24741e882fd11d6 0x123c422892f0602 0x32fa17ec0eb0626 0x1a161c8830183fe)) (q (w 0x1e861998c8f1132 0x1ec618988451c21 0x1ec402a8ad71019 0x1e844988cd91132) (w 0xf3461b892b0c36 0x434088815711d6 0x1bfc1168a611826 0x2c4147884505fa))))) (q (q (q (q (w 0x3cc43f80f3118e 0x347401c84b48163 0xa3e2458e3081e7 0xbf6366873d0bf9) (w 0x1d24386844f16f9 0x14943fc47a19802 0x1c343878c270fc2 0x394c500844b0792)) (q (w 0x1a0410b860a8f63 0x222e0508e36907b 0xa3a519c2d7051d 0xefa147c2d7021e) (w 0x375425b4a4d8066 0x2a1e0d28d9c94c3 0xbc2147c0e3051d 0x1b7c16186eb15da))) (q (q (w 0xa0460c82ee9517 0x149c5e94a9f84fa 0x2bb63328b869587 0x2e0a4b7c2d712dd) (w 0xecc2f44b7d81b2 0x2e1e19588689707 0x2c163798b050965 0xcf45778e6d1801)) (q (w 0x30d45674b898e0e 0x11743c14bd385e2 0x117634387cd103e 0x1d242c782870bf2) (w 0x1c3c1778937098a 0x300436286c30e1a 0x3a5a609c561067a 0x2312613c5c905aa)))) (q (q (q (w 0x183a61ac48318f6 0x3544b14adf95be 0x25c40fb82da9897 0x2aa406f8d8b18c7) (w 0x1624628874698cb 0x1dfc3ca8c650a4a 0xdb41b7829f0542 0x82441c4c65985a)) (q (w 0x1dcc6408794991f 0x33ae19588669903 0x83c6a64d338162 0x323e1088c8e9b07) (w 0x362e0fb81fd0f3d 0x3676227844d0e91 0x2fd45e1870d171d 0x1ea4083807f00f6))) (q (q (w 0x2e3e1ce877b0ee6 0xbba23dc0d908f5 0x394c3a48a230bf2 0x1ec619e85610f62) (w 0xdcc5e1c0a50b21 0x1ea410c8799035a 0x2df45fa8107171e 0xcf46ce8d971852)) (q (w 0xf1414387a08433 0x24dc7298749035a 0x36742b08c130f62 0x159472647a1867a) (w 0x15843d08c568acb 0x37c10c47a1867a 0x8663d082c505ba 0x36743a4828718a1)))))))))) (q (q (q (q (w 0x6b42c48c011b2e 0x149419e836f034a 0x86669981250432 0x124a3d0c1d90441) (w 0x185455147b18c36 0x3a2410c8b869547 0x240463288968433 0x369c193833d1996)) (q (w 0x23125c7cccb115e 0x8640588b8f1996 0x22ec5c48910971f 0x2c410c8b8f114a) (w 0x2abc05d873e8433 0xb1416e8d971852 0x2e2624781250e7f 0x314a5c7cd330432))) (q (q (w 0x39445184bf5983a 0x391c294852117fa 0x229c3838aef0ac2 0x49439f88a1115e) (w 0x304e271873f891e 0x22ac66c83271101 0x120c43380eb160a 0x2e3c6098b89115e)) (q (w 0x2c439f82190162 0x220a39fcb8f0432 0xbb45f74b0586fe 0x18641e284cb098a) (w 0x2e2639f8b8685db 0x31225c7c61b145d 0x3a925f7c6f1090a 0x1484176c2ed064e)))) (q (w 0x15847358d870a52 0x13bc45e88b510d2 0x1c1c45b812509c6 0x20bc5e94c13918a) (w 0x2c1c2dd888297a7 0x312c25a83af1182 0x231445e848317a6 0xbd3858a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(39,65288783381669163501232261),(44,70126220906306276716781701),(49,900803498022609028),(66,1824000733125787664),(73,95668115996806),(85,65289927187904619238072468),(88,1144037463540818073),(89,609135718301478805002182140038),(90,633901773896649346618704527575),(98,698225386013387028763422916627),(121,604183655912936430039031128212),(142,819742003801809042),(143,117658147291287),(144,121504424173632),(145,1004420376862843026),(159,77380661420835825108852808),(161,8560081975006121369749),(162,13422362668),(164,9003002018649833939091),(171,1040442027123351617),(174,1044931881580167207),(180,9076798002144061595846),(182,619035913221158128988615590034),(183,55314001523069623699431497),(189,633895425966095133300089233584),(198,74355727132375418508853392),(199,7822320263809011974215),(215,23576414872910430543740944),(217,29017097651082266016989200),(219,633902376256382602410282164358),(227,9335115478367811158212),(245,128654404575399),(247,55314001523069623900758089),(266,70126110081705203691749508),(268,76775054641742658860474465),(280,1035927981531652258),(287,65288156192370657375739954),(300,90066744655911273919430668),(313,101167352111254),(327,118208037331091),(330,6789226074625692434568),(345,1044936280230731909),(348,97318390186118),(374,2810155257961329312632009568601859377733296183),(382,314468205850267247214774861862),(384,57181383196717),(385,855785096552431766),(389,74356059173768195860537478),(447,6778404909),(452,887298196832829572),(453,109412279795844),(454,950348591616016516),(455,1022406185653944452),(462,224852409729028),(470,1013405584475791494),(478,954875284611965060),(479,1026932878649892996),(480,574473094970082794893887996036),(483,179226167279687),(484,179227241021511),(486,14362935495),(487,15436677319),(488,15436792007),(500,1148557008704413910),(503,74357719596934553291792550),(504,74357129229057803381031049),(519,1824016129241759820),(520,74355727132375418844348550),(521,923326993851793540),(524,83019436843078),(525,7932955736791659724953),(526,986377388634980484),(527,1058434982672908420),(529,128657491853447),(537,80999801004296306214174724),(539,8560284664479895593158),(540,1153052362061488304),(541,626471412876826119357358211269),(547,572010484829167638),(552,193132550214457578549212741636),(553,463922444504809545),(554,224852409786389),(555,855785096551391255),(558,2251609940124851391568269034242078),(560,1513254010118275088),(561,1513262256791060496),(564,2877912777172151681040),(569,1008921229187940496),(572,52232909922324),(573,5704810515),(576,14942268070955837972498),(582,9224371956933029175443),(585,3837377681477190885412),(587,3984965149814021595204),(588,76775201828336747751743524),(600,990910679573102740),(604,46731391868936),(608,31435871780660140518457367),(618,999917878962077846),(621,5192928275965058066074050271355014),(645,9076793500193768792262),(649,74357940935343790536409266),(681,12953501750),(683,1099004218328064201),(690,572010485164548127),(694,14462679751585358856222),(695,12913288357932669026334),(696,12913288357382577635358),(703,1008928926708973726),(704,1144037465621479582),(705,1144036915530088606),(707,378330407856414724),(716,9408852909017017884806),(719,869299743725060230),(721,7674638256168789745804),(732,30529029805962833669799940),(733,6778445869),(741,129203757678755),(742,1053968771944571042),(756,1062977070777794724),(759,68725651447876),(773,1071984270166769830),(775,4161200150),(779,486445391383535689),(796,1148553157259223190),(797,549500184615862322),(802,1067482317055213722),(816,572010485164728352),(828,9445881522747860492493),(834,108308875485229),(835,1648378493627318318),(836,1648386740300103726),(844,77380661420849021597499567),(845,1148545463832297647),(846,1144045712696983726),(920,118210252169369),(927,76775054551649224091246657),(933,1044936280431984690),(938,1153061708313116862),(939,463918595878494230),(951,3689546993468761587716),(952,1751958535203831884),(953,216056316706820),(954,139101643276332),(955,218255339962372),(956,100065961246871),(957,220454363217924),(958,1806001730732277836),(959,1783468336479453200),(960,1153052362061652113),(961,1842015131635269648),(964,3252489),(965,3350793),(966,23576857594766549365923844),(967,3219725),(969,1751943139087859728),(970,1765453937969971216),(971,14499546213186808733714),(972,1805986334616305680),(973,3187055),(974,14832083052),(975,3099206139966084235268),(976,1324114368627269669),(977,3350805),(979,3252503),(981,3350807),(982,3219739),(984,454914145604149284),(985,2498849),(987,3252517),(990,3252519),(991,3285287),(993,3350823),(994,3219755),(995,3350827),(998,4095654622005155168302),(1000,3350833),(1004,89070240825423),(1006,3252549),(1009,3252551),(1011,32947139744651717431099436),(1012,9445881507354093740233),(1013,1783483732595425356),(1014,32040076413534074370113612),(1015,3219805),(1016,1837526928123871308),(1020,1769972933713313868),(1021,900808995714924616),(1023,774708206148550700),(1026,454910297112125465),(1030,1144003375592931454),(1034,1026909785281298532),(1037,89070912028804),(1040,1035916984536039526),(1041,963859390498111574),(1042,864780198695960640),(1044,954852191243370580),(1048,126456052408487),(1051,9076870067985174937766),(1052,819744202422255670),(1054,1044962120431427623),(1063,729666712316706840),(1066,1107986675685179542),(1077,1134996176338190460),(1080,128657491853468),(1090,77077581325616841105809542),(1093,53332622581777),(1102,69825297104916),(1105,1139539363417522260),(1113,20771398479256600583530397227857100804),(1116,1135035763789889620),(1124,604181237950387018668943917188),(1125,8117526757569056522372),(1126,1053962173800874068),(1127,986377389238960260),(1128,990909029164671124),(1129,1130522268021194876),(1130,117108659921043),(1131,959351393092796563),(1132,8707894651364685938852),(1134,53332622811168),(1143,8449599696438547783828),(1145,1067479014090506284),(1147,1148538865957134493),(1149,74355727132375418844422291),(1151,1013431976647647389),(1153,1031445275377049801),(1155,15772475565),(1177,8449599696438547857609),(1178,423386197889835030),(1179,436896996973273119),(1180,9445746397716004733073),(1181,391858252256043033),(1182,52594619603403980974112900),(1183,1040432681274704008),(1184,900820541996081253),(1185,1013405584475758726),(1186,83019436843090),(1187,2877912777172151705630),(1188,15906611325),(1189,1153052362330136749),(1190,1220658),(1191,8560230599291517042833),(1192,11878801470),(1193,7674638256168252833925),(1194,15905824890),(1195,32039854985043495507607556),(1196,16980181064),(1197,13422788680),(1198,9445872506202757030113),(1199,3691282452),(1200,53330676531225),(1201,450580),(1202,1108016365720871078),(1203,140200551514246),(1204,1148527868960636979),(1205,1044950024864448657),(1206,9445795941157780619409),(1207,9224480056518695936147),(1208,26642636804),(1209,9445881521099733975223),(1210,1153061709118423223),(1211,1044936279761035409),(1212,1099005867931246765),(1213,108311895253074),(1214,130306959974522),(1215,9445881512850846253229),(1216,1351730),(1217,109964115378220),(1218,1099008066820260004),(1219,4058752127205888016406),(1220,23576710020813959689478148),(1221,1153027620230914201),(1222,106114751643782),(1223,9076770979996407218326),(1224,4990076947061397782216860088074386),(1225,1139534415213011092),(1226,73752777004220180549836948),(1227,73753035317186206864400548),(1228,32039854985043496313012240),(1229,1004422574141300882),(1230,1153052362061512897),(1231,128106527227976),(1232,1153052362330144961),(1233,7859114700806403817619),(1234,567045152502920110435027959940),(1235,954858789118541908),(1236,9003033546046450606276),(1237,56631627382820),(1238,8560302678878136615048),(1239,4320650957624447180485462869581960),(1240,11878793260),(1241,9408839395470833500310),(1242,8707908161613006905520),(1243,454911396825079828),(1244,9003002020299303198868),(1245,74355948493304302486552710),(1246,1044941228704391304),(1247,106115154436246),(1248,105015240040582),(1249,855785096552407190),(1250,9076838541684244783250),(1251,4161200166),(1252,73753035317191152720199813),(1253,574469467638996418572978274436),(1254,1107986675685154966),(1255,8560081979953923776648),(1256,8560320698775009566884),(1257,68725986992148),(1258,954853841182040210),(1259,69827377799213),(1260,8523368657784919367830),(1261,140200014856346),(1262,140204712976574),(1263,9445881522748867313884),(1264,2147688453),(1265,8560329682331475583112),(1266,9445881518900173824215),(1267,139103590695076),(1268,1139538264443338925),(1269,9003074085041173471428),(1270,8560320675683251806344),(1271,125906430828680),(1272,1148524020670529670),(1273,1107991623554752662),(1274,1044936280432205960),(1275,1148522920622030982),(1276,1765480330611736622),(1277,9445746396615218036889),(1278,9445872500153563455641),(1279,1022438076189417620),(1280,572024229395619902),(1281,16845357180),(1282,68010047053911997807755400),(1283,1139528917520195737),(1284,35736275525641),(1285,77380661308241986201305238),(1286,9445881521098324631742),(1287,9408979025751650787518),(1288,2415992837),(1289,8191210140627843129494),(1290,9408708773487305965718),(1291,7933059316282608001171),(1292,7859137220454009438355),(1293,73752592523266994365243539),(1294,8707908163813708046537),(1295,8389361715),(1296,1153061707910348975),(1297,69825297104947),(1298,5704810516),(1299,5704810521),(1300,468414498119122961),(1301,51682885672982),(1302,139653010940059),(1303,499958389490360388),(1304,8523849836),(1305,968360241614979219),(1306,25691666068309712209895445),(1307,59380540940324),(1308,1153027620230865041),(1309,1153051260939215024),(1310,9408879932814141145254),(1311,9408947490659057287351),(1312,8560248627436069265541),(1313,8449581680390569140357),(1314,1103509467558363319),(1315,9003074086690306465988),(1316,1099007517265797316),(1317,11879563398),(1318,1026932878649893005),(1319,9076811514592278274246),(1320,1108014716520554694),(1321,1148557008972873936),(1322,1153060609606852828),(1323,77078097838972098397282438),(1324,1044961022799683717),(1325,1040457422299799716),(1326,1139531116543770772),(1327,73752924596188818204934349),(1328,604185469781312727495552417940),(1329,100616925110425),(1330,38084041298201331548536848),(1331,38084041293692784118841360),(1332,65289927187904618030112904),(1333,5704548377),(1334,563009334029361188),(1335,74357461333487229607395474),(1336,1040457422434017446),(1337,74356870835014338048475289),(1338,120408536825988),(1339,73753035317191153861034117),(1340,73752924623208766164541603),(1341,1107989974287311011),(1342,55617081703874596701413527),(1343,42540427933790804335931922703894331592),(1344,46734747664409),(1345,1099008066954502308),(1346,108308070047764),(1347,15089873544343584096289),(1348,9003002018649834406021),(1349,8191327264456065925175),(1350,3837377677627759034388),(1351,436895897461399574),(1352,7969961814379738636420),(1353,8389353557),(1354,50583374045252),(1355,968375087236694163),(1356,50583374045204),(1357,9076838520244976148658),(1358,75566940582470409327886514),(1359,571991241227903023),(1360,9003002017000365522994),(1361,60480052568134),(1362,463926292795432998),(1363,391847256133091353),(1364,6174711828),(1365,563003285439807508),(1366,193135270555792614949463916548),(1367,450596),(1368,67626139820052),(1369,47833453600787),(1370,31133492715770148257153028),(1371,67103352950441143751065734),(1372,9076653868811560337545),(1373,7969822186296669536391),(1374,3691298838),(1375,9445881511203122495678),(1376,584376917811004681323682136212),(1377,7084256842778520756288),(1378,1153060609405452493),(1379,1148545463832297670),(1380,8560194574893215695001),(1381,279253416822579247),(1382,213857293451268),(1383,69827377741886),(1384,53332421566534),(1385,8560194574893215694993),(1386,110513267982481),(1387,15503564963),(1388,9335115478367811158149),(1389,131403183644834),(1390,1144045712361414830),(1391,609131789255712062669834403895),(1392,9445732870418139185206),(1393,8389361684),(1394,6174711833),(1395,9076653869361651925167),(1396,1153027620231119008),(1397,140203236565190),(1398,139104127500332),(1399,8523849820),(1400,9445795942809531424944),(1401,8389361700),(1402,47834460635158),(1403,68726255484973),(1404,247725469846380563),(1405,959367336682528915),(1406,65289927187904618030112916),(1407,17047232638),(1408,129757741613220),(1409,129757741613093),(1410,864785693233643570),(1411,12886319168),(1412,7674750854956036792460),(1413,9445881510651823202480),(1414,85772108210197),(1415,3210102802482041643047),(1416,9445881518899972595902),(1417,127558718357677),(1418,29017097570010325697363984),(1419,7969885235041178214486),(1420,3579091739247999885385),(1421,9408902454662783312048),(1422,94568536604716),(1423,38387305910397901178519568),(1424,1417280),(1425,68725651447833),(1426,1153051262348558512),(1427,7121163872514973270161),(1428,1044961020786090148),(1429,1153061708850094270),(1430,1071986469458567338),(1431,7969898764533436194964),(1432,8191327264457341984921),(1433,855784546460819582),(1434,9445881518899032973502),(1435,9445881484811621900447),(1436,631414406587574302241830600838),(1437,36724304899071363174228330999664812177),(1438,74356870862036485904154771),(1439,69827377856604),(1440,59380608049188),(1441,9408947490108898730150),(1442,3837377677628564643910),(1443,572025879401341013),(1444,1076417492459208742),(1445,1112518865702125732),(1446,140203706269879),(1447,423386199232012313),(1448,423386199433338905),(1449,8781695141208057897161),(1450,77380661308244735987212448),(1451,495453140528439334),(1452,9408708773487305949344),(1453,119687567279481713177509904),(1454,999920078253867162),(1455,69823435900427531747131526),(1456,68614657803417266240544902),(1457,3286111874179291240596150509764612),(1458,1148547663124029613),(1459,1580806353247780880),(1460,314474552452511761591590961198),(1461,9408902454662380519569),(1462,9408852908468805566609),(1463,1130524467246309524),(1464,117659959255191),(1465,1148547113166889158),(1466,604184865318429938479321612420),(1467,9445881521099733712991),(1468,1044936279761125521),(1469,1053962173263740972),(1470,6174711827),(1471,5704663065),(1472,1053962173263904832),(1473,8707908163812029923461),(1474,15905841277),(1475,16980115520),(1476,76776124606942129542914145),(1477,463926291855884326),(1478,3763460089245669244944),(1479,499958389288804420),(1480,1053962173263822902),(1481,1008892082800304153),(1482,83014805782536),(1483,32039854998555396720361488),(1484,14610393306415957008400),(1485,688333048816540436867087261714),(1486,9445795942809799860400),(1487,75318694191124),(1488,9003074084491283243209),(1489,55617007876359857164566661),(1490,8523825231),(1491,69827175915551),(1492,25993897523213369436422148),(1493,688333048816540419273290604562),(1494,427877700808679444),(1495,141304223744064),(1496,141304223498319),(1497,1328599825708761106),(1498,2515281263158786803707249154441236),(1499,46734747738132),(1500,6510207008),(1501,619044377583409274917980520580),(1502,46734680629268),(1503,283744370790965268),(1504,3911115110478942461956),(1505,436899744678412305),(1506,53330676416537),(1507,9076653869361651925015),(1508,139104126992484),(1509,139104126533676),(1510,9445746397716005068960),(1511,4989943235330579381100619007582306),(1512,9445746397716005101728),(1513,41875631310022620359353852028558753847),(1514,1135035763589218428),(1515,71334740861516989100040349),(1516,35738288906265),(1517,9003074083389556687011),(1518,119686534126683053747322905),(1519,9445881521098123100343),(1520,9408938480160462266546),(1521,425883413369146834369548369936),(1522,9003074084491283210404),(1523,6510313551),(1524,1157550457016320096),(1525,1071984270166646947),(1526,1153061708850094302),(1527,1139531116745236628),(1528,4685954937063872413766),(1529,4095668132804037279793),(1530,4949472510447811757483962417119432),(1531,68727664812117),(1532,1062977070777917636),(1533,8560190076241860485272),(1534,572024230268117079),(1535,5192928283521803164900276073914438),(1536,572024229194113079),(1537,572025878461554743),(1538,1022435876964696212),(1539,140203504967863),(1540,77078097811945552831226054),(1541,70126147119328882098208916),(1542,216057726263300),(1543,215425142586392244015402713092),(1544,32040113316027771239383056),(1545,5111704550479654935197890051047479),(1546,1153060608667246805),(1547,32039744327098153717481476),(1548,69826370846771),(1549,1103508916728832183),(1551,604183656060523895077528502472),(1552,1112512817314111641),(1553,1013427026160492697),(1554,8560302678878136598664),(1555,9335160513813255176355),(1556,69823350890518),(1557,55528692809733),(1558,69825498456095),(1559,53330676473887),(1560,73752334255334215747051668),(1561,140754468774108),(1562,5111771400149319530922810572013618),(1563,1108012517295702182),(1564,8671001134076987064454),(1565,30225949719762041823182852),(1566,4058752127208774099017),(1567,5704704025),(1568,4949492321115697447297210518143141),(1569,51682885394454),(1570,423386197889835033),(1571,73752444949314405024342149),(1573,1220663),(1574,75566940623006105717063858),(1575,4058752127208035762198),(1576,38387933023129164310626320),(1577,9003002018649968648388),(1578,1787984582302801971),(1580,51682885673030),(1581,609131789255712101706524459157),(1582,29319956398876568123195408),(1583,499958389087551538),(1584,68726725304412),(1585,218256078299140),(1587,609136625549371930726565593222),(1588,563003285574426644),(1589,314468809833471633321965903888),(1590,1351829),(1591,65289410742128095838478472),(1592,752161617823416390),(1593,4612172464368527310916),(1594,23575750736078931868385284),(1595,37783433323428040753315865),(1596,26642513945),(1597,73752444949314399923814450),(1598,563009334029361220),(1599,1044961021926809733),(1600,1967586869847082422318949948604420),(1601,262472608100391528860559532080),(1602,119688268305301608740798540),(1603,14610384323408709820494),(1604,20771398479259925572409321462939402244),(1605,8389402715),(1606,9113790569483148492948),(1607,1031424381300129846),(1608,47833453846550),(1609,3800421132487614578713),(1610,14462814860124271362078),(1611,463922444504735766),(1612,900805694293991495),(1613,309514329150455567595044478992),(1614,8389484589),(1615,117658280968236),(1616,3355762723),(1617,193132550435818507434197123076),(1618,8560226109437932765329),(1619,1153052360450842800),(1620,16980426854),(1621,53332622319625),(1622,1153061709118496927),(1623,1148555359906701527),(1624,11953940565911115702281),(1625,1108014716520554662),(1626,129208120172745),(1627,139103724937412),(1628,11216075287318893994000),(1629,1787984579886465028),(1630,468429891147554852),(1631,57181383196708),(1632,140203236540614),(1633,55531042054164),(1634,1040435979809603737),(1635,468430992672432175),(1636,14610258206123582955552),(1637,69827377766485),(1638,7969822189595405746312),(1639,1040432131048939656),(1640,7969817686545936883848),(1641,311984466277931289151889719305),(1642,25390246441303525124358148),(1643,8389492787),(1644,8389435437),(1645,968391031162069145),(1646,64382716314359581811826824),(1647,59380608049197),(1648,68726456885293),(1649,8389484645),(1650,40546200495094335596389152312161173656),(1651,631420150498008126055739801686),(1652,16845996156),(1653,16980033590),(1654,7969822190145161576581),(1655,729669461565677652),(1656,9445881518899301408958),(1657,40134322102277),(1658,8117526769666905841817),(1659,8560194574893215678609),(1660,8560194574893215678617),(1661,544758907138806078456575311908),(1662,122605680648274),(1663,9445881521099733713071),(1664,1148555360443310255),(1665,532372554352735999789439778950),(1666,8560320675682781823109),(1667,1031434827935907973),(1668,572024229798092847),(1669,1787953793560887300),(1670,3837386685926659637270),(1671,9003002016999425630355),(1672,74357571995958167096451285),(1673,8560118009301302313093),(1674,1044936280432230533),(1675,1148519072331612335),(1676,9408803348528852304023),(1677,1107986675685277831),(1678,604183655912936430039030988932),(1679,4949487368146134812267670362366100),(1680,1153061708850118839),(1681,77380034150473625203245217),(1682,69827377872990),(1683,455617248606234082808712699969),(1684,9076626847213796245663),(1685,972888033719361672),(1686,262473817026211141840735059986),(1687,9297843630118741057560),(1688,14610384323408374276174),(1690,436899746289295377),(1691,999917328065290387),(1692,1108016365787996323),(1693,8560118009300698407045),(1694,8560158546095391252613),(1695,1067479020399337635),(1696,135252279746735),(1697,70125077064031577861980292),(1698,8449622213886928822429),(1699,130857454854279),(1700,1107991623554752678),(1701,127008962560183),(1702,1112518865903722660),(1703,619035913221158128988615532690),(1704,486445391383437348),(1705,68725986992153),(1706,455617247499208736162250940486),(1707,1144042962843959422),(1708,468429893161000965),(1709,15053110669932885622814),(1710,74659729681894429093560452),(1711,463926292661215268),(1712,8560302670631463493768),(1713,999920078253867165),(1714,1008904733694394464),(1715,1135037412856406140),(1716,9445881513402212679855),(1717,1135037413594972284),(1718,68726725288013),(1719,68726255525965),(1720,9003069581441411858596),(1721,1652863947285708816),(1722,69827176415279),(1723,6778363924),(1724,1031421082832502920),(1725,74357424408490929508909206),(1726,8449599694786998206597),(1727,1148553157863170223),(1728,50583239802905),(1729,1112518865903722669),(1730,47832917008409),(1731,572025878663061566),(1732,71334482607099957166186636),(1733,3099255686709012242450),(1734,1148541615004516551),(1735,995412078767349824),(1736,9335106465120168443968),(1737,572004985794387993),(1738,2150158270771006113733280138633246),(1739,69823350890534),(1740,9076798001594171441305),(1741,59380540940333),(1742,8523472958),(1743,9076847527444163739798),(1744,262470492037476332242832039966),(1745,9408974522701309378684),(1746,9408947490659057287334),(1748,193137688518112311398983925764),(1749,81915763957782),(1750,283744370790965256),(1751,1144053408405110880),(1752,1139532215987470420),(1753,104465954168967),(1754,74357424408491479600349384),(1755,1148549307223376006),(1756,633902378359595173931130159238),(1757,1108004270019068039),(1758,1148557009979482332),(1759,9408947497255791378615),(1760,70730204146716229030150216),(1761,8117540287063193190533),(1762,83015275585544),(1763,77077470564091997629104212),(1764,9445881513402145833161),(1765,1148555359436939479),(1766,8560320691627646886052),(1767,75566940623002805772632227),(1768,1053968771273293926),(1769,8634058123378244501636),(1770,1053968221517553861),(1771,4949482416688577839828928606290052),(1772,1053965472738410592),(1773,1053962173935091798),(1774,77379554490086765215948960),(1775,604185469892033728732838142116),(1776,5172635968584006336684446965211300),(1777,7010591510956984156304),(1778,128657693253756),(1779,9076838541685452890291),(1780,1148553157191975062),(1781,3837341646082565283910),(1782,619044377583648002536367603895),(1783,73752592523266994701131924),(1785,77078097856988695796269234),(1786,74357498235982576751108272),(1787,140203236311206),(1788,9445881518898898723006),(1790,534847829968320378085479334021),(1791,5192928283521803664847668568522886),(1793,905319193217540233),(1794,1153061699789250623),(1795,619044377030187124733630783666),(1796,77078097627279823683657872),(1797,9408970009756571443397),(1798,9445804952208547651729),(1799,1153052362330144913),(1800,8523224525001167274118),(1801,8634107672321068671133),(1802,1053967671761666148),(1803,783714856385847430),(1804,1053962173263577112),(1806,1040423333747884166),(1807,869290396399902854),(1808,8707894651364685750405),(1809,77078245480485829578776766),(1810,9408947493956786774206),(1811,631424986976139913709242269847),(1812,79792941346134117385961476),(1813,74357461171357093333246086),(1814,9445881510651353235601),(1817,8560226109437932511365),(1818,76473634987717077598093490),(1821,69218567076679453313663109),(1822,999920078253891741),(1824,7895936133009253769302),(1825,9297888682611179692156),(1826,38387896255756103330775116),(1828,1134992876527951957),(1829,10256632927401948676119),(1831,38084041293692783649079312),(1833,572010484829167686),(1839,8523427186984063484040),(1840,35737148063761),(1842,314473646016451012196487979058),(1843,262470492037476326194242846743),(1844,3837386676580341112870),(1845,314473645795076575261601824792),(1847,6789108968389319229585),(1848,3837386685926861209608),(1850,55616233081580814252646462),(1858,1992455546986249207812),(1859,828762947690160278),(1860,16980279380),(1863,29017097655594662542688280),(1864,1008895387241717856),(1866,123155839418464),(1867,9335160511064476106930),(1868,6789149506833816289414),(1869,55616971023409604486824070),(1870,32946327961800136819097604),(1871,32946327961800137959948292),(1872,8449581680390435315910),(1875,423386199232077855),(1876,8449581680389965529224),(1877,9335025395928627650713),(1878,8634058127776761315525),(1879,55617339782617703566205001),(1880,55617339782617703767531593),(1885,8449581680389965529241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c5e986cf15bd 0x2b7e45e8483118a 0x33845e9c3271105 0x30d437988c10c36) (w 0x3076462870710d2 0x285c18f825d0711 0x1554287850d14ea 0xea44608b05064e)) (q (w 0x12d42598c47075e 0x2c1212ec483105e 0x97437988c1160e 0x2b7c19b8c1d116a) (w 0x304c62582c5117a 0x21a417688b484bb 0xbb64628d870ac2 0xebc46083271609))) (q (q (w 0x14a429084b105da 0x15844348e6b0a3a 0x4946258c1304ba 0x231438382c5116e) (w 0x1cfc44d82191712 0x5f458a42198162 0xdb41b7827d0142 0xbb656c83bc84bb)) (q (w 0x494307825d1b2d 0x22a445f833d11ea 0x2aba10cc0b10432 0x2e9c58a425d83ea) (w 0x28413e84508a1b 0x11461b6836f138e 0x21fa287c1f71901 0x285e10c873f8656)))) (q (q (q (w 0x320a56cc0ed1349 0x114256fc26b0cba 0x1146011860f0176 0x30bc64e8d951905) (w 0x1c8438f8a60960b 0xc9c43f4a618dc6 0x1c2c56f8b079132 0x2abc395872f0e12)) (q (w 0x226256fc925120a 0xce45828b89864e 0xb746178aaf08a2 0x148443f82c5120a) (w 0x285c4988adf0a52 0x231c05888b1124a 0x368464140b18432 0x2eac6554219985e))) (q (q (w 0x1e1c3d2804d00f6 0x2014540839f0ee6 0xe7e36582c70592 0xf5c2c78e531735) (w 0x1e943ed83a307ba 0x2a0400f8773159a 0x7e36582c70592 0x2aa250bc97105b5)) (q (w 0x2c41958873161a 0xcf41cf801e95bf 0x12e44b08b7f151e 0xcac423401f8356) (w 0x2c4292801f073f 0x1e945d58132951f 0x2e643b9809d1116 0x31e416382c901b6))))) (q (q (q (q (w 0xcf40d582db05c6 0x2b7c5478e88961b 0x4d404e8b98951f 0xcac5c9836f06ea) (w 0x1b2c540802712e2 0x242c06e82dd05c6 0x2c4547885b11ea 0x1dcc3c3804c951f)) (q (w 0xb1c164880515bf 0x332c43048058d96 0x7c2928aa89737 0x81200fcb9b01ba) (w 0x2b343f587b5193a 0x28c401385d512e2 0x148c29582e31502 0x2c8c36582c70592))) (q (q (w 0x23d449180dd05ba 0x2a3c058801f10b6 0x9ac193888c803f 0x30b44b08a31161a) (w 0x24440d5837510e6 0x7c42b890b11da 0x179a00fc0b1151e 0x14f470c47b58b86)) (q (w 0x10ec65b4a8f8aa2 0x148c5e0443b94aa 0x942586cae305ba 0x2c325cdc217008a) (w 0x32ac0994b0d993a 0x2f0664e8d949757 0x1184026878b0fed 0x4d404f8bbd07ba)))) (q (q (q (w 0x2132230c49d0b22 0x21a224ec0b115ca 0x22fc45d849d1586 0x1a0435c401f803e) (w 0x1fde14285fc893b 0x2ac2561cd291d31 0x195c3934ae5976a 0x122c08c84d6976b)) (q (w 0x304e33886be977b 0x1ce41b3848f003d 0x30d601983bc983b 0x11a2624c1a70f29) (w 0x6845e04c578502 0x31961b6836f053e 0x2a6a640c29f1781 0x32418f4a9b8dfe))) (q (q (w 0xf143a086008193 0x313a300ceaf0c32 0x3abc30c83c50e82 0x19b44ae89e69a67) (w 0x365e23b84529b2b 0x17ea4d6c62f1359 0x193c51b473b8e76 0x2bd42b58e4a9b43)) (q (w 0x11dc1728d550d9a 0x19b44ae85e49b4f 0x37c637787670c56 0x1cee360873b1aa9) (w 0xb1c3d487bf043d 0x1b346d38b8b1a12 0x16dc1e2847705ca 0x54c11489428f7f)))))) (q (q (q (q (q (w 0x369e02d81549aab 0x26b26cac7671b29 0x33dc0494dfb87a2 0x34a67bc62f1496) (w 0x93a0acc11702b2 0x18bc5258cf70452 0x386e0be84509c03 0x2f72717c02712e1)) (q (w 0x60458a4bdd8342 0x4c0058dc09c63 0x31260d08c489b83 0x29ca71bc5371ac5) (w 0x14ac5da4e398e02 0x1c3c3618ae4976b 0x1bfc1824ae58e1a 0x391e07a8af49c7f))) (q (q (w 0x17f410f8bb30935 0xb8c36482c70592 0x223a24dc47705ba 0x251a5d9c8490e62) (w 0xdbc2b582811782 0x1c1c567874506da 0x251e57785230a56 0xdb45b4c28116d1)) (q (w 0x1d1460e8585128e 0x399c51549478e0e 0x18025e0c7410c66 0x2aba22bcd3308ae) (w 0x30a41b789631c36 0x386e60682f08c03 0x46e01f811b0125 0x364725c2c905b9)))) (q (q (q (w 0x394602d824c9c9b 0x29324f4c5c113d1 0x19b46b54a4d887e 0x359e33a8d669ad7) (w 0x2c42479c5cf11e5 0x1bec31c4b118dee 0x37a637d8de88c73 0x38924f2c6f913c9)) (q (w 0x1c045de4e258df2 0x2d8601f8b60977b 0x2c9a53cc5c514f1 0x1bec6df4b27839a) (w 0x25e630e89789b7f 0x265a6f3c6df1bcd 0x17c69549978de6 0x311e2778c469a57))) (q (q (w 0x56250cc0e71431 0x189c02c415985a6 0x2d0e37c8b4280b3 0x38aa6fac6df1be9) (w 0xc4c7044e2b8dfe 0x39560078e9a9c13 0x10425d1c0051745 0x188463344119a36)) (q (w 0x295e37c8a5698cf 0x37b26dcc6fb1b71 0x146fe4ded8dfe 0x29fe3788a7e9bfb) (w 0x2e1a561cd1b1585 0x113c22e4d1b864a 0x2b963838ae488bb 0x382253cc6f314f1))))) (q (q (q (q (w 0xb3c2084e098df6 0x319e37f8c668823 0x143a6f6c6f31bd9 0x284718450f83fa) (w 0x2192718c36f06da 0x20da72bc32b0652 0xc4c37086e514e6 0x2bf241bc22d0dfe)) (q (w 0x27a2539c0d509ce 0x1b1417846218c42 0x28ca4f4c17d174e 0x545dd4a338232) (w 0x13941e74afd8016 0x306660c8aa69cb3 0x7c632581f10b99 0x173637f822d0619))) (q (q (w 0x192e48d811510c1 0x23a272dc6570bad 0x18544724e5d9abe 0x139c0554e638c32) (w 0x12c42428dd49ccf 0xe4465e4e6b8966 0x3b40274cbd85b6 0x1c846ea84ae809f)) (q (w 0x52736c6e30e3e 0x12c4076838d14f2 0x1efa53cc4851baa 0x17ea39dc3c50e76) (w 0x31c418147bf8e82 0x2bd46cb80f50e82 0x284a638c337078a 0x7dc4ab4a138222)))) (q (q (q (w 0x15c1d98d609ce7 0x2a6c6fd40578c52 0x13c418980610e62 0x37ee01c83889ac3) (w 0x39de1dd80ed0961 0x370a73cc76714a9 0x6f46684dc381da 0x274456c8c0a9cf7)) (q (w 0x39f61d7862d15b3 0xbd26b8c5c31ae1 0x20f607f8c19107a 0x2f5e233867717ad) (w 0x306627f847d0989 0xe2273fc47d098d 0x3a062578a8901ce 0x12ca648cc91154d))) (q (q (w 0x3fc6484e819d02 0x18cc2de85fa9923 0x3a2e3908dd49d07 0x1792746c7210dd9) (w 0x1fcc2314e938cde 0x1c7c54e4e998f26 0x197432a87f0953b 0x3a8e21887ec9d37)) (q (w 0x3a965188aef193a 0x37451383991619 0x3ad62908e9a9d67 0x375275bc54d096d) (w 0x3af62f48eb989fa 0x2bbc21884ff17e5 0x1de428d4bf39462 0x7d41714ebf89ba))))))) (q (q (q (q (q (q (w 0x3b0e16b838a9d83 0x3112613cc271d2e 0x86c5564c458ac2 0x2ab617782f1043a) (w 0x239a762c9d71221 0x331630a861b198a 0x275c47483970601 0x33161678cc49d8f)) (q (w 0x34bc763861b113e 0x34be19e83371d8a 0x3b164248327108d 0x35646444ec99a5e) (w 0x2382765c5b71abe 0x3b2e6628ecb0e62 0x2e943fc856d1c89 0x1c1c5d285851d96))) (q (q (w 0xe7406f849a8adb 0x1b3416387f11782 0x11dc7268ba50b6e 0x1b3416c85da8937) (w 0xe5c4db80df0b72 0x4142644bc188ee 0x1fe43f087a50792 0x15b423b849b1782)) (q (w 0x2e945da85231c9a 0x1c1c6718a3115de 0x331419f8341067a 0x1cec496449b866e) (w 0x1cc454d891b0adb 0xb3c24d88e90626 0x34bc7648337198a 0xf143df8eae8937)))) (q (q (q (w 0x2a6c484890f0b6e 0x331416783130e62 0xcdc24d885711be 0x220419388668937) (w 0xcf4697849b0e77 0x245c69989268937 0x41418987311536 0x217419b8e9b0f56)) (q (w 0x28c445582cf11f2 0x224c7268aef0a46 0x24a44868879064e 0xd0419e849b11ca) (w 0x21844eb8ec48937 0x2ed61678d608f7f 0x275c39d4bc1866e 0x1efc19e8bc1115e))) (q (q (w 0x2ed445547bf8936 0xcdc24d87bf10ba 0x307442b449b867a 0x1efe39c83670162) (w 0x2f061cf849b8936 0x256665f839712b1 0x33144ac81ff1cad 0x1d9c4fe4959866e)) (q (w 0x2f046b0895893fb 0xb3c3df83370936 0x2f06195887892b3 0xcf4675849b12b2) (w 0x126e24d8e890936 0x25660068005109d 0x214c662c49b128d 0x1ecc0d84d2f90c2))))) (q (q (q (q (w 0x2845d387b38546 0x1d141b6836f0502 0x3b2638389d71a67 0x2a6c48d856d11d1) (w 0xc4c16787311ac2 0x8543178ec68adb 0x168c0358067112e 0xd6c049847100b6)) (q (w 0x714421856d06b2 0x55c474456d8626 0x15b430a861b125a 0x3b2443e836d053a) (w 0x34bc24d87bf0b0a 0x15b61408e3082af 0x55c49488f91989 0x185c1358d5e82af))) (q (q (w 0xb6c3628ba68c2f 0x33160ff8e8f06de 0x217442383331092 0x126c3df858510a6) (w 0x1fc1514d2f82ae 0x2b343d787c90362 0x2840fd820303fe 0x6c61b6836f197e)) (q (w 0x1aea3d7cb490d6d 0x15643a4868115da 0x67c4fd85b10a6a 0x1d9c1b6836f053a) (w 0x6c23e4c46b09e2 0x186c1cb847b0b0a 0xb6c7188a228363 0x36742c281ff053e)))) (q (q (q (w 0x1f243ba49fb86da 0x126c3df81b113f6 0x245a4fdcd2f02ae 0x2e9c5158ae514e6) (w 0x3a3c1b7818102fa 0x21e40e283331126 0x34bc4fd88f90626 0x126c3df858502ae)) (q (w 0x2184429894682af 0xccc2dd884893f7 0x212c4fd8a73908e 0x22bc450894693f7) (w 0x27f40d8889e9a5f 0x27ec3df88671a5e 0xdb20d8c49b02ae 0x367456787450ada))) (q (q (w 0xa043d9456d8e0e 0x1ece0508745174e 0x3a3a2b6c5850ad9 0x27ee6ce836f13d2) (w 0x6c424d87bf0b0a 0x1b145658b149a5f 0xdbc05087b313d2 0x16146978d9d06da)) (q (w 0x6c60d8849b0f7e 0x24a419989fb1125 0x6c445588790ada 0x126c3df858502ae) (w 0x24444eb890c82af 0x1efc2c28d3302ae 0x55c48887070936 0x1efc2c28cc48363)))))) (q (q (q (q (q (w 0x55c48688ed0936 0x126c199888c8937 0x55e0ab88730362 0x9620d8cc630eed) (w 0x25c0d8800103fa 0x3a6c4cc87eb0f8e 0x39345188c9d06ea 0x2bbc291852b1902)) (q (w 0x15b60fe82e28937 0x1f1e0d887b381be 0xcfc193849b1091 0x211c43088530682) (w 0xe7c4298861128e 0x1c5429a8e78873f 0xcfc1a0849a928f 0x24b224dc707174a))) (q (q (w 0x2a6c48d88e908ae 0xb3c1898731176a 0x31c222bc337115e 0x221c44a87e70c6a) (w 0x353402d89ba93d3 0x36cc315820f13de 0x27a45d94acb8626 0x14ac518864f1596)) (q (w 0x2a6c2e78aef0a46 0x2ed416783370626 0x55c5d2873b066e 0xcf422b849b0e0e) (w 0x355222bc7bf073e 0x292c4e58255021a 0x26b473d89ed0086 0x18ac278805700c2)))) (q (q (q (w 0xa7c28640578626 0x1c1c1b6836f0542 0x1c1c5d287bf0b0a 0x354733449b88ae) (w 0x2e9c5158ae51236 0x161458a8e3102fa 0xa8414f836f1202 0x1efc167831306da)) (q (w 0x143624d8457073e 0x126c48084570c01 0x126e24d850d115e 0x1efc2c287071a65) (w 0x21f222bc49b08ae 0x115c286c897064e 0x27f443344578936 0x126e19e805780ae))) (q (q (w 0x161424d89fb00ad 0x115c1cf81570f7e 0x37c431582ec80af 0x257438b8a550a8a) (w 0x1efc176c7670cda 0x15e22b805702ae 0x55c3df849b0f91 0xbb402b8457073e)) (q (w 0x15e22b81570f7e 0x2e74176cc410bcd 0x10fe21f8c3488af 0x1d1224dcbad18ad) (w 0x88c0f9473b850e 0x1d1424d87468447 0x2e645ee8e608937 0x7fc6ca8bc08f7f))))) (q (q (q (q (w 0x307472b8a6b03ea 0x16e62dc85da8f93 0x27a65d287071201 0x12e24fdce2f14d5) (w 0x31d45ee8375013a 0x2894163802713f6 0x27a406e8a6b16fe 0xd0419f89fd8f92)) (q (w 0xa7c572849a9597 0x2840d089fd01ba 0x1614565836d06de 0x126e3e489e9183a) (w 0x7aa3e4c65d0e5d 0x2b6c3a846498c92 0x9bc010806493fb 0x14ac3e4402184e2))) (q (q (w 0x9be28a899a80cb 0x2c224cdc1ab1771 0x15e46db4acb9496 0x2b963b087530ea2) (w 0x2c262258c5911e1 0x1b643718a0b1af5 0x151c49c4a0b8aee 0x1a541d64b9d875a)) (q (w 0x119c2a387550b5e 0x1a4401f8a0a974f 0x1d842bb8755174e 0x2db456584f69417) (w 0x23c44cc406d80da 0x2e9e6a988a89597 0x180c2fe83d9078d 0x2f5c6788b9087b3)))) (q (q (q (w 0x22043188b4b0ec2 0x193c58689571156 0x7d401383910baa 0x219c5358a250e52) (w 0xb2428e85230a56 0xb7457186c5058e 0xcdc61f88a101ba 0x2e9e61f8ba69697)) (q (w 0x2a4c4ab4b4b9696 0x2ece0bf8bbe975b 0x17325dac1871d4d 0x11345844bbf859e) (w 0x20c75982049613 0x1ee43ed83490746 0x1dcc0018acd0fa6 0x289439480270baa))) (q (q (w 0xb242958a6b1766 0xb7457186c5058e 0x3745a582e50936 0x1ee634887588007) (w 0x9c58683271121 0x14ac43b8a6b144a 0x354c47a80dd15c6 0x9c5868b889697)) (q (w 0x14ac43f8a6b144a 0x126c06e890515c6 0x2832001c003161b 0x151c4914bc18ec2) (w 0x4c57e4c1d90fa 0x19cc2a289de986b 0x2f542a3806c9883 0x11c43a88cf10d1a)))))))) (q (q (q (q (q (q (q (w 0x2b943b080890392 0x1bec42184bb091e 0x30d62118c3480db 0x31063468c411721) (w 0x2a62562c5451589 0x2e4433289df0a3a 0x31c604e898898af 0xc662cc3f115d)) (q (w 0x34ce4b188ae9a5f 0xc48d83371781 0x2ecc66984b89783 0x6ac669c37504fe) (w 0x37424d8bc11246 0x2f0617280031202 0x17f46cb85d30745 0x28ac07a8bbf125a))) (q (q (w 0xdd40d5852f09fe 0xd24144828504fe 0x2b343ea88010fb6 0x28945db802713f6) (w 0x1b2416382c914d6 0xcdc24d82dd1552 0xc23b8bb505ca 0x1c746978bc101ba)) (q (w 0x283c61f88a88693 0xe8e19b83490e2e 0x174e06e849b19a5 0xc34120823b0d7d) (w 0x23d42e94bbf860e 0xcdc1a48717141e 0x174a1d1c3a305ca 0xe8e1d18c3f1772)))) (q (q (q (w 0xe8c4788c3f0ba5 0xf644ee89208747 0x1ea43f281090262 0xa24142877b073a) (w 0x2a045338a6b004e 0x1b2c16282c70592 0x37447a82dd0d92 0xe8c0d581a70342)) (q (w 0xe8e19b83490936 0x283c1ecc32b10e9 0xd2438b83370746 0x112c2268c588747) (w 0x17f22e9cc3f0ba6 0x22ac30a85b71c9e 0x1a0462080950dde 0x1c5c3a88cf115ca))) (q (q (w 0x228423b8bb50936 0xcdc4ee88ad105a 0x337c44047e58692 0x22ac32786750c2a) (w 0x315c29a894713be 0x22b43f286cf158a 0x37419b88a913ba 0x1cd461a47e58692)) (q (w 0xb3c34686fb0ce6 0x283e5b58ae48e6b 0x19264ed83290c91 0x1cd4507857f032a) (w 0xb3c6cf87510ea6 0x18e46f4823b0df6 0x8ec28a86488477 0x1d4c1678de91666))))) (q (q (q (q (w 0x12ec11dc6fb0ea2 0x1d4c2ac84c701ea 0x11dc24d87170df6 0x174e2e983a28c93) (w 0xb14454875d0fc9 0x3741d1834905ba 0x2e4a39ac5d30356 0x3d411d875d0656)) (q (w 0x200429784ff1456 0x2aa45128bb713f6 0x174c0d5873505ba 0xcdc1d184bb08ee) (w 0xd2438b80dd0006 0x1cfc49843498936 0x126c00183490747 0x1945498c808007))) (q (q (w 0x14be3b088a88693 0x2e742e9c68d19cd 0x1cd61d689390a6e 0x25823f2c54717a1) (w 0x258449149fb8006 0x33c45058da2941f 0x2d9a505c6f9141a 0xbd4225856f04fa)) (q (w 0x2b1607f8c9116a2 0x15ba599c35d0609 0xc1b74b67830a 0x32bc1b085d29727) (w 0x1d8438e88ff141a 0x67c3f285770976 0x174e3b085771726 0x22b23f2cc3f114d)))) (q (q (q (w 0x14746c048ff9b0a 0xf1462c85590b5a 0x361444f4b9d88ee 0x2e4c0cf88ff173a) (w 0x123c09284f70fca 0x30fc43348ff8006 0x330a2e9c5d3173b 0x2b1444f88ab01ba)) (q (w 0xdb454981a1034e 0x1f9447f8aeb06de 0x126c3b085d3079a 0x2e422e9c5850006) (w 0x2f345eb897f0aea 0xd2428e83911102 0x228406e8b23144a 0x67c0d0829d187e))) (q (q (w 0x11ac3b0836f06da 0x2e9c2e98b9d0006 0x32bc3468c348693 0x137437586e30912) (w 0x119c234827b0236 0x14ac49c85af18ca 0x1bec591851d0a46 0xdb42bb8761079e)) (q (w 0xc1b781a7033e 0x20d438e8db88237 0x67c28e89390236 0x1d84001836f1646) (w 0xc1b781a10aee 0x331c1cc8c748237 0xdbc51381a1034e 0xdb430c86c9058e)))))) (q (q (q (q (q (w 0x246447888e116fe 0x225208dc0030236 0x301c61a4399864e 0x119c5bf82c30e3a) (w 0x67c2d685b30aea 0xc591836f0a3a 0x12ec27b87610df6 0x46e24781250236)) (q (w 0x1d8423585771bb9 0x14ac6328c9e8ba7 0x23c443a8ae30a46 0x1afa47fc00301ba) (w 0x175461d497f87ea 0x29ac5128729004e 0x2dfc36282c70592 0x3741e98b230a56))) (q (q (w 0x1fa63b087e8958b 0x224a08dcac50235 0x9ac5418879064e 0x1ca40fa85d50c9e) (w 0xdb43628a6b144a 0x46c06e800316fe 0x246a08dcb4b0692 0x1c741ae806d1416)) (q (w 0x283c66281250ec2 0x1b6001811b10fa 0x1a5435183ad0b5d 0x12242bd8ebe8237) (w 0x282e6c28914875b 0x1b249cc1c91271 0x7fc5e44a0f8656 0x147453589df1cae)))) (q (q (q (w 0x283c06e806d1552 0x135a036c06d0eb6 0x2b9226bc4dd1cb2 0x28ea507c6fb13ee) (w 0x1d744544a3b88de 0x282c454475d915e 0x1d841ae8a0c9417 0x135a591c06d0da2)) (q (w 0x2d2a26bc6d50d9e 0x22aa591c3491646 0xd745cec8af0dde 0x1b4436787610ea6) (w 0x80c4024ba78aee 0x3745bf8a6b0262 0x24c04a860f174e 0x1a540cb80f5007e))) (q (q (w 0x372c657875309ae 0x1b3c00185770ec2 0x135e591806d0da2 0x2e9e049896719fd) (w 0x7fc448833310ed 0x248c377891f14d6 0x27ec26b806d1646 0x2c8e13e836c89af)) (q (w 0x282e4fd80031415 0x2b523f2c4d70fc9 0x16dc44f85fd042e 0x1a0445689b70c2a) (w 0x1b3c3a889dd15ca 0x49418b80dd0da2 0x20b44578b9d06ce 0xc3f28d850eba))))) (q (q (q (q (w 0x27ec0368a0b0692 0xd8467b475d89ae 0x26dc4b481f506be 0xc5c06e8b7f14d6) (w 0xd245ce8367024a 0x1b43f28d85105a 0x283a001c75d0006 0x135c47f434996da)) (q (w 0xd745ca823a8ebb 0x2dfc5358203100a 0x2543b080dd0936 0x20ec3688003141e) (w 0x1bbc48b89fb122a 0x135c036875d1236 0x21041e288328477 0x2db42ac8a0f18b2))) (q (q (w 0xf340cf85ad15d6 0x2e4c3b0851d09ee 0x2d2c5718ac50dea 0x1b4424781250e46) (w 0x37400184d700da 0x25145df44d78476 0x33c43a98d6b0ab2 0x8ec23b86cf0dae)) (q (w 0x11c424786f50ec2 0xc26b8843141e 0xc1ae806d0da2 0x1d84324823a8ebb) (w 0xc3ae835d0006 0x247c37789228ebb 0x135c4fd806d0eba 0x8ec324800289af)))) (q (q (q (w 0x135c2e786f50eb6 0xc1ae806d091e 0x1b627d8db48007 0xe8c11dc0031619) (w 0xea001c49b0006 0x38da028c051041a 0x34fc2f6449b8aea 0x147c24a85b889af)) (q (w 0x1a3432644fb8a4a 0x1d761018cba8c93 0x31d226dca2109b5 0x30223f2caaf03fa) (w 0x19bc5b5480589be 0x1a344d388cd057e 0x7dc3f248ff8d2a 0x7fc6a847e5955e))) (q (q (w 0x2aba4dbc659128b 0x7643b749fb83ee 0x29ae2e28ada9417 0x2b1616e80d70361) (w 0x1cbc36285290fd6 0x1c2c586cc9d0e52 0x2db63888dbc9697 0x58c6df8a6b13b5)) (q (w 0x1ca20b1c6f3090a 0x335c16e80db1696 0x1fac290872a94d7 0x2d2e16d8c790d8a) (w 0x2e4e32e865504d6 0x321a562c9711589 0xf325cac7eb0e16 0x37825cecaeb1b96))))))) (q (q (q (q (q (q (w 0x12da5dac6f30dc2 0x3d43074bbf8dba 0x29ac5c98bc49783 0x2e4e104824e94d7) (w 0x3a4a5e6c22d1bed 0xeec0314bd19baa 0x18ac4f7896d0bd2 0x2ca24b6c20f0ce2)) (q (w 0x2ca6317820f075e 0x11ac275854309b5 0x137c5aa44db8c5e 0x2cf61698b3c96ab) (w 0x375a064c2d70191 0x2f5e1078c7f071e 0x12ca3dac66b0f69 0x1072604c4b51c26))) (q (q (w 0x30d637482d314b2 0x269c043873510e5 0x2834657835f06c2 0x12ec38e80030aee) (w 0xa8464d89608e6b 0x313a506c1ab06ea 0x28f448783c50c32 0xbcc34483cd042e)) (q (w 0x31c4606881f07a6 0xcec00d87950f06 0x4cc150829f066e 0x1ce41ba836f025e) (w 0xc48480ff11da 0x301c13389da9877 0x30ea08fc639023e 0x361464e833917ba)))) (q (q (q (w 0x242416e80db158a 0x283448582c50e6a 0x244444688ed114a 0x19bc35f47358006) (w 0x1c744fe89da9877 0x15e447f49fd8df6 0xd743a9875119e2 0x243431586fb0e3a)) (q (w 0x23fe001888d19b2 0x1cd447f8a6b1215 0xc488888d11da 0x28343b0890a8e6b) (w 0x23fe001888d11da 0x36c06b85211ce5 0x2ecc46e858d1696 0x327453381ab030e))) (q (q (w 0xdd4150829f12c2 0x1d844858a6b8356 0x2234488873511fe 0x1cd639c800311da) (w 0xf3c2388e1d1685 0x2d543f485a90316 0x36ec4028bed1a22 0x15dc24189b30df2)) (q (w 0xa7c1b6418b89be 0x15bc26348ff8672 0x131a5a1c6c30e16 0x1ca474d847d09fe) (w 0x1e0c4058b430e56 0xcec2344b438f32 0xdd41b7809d0672 0xcec3f24b4b8266))))) (q (q (q (q (w 0xdd4150829f06de 0x132a620c8f116ab 0x2d0e5a1844b089a 0xa8414f836f0676) (w 0x1ce462080ff06ea 0x23fc3f24c418b0a 0x23fc5a14c5791e2 0x6840d38c5701fe)) (q (w 0x31062c287391882 0x131c02286cb0e95 0x299c0c181870266 0xdbc14e82a1053e) (w 0x7f463c474b86ea 0xa147344ac5958a 0x2f7414f836d18af 0x22b430c83c5158a))) (q (q (w 0x219c26d889f173a 0x1c74455862b0e96 0x20b445088a719b2 0x49418b87391882) (w 0x69c5a5474b86ce 0xce419d81d918ea 0x36c6c282f3155e 0x223c16280ff05ba)) (q (w 0x62c3a588891102 0x11fc3bb474b8e6a 0x24b41e2821b0992 0xbcc1e68217147a) (w 0x1e546388c0d07a6 0x6c19b833b0efe 0x4bc1b782a1053e 0x3fc48083750266)))) (q (q (q (w 0xce46514a3d9236 0xb7406d8d85155e 0x246c51e81a1034e 0x225c45782c50316) (w 0x1d2e39a874b1202 0x326c445871d16ed 0x22244b08bc5066e 0x23d45aa4a3d9122)) (q (w 0x2d545dc8c9a96ab 0x1f925aac3750542 0x2d540d381ab11ea 0x2f725aac8ff0676) (w 0x25841b788f5158a 0x28f45aacb5511fe 0x398251ec74b0df2 0x3fc5a14b9d834e))) (q (q (w 0x2ee45064b43922a 0xcec5ec4a0d8356 0x2e745068b4297b3 0x2d2a506cbd911fe) (w 0x223c44880ff0356 0x28f4506ca0d1112 0x22a251ec74b0e72 0x28f4450888114d6)) (q (w 0x2aba51ec74b0e72 0xa7c06b8bd90a1e 0x2404162837505ba 0x225c45789230356) (w 0x1a223a5c74b147a 0xf3a491c44f1ae6 0x28f637c84cd0f72 0x2d0e3a5876116a9)))))) (q (q (q (q (q (w 0x26cc26e84e11479 0x3d4445871d0ab2 0x25845a583371936 0x1d8444881ab06ea) (w 0x1be43a58b431112 0x28324d9c7350906 0x1d2c4d987390ec2 0x1ce4535852e9367)) (q (w 0x1d2c4d988811142 0x1d2e07a8daa8a5f 0x17fa0bfc17f1b59 0x2c24d9c3c50c32) (w 0x183a506c1cf1c3e 0x25845b44b43830a 0x2d2e383874506da 0xe225aac7191899))) (q (q (w 0x12da5b4c08d02b2 0x185440a4b9d8a12 0x32744494c419042 0x382c3764c4d99c6) (w 0x2aea632c4b71be6 0x13ec2494abb807e 0x186c54680d901be 0x1c244cc4493872e)) (q (w 0x1644397872b0856 0x6ac2c681871772 0x1bec3128a3e951b 0x304e3158c12947f) (w 0x321a638c2251ca9 0x40c5c64ca3993a 0x19fa657c4c7098a 0x314a65dc4150842)))) (q (q (q (w 0x19ac0094cc589be 0x1bdc6d2466b8cfa 0x2b6a66fc62519a7 0x24e45074ce784ca) (w 0x24e638d85370aea 0x1bec1828ad513ed 0x33fe73c885a99e3 0x1cbc688c5290fd5)) (q (w 0x1f9a6a8cc9d1a5f 0x1ca439584311d06 0x2cce37d8b329aa7 0x215a6aac2cf1c7d) (w 0x186c5a0439f873e 0x211c19588609ac3 0x39142c483749ae7 0x1c1c6168c9d1902))) (q (q (w 0x132a6bdc5210a52 0x2fcc1b64d818ac2 0x2fce3838acf0e8a 0xb6c06a86c919f5) (w 0x1c7c3764cfb85c6 0x367e23786bc9b2b 0x271a6d1c71f1d15 0x38142654da5866e)) (q (w 0x36b607f8c91189e 0x3482266c4cd0799 0xe342574db58d22 0x5400580130712) (w 0x3b042f64db98846 0x8241c54dbb875e 0x39f43168ebb14b2 0x1a6638c86989b7b))))) (q (q (q (q (w 0x372e1d883a91ba5 0xbcc1778183020d 0x305c6968e5a820f 0x1b346ac847f08fa) (w 0x122c08784d89a5b 0x18946fa8a9a821f 0x34f61088d3c9ba7 0x2c25c1c62d1705)) (q (w 0x12242698a4f0af6 0x19454987ea949f 0x26bc0a84065993a 0x1c0408a8cdb139a) (w 0x26be03084e30626 0x392a5d6ce4d1759 0x1bcc5304dd781ae 0x120c26f899494c3))) (q (q (w 0x2d5637b8b54932b 0x12cc25b83f312fd 0x18641e28dac87e7 0x180619e860092ff) (w 0x31da6d6ca090269 0x31de3838d310eba 0x31e26eec32b1259 0x2b141cc4de18eba)) (q (w 0x1034135865e9be7 0x204c5ee852d06ea 0xc47e8df31002 0xe626f9c4310b9e) (w 0x2e645ee83750542 0x37cc19f88fd18f2 0xcfc2c28aef1462 0x14cc6724df397e6)))) (q (q (q (w 0x37ce6f9887a99cb 0x37d63958eb50e51 0x1b9c24384d70719 0x34fc5ed44d78de6) (w 0x198c337800a97b7 0x204e409865e9a7f 0x37de390871f1ba1 0x8ee247823b00ad)) (q (w 0x18ac36886e117a1 0x37de390871f1bee 0x1142702c45105b9 0x39bc7044e0b985e) (w 0x384e189810d05a6 0xb441128e511c11 0x129c26b4e1d8626 0xc02b44d7890a))) (q (q (w 0x15e02b890e9c5f 0x1fa271bc6f90ea1 0x24d22ccc5d30b32 0x3ec0978bb30302) (w 0x6060c384c681f7 0x3a823f4c64f167d 0x1c9a71fc46b09d6 0x2872725c70b0a42)) (q (w 0x1d6c4ef4e4f8c52 0x3966293872e9ca3 0x114419c850f0731 0x21ec16e80d9155e) (w 0x396e61782c511fa 0x375432784fd1aa1 0x8842f585e70f7a 0x2ec41082f30b8a))))))))) (q (q (q (q (q (q (q (q (w 0x31fc16e850f0172 0x2abc0fb862b1ae2 0x398616288fd0de6 0x97473085bb124d) (w 0x243c617839911fe 0x32a4496887b1cb6 0x27400e8da89cb7 0x4d41b783750306)) (q (w 0xb1c17181ab025e 0xd743984da985ba 0x29ec63f88209cc3 0x336449383130c56) (w 0xd7437d8327112a 0x1f9a733cddd1432 0x10bc2ea8bad03ee 0x17bc39782db0046))) (q (q (w 0x2a4c36287091562 0xcac4968bf70a4e 0x23f443d8e67121e 0x3772456ce5b115a) (w 0x217c47e839914d6 0x396c49788ad10f6 0x2bbc6bd8398915b 0x377445688fd10f6)) (q (w 0x13bc56c48ad90f6 0x36c2b64ab1875e 0x2b665628ca28adb 0x230c651c32310f5) (w 0x12ca456c8ad1af7 0x2e4a6eec48309c6 0x1546824b93844a 0x387c6bf8e089a0b)))) (q (q (q (w 0x1d8c5ac86fb1472 0x37fa6bfc30f057a 0x39f26ffc6f913e2 0x13a45344e5b89de) (w 0x399e3ae87ea94d3 0x39a6030831504ad 0xb8a739c1b100c9 0x289606f8a25004e)) (q (w 0x26fa73cc4ef1d75 0x387a09ece1f027a 0x18408a8a69137e 0x283c0e4834894d3) (w 0x217c0018d7a8693 0x25744da84569cf7 0x243a22bc6ef0cda 0x1ca4496495d9cf6))) (q (q (w 0xc9c43d4e839952 0x24b47418659112a 0xdfc1cc4e839952 0x3a0e74186c510f6) (w 0x1bec68b8a7b023d 0x25b429782cf06ba 0x1d840c583d11c7e 0x3a0c4938df3125e)) (q (w 0x24b465188c310be 0x257445689211952 0x257614c869c823f 0x1d8426d861b11cd) (w 0x7fc32c892f14da 0x22b4490884113ae 0x136e1cc8e7b121e 0x2dac603866f1ba1))))) (q (q (q (q (w 0x1d845078939057e 0x37dc3158df3125e 0x248442084db124e 0x39ec487885f115a) (w 0x328c461811f062e 0x32a4496411f90f6 0xaa46b4411f823e 0x39dc0a488208553)) (q (w 0x22b449084ed0de6 0x36dc35b44db823e 0x20863b08a4b16d6 0x15d436e811b0e9d) (w 0x19bc6e8849b0a6e 0x1d8438e88410cc6 0x24f208dc8ad1242 0x3534085831f0422))) (q (q (w 0x56c572819d0dbe 0x24404483610af2 0xe64134811b1042 0x1c7474189270c56) (w 0x47c43d81c51082 0x3a92085c8ad1242 0x1a043a1811b8ace 0x2bf43318265165a)) (q (w 0x12cc0a48919090a 0x1bcc26d83b5132a 0x24b438388fd1082 0x12c46118c21091e) (w 0xc9c44a84ed16de 0x24bc02b80eb0a86 0x47c65481250216 0x15e43d88ad1242)))) (q (q (q (w 0x225402b89d7124d 0x21ec085892f064e 0x39ca02bcca9125a 0x42e16e80df01b2) (w 0x35ea08fce4d1ce5 0x3dc062405780ae 0x1f4c3bb87ad01ae 0x37a441683470faa)) (q (w 0x3c002800d101a 0x20b2062c03f0082 0x222c5e24399861e 0x23743418521172e) (w 0x210c69286610b1e 0x20940d58561106a 0x126e007800d000a 0x126c26dc32b1035))) (q (q (w 0x15c27c83d30732 0x37a44228db30dfe 0x3400b803f0082 0x1c0441d800f000a) (w 0x36a21ccc125105a 0x1474259849b81aa 0x209400f81ab0cc2 0x140068017106a)) (q (w 0x37a41878845001e 0x1b74367803f0082 0x20b46d987011076 0xc9c3ff43998732) (w 0x209c18880b08f5b 0xfc0208de90732 0x209a1ccc82d1b66 0x2fc23e9cdb30626)))))) (q (q (q (q (q (w 0xf1460c87ed0b7a 0x26b2410c8350c32 0x10c4410883309d6 0xcac4218a3115de) (w 0x269c2c28043007a 0x21c047808d0006 0x3c0068005104a 0x3c00680051036)) (q (w 0xfc0208de9108a 0x20ec3e986ff00ae 0x36cc1cc830f0e02 0x38bc4144399905a) (w 0x3400284da8fa7 0x1a0c7514821801e 0x1d1c3a28a310ace 0x20ec41a823b15de))) (q (q (w 0x210c02b85850e0e 0x8ec6c380168477 0xd2c41288211086 0x1c0441d8399066e) (w 0x3c002800d0dfe 0xfc0208de9108a 0x3a8c518423b905a 0x2804001883515de)) (q (w 0x1d1434187470ace 0x34002834b104a 0xc3419b8707001e 0x1046f48845059e) (w 0xcdc4ac8bf3007e 0xc341a588251076 0x3c0068005059e 0xfc0208de9108a)))) (q (q (q (w 0xfc02088550626 0xe6419588428733 0x3c00680051036 0x336c5a589588733) (w 0x12ec0218835001e 0x3400288250fa6 0xe644108843001e 0x8ec18683370696)) (q (w 0xfc1678de9108a 0x108a11dc82d0082 0x3c40d4399890a 0x20923e9c005001a) (w 0x1400683250c02 0x20b611d8835001e 0x142442acc4b1bb9 0x135436786f90b02))) (q (q (w 0x234021803f131e 0x2ec263485f8476 0x338c3cf8c1710f7 0x1bcc46e883f03f6) (w 0x2fbc259819f1086 0xb6c06a8023029a 0x15fc242850905ba 0xf441a803f0ab2)) (q (w 0x140068017011a 0x20ec2478125001e 0x217e11d82c510be 0x22563a986a70eb1) (w 0x2252456c4b30d9e 0x326a44ac71d0dba 0x22b4421851d1786 0x94438e88951d56))))) (q (q (q (q (w 0xdd41b7829d066e 0x10441a81c3104a 0x3c002800d002e 0x3540a6819f10be) (w 0xb6c0fa803d007e 0x75242fc23b058a 0x234043885f062a 0xfc06a814d1576)) (q (w 0x8ec16282dd007a 0x3ac0e1814c83ab 0xfc0ea80b11036 0x3c002800d007a) (w 0x2a6458b858c83ab 0x1ffa42fc043007e 0x258c11d48958666 0x340ff8894915b))) (q (q (w 0x20ca44ac00f000a 0x16e424986130782 0xf441a883f112a 0x20a406f80d90086) (w 0x2db4007800d000a 0x70c05888ad092a 0x149c28f881b1086 0x20a400b851d0a4a)) (q (w 0x3c006800503aa 0x17ec62f82188783 0x2c4c02b882b156a 0xf5441f862b15d6) (w 0xff4419839707b6 0x2a542ad8391084e 0x20ec41280b108ee 0x116440d84d50386)))) (q (q (q (w 0x16342c880df0ab2 0x67c1e08b7d10be 0x10c01e8835007e 0x75441482c5002e) (w 0x8ec007800d000a 0xf0606a88ac83ab 0xf401f81d5029a 0x740ec8b6283ab)) (q (w 0x11fc179828512be 0x162426389350d96 0x3ec098812f0136 0x3c002800d01fe) (w 0xc8413343db8476 0xcdc19e882f063e 0x1b7c11d808f001e 0x20b442144278db2))) (q (q (w 0x28b42108427159e 0x263c37c88450b02 0xfc26a8559011a 0xcc442144278086) (w 0xc293882f1036 0x3400b84271052 0x1d4a213c00f000a 0x1eb440d44938ec6)) (q (w 0x20fc162837f0a3f 0x3406e89a70de6 0x234043800f000a 0x149611d83db011e) (w 0x131c2b084931019 0x149c4d384b308ea 0x21c0078005001a 0x16e628e808f011a))))))) (q (q (q (q (q (q (w 0x209419c8b050f59 0x14a429085b91036 0xcdc29288351086 0xf6c06a808d0afe) (w 0x2564213883b01fe 0x3400b823b03aa 0x16e6410800f000a 0x26e4416c0dd1051)) (q (w 0xf6c06a851d0b72 0x2564213883b0a4a 0x14006801703aa 0x1c5c42145b9801e) (w 0x345b788290a4e 0x217e28e800f000a 0x225641d8d850475 0x16e436e84b31059))) (q (q (w 0x354292885f112a 0x1474213883b07b6 0x2564002800d002e 0x2a621edc00f03aa) (w 0x7544ac83db01ba 0x187441f4427801e 0x2e346a383d5171e 0x1a042fc884108ba)) (q (w 0x6a4361847d17fa 0xd14330858b098e 0xbcc14285611b02 0x8ec6c280ff058a) (w 0x15fc28489fe8a4b 0x10c02087590c22 0x12ec34886f7011a 0x23c0468427134e)))) (q (q (q (w 0x8ec6c28337010e 0x25641ed8525101a 0x14006801703aa 0x36c61545b9801e) (w 0x314754883f0cc3 0xf142b1855b1066 0x10c01e893b098e 0xbcc10d8d85050a)) (q (w 0x31611d80ff058a 0x4bc099801b0eed 0x29941a381a90faa 0x68c2c647d5906a) (w 0x31423f87d5030e 0x14942dc80570436 0xb146c282f3050a 0xf6c002800d002e))) (q (q (w 0x7544ac823b01fe 0x23421389a7001e 0x210a062c087011e 0x8ec19c8a8d1042) (w 0xdcc13e8794884f 0x27c21382f51c36 0x16342c8801b0ab6 0x6ac49b812f0266)) (q (w 0x5c41a80ff018a 0x7544ac8005001a 0x3161ed823b001e 0x20bc17ac3231035) (w 0x13542ac858d0356 0x10c01f80c51076 0x2564002800d002e 0x3161ed800f03aa))))) (q (q (q (q (w 0x1c1438b872b1085 0x3161ed83c1018a 0x108c1d48eb71035 0x3c002800d0e36) (w 0xbca0eac6e30da2 0xfbc36580570bf2 0x15846c08681098e 0x1c7c0ea884517fa)) (q (w 0x10437086d90e0a 0x351a0eac23b01fe 0x17e434088410c4e 0x1b2c36182f317fa) (w 0x3fc2b08d81098e 0x1b4c5ce43738476 0x351c1f7857f07ea 0x1bdc04680410eb2))) (q (q (w 0x31442083a98d22 0x9c2eb43c1866e 0x6a45d543db946e 0x5fc00d8ade87df) (w 0x744af43f59766 0x4c2211c23b0036 0xfd45b1842301b6 0x12ec1e0821b07de)) (q (w 0x7541b9880d07a6 0x140068017018a 0xa1423f8475001e 0x1b2c55380ff05e6) (w 0x6ac1a343c18476 0x20d414287990fae 0x4cc00d804c868f 0x1e4c3c28347025e)))) (q (q (q (w 0x3121fac285106a 0x10c460b43a98752 0xebc41f8a2f0bae 0x1d6436784b70722) (w 0x11d441a8c4f0d02 0x12da213c51d0d8e 0x310437984d5875e 0xea402b821b084e)) (q (w 0x6c04f85910a3a 0xfd40d4812f0266 0xf042ac8563097a 0x1b2c55382f3066e) (w 0xf4c07f84bb08ea 0x3140ea8373101a 0x3c002800d002e 0x17d455e43a98476))) (q (q (w 0x2af411d43c18476 0x198c232839887eb 0x164428e8ac1096e 0x26241ff81a9013e) (w 0xfd414284230c5a 0xf441a86f3075e 0x131c2b183d30086 0x1400680170752)) (q (w 0x31425d84f909ea 0x3c4ac823b01fe 0x1d4c35687588733 0xfd43678bbe87eb) (w 0x109e021803d07fe 0x193c3928e511085 0x109c1c884a90bae 0x27c2c8851d0c5e)))))) (q (q (q (q (q (w 0xb9c4c486cd0352 0xf4c11d8835050a 0x282204fc5b7066e 0xa245b187d51892) (w 0x261c16582cd181a 0x20fc211809f05e6 0x203441a83c10732 0x156449d81d506e6)) (q (w 0x13d41d484c70ac6 0x3fc06284bb09f2 0x3400b823b12b2 0x1ee204fc00f000a) (w 0xcdc04f88410dee 0x15640ea8373101a 0x13e427a83a9098e 0x256407f80c50976))) (q (q (w 0x1400680170476 0x8ec4ac8d85001e 0x287c553409f801e 0xd1c17941d58476) (w 0x8ec07f81d5143e 0x210c2c481a90ac6 0x206c0d5882f0662 0x4cc002800d001e)) (q (w 0x3fc1d484c7013e 0x12ec27c837309ea 0x8ec00b8959018a 0x312c0078005001a) (w 0x32845b1409f8476 0x6a409880db01ae 0xbc417982850346 0x3400b89590476)))) (q (q (q (w 0x258a0d1c00f000a 0x256411d81a3025a 0x49c4b141a3801e 0x8ec00789590346) (w 0x6a615e824c8347 0x1d7441f82b51af1 0x1c2429487ff0fd6 0x392c394872f161a)) (q (w 0x20d40078005001a 0x7566eb8041007a 0x156440686f909b9 0xfc006858d15de) (w 0xb2e021800f000a 0x7543928ad90f59 0x206c19588430596 0x20cc679898105b6))) (q (q (w 0x5c41a848309c2 0x25640628005001a 0x68c04f883b001e 0x20a461f823a813f) (w 0x140068959013e 0x27e11d82c5001e 0xf1442086f7186d 0x16ec287883f1566)) (q (w 0xce440d83271056 0x24dc16e82db08a2 0x10441a88250162 0x1400680170086) (w 0x20ec2778833001e 0xb14062809f09c6 0xc540d440438476 0x10c04f8041007a))))) (q (q (q (q (w 0x8ec16282db03ea 0x257c0fa81a88087 0xf401f814b01aa 0x27c11d81c30082) (w 0x3c40d809f062a 0x143a020c005001a 0xb6c61784510672 0xccc41582dd1c9a)) (q (w 0x10c4148835058a 0x140068017104a 0x3440d823b001e 0x27e020800f000a) (w 0xb1416e8e0b05b5 0x340028825106a 0x17ba062c23b001e 0x68e02188290a4e))) (q (q (w 0x1400680c5002d 0x68c00b40c5801e 0x68e0078005001a 0x320c4cc83691785) (w 0x2a4c3978709085e 0xce419d81a317ee 0x8ec41a8825018a 0x20a404f88430a4e)) (q (w 0x1400680170086 0x2812020c041001e 0xdba01ec03d007e 0x13b401e403f82fa) (w 0x3400782f4807b 0x269a021c82f000a 0x14bc08f8827007a 0x23404388351086)))) (q (q (q (w 0x8ec41582e5011e 0x8c40683270656 0xb7416d860101aa 0x10416280430fa6) (w 0x20d40078005001a 0xaf459240058476 0x3e2f88702801b 0x15a01ec61d00ad)) (q (w 0x17c41e74041927e 0x21e2f8869c8087 0x15a046c5f107a1 0x171c02b408f8b82) (w 0x3163488056813f 0x15a0d1c60700ad 0x182402b41a98c1a 0x8ee305805683ab))) (q (q (w 0x8c2165c61100ad 0x17c441842318be2 0xbd6311805685cf 0x15a1a3c61f00ad) (w 0x189402b43738dfe 0xea62f888848733 0x15a1e0c6fd00ad 0x181402b43cf8dee)) (q (w 0x8b6116805687a3 0x15a211c5c900ad 0x1a5c02b44278d16 0x12a6349805688cb) (w 0x15a1e5c3cb00ad 0x89c02b422f845e 0x8ae1158056844f 0x15a25ec9d900ad)))))))) (q (q (q (q (q (q (q (w 0x296c02b44f594e2 0x156e56380568a4b 0x15a2dcca4500ad 0x1a6c02b45c19616) (w 0x17265b980568b8f 0x15a2facbeb00ad 0x2f9402b46019636 0x181e5d080568c0b)) (q (w 0x15a304caeb00ad 0x278c02b460b995a 0x184665b80568c1b 0x15a30ec9dd00ad) (w 0x32cc02b461f9506 0x189665a80568c47 0x15a313cb5f00ad 0x2d4c02b468b957e))) (q (q (w 0x1a4e4e280568d23 0x15a34bcc3700ad 0x241c02b469b95ae 0x1bde4c880568d3b) (w 0x15a37eca6f00ad 0x16402b46ff9836 0x1c0e633805680b3 0x15a38fca5700ad)) (q (w 0x37b402b43e987d2 0x1eb66e480568f33 0x15a3dcc9eb00ad 0x384402b47d39622) (w 0x1f5e4bc80568fab 0x15a410c94b00ad 0x2d9402b48279c5a 0x2d605a80569057)))) (q (q (q (w 0x15a416cde700ad 0x38ac02b482f92ca 0x20ce71a80569063 0x15a41ace5f00ad) (w 0x188402b443b8876 0x20ee6a580568c43 0x15a41fca9b00ad 0x34e402b4837906e)) (q (w 0x17362e680569083 0x15a41ec83d00ad 0x333c02b484394a2 0x217e6138056908b) (w 0x1b2442cbcd00ad 0x334c02b406d8be2 0x22b666f8056912b 0x15a461ca3f00ad))) (q (q (w 0x2d5402b48dd9ba6 0x23f6660805691cf 0x15a483cdb500ad 0x17c40f840579aaa) (w 0x17c62f8895c83e3 0x1fb2487c70715b1 0x28c439586571832 0x1ffc199886b0e0e)) (q (w 0x150c46480d51aee 0x16dc2fd86831036 0xc41487d9078a 0x2466002861b0b0a) (w 0xe641b9822d0351 0x18bc2378ca49243 0x36fc2568348924f 0xe3c16e82c51072))))) (q (q (q (q (w 0x150c38e80d5071a 0x213c0018829000a 0x24821a4c80d1036 0x23643fd88151232) (w 0xb8c00b81f509d6 0x36e446480d51b52 0x193c57788390a3a 0x107c1c58a311b26)) (q (w 0x104c3ec8389083a 0x140018829071e 0x232424d80168827 0x208c577851d198a) (w 0x20a43ec83890826 0x104e002886b0006 0x1bcc40a89d70a3d 0xc414886b0826))) (q (q (w 0x1964644441389b6 0x1c2c32788d9102a 0x1cbc06d81f50e12 0x2b8c5578dd70e56) (w 0x23246df851d1072 0xe341c787d90712 0x21ac40680031052 0x322224dc00509b6)) (q (w 0x1cbc16d86610e16 0x375c66c8a1f0e56 0xd2400b44ad99c6 0x4943ec80d51b52) (w 0xe5432b8c7c8693 0x13ac3fd861b0fda 0xe2425887d9002e 0x2324379881519c6)))) (q (q (q (w 0x20a428e84130692 0x1f6468880050006 0x1bcc40a8de119c6 0x147420983491192) (w 0x146eb80031052 0xae42cd86ba8a3f 0xf14062860b0e9e 0x1d8441187fb1832)) (q (w 0x5c327880509d6 0x147c38585210e52 0x1bcc40a8cd90ffe 0x232425886cf0da2) (w 0xe2c209880d0692 0x147400188290712 0x1bcc24d4349800a 0x2b8c06a84ad102a))) (q (q (w 0xc41487d90826 0x136c43543498692 0x33bc46443498692 0x123c20f881b1bca) (w 0x13842694413800a 0x126e1db8d88883f 0x331226dc2270475 0x263228fc6f10a82)) (q (w 0x140494661800a 0xea600283a88127 0x250a48cc0051349 0x1415c492d800a) (w 0x24be00289ba8573 0x259a49cc00513e1 0x144fb493b800a 0x24fe00289c0927b)))))) (q (q (q (q (q (w 0x2ada2cfc0050b3d 0x141c64943800a 0x252e00289ca871b 0xe3a20ec0050839) (w 0x141c4438f800a 0x232e00288ca8713 0x233a4acc00514e9 0x145dd48cf800a)) (q (w 0x25960028a4a92bb 0x189a4b3c0051871 0x140db4627800a 0x25b60028d02836f) (w 0x1c0a185c0050615 0x1438f4703800a 0x1f5600287d48e3f 0x2ce24bcc0051c3d))) (q (q (w 0x144184987800a 0x232600288c89063 0x3802059c0050165 0x1467b498d800a) (w 0x26560028a789323 0x3a024d2c0051cf9 0x1457e49a7800a 0x26ee0028c34935b)) (q (w 0x2e9a4e0c00517ad 0x146de49c5800a 0x27660028dfa9397 0x385a4eec00519e1) (w 0x146e549e3800a 0x27c60028a0c93d7 0x166226bc00509ad 0x145584599800a)))) (q (q (q (w 0x28160028d7e93ef 0x396a504c0051bfd 0x1409e4a0d800a 0x160028a68827b) (w 0x283e24183c10dd9 0x168a516c475096d 0x9841114a3f8576 0xfc228422385aa)) (q (w 0x9860888092807f 0xc4c41f44519746 0x292e16a8d64948b 0x1984528c1110605) (w 0x2d621bec31506fa 0xd4c5024a578622 0x296e2cf8386940b 0x29a646e805b0b3d))) (q (q (w 0x2d606280b507d1 0x29be3a88e0f1275 0x29ba538ce9510ed 0x22a253ac0c50732) (w 0x29d253cc2c51cc2 0x1bec6904a75879e 0x26bc0218cda9507 0x2ac64bc81529537)) (q (w 0x25e405480af0b45 0xc2c1a7859f13ea 0x2a618a822514f6 0x24ba185c4ef1395) (w 0x1bac4bc81cd069e 0x16c0a9434f8dba 0x199421386b69397 0x29ee1cc8769057a))))) (q (q (q (q (w 0x8b43cc84870df9 0xe6411d46fd86e6 0x1d3a55dc5f9156f 0x1d6c05a4abf818a) (w 0xf2c08740b58e22 0x2b5e04786ec958f 0x2b7e1e780c50ea1 0xebc6058997096d)) (q (w 0x15345604ae58de6 0x2bae6ec8dd50cde 0x1f3257ec32310ed 0x2bbc51884ff0862) (w 0x1c1c5678745193a 0xf404788949617 0x2c461bf891e961b 0x2c2a58bc2c5161a))) (q (q (w 0x2c5c49287070e76 0x283239dc21714e2 0xc545644a0d83ea 0x1a5421c8dd89593) (w 0x279634a89e50d32 0x2ed42be83f100d9 0x282404986e30e32 0x1be449c89e50df2)) (q (w 0x1b546b8406d8ec6 0xeac1f68dd909b2 0x13f4016806307ee 0x193c74d8d4d0bd2) (w 0x25403689251462 0x3dc5568915073a 0x94418a885b1b0a 0x23d415e862b049e)))) (q (q (q (w 0x247c10d821701ea 0xbc44e3873b0b76 0x3812036ca71058a 0x1b445f836f02fa) (w 0xbc455781f503fa 0x1b6162889111ea 0x2c4207bc5c5071d 0x37521d5c891058a)) (q (w 0x292c1e683ed97c2 0x29642928d710bd6 0x7f408f890b0de6 0x23d43048aaf03ea) (w 0xfc6047862b14e2 0x47c30f86f31215 0x1ca40fa81fd0c9e 0xfc44928707155e))) (q (q (w 0xeac4488a7111ea 0x120c07284b487e3 0x824108808d1296 0x1bcc03089a51cf2) (w 0x25346ee43f7875e 0x70c1c344d98de6 0x23d4085473b862a 0x37524a6c2c514e2)) (q (w 0x35437c84b50a16 0x35c457782dd124a 0x2abc26c81f50a3a 0x120c27183f70086) (w 0x1bcc31582c514e2 0x2696144868889b3 0xb744f2cab30f3d 0xf1455781fd03ee))))))) (q (q (w 0x24540468e7911c6 0x242c162812509b2 0x14ec57544d9929a 0x3546b88ae510ee) (w 0x238c55782dd03ea 0x216c37982c512fe 0x249429788bf0ec6 0x18ac1728a710e46)) (w 0x136442d894d1216 0x282644883ab07e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,7933005281335430275225),(5,128657491853445),(6,1153051262348558529),(7,1144050109400924263),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(15,1144037464883069055),(16,81002014753200038947930128),(30,15638241382),(31,23576451838468267098431509),(32,828762948562387046),(33,13423403111),(39,65289853400915678338359429),(40,7231902881003271716997),(43,855785096552431718),(44,7969961826475842773094),(49,900803498022609028),(50,1783494177620344877),(54,1008900880973938743),(66,1824000733125787664),(67,1144045712696524903),(70,14362927207),(71,15369789542),(73,11678236816),(79,15772442726),(84,9076843025493803688089),(85,65289927187904619238072468),(88,139653010686105),(89,74357387487973486938742937),(90,1148557008570155110),(98,17114718310),(100,1126004371856990355),(121,604183655912936430039031128212),(123,125909316288644),(125,391843406231576596),(131,84023517550922875531362322),(133,562996687900393517),(135,9076770979995400216723),(141,314474552452552298937314820141),(142,819742003801809042),(143,562996687900352516),(144,121504424173632),(145,1004420376862843026),(158,977387234293719193),(159,77380661420835825108852808),(161,8560081975006121369749),(162,13422362668),(164,9003002018649833939091),(171,1026937271796375576),(172,7748456757111532191891),(174,1044931881580167207),(177,631421661802861105479381516445),(180,9076798002144061595846),(182,619035913221158128988615590034),(183,55314001523069623699431497),(189,633895425966095133300089233584),(191,34636696854536),(192,391858251786084374),(197,1153061707440644309),(198,74355727132375418508853392),(199,7822320263809011974215),(209,9076870068534930620518),(212,9076843043636752203878),(215,23576414872910430543740944),(216,218256078159876),(217,29017097651082266016989200),(219,77380661164109204395786397),(227,9335115478367811158212),(234,9076870068534930358374),(245,128654404575399),(247,55314001523069623900758089),(248,125359560679527),(266,70126110081705203691749508),(268,262472608100391528860559532077),(273,124256559333539),(275,11208515686),(277,11745419366),(278,12282290278),(279,100616522457190),(280,819750800901554279),(285,1071984267951915110),(287,65288156192370657375739954),(300,90066744655911273919430668),(302,1351735),(304,824254399589310608),(311,122606016749714),(313,101167352111254),(327,118208037331091),(330,6789226074625692434568),(340,9445881513402212671661),(345,1044936280230731909),(348,11879686302),(357,9076870065234516426854),(371,100067035111527),(374,604186074354943536047022768328),(378,15638012006),(382,314468205850267247214774861862),(384,57181383196717),(385,855785096552431766),(389,8449626716386238865554),(419,128108474212454),(420,729663412841750553),(423,950365636529496217),(441,16577388646),(446,9482495749231985606809),(447,6778404909),(452,108312768168068),(453,109412279795844),(454,116009349562500),(455,124805442584708),(460,1908838),(462,224852409729028),(463,954846692409614360),(465,17046683772),(468,9408884418821112406119),(469,1026943871886295095),(470,5172633493307874108342654270357656),(478,954875284611965060),(479,1026932878649892996),(480,16577650790),(483,179226167279687),(484,179227241021511),(485,118210990497894),(486,14362935495),(487,17114783846),(488,131407277514854),(492,16980295766),(493,3984965150914137309189),(500,1148557008570073190),(502,5172618634400957297853993127026866),(503,436900842579345425),(504,1008900881376870455),(505,5192901044608739778142383453372564),(506,9408965512753544044734),(507,70126147119328882098118759),(519,1824016129241759820),(520,1107986675685179536),(521,73752334039135041998585980),(524,83019436843078),(525,7932955736791659724953),(526,120407396073604),(527,74357129229059453252870342),(529,15235047526),(531,16040943718),(537,80999801004296306214174724),(539,8560284664479895593158),(540,1153052362061488304),(541,633901773896676367115816075366),(543,116561655931021),(547,572010484829167638),(552,55617339994316576826458245),(553,463922444504809545),(554,224852409786389),(555,633901773232526024268838346928),(558,274854729019146898384798203934),(560,29319845709387882234544132),(561,1513262256791060496),(562,140203773485158),(564,2877912777172151681040),(569,1008921229187940496),(572,52232909922324),(573,5704810515),(576,14942268070955837972498),(582,9224371956933029175443),(585,9408965512753543913662),(587,3984965149814021595204),(588,76775201828336747751743524),(589,71334482607099954548801669),(590,1062977069368344687),(596,16040452198),(598,563005484933169177),(600,990910679573102740),(604,46731391868936),(606,7969961829224621981798),(608,31435871780660140518457367),(614,122610110759111),(618,73752924596187168736092308),(619,69218862436267560658968708),(620,69219268003389916410470445),(621,1071984267951890534),(634,1031442525658071142),(637,17282012708762353449429917008943792132),(645,9076793500193768792262),(646,16912449580),(647,240183944073130178505932521490),(649,74357940935343790536409266),(655,1139534415213011140),(658,1031441426146426982),(663,77078318979195458072092697),(681,12953501750),(683,1099004218328064201),(685,1148545463496523878),(690,572010485164548127),(694,3020103685),(695,12913288357932669026334),(696,12913288357382577635358),(703,1008928926708973726),(704,1144037465621479582),(705,1144036915530088606),(707,378330407856414724),(716,1148541614467653825),(719,106115691372688),(721,7674638256168789745804),(732,1103509465343647846),(733,6778445869),(736,9445881498006969516134),(739,1148545463496335462),(740,1148547113166618726),(741,129203757678755),(742,855784546460942438),(745,1148541614467653792),(756,1062977070777794724),(759,68725651447876),(760,1144045712696664167),(762,1071984266945257574),(768,9408902454660233035878),(770,9003074083389892231270),(771,9003074083390160969830),(772,140203102093414),(773,1153061709117907046),(774,8560113499103262998630),(775,4161200150),(776,139103590449254),(779,3800484189480675581997),(782,140204712640614),(783,1099008066819752038),(784,139103590260838),(785,1108014716520022118),(786,129207046316134),(787,7969817682696907849830),(796,140200082071702),(797,549500184615862322),(802,1067482317055213722),(804,9408965507256858460330),(805,9297983254902872915992),(816,12953460894),(821,1067479020399337619),(828,9445881522747860492493),(834,108308875485229),(835,1648378493627318318),(836,1648386740300103726),(837,9445881511200907837542),(840,8781695138458540515430),(841,9076829499850306502758),(843,1108011415703437414),(844,9445881518899972260015),(845,11611168870),(846,15772000358),(891,4990076946455864889185779764576358),(894,75566313294067970375811174),(895,1103500119696138342),(897,1031424930250670182),(911,1148541614467260518),(920,118210252169369),(922,9408974501257744490521),(925,9445602264932790018201),(927,17047724158),(933,83023127379993),(938,1153061708313116862),(939,463918595878494230),(942,218259836411922),(951,3689546993468761587716),(952,1751958535203831884),(953,216056316706820),(954,139101643276332),(955,218255339962372),(956,100065961246871),(957,220454363217924),(958,1806001730732277836),(959,1783468336479453200),(960,1153052362061652113),(961,1842015131635269648),(964,3252489),(965,3350793),(966,23576857594766549365923844),(967,3219725),(969,1751943139087859728),(970,1765453937969971216),(971,14499546213186808733714),(972,9224403478281526370406),(973,3187055),(974,14832083052),(975,3099206139966084235268),(976,1324114368627269669),(977,3350805),(979,3252503),(981,3350807),(982,9445881513400602271846),(983,633896635297553904786826084390),(984,454914145604149284),(985,5704622085),(986,9003069581441411424420),(987,3252517),(988,9003074085041038983270),(990,3252519),(991,980486897386778786308576092185),(993,3350823),(994,3219755),(995,218258762735634),(996,68725651382317),(998,4095654622005155168302),(1000,3350833),(1001,1153061708111528038),(1002,828762947354427494),(1003,134155787935846),(1004,89070240825423),(1006,3252549),(1009,3252551),(1010,23576082831523700841586704),(1011,32947139744651717431099436),(1012,130300651741276),(1013,1783483732595425356),(1014,32040076413534074370113612),(1015,3219805),(1016,1837526928123871308),(1019,4058752127208773902383),(1020,1769972933713313868),(1021,900808995714924616),(1023,774708206148550700),(1026,9408947486809692741830),(1030,1144003375592931454),(1033,14610312257018176045100),(1034,1026909785281298532),(1037,89070912028804),(1040,1153052362329661542),(1041,963859390498111574),(1042,864780198695960640),(1043,9445881494157000843366),(1044,954852191243370580),(1045,1148547663123554406),(1046,1031425482019987558),(1047,1108016365586137190),(1048,869295345275969638),(1049,76473634987717076188545126),(1050,8449433028613221974118),(1051,1130534360635875430),(1052,819744202422255670),(1053,125907370434662),(1054,574464024742419781414476505113),(1055,855785096552530022),(1056,1108016365787439206),(1057,1108014716520284262),(1058,824255499100815462),(1063,729666712316706840),(1066,9003002018100078125111),(1071,626472017155196422292625195110),(1077,1134996176338190460),(1080,128657491853468),(1085,423386199231733779),(1090,140201021595750),(1093,53332622581777),(1098,1148545463496261734),(1102,69825297104916),(1105,1139539363417522260),(1110,140202900504678),(1113,20771398479256600583530397227857100804),(1116,1135035763789889620),(1121,140202900643942),(1124,73752592523240602864861316),(1125,990909028023566468),(1126,1053962173800874068),(1127,120407396147332),(1128,990909029164671124),(1129,1130522268021194876),(1130,117108659921043),(1131,959351393092796563),(1132,8707894651364685938852),(1134,855785096552513638),(1139,9408938485107660308582),(1143,8449599696438547783828),(1145,130307496837164),(1147,1148538865957134493),(1149,74355727132375418844422291),(1150,140202900766822),(1151,35737819275309),(1153,1031445275377049801),(1155,1153061708849668198),(1159,4686035998007196229657),(1164,69219378967641615043338372),(1168,124258102992998),(1169,4649079464410648657936),(1171,110514207752337),(1174,123706736386201),(1175,9076653868811560362128),(1177,8449599696438547857609),(1178,423386197889835030),(1179,436896996973273119),(1180,140200686117008),(1181,17114325136),(1182,140200551833744),(1183,12819243169),(1184,900820541996081253),(1185,8191327264458147430550),(1186,486445391383437357),(1187,139103590686939),(1188,15906611325),(1189,70125667436400930001584260),(1190,1008859098793828397),(1191,8560230599291517042833),(1192,11878801470),(1193,7674638256168252833925),(1194,15905824890),(1195,32039854985043495507607556),(1196,14698307716),(1197,13422788680),(1198,75566940622974765004636292),(1199,3691282452),(1200,53330676531225),(1201,450580),(1202,1450142),(1203,1058471818124632210),(1204,1148527868960636979),(1205,1044950024864448657),(1206,64986884076261718724296848),(1207,9224480056518695936147),(1208,26642636804),(1209,9445881521099733975223),(1210,1153061709118423223),(1211,1044936279761035409),(1212,106114550341785),(1213,108311895253074),(1214,130306959974522),(1215,77380660758732454326886425),(1216,1351730),(1217,109964115378220),(1218,1099008066820260004),(1219,77076953929147253691629712),(1220,23576710020813959689478148),(1221,1153027620230914201),(1222,905324692453490846),(1223,9076770979996407218326),(1224,905324691849511070),(1225,1139534415213011092),(1226,4746650890291373614996738452693138),(1227,8560320693827207323812),(1228,32039854985043496313012240),(1229,53331616079897),(1230,1153052362061512897),(1231,128106527227976),(1232,1153052362330144961),(1233,7859114700806403817619),(1234,1648386740300103743),(1235,73752592536779443454361757),(1236,9003033546046450606276),(1237,56631627382820),(1238,619044377583661507287331520658),(1239,968391031363395737),(1240,11878793260),(1241,463924643527991334),(1242,8707908161613006905520),(1243,563006585048735789),(1244,9003002020299303198868),(1245,70126147132839679772483746),(1246,1044941228704391304),(1247,106115154436246),(1248,604184865318371370241138860178),(1249,855785096552407190),(1250,9445881521099733450896),(1251,4161200166),(1252,73753035317191152720199813),(1253,7969822190145161576593),(1254,1107986675685154966),(1255,8560081979953923776648),(1256,8560320698775009566884),(1257,68725986992148),(1258,954853841182040210),(1259,69827377799213),(1260,108312969625746),(1261,140200014856346),(1262,9408744802284324929702),(1263,9445881522748867313884),(1264,2147688453),(1265,95668317429913),(1266,26297235944893234978922500),(1267,139103590695076),(1268,16912474191),(1269,1053962173867958469),(1270,8560320675683251806344),(1271,125906430828680),(1272,1144009973669503121),(1273,1107991623554752662),(1274,1044936280432205960),(1275,8560320691627378376857),(1276,1765480330611736622),(1277,3691356195),(1278,77380661150598405110907034),(1279,1022438076189417620),(1280,572024229395619902),(1281,16845357180),(1282,140200686051481),(1283,1139528917520195737),(1284,8264916033433462562871),(1285,3689546994568474542084),(1286,1031441426146336805),(1287,75566866754954021261688934),(1288,2415992837),(1289,67102393575606632236425369),(1290,9408708773487305965718),(1291,26642513924),(1292,959367336481202323),(1293,73752592523266994365243539),(1294,8707908163813708046537),(1295,8389361715),(1296,1153061707910348975),(1297,69825297104947),(1298,696325),(1299,5704810521),(1300,468414498119122961),(1301,51682885672982),(1302,9003002016999425605715),(1303,499958389490360388),(1304,8523849836),(1305,968374535735902355),(1306,25691666068309712209895445),(1307,59380540940324),(1308,1153027620230865041),(1309,1153051260469248145),(1310,77078245349868794726113470),(1311,7674714817362455044236),(1312,8560248627436069265541),(1313,8449581680390569140357),(1314,855784546460967014),(1315,9003074086690306465988),(1316,1099007517265797316),(1318,125357748953229),(1319,74357018553099709329178777),(1320,7010591510957521100953),(1321,1148557008972873936),(1322,1153060609606852828),(1323,9408708772937080242329),(1324,1044961022799683717),(1325,77378373727311667630702736),(1326,1139531116543770772),(1327,73752924596188818204934349),(1328,1130529415317069972),(1329,100616925110425),(1330,38084041298201331548536848),(1331,38084041293692784118841360),(1332,58337460022480481895391334),(1333,311998672410798453244628934681),(1334,563009334029361188),(1335,77380661420849021799203048),(1336,15033401440),(1337,1139494275386892312),(1338,1153061709118537830),(1339,73753035317191153861034117),(1340,9408848402116170743859),(1341,139103993077862),(1342,55617081703874596701413527),(1343,5192923331760982463072209833967816),(1344,46734747664409),(1345,140754603065527),(1346,108308070047764),(1347,15089873544343584096289),(1348,9003002018649834406021),(1349,8191327264456065925175),(1350,2535541388632694724605089060954128),(1351,9335106465116410019864),(1352,7969961814379738636420),(1353,8389353557),(1354,50583374045252),(1355,968375087236694163),(1356,50583374045204),(1357,968391030155190375),(1358,9076856556085908750514),(1359,571991241227903023),(1360,9003002017000365522994),(1361,60480052568134),(1362,463926292795432998),(1363,391847256133091353),(1364,6174711828),(1365,563003285439807508),(1367,450596),(1368,65289115531160426537730184),(1369,47833453600787),(1370,31133492715770148257153028),(1371,130855172620390),(1372,9076653868811560337545),(1373,8781541983078880698407),(1374,3691298838),(1375,9445881521099733975142),(1376,584376917811004681323682136212),(1377,74355727132375418844512392),(1378,26642587673),(1379,74356907868123967842836582),(1380,8560194579841018019993),(1381,529870376669163829950157144080),(1382,213857293451268),(1383,69827377741886),(1384,53332421566534),(1385,8560194574893215694993),(1386,110513267982481),(1387,75566940623002805772632166),(1388,4612235510913475911705),(1389,131403183644834),(1390,1144045712361414830),(1391,1153061709118160998),(1392,9445732870418139185206),(1393,8389361684),(1394,70126147137343280607690900),(1395,9076653869361651925167),(1396,1153027620231119008),(1397,4746650891500373221557974242328672),(1398,139104127500332),(1399,8523849820),(1400,9445795942809531424944),(1401,8389361700),(1402,47834460635158),(1403,68726255484973),(1404,247725469846380563),(1405,959367336682528915),(1406,15033966688),(1407,17047232638),(1408,129757741613220),(1409,129757741613093),(1410,2535541388027789142480701461217325),(1411,17046683692),(1412,14361993295),(1414,140203101831270),(1415,3210102802482041643047),(1417,127558718357677),(1418,29017097570010325697363984),(1420,3579091739247999885385),(1422,94568536604716),(1423,38387305910397901178519568),(1424,1417280),(1425,35738289037351),(1426,1153051262348558512),(1427,869278850789572753),(1428,125908377215149),(1429,1153061708850094270),(1431,7969898764533436194964),(1432,8191327264457341984921),(1433,1148519072331612326),(1434,9445881518899032973502),(1435,9445881484811621900447),(1437,36724304899071363174228330999664812177),(1438,9076766462650938220691),(1439,69827377856604),(1440,59380608049188),(1441,52230963519519),(1442,3837377677628564643910),(1443,572025879401341013),(1444,1076417492459208742),(1446,140203706269879),(1447,423386199232012313),(1448,423386199433338905),(1451,495453140528439334),(1452,9408708773487305949344),(1453,119687567279481713177509904),(1454,999920078253867162),(1456,8375812720143709257879),(1459,12913288357932669026327),(1460,519994362848713737483528077444),(1462,140204712960220),(1463,1130524467246309524),(1464,117659959255191),(1466,604184865318429938479321612420),(1467,9445881521099733712991),(1468,1044936279761125521),(1469,1053962173263740972),(1471,5704663065),(1472,1053962173263904832),(1473,1062975419631042693),(1474,15905841277),(1475,16980115520),(1476,139648513851436),(1477,463926291855884326),(1478,3763460089245669244944),(1480,1053962173263822902),(1481,8560320675683251912867),(1482,14610384314612012662860),(1484,14610393306415957008400),(1485,1044931881579372553),(1487,75318694191124),(1489,6789185531782209126533),(1490,8523825231),(1492,25993897523213369436422148),(1494,37782842955549642515038212),(1495,141304223744064),(1496,141304223498319),(1497,34636696854548),(1498,77078282319927483605622948),(1499,46734747738132),(1500,6510207008),(1502,999917878961954963),(1504,10133946423),(1506,53330676416537),(1507,9076653869361651925015),(1508,139104126992484),(1509,139104126533676),(1511,4989943235330579381100619007582306),(1512,604185469892033728732838142157),(1513,105563652882476),(1514,1135035763589218428),(1516,35737819144217),(1517,73752924587170621149184163),(1518,14610172622886114959385),(1519,9445881521098123100343),(1521,425883413369146834369548369936),(1523,6510313551),(1524,1157550457016320096),(1526,1153061708850094302),(1529,572025878998425662),(1530,4949472510447811757483962417119432),(1531,68727664812117),(1532,1062977070777917636),(1533,8560190076241860485272),(1534,572024230268117079),(1535,5192928283521803164900276073914438),(1536,572024229194113079),(1537,572025878461554743),(1538,1022435876964696212),(1540,604185469781294710348062105748),(1541,70126147119328882098208916),(1542,216057726263300),(1543,215425142586392244015402713092),(1544,32040113316027771239383056),(1545,1153047412648313005),(1546,1153060608667246805),(1547,32039744327098153717481476),(1548,51133398310982),(1550,1135028615890567264),(1551,604183656060523895077528502472),(1554,8560302678878136598664),(1556,69823350890518),(1558,69825498456095),(1559,53330676473887),(1560,73752334255334215747051668),(1561,140754468774108),(1565,9445777926760882086064),(1566,4058752127208774099017),(1567,5704704025),(1569,51682885394454),(1570,4685909891718998056985),(1571,9002970490153102155909),(1572,14462598670296438546457),(1573,1220663),(1574,125355869315179),(1575,4058752127208035762198),(1576,38387933023129164310626320),(1577,9003002018649968648388),(1578,1787984582302801971),(1579,468430990793498671),(1580,51682885673030),(1581,609131789255712101706524459157),(1582,29319956398876568123195408),(1584,68726725304412),(1585,218256078299140),(1586,42374132442590650273090883088098410644),(1588,563003285574426644),(1589,314468809833471633321965903888),(1590,1351829),(1591,65289410742128095838478472),(1592,6789226072975619637384),(1593,4612172464368527310916),(1594,23575750736078931868385284),(1595,38388006913699797597888530),(1596,26642513945),(1597,73752444949314399923814450),(1599,1044961021926809733),(1600,309512213530320782688998760478),(1601,262472608100391528860559532080),(1602,119688268305301608740798540),(1603,14610384323408709820494),(1605,8389402715),(1606,9113790569483148492948),(1607,1031424381300129846),(1608,391851654649405465),(1609,3800421132487614578713),(1610,14462814860124271362078),(1611,463922444504735766),(1612,900805694293991495),(1613,309514329150455567595044478992),(1614,8389484589),(1615,117658280968236),(1616,3355762723),(1619,1153052360450842800),(1621,53332622319625),(1623,252568180981081323446043262992),(1624,11953940565911115702281),(1628,11216075287318893994000),(1629,1135037413527871660),(1630,108308875485220),(1631,57181383196708),(1633,55531042054164),(1635,468430992672432175),(1636,14610258206123582955552),(1637,69827377766485),(1638,7969822189595405746312),(1640,7969817686545936883848),(1642,25390246441303525124358148),(1643,8389492787),(1644,8389435437),(1645,968391031162069145),(1646,64382716314359581811826824),(1648,68726456885293),(1649,8389484645),(1650,332154474597802044738379554713016718295192),(1651,131407411511467),(1652,16845996156),(1653,16980033590),(1654,7969822190145161576581),(1655,729669461565677652),(1657,40134322102277),(1658,8117526769666905841817),(1660,8560194574893215678617),(1661,8117540287056951681060),(1662,122605680648274),(1663,76473782494107421224206360),(1664,1148555360443310255),(1666,8560320675682781962373),(1667,1031434827935907973),(1668,572024229798092847),(1669,1787953793560887300),(1670,3837386685926659637270),(1671,9003002016999425630355),(1673,8560118009301302313093),(1674,1044936280432230533),(1675,1148519072331612335),(1676,9408803348528852304023),(1677,2072640),(1678,604183655912936430039030988932),(1679,4949487368146134812267670362366100),(1681,77380034150473625203245217),(1682,69827377872990),(1683,455617248606234082808712699969),(1684,9076626847213796245663),(1685,118760746303633),(1686,170161456337597891742990409773028202659874),(1687,119688268314313756066398286),(1688,14610384323408374276174),(1689,138550679928852),(1690,436899746289295377),(1691,999917328065290387),(1693,8560118009300698407045),(1694,8560320680631121092741),(1695,130307497607301),(1696,135252279746735),(1697,70125077064031577861980292),(1698,8449622213886928822429),(1700,1107991623554752678),(1702,1112518865903722660),(1703,619035913221158128988615532690),(1704,119688268314308807794212909),(1705,2535603289261916225449470502420524),(1707,1144042962843959422),(1708,468429893161000965),(1709,15053110669932885622814),(1710,74659729681894429093560452),(1711,463926292661215268),(1712,59380406493220),(1713,999920078253867165),(1715,130306759041148),(1717,130307497607292),(1718,68726725288013),(1719,68726255525965),(1720,1099007517265797284),(1721,10201563160),(1722,69827176415279),(1723,6778363924),(1726,8449599694786998206597),(1729,1112518865903722669),(1730,47832917008409),(1733,3099255686709012242450),(1734,1148541615004516551),(1735,995412078767349824),(1736,9335106465120168443968),(1737,572004985794387993),(1738,9076897091781962383538),(1739,463922444504834121),(1740,9076798001594171441305),(1741,59380540940333),(1742,8523472958),(1743,9445804950007443751057),(1744,130299040931876),(1745,138004078960837),(1746,12818243622),(1747,7969822190145161560209),(1748,436892049170702356),(1749,81915763957782),(1750,292751569643012113),(1751,1144053408405110880),(1752,1139532215987470420),(1757,73753182891143744343056404),(1759,1148552060566388919),(1760,1053962173263970376),(1761,8117540287063193231493),(1762,83015275585544),(1763,77077470564091997629104212),(1766,8560320691627646886052),(1767,75566940623002805772632227),(1770,1053968221517553861),(1771,204819),(1773,1053962173935091798),(1774,9003002018100078125204),(1775,604185469892033728732838142116),(1776,218259836313618),(1777,7010591510956984156304),(1778,128657693253756),(1780,140200014823574),(1781,3837341646082565283910),(1783,73752592523266994701131924),(1784,139103590686916),(1786,15053106181177134923821),(1788,9445881518898898723006),(1790,65289041744179733653012613),(1793,905319193217540233),(1795,619044377030187124733630783666),(1796,1148518522240049296),(1798,9445804952208547651729),(1801,9408663722645611774099),(1802,1053967671761666148),(1804,1053962173263577112),(1805,1769948742108233732),(1806,9408663733091710558361),(1808,8707894651364685750405),(1809,77078245480485829578776766),(1810,1148548761561784510),(1811,631424986976139913709242269847),(1812,79792941346134117385961476),(1815,116556756066369),(1816,29017724903441614231683096),(1817,8560226109437932511365),(1819,9445881521099197046974),(1820,7932928714643804045465),(1821,69218567076679453313663109),(1822,999920078253891741),(1823,1031448024021803206),(1824,7895936133009253769302),(1825,9297888682611179692156),(1826,38387896255756103330775116),(1827,83018967064646),(1828,1134992876527951957),(1829,68726725288027),(1830,696339),(1831,1062975421309165769),(1832,1148557009576886492),(1833,572010484829167686),(1834,6789181033131055235208),(1835,2072620),(1836,68726725288021),(1838,76169705891854107248599076),(1840,140202162446489),(1841,125357748199527),(1842,314473646016451012196487979058),(1843,32040260867457414976544786),(1844,8560194579841018003609),(1845,73753109104164151171391636),(1846,9261364529220120412373),(1847,6789108968389319229585),(1848,3837386685926861209608),(1850,55616233081580814252646462),(1851,8449599696438547390597),(1852,1031441426146705561),(1855,51683154124822),(1858,1992455546986249207812),(1859,828762947690160278),(1860,16980279380),(1862,9076897086833690296498),(1863,29017097655594662542688280),(1864,1008895387241717856),(1867,9335160511064476106930),(1868,29017208394613596604317712),(1869,15053106174029839581229),(1870,32946327961800136819097604),(1871,32946327961800137959948292),(1872,8449581680390435315910),(1874,38388006891177951573426221),(1875,423386199232077855),(1878,8634058127776761315525),(1879,55617339782617703566205001),(1880,55617339782617703767531593),(1884,1053968221181878363),(1886,71335257478450639304687707),(1889,109413420777604),(1890,10200907800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b419e8afd117d 0x124c2bd8aea9497 0x3546b88bb510ee 0xb1455782dd03ea) (w 0x245445f86f90de6 0x292c4928a090a5e 0x253448584d910b6 0xcdc1d5862b07e2)) (q (w 0x224439182e500da 0x6dc43b406d94e2 0x2e4c683801705a6 0xc3c3b182bd0c56) (w 0x5c0668638836f 0x24c56d8d3d13b6 0x2cdc0db8bfb1a46 0xaf43b18b591726))) (q (q (w 0x18ac03688a9061e 0x193c75e8e9a802f 0x7f4394839d1ae2 0xb8c36282c703ea) (w 0x6de3798dd705ba 0x14ec2598e2509f1 0xd74379848502c6 0x121c10489d882c7)) (q (w 0x170c54e8d710bca 0xe76379862b0cc6 0x121429d84d502c5 0x6dc06a839d15d6) (w 0x1cd437982cf10ee 0x23d437d8017117e 0x22a44488a710e46 0x5e315885b00da)))) (q (q (q (w 0x35d43df8323117d 0x1fac27f8877159e 0x2bbc5188c9d0cba 0x2b1400b89250e0e) (w 0x216c538889111ea 0x2b542cf88dc802f 0x58e116830f057a 0x224400b8cd9123d)) (q (w 0xb3c599401794e2 0x1b042ff8217036f 0x1d5a1d5ca710e52 0x29e431c891501ea) (w 0x238c18982db0d96 0x13f43c58e9a87e3 0x17a41c88dd51c52 0x35c41e283ab0c9e))) (q (q (w 0x242c54d86f3122a 0xfc40fa81fd023e 0xc4c09288f50c56 0x238c30c89b7123e) (w 0x1b4454889114e2 0x289408f43ab802e 0x29c447a84ef1216 0x7fc30a8a6c823f)) (q (w 0x2cc48f43f18cb2 0x29c4046811f07e2 0x22a437d80171122 0x542059c3ab00da) (w 0xc4c03089cd1d22 0x47e27481150df6 0x2ca002c3110009 0x1b445483ab023e))))) (q (q (q (q (w 0x1ba446140b3802e 0x5c189822d0612 0x2cc03688a90df6 0x1f5403083cc823f) (w 0x3984184c313110a 0x22a4059811f0222 0x2c2036c01700da 0x5e00b806d15fa)) (q (w 0x175c2da85b711f9 0x2ce0e68da680db 0x2b9208fc62d14ed 0x10c06243ab8c52) (w 0x22b2249c4d30eaa 0x274226ac423044e 0xdcc6a444d98c52 0x216e19e8bf28eaf))) (q (q (w 0x33e2448c2d311f5 0x43431c48a98c5e 0x5c1938876917f 0x1cbc2958bac802f) (w 0x7ec0118ce30f3e 0xfc1784877955e 0xfe1628aaf05ba 0x209a46ec313117d)) (q (w 0x102413ca3b1b42 0x29f44df404194d2 0x2362471c9790452 0x1ba41dd88d112fa) (w 0x23ee3678c8c91eb 0x242e1d784ef1231 0x1ec0bf836f0549 0x1fe0998ba900fe)))) (q (q (q (w 0xebc1da84731825 0x35423480951582 0x31dc6d4886510f2 0x258419f890f1bae) (w 0x30b428e864f053a 0x211c577886f178a 0x21fc00f8a31002e 0x1c8c3b680b110d2)) (q (w 0xa9673387e6803f 0x21343838ad917a5 0x7c46388b7002e 0x29ac5c449158162) (w 0x6ac5dc801f185e 0x7a48fc017122a 0xa843f249259712 0x9fc48f892514d6))) (q (q (w 0x6ac5dc837512c2 0x1b323f2c017122a 0x42416387a50f2e 0x18d42b081331752) (w 0x11a43f3888b013a 0x28c463b85210a52 0x2bbc19e8341121e 0x36a406d87e50e0e)) (q (w 0xdd44b0827f0006 0x24540d58bb91bae 0x30b46404109802e 0x1e5e57785210a52) (w 0x31aa3f2c853002e 0x16240d68acf193a 0x2bbc1ba85210a52 0x1f9642980170fca)))))) (q (q (q (q (q (w 0x218c3f283271091 0x2c400f89150212 0x7c0588d72803f 0x36c6318c748213) (w 0xdd41508bb91b52 0x9fc3dfc7bf0356 0x1f96616896106ea 0x7c1958327112d)) (q (w 0x7c19589310fca 0x5c08481ab1772 0x30b45dc87be8fcb 0x6ac1ba896104fe) (w 0x1f9443e8e570f7f 0x21fc00b8109003e 0x2e1c46241098fca 0x7e00f81090fcb))) (q (q (w 0x42622d85290b21 0x15c248acce31a5d 0x222c30181330986 0xa8c344807b013a) (w 0x202c3e7881d03b2 0x255c55a8ac518f2 0x14845ca877d081e 0xdd44b0827f0a52)) (q (w 0x2ee46d480db1bae 0x2b143f344c38356 0x3324256870b0856 0x130c397872b0b22) (w 0x6ac5dc837512c2 0x16440528a8c895b 0x3212261c27f0356 0x1f3e5dc8cc90a52)))) (q (q (q (w 0x202e225844f0bf5 0x120c4818d4519c9 0x38fc2758a49011a 0x232445c6f3075e) (w 0x38fc275853f18a6 0x222e379888b075e 0x23b248fc33110dd 0x3672492c0031116)) (q (w 0x24b42e9494d867a 0x174e23587611442 0x39a2496ce2f11d9 0x22dc15e89b50bc6) (w 0x2342e98905125a 0x1842358c250806 0x174e31584f107ee 0x22822f1c2bd1591))) (q (q (w 0x9540fa8313155e 0x672496c06104a2 0x2c240ad857d0226 0x56e12289f711da) (w 0x1f6445080d51c25 0x8241088aaf05c6 0xcdc0ad825303ea 0x259443789e306da)) (q (w 0x22dc496829d055a 0x56e31580610bc6 0x266c45b832310dd 0x5c0ad8853033b) (w 0x166445b415b920a 0x222c47680031612 0x24140ad85d310a6 0x249400f415b8c56))))) (q (q (q (q (w 0x916429891f116e 0x9142e985e30161 0x236c0ad873913d2 0x202c3018619042e) (w 0x2c6315844f0896 0x2c447c86151015 0x16d44c089e68163 0x2c42db88f90d92)) (q (w 0x2c43608ba482b7 0x1dcc3c3804a848b 0x2dfc72683e50046 0x201447682db05ba) (w 0x186422988f10df2 0x112c224804311b6 0x1b1c364807d089a 0x2c412289050b7e))) (q (q (w 0x180e00188ec8b33 0x1b245bf85d310a5 0x2c42db88f90b32 0xfde27783f68ba7) (w 0x18a42e988ed1116 0x2c42db88f90b32 0x16d44c084d88b33 0x2c42db88f90d92)) (q (w 0x2404293858a8ba7 0x11242e988ed02b6 0x56e2cc8017089a 0x23b437984831541) (w 0x11242c5851d0a4e 0x174e1c888f9089a 0x24042c5851d16d9 0x114c47883df0ba6)))) (q (q (q (w 0x5c0ad88db0c32 0x23e412289050b32 0x2c436486c70b6e 0x2c6226844b0892) (w 0x13140adc6c71015 0x21bc50388f0848b 0x27a45d286c3098a 0x21ba2ccc44d0896)) (q (w 0x147425885d381d6 0x113422484e30b16 0x14742e984b6900b 0x174e22684490b16) (w 0x2402445c52717cd 0x247e058888b0c22 0x23e4492c61b1689 0x247e2258449123e))) (q (q (w 0x156c23a86d30ba5 0x201447883cd098a 0xc8c45b899b10a6 0x23b41e9844b10de) (w 0x2c41cc8905123e 0x13446f445d3889a 0x23c41168885169a 0x1b2c16284c51142)) (q (w 0x2c4062844d0896 0x37546d28e24900b 0x85c450888b11da 0x198c46183cd1202) (w 0x23c30480b5161a 0x3142e9858507a6 0xf7a48fc9050162 0x174c1c8844b0892))))))) (q (q (q (q (q (q (w 0x1bcc4c0861e8ba7 0x228444582c511da 0x2d448f88c31202 0x174c30d88f9011e) (w 0x2d648285850162 0x1ce400f832513d1 0x375205ac585016a 0xaf422b8df1128e)) (q (w 0x1b2c09482de88af 0x222426284cb03fe 0x147c197885311e2 0xe441cb88ed0b32) (w 0x23e430d83e507be 0x112c2248a7b08ae 0x5c4f48399089a 0x3c216fc0b1016a))) (q (q (w 0xcac28f8993006e 0x214c08c800311da 0x23c416787310b9a 0x36743618337098a) (w 0x22dc4a688a1174a 0x112c4f48bb105be 0x2d400b80b1089a 0x1a2c6c68754806f)) (q (w 0x214a16fc761018a 0x1d8438f818b0c06 0x8ac30580928317 0xf342ad823b0dc2) (w 0xb7c49c88b70316 0x241406287610f02 0xf4c0588399006e 0x187a01bc0b5002e)))) (q (q (q (w 0x6a205ac6f3041e 0x18720c5c3c10796 0x316447641a986ba 0x4c00587d885bf) (w 0xcac437432f802a 0x147e3348a1c88af 0x7e3ad8767003d 0x5a275c4eb002d)) (q (w 0x1d9400b41cb8396 0x17363b380168b33 0x5a2a0c541002d 0x1dac00b44ed89da) (w 0x164e2c980168ba7 0x5a2a4c549002d 0x71400b41c98392 0x150e2a18016838b))) (q (q (w 0x5a301c761002d 0x151c00b45458a8a 0x14fe29f80168a8f 0x5a233c467002d) (w 0x15dc00b45978b2e 0x15d62ba80168aef 0x5a2bcc579002d 0x165400b459d8b3a)) (q (w 0x11ae23580168b2b 0x5a236c46d002d 0x11c400b45a58b4a 0x169e2d3801688e3) (w 0x5a2cdc59b002d 0x13c400b45a18b42 0x1396272801689e3 0x5a273c4e7002d))))) (q (q (q (q (w 0x74400b44df89be 0x14ce299801683a3 0x5a29ac535002d 0x15cc00b45378a6e) (w 0x6fe0df80168ae7 0x5a0dec1bd002d 0x74c00b41b98372 0x73e0e7801683a7)) (q (w 0x5a2d9c5b3002d 0x16b400b45a98b52 0x16be2d780168b5b 0x5a2d5c5ab002d) (w 0x16142bf40178b62 0x16062c285808aff 0x13e2239c58508e5 0x16142aa44f98b0a))) (q (q (w 0x13ce2c284f28aab 0x7a2c2c5850ed9 0x15046d8401f8ed2 0x19a62778dc28b63) (w 0x27c238fc62b1625 0x14ec71e47618116 0x7360e68a3e8ecb 0x2ca3b3c4e9158d)) (q (w 0x18bc2f140b3862a 0x1dae1ae89fc8bc7 0x238a020c3150081 0x10545e8476d862a) (w 0x22de1b38b208f03 0x100c20084350015 0x108c113818a91c7 0x112c22489248317)))) (q (q (q (w 0x11340ad8452923f 0x24b623586be82b7 0x916226844b0489 0x2fb20adc61902b5) (w 0x107a4a3c6f90aee 0x2c446d83c10796 0x28724a6c483006e 0x24124bec347011e)) (q (w 0x115c304899393d2 0x186c122415b82b6 0x241444288a0848b 0x91426589e901fe) (w 0x236c1e6815b11f2 0x13b427588f110a6 0x115c226844b09be 0x119c29f85a882b7))) (q (q (w 0x266e2418bf4848b 0x264a4dac03711b5 0x5ec213893f0eaa 0x16a400b8533065e) (w 0x9144da82f508d6 0x202a4e8c45702b6 0x23e44e886150b6e 0x274622b89e89017)) (q (w 0x16a45248533065d 0x91423583af0c52 0x26d440586f302b6 0x142428884ae82b7) (w 0x14fc4d48556848b 0x18a45248245065e 0x26d437984eb075e 0x27ac1fd480b82b6)))))) (q (q (q (q (q (w 0x13ac2b983cb0c4a 0x275c48249a988d6 0x115c48089650af2 0x264a444c2b51112) (w 0x236c23588890b82 0x23e40ad80370162 0xfb20adc4571016 0xfb624188e7011e)) (q (w 0x202e4e886031209 0x22265f3815b82b6 0x279e28e8cf510dd 0x22220cec19d02b5) (w 0x6760ce885313ce 0x109c4204889936a 0x121c242838d13d6 0x214a4f3c3b10dba))) (q (q (w 0x23c407380ff047e 0x85c3ec88a105e6 0x2014437869107d6 0x156c44a84d51186) (w 0x2ee4482819f018a 0x2404226844f1a4a 0xbd41d8815b08ae 0x2224058803711b6)) (q (w 0x2d8428589ea806f 0x108c04f83cb097a 0xdc37386db0162 0x31c4d6415b89c2) (w 0x12f417a8245086e 0x2c44a6809f0796 0x12bc37486e10db6 0x1b4c27086e7096a)))) (q (q (q (w 0x268a0adc03702b6 0x21bc07381610832 0x108c04f87d913d6 0x1ba4226844b0162) (w 0xec40ad88f1006e 0x23b201bc9b5033a 0x115c48080371116 0xb7a0cec80b02b7)) (q (w 0x8fe225844d006e 0x122c1c68059065d 0x17242bb84d30912 0x56c27289d1120a) (w 0xf041e584f5044e 0x20403e823f1596 0x102c20484070106 0x23b202cc9b5068e))) (q (q (w 0x16447c8037123e 0x182c382872880fb 0x17043d689650c9e 0x264c0ce84571202) (w 0x1f622b807d11b6 0x1f603e815b08d5 0x112403e892511b5 0x23e401b88ed0896)) (q (w 0x220a01bc0b100b2 0x1bb202cc8490006 0x144a03ec5170a32 0x11b41fe40818a22) (w 0x1b2417589b28107 0x2c2a584b68163 0x1c5438986e3006a 0x676116882e82b7))))) (q (q (q (q (w 0x20ec1168a970799 0x8fe23385b2844f 0x299a122c0371311 0xdc55a42df806e) (w 0xcbe01b88b285d7 0x1faa1f5c0370efd 0xdc3c943fd806e 0x21601b8084880f)) (q (w 0x1e0a204c0370f29 0xdc3f8440b806e 0x10de01b87f88833 0x1dc2224c0370ef9) (w 0xdc207444b806e 0x113601b87ec881f 0x2662227c0370fcd 0xdc5cc4457806e))) (q (q (w 0x6ce01b81b28913 0x299225ec037181d 0xdc60b44f5806e 0x144601b8c9a8a17) (w 0x1e32289c0371905 0xdc63a4517806e 0x156e01b8c868a33 0x2c522e4c0371a61)) (q (w 0xdc0d7460b806e 0x1a4601b8a86835f 0x3a3a389c03718a1 0xdc5824771806e) (w 0x86601b82188efb 0x143a234c03708d1 0xdc718450f806e 0x1e0e01b8bdc8eff)))) (q (q (q (w 0x31aa3c6c0371891 0xdc74c4793806e 0x1eb601b8ea48f2b 0x3a6a3ecc03712ad) (w 0xdc27d47e7806e 0x1fae01b8a6a89f7 0x34b23f6c0371aa5 0xdc03247f1806e)) (q (w 0x1fe601b8d5080cb 0x36a2402c0371759 0xdc487480b806e 0x21be01b8c7690a7) (w 0x42a444c0371be9 0xdc08d410b806e 0x21de01b88768237 0xa9201fc037007d))) (q (q (w 0xdc3cb42a5806e 0x222e01b8b948f2f 0x71a01bc0371229 0x26c0d941c7950a) (w 0x22563bb83ea8367 0x22861d087dd07f9 0x26a2459c3cf157d 0xf041e5841f05ea)) (q (w 0x14cc6ab441f8906 0x240c52488db8a7e 0x14cc49948ed875e 0x35c46ef48f1890a) (w 0x14542c048f98de6 0x10c4319844e9203 0x243e40c8686920b 0xb720cec3730339)))))))) (q (q (q (q (q (q (q (w 0x174416486cd017e 0x259435e49158eba 0x1d362bc874d123f 0x1d4a02fc05f04a1) (w 0x24b2492c6f90aee 0x199c466492d8c5e 0x11c435d494d8cee 0x11c42d38a5a92af)) (q (w 0x21c04584728b4f 0x264e23880169313 0x24a4ccc46b0805 0x1aea0dfc1bf03a6) (w 0x13942d441d38572 0x13962bb84d28573 0x26a61b285790ea5 0x13224d6c6950125))) (q (q (w 0xe6c2ed49b58202 0x24e43e949d18402 0x10e435e867f08e2 0x22ca300c601018a) (w 0xa5c56e49398aea 0x35b214bc5e70d6e 0x10d435a49e98fce 0x72404949f18bca)) (q (w 0x281e088814a93fb 0x1aea504c6191879 0x43441a4a1d92ca 0xb4c40647038e06) (w 0xce41b6483585a2 0x28fe2a087369477 0x36bc6194a4b8de2 0x42c1524a5b803e)))) (q (q (q (w 0x287c384842f05b6 0x2a4c39585ef0e5e 0x38c40645ef9c9a 0x6c40324a6581d2) (w 0x3934512887f1712 0x1f1a52dca5b1262 0x296a032c0651c9a 0xb8a3e3c5ef0a4e)) (q (w 0x23aa533c027004a 0x39e427f850108a6 0x1f6c48e808d0896 0x173c48983a71536) (w 0xb1c16e444b885a 0x299c2258495100a 0x564049444b885a 0x56608680e31cde))) (q (q (w 0x248a24ac43713f1 0x8b431147db850e 0x11ac20249f98732 0xdd44634a698c5e) (w 0xa1c517892294d7 0x2a942fd8a29030a 0x16dc1cb8d9715ea 0x2ebc4984a71878a)) (q (w 0x29e62a1887e94ef 0x25b22d3c5d30b4d 0x25b6380859f15ce 0x21fa4f2c3c513c9) (w 0x1c5c00f8a550a9e 0x18d43198a0894f7 0x18d459488ea8c6b 0x12b444c87090e52))))) (q (q (q (q (w 0x18d43944a7d8fd6 0x7647424a858e12 0x331c4d980231566 0x1b1436082db05ba) (w 0x11645924a87878a 0x1ca4225864f07be 0xf145428a870e56 0x29f44318e7911d6)) (q (w 0xa74172891d011a 0x2cf431589c08897 0x25843f583371132 0x2a6c37688630b8a) (w 0xb9437987010906 0x270653d893110fe 0x23ac1e28c5705bd 0x218c0d681a51cf2))) (q (q (w 0x112c53e837506da 0x112e172891d011a 0x844077870911e9 0x27044318835095a) (w 0x161443f844b1536 0x23d653d893106ce 0x1bf44168d2912c9 0x226237ec373045a)) (q (w 0xfdc59488630fd6 0x1fae309861911d6 0x24c417286fd11ea 0x18cc5e746fd94f6) (w 0x258425683370b7a 0x112c3948a9b10c6 0x161449882e50fd6 0x1b64372836714f6)))) (q (q (q (w 0x1f52225c6fd0e0a 0x24c43187eb80b6 0x34a419b829912c2 0x112c116819d107e) (w 0x112e37e86e50db2 0x23aa313c0610c4d 0xcbc43b46fd80c2 0x71427885b290ef)) (q (w 0x119c1de48f588d6 0xc3c11687569383 0x26862e989a08eaf 0x29ee0ff86591ac1) (w 0xb6c65f8c551115 0x4c253eca6d0ca2 0xfa0d9c12f0366 0x7441c34a87867a))) (q (q (w 0x1f8c4874a8d8ba6 0x1b0c38684c50792 0xf262b08a010e92 0x163a3f1c0a30b15) (w 0x1f3204bc0970132 0xf2465583e7085a 0x1a041e1823b0c26 0x17e422e858b042e)) (q (w 0xbbc14386c3098a 0x1c3449a81031446 0x1584500870f0e92 0x12c00082208133) (w 0x1e143e0842d07ce 0x101c0428caf0e26 0x1174309858b0132 0xa1c1e185f90476)))))) (q (q (q (q (q (w 0x1a0417784c5042e 0x40c361870f0e1a 0x24d450087491446 0x552000cc450ac2) (w 0x2ff204cc06109de 0x346a1e4c6c10bee 0xbf222ec001067a 0xf2426242fd8982)) (q (w 0xbca1e4c5610d8e 0xba426342f385fa 0x14c42c642e98d96 0x13063f1858c85fb) (w 0x1fa208fc211023d 0x13045c644c58a3a 0xba47298e6518b2 0xd142b084770a4e))) (q (q (w 0x17de38380010686 0x115a155c2ab12f1 0x6bc22d80ff1cfe 0x1634260858b0c66) (w 0xd1419e8561167e 0x2182389c0010686 0x162a3a4cb510a4e 0x17e417947cd87aa)) (q (w 0xd145c683c90be6 0x132c2b082e90686 0xba62b080ff07de 0x12cc4ff86cf0595) (w 0x22e4318868685e7 0x3543d0895e8793 0xf4c27c83c905e6 0x2ff434082e90bf2)))) (q (q (q (w 0x1b0c1e187c1103a 0x2444042821708ea 0xfbc55e84c70996 0x12ec43080ff16a2) (w 0x41a183450ac2 0x147417943c988ba 0x85c23a83c309f2 0x132c1e98713078a)) (q (w 0x3fc1748abd098e 0x349434080010976 0xba662585610792 0xba44268323108d) (w 0x17da174c001067a 0x11742b087491632 0xf0c55d42f38792 0x3fc55e84cb042e))) (q (q (w 0x1a0417482f310ae 0xba62b083c91a4a 0xbce45d832310e5 0x419e87130a4e) (w 0xbca1e4c5611a4a 0x419e83c90bee 0xf26191887c85e7 0xcf417983ef918a)) (q (w 0x1632179c45d0002 0xfba0d7c4c1035e 0x130622e8001067a 0x1e8c07080bf10f5) (w 0x28c401186330832 0x131a070c2db05ba 0x382080c47f0202 0xd0c0d785290a42))))) (q (q (q (q (w 0x3494000833d068a 0x494179848f0982 0x62b082c505d2 0x2192070c46b0d69) (w 0x30a408183290ee2 0xc940008869067a 0x1bcc14b41af824a 0x21cc2e982bd049e)) (q (w 0x327443c88050c56 0x8c0fa85bb03ee 0x193c16282dd05b6 0xbce190886485d3) (w 0x2bbc518843105d2 0x21a2174c3150e72 0x6bc43e82e9150e 0x13c459741af8002))) (q (q (w 0xf5c04d824485d3 0x257c098812f004e 0x11dc54080dd15ea 0x16c443e402781fe) (w 0x13ac21784b11462 0x21cc1e28c990742 0x18541d2409b8722 0x1d043638c4f1412)) (q (w 0x26e04d84cb0992 0x184c30a8c0b10f1 0x1d044368c4f09d6 0x302a122c4cb07c2) (w 0xdfc17943298c5a 0x3264275832910f2 0xb1409680a3048a 0x14640fa887310d2)))) (q (q (q (w 0x1dcc3dd82210136 0x76422a87df01ae 0x30a40d980d501b6 0x2af41a28343004e) (w 0x6bc42380ff0c1e 0x18bc128409b8002 0x21e41bf88650562 0x12443684eb0652)) (q (w 0xb1404d8133008a 0x9c439821710d2 0x36c28c81f501aa 0xd0c0008c290366) (w 0x2af40ec860f068a 0xb6c0d7884701fe 0x66c2c14027858a 0x26e20a84670b5e))) (q (q (w 0x13ac096c46b0b65 0x16b423584f6835f 0x1bbc0ab41b38b5e 0x5f423442458de2) (w 0xac607a8abc82fb 0x21da179c2171579 0x338c0018a931c9a 0xb6c10181fb12c6)) (q (w 0xa7c1f54329858a 0x123c71743a18542 0xf5e29385ee874b 0xe321f0c2690669) (w 0x234381438d890e 0x130603089af1cf2 0x6f60e781bd0125 0x13de217842b07bd))))))) (q (q (q (q (q (q (w 0x137c24186f909c9 0x29f448a855a89cb 0x186c29487290ca2 0x7fc67d45f38e56) (w 0x10641880408bef 0x17e648880ed10d5 0xf144d986c70991 0x3d432588e90ca3)) (q (w 0x1c4e284857e8d8f 0x35742f588d50711 0x24c49786db0d9e 0x95c682822900b6) (w 0xc4c315824f1726 0x1d261bd8385059e 0x208c3fd8eb11019 0x1e8446a80928f43))) (q (q (w 0x4f40a58b2700aa 0x270c4df841b0082 0xdec18982cf142a 0x3943d047a389da) (w 0x13b43d180ed0fbf 0xdec4e1841b0082 0x1e8e1678313142a 0xe143d184f31519)) (q (w 0xb3c189837b0836 0x2a94758892a8f47 0x23ac4eb88868fc7 0x1b1c43a87e311ca) (w 0x168c3d0806700d2 0x24c52b87690d62 0x85c1148225151a 0x4440a0824d04ae)))) (q (q (q (w 0x4943a487a3021a 0x106c1c28041027a 0x22a4167831306f6 0x1f7a1bdc313070a) (w 0x174a1c2c04319b6 0x1da447446c79d62 0x1da432547498d8e 0x1e861b38a770e92)) (q (w 0x1b1a3d1c2231019 0x267a3efc0410626 0x7cc12d888713ae 0x1e843d187df0ff6) (w 0x4340888093024a 0x167c49786db0606 0x18402a805b1c12 0xc4c1be824f049a))) (q (q (w 0x245a3efc041059e 0x96c44789d70c56 0x1e8c3ef882303e6 0x43408880930f42) (w 0x167c49783030db6 0x18402a805b1c12 0xdf41278e39049a 0xb3c0208313024a)) (q (w 0x2cc130814e83e7 0x254a12dc9790626 0x208c12b802f0d62 0x45409c86610126) (w 0x894189810d0222 0x7cc114825b12f2 0x330c48b402f86f6 0x1b3c0728b751212))))) (q (q (q (q (w 0x25b449788230db6 0x33b402d82430b3e 0xc4c1e9802f02a6 0x3544bc8225059e) (w 0xdec0f9822904b6 0x16c4b688e0805f 0x23821bec31300c2 0x454049808d1a56)) (q (w 0xc4c1be815319a2 0x8a44bc82cf0082 0xbe017837b03e6 0xc4c01786c70081) (w 0x1fec071886c8d63 0x54c67680610d62 0x96c4bc82250626 0x1ac61bd81f30452))) (q (q (w 0x11b43fd80e91931 0x2a642ac851d0b56 0x3546868a2b088e 0x237a236c10d01ea) (w 0x89410b846d1152 0x25e40498041005e 0x44433082570c26 0x96c35881390626)) (q (w 0x11b61bd81f30452 0x2341c489270ff5 0x3b423646c78976 0xbc11280410d8e) (w 0x24c1bd825b021a 0x7cc11486b10222 0x1b1e1e28d0c88db 0x198412b861308da)))) (q (q (q (w 0x1ac407a81110272 0x96c10b8313005e 0x1041bd81f30452 0x3574538892a805f) (w 0x167c49780e51226 0x33b402d8243101a 0x194407a8a1502a6 0xb3c18983d30c32)) (q (w 0x96c4bc8225042e 0x1041bd81f30452 0x1bf40a9446d805e 0x22a2358c313142a) (w 0x1ac418981110cc2 0xb3c4bc802f08da 0x1bf61bd81f30452 0x1d7c46f89d311d1))) (q (q (w 0x1fec47580ed0b32 0x11b4358810d0dfa 0x3544bc8225059e 0xdec0f9822904b6) (w 0x272c4b6446d805e 0x2472358c313022a 0x1ac4017846d0ec6 0xdec0f9822912f2)) (q (w 0xaac3b6402f859e 0xaae1988e4283e7 0xdde330837714a1 0xdee03084f102a5) (w 0x26a236c6c10bf9 0x110e03c809b8886 0xaf4358c34b070d 0xbe0f98313005e)))))) (q (q (q (q (q (w 0x7ce07280ed1045 0x8dc02d859f0605 0x110a37ec02f0626 0x169c2d1827702e6) (w 0x1bf40a580350ba6 0xbc4df89790626 0x52a13bc59f0576 0xaee18989bf12f2)) (q (w 0x35223afc9bf1561 0x1db601782390626 0x221c4eb832511d1 0xd407287fb040e) (w 0x1d244eb89828f43 0x3cc17f813d070e 0x1b3c36e87a10576 0x239450288eb0eda))) (q (q (w 0x238401782490626 0x1db6020804319b6 0x1e8608680e50575 0x1e8e01782090ed9) (w 0x1e8c3fd82110ed9 0x1db601788df0f42 0x1e8e0e884ed02a9 0x223c4eb83250c95)) (q (w 0xc4c0928eb1122e 0x844106804319b6 0x313a325c041005e 0x1a223edcd0d0fb6) (w 0xc4c35847df850e 0x24c2358c02f0492 0xc123f1c769136e 0xde407988fb0dae)))) (q (q (q (w 0x1f8c358834f027a 0xc4c325892b1132 0x83401a80390472 0x1040178211140a) (w 0xc4c01a82bb0f46 0x1021a7c76d005e 0x2cec2d941ef83de 0x2a342e9859f08e2)) (q (w 0xbc1248313040e 0x264c2cf437983a2 0x192e0e88a8d0ba6 0x3ac1bc841d0b06) (w 0x74427687a319a2 0xbc124831303de 0x1e84020804319b6 0xcc443a41ef8e72))) (q (q (w 0x223c48b89d71236 0x7bc41182070412 0x10c66d876d005e 0x7be1a787a10082) (w 0x1b7409e81371a39 0x35244e183870d9e 0x8e412483130696 0x24ac3f1802f0412)) (q (w 0x81c1048a051132 0x203209bc041005e 0x7bc09b8379940a 0x4de3b687a1069e) (w 0x244c0a98eb104ed 0xc0c50a890912f2 0xb4c0868a97137e 0x7320f7c0410626))))) (q (q (q (q (w 0x167c19884710886 0x74454685d31222 0x28144898eb113ae 0x38e4446890d1212) (w 0x20a40f382070412 0x8e412480410626 0x169c2d141cd805e 0x74454681550b3e)) (q (w 0x45448989091d62 0xd401882bb140a 0x1db409b81ef039a 0x8e412480410626) (w 0xc4c3af4137805e 0x4de3178136839b 0x33444a5866113e9 0x25e418984ef1482))) (q (q (w 0x2a6c04687a1137a 0x85c32841ef8082 0x27d412a87fb1046 0x73466880f50cc2) (w 0x2a6c4de89790626 0x9260f787a10082 0x3d415d8a050709 0x208c3fd83130ca2)) (q (w 0x85c3d080411536 0x924276831304aa 0x2942124c2bd03de 0xddc4fa434f86a2) (w 0xdde017831303c6 0x23ac1c2c9d70e91 0x1944221c88711ca 0x275c3b4891a8d63)))) (q (q (q (w 0x1ac448e8917111e 0x85c17d8a39140a 0x444330809304aa 0xd410682bb01ea) (w 0x2a6c0f782490422 0x26f401780410626 0x249c27941ef86ee 0xbec51c85a50493)) (q (w 0x24c046825512a6 0x96c08881150cc2 0xe401a80310576 0x25e401780410626) (w 0xe609b81ef137a 0x43415d80e310e5 0xddc0f780391052 0xc4c5464039826e))) (q (q (w 0x21fa09bc02f0466 0x31a472041ef9c92 0x7ba155c0d50556 0x89409b82ab0ed2) (w 0x25e40178233070e 0xe4189841b0452 0xc4c1678a150576 0x92454641378696)) (q (w 0x926018895283df 0x276401c848f03dd 0x4440498225021a 0xbec0208115011a) (w 0x8cc1898229026e 0x19443fd41ef805e 0x100412d80351046 0x276407a8239042e))))))))) (q (q (q (q (q (q (q (q (w 0x4540468225021a 0xbc11481370082 0xd2c181413783de 0x18bc3fd41ef8626) (w 0x7bc07a8af5078a 0x198412a80390082 0x208c09b8313069e 0xfe4279847083df)) (q (w 0x18bc27942498492 0x7bc124859f151a 0x95401c848f005e 0x4dc189834f0cc2) (w 0x2042c141ef827a 0xcc40bb86f50b5e 0xbfc2d1809b00f2 0x169c13b85d30b3e))) (q (q (w 0x178c50284f3151a 0x79c103820903d2 0xe4247802f0012 0x4dc189834f0cc2) (w 0x13cc13b4079827a 0xc0c01c848f0bc6 0xc4c0868a15026e 0x1e603c81ef05a6)) (q (w 0x14242cf84710b65 0x192c54685d30b06 0xd3c33081d1140a 0x26e03c81370626) (w 0x274c1988e5d1251 0x123c0fa80d513aa 0x111c475413d8412 0x5dc758849882ef)))) (q (q (q (w 0x5540e1817790ea 0x43407a81f5027a 0xe404d8079039a 0xbc1048041140a) (w 0x198412a862f0626 0x4f609b8313069e 0x7d42f18a0502ed 0x3d409b8041005e)) (q (w 0x70c01c809b039a 0x5de03c831302aa 0x70c0bb82111035 0x434189802f02aa) (w 0x5de09e8079039a 0xd4411844706f1 0x43404d813d02ee 0xbc03c81cd01ea))) (q (q (w 0x10742c040398072 0x137401a84e706a6 0x73418189cd0dd6 0x38e454b80430576) (w 0xe400281150e02 0x1041898137069e 0x23ec6a44005805e 0x1fec1e28af51052)) (q (w 0x18402089d91046 0x43407a82370056 0x1bf409c8141022a 0xae01780050626) (w 0x243448983851119 0xf1422140359212 0x357c48b4039989e 0x1a040fa803906fa))))) (q (q (q (q (w 0x3cc01a81e50536 0x2a436e81410d9e 0xd3c0498d170496 0x79c1038209046e) (w 0x16c2cf83870056 0x4e401782470276 0x18437e80f5022a 0x398c1898041000a)) (q (w 0x14030802b0412 0xc0a002c041005e 0x2e4c4b2811106b6 0x34a015c313044a) (w 0x64c36e8d5d01ca 0xc4c4b2823d1a52 0xbe08682d300aa 0x24a01ace2f11bd))) (q (q (w 0xbc0c9824f0452 0x23e2017c05b0626 0x2ae46f186db02ce 0xc4c07289a3005e) (w 0xd408682d300b6 0x38244758005116a 0x15401587fb05a6 0xd64049402f80b6)) (q (w 0xd407289a30326 0x23ac01782370606 0x1fec169810d1c12 0x22d4189805500b6) (w 0x1d82017c02b000a 0x954114809311ba 0x268c0a5818912ca 0x184c017831301ca)))) (q (q (q (w 0x1854472810d05a6 0x22fc47540398c32 0x1445a8039006a 0x21b201ac6190626) (w 0xab408880399746 0x1063fd8d0512ca 0x1854472802b006a 0xd618986130c32)) (q (w 0x106189802b0081 0x21b466c832b11d1 0x23aa03cc2b5110e 0x10bc31c8cd5074a) (w 0x28dc53382c7017a 0x7fc6bb830105b6 0x2a602a8d128137 0x1fec1128207049d))) (q (q (w 0x1e404d88870152 0x10447283130222 0x1e600288b5006a 0x1b740a080f302ad) (w 0x350413988eb0d9e 0x34543fd82d11c12 0x24c114824f04aa 0x494020807912ca)) (q (w 0x10600288b50626 0x193c474801f0f5d 0x221c2db8a3707e2 0x85c108820d11ca) (w 0x27d412a81f50ff6 0x3ce02d82bf04ae 0x8a412a813904e5 0x10403c89650126)))))) (q (q (q (q (q (w 0x106189803501e6 0x1bec182896905b5 0xb2416d40798626 0x123c012842f19aa) (w 0x55c6bb8a371356 0x81c443807911d6 0x22d409281d705a2 0x310a079c1f5000a)) (q (w 0x56c52582db0ac2 0x193c470801f048a 0x28dc54d88e901ea 0x4940ab89d70136) (w 0x221c0fa80350626 0x4de00288b5041a 0x23ac03c82c305b5 0x3cc3fd89d9026e))) (q (q (w 0x18ac4cf81f50472 0x156409f40798082 0x1964474801f1456 0xc02079c1ff1682) (w 0x7fc5a0865b19aa 0x1c7447080f501e6 0xb244b4841b060e 0xc4c1bf82c3058e)) (q (w 0x3ce37d8019006a 0x4de18981150071 0x23a201cc3130071 0x1c1438b860317ee) (w 0x28ac2ac87590eaa 0x1bec01c80f505f6 0xcbc47440398452 0x4e627e80810de2)))) (q (q (q (w 0x23a438c86031495 0x11f4197800b0afe 0x1564263847f0272 0x193c13c81f1169a) (w 0x32fc2eb8a2f03f6 0x1a401d8391076e 0x3d408882f90126 0x221c37d80190b6e)) (q (w 0x18e407688e10d02 0x17f4340803911be 0x4dc47082170b6e 0xad41268229006a) (w 0xc4c02a80f3110e 0x28dc05e8e9e8073 0x7fc6bb837f0602 0x55c247814500d3))) (q (q (w 0x49400c803911d6 0x1044cf862b006a 0xe603c8005116a 0x3ce1f88a63110d) (w 0x26ac247802500d1 0x1a60ff81571aee 0xb4470e82bf1c11 0x1a43ba88e8826f)) (q (w 0x1fec09b88eb01e6 0x267c31580790072 0x22d401a81250082 0xb447044039800a) (w 0x1a615382948083 0xb7406a8e1310d9 0x23ac37d830712d2 0xb4c189848f1c5e))))) (q (q (q (q (w 0x1e600288b5021a 0xc1c6f186fb0ec1 0x67c0c4836f066e 0x237c07289a30296) (w 0x1445a831300f2 0x1e601c810d05a6 0x26c472899f005d 0x1e408680350626)) (q (w 0x1e600288b50072 0x173c4cf802f13dd 0x49446e88eb02ae 0xbe00288b50626) (w 0x26e0b282730125 0xc4c39c8afb0ec2 0xb4c072810d1346 0x4e619b8e7481e7))) (q (q (w 0x1bec704830700b6 0xbc07280f311d6 0x22d408682d30626 0xe403c8887000a) (w 0x1bec09c8306805f 0xe608682d30626 0x52c03cc0e310fd 0x43418988dd0ec2)) (q (w 0x296c48940f380b6 0xd6c36e83068273 0x9cc04d809301a6 0xb4c079810d0626) (w 0xb4c0798e0900f2 0x2a942df876e80f3 0x112c495409b9366 0x244c36584ed06fe)))) (q (q (q (w 0x55407a8af50992 0x16c3b08e6f01e7 0x3cc0a5413b8626 0x317426540f38626) (w 0x9ec13982a101ea 0x278c0e2837506de 0x4f618982e5033e 0x50457a84b51225)) (q (w 0xd6c049413f81ea 0x4fc4e182730283 0x89420886cf0dba 0x1541f1880d0722) (w 0xc4c09d80f3008a 0xa1c74240f3827a 0x7f450489b30277 0xb8c0eb86c90592))) (q (q (w 0x3cc06a8a6505ba 0x21fc17283c5160e 0x20345328d2681e7 0x247408a8701139a) (w 0x3ce189887f01e6 0x15402d80411045 0x4f671789088083 0x2e8c0498e871045)) (q (w 0x9cc50c80eb1cde 0x246a09fc8750626 0x51664f8ce10656 0x55c27788e10c36) (w 0x22f448e81250b9e 0x21d20adc875000a 0x189c4704145828a 0x56c0a2861b0c2a))))))) (q (q (q (q (q (q (w 0x4942e7815701d6 0x21d400288bd123a 0x56e3158c7e828b 0x88c049862b16f1) (w 0x208c11282090b8a 0x286409f811102b6 0x21d40a28917027a 0x1445e8313123a)) (q (w 0xafc3158256827b 0x4fe10880550626 0x272414582f91745 0x1b5c37483131a0a) (w 0x56e1898450828b 0x382443a862b0289 0x208a09fc13f027a 0x1ce409f814580f2))) (q (q (w 0x104561413f827a 0x4416882250412 0x4f437d8313027e 0x94c145815a8023) (w 0xb6c0fa887504ae 0x230c411808d124e 0x1ba416182d305a2 0x4fe030813d0626)) (q (w 0x2774493808d0459 0x4f4189813f1c12 0x596161837e827f 0x2a20b3c011122e) (w 0xc4c0b3888f056a 0x59e16982d11046 0x4f470480890611 0xb6c6af858682ef)))) (q (q (q (w 0x245c47081251aee 0x95c0fa81898022 0x224189801912ca 0xc4c10a41cd80b6) (w 0x3824044896500b6 0x4444781cd027a 0x5de0bb813d1c12 0x5dc63882b30289)) (q (w 0x59c704808900b6 0x4f439c8313027e 0x5160ff8d5e827f 0x21d401d806702b5) (w 0x24240f980791046 0x8941218239028a 0x238409e87390452 0x5160ff81888077))) (q (q (w 0x245c1cc862f0032 0x2cca0b3c13f0022 0x5de189813d05a2 0x22440bb81671045) (w 0x4fc1cc862f0076 0x4f437d8011122e 0x81c09b403b8626 0x1bc028815a826f)) (q (w 0x208c43a80691c82 0x1ce418980790082 0x14609e8137027a 0x8e410688911045) (w 0xec447813700a2 0x4f437d8313027e 0x223c19388748077 0x1be46e813c80a3))))) (q (q (q (q (w 0x1bc4ec83131319 0x4f470480890076 0x2de23880b6826f 0x4dc0088145122d) (w 0xe2400c822d00a2 0x245c0b2803b00de 0x1d42008c0510022 0x1aac359893d0dca)) (q (w 0x93437d82bf1586 0x224402089d904a6 0x4f437d83130022 0x89459940118076) (w 0x4f4189801105a2 0x64c31c89008023 0x45424580d31a6e 0xee18980ab09ce))) (q (q (w 0xc4c08a8ba310d1 0x11ec27d4041800a 0x23041cb87b105c2 0x9540fa82110c26) (w 0x378c161828d049a 0x22c0488229031a 0x138c45a88bb0082 0x52c0a884e709d2)) (q (w 0x454189801900aa 0xea020c0050e02 0x2ac11684e90086 0x20941698a97167a) (w 0x4544e680050082 0x21a2020c3130e02 0x14008804101c6 0x2094074886880a3)))) (q (q (q (w 0x2734002804100a2 0x441898701022a 0x14639880108083 0x37f40e782f70319) (w 0x1c0408a831319da 0x1be00884e700a2 0x2ae02d81cf02a5 0x4de0cd80431661)) (q (w 0x2ac0c6809306f6 0x2a4471c8229045a 0x45418984e700de 0x1be02880110e02) (w 0x8a411681370125 0x18402d8a911c72 0x454189815319da 0x102055c0510022))) (q (q (w 0x1440cf833706de 0x18e407940ab8156 0xbc01a88731c5e 0x2e8c11684e90082) (w 0x1b8c4ae8e390452 0x1c041898115139a 0x138c37586d50916 0xba09bc0110156)) (q (w 0x844165815701e6 0x95412686e90c26 0xd8c14682991c72 0x10418981250452) (w 0x2ac27184e900a2 0x3ce008870100aa 0x21cc717863910fd 0x10418980f31746)))))) (q (q (q (q (q (w 0x4408a80ab09c6 0x107431c858081e7 0x1bc18989cd01e6 0x1c0409b84dd0336) (w 0x3ce0288011022a 0x156419b889d00f1 0x454380813709ba 0x144169803b01aa)) (q (w 0x39d201dc01101e6 0xb0c02a82dd01aa 0x10402883371c72 0xc4c4e68a970716) (w 0x13a401d8043045a 0x4408a87010156 0x18427889988023 0x10621b8c948077))) (q (q (w 0x24ba055cbb708f2 0x1062079c6eb0dba 0xf0c72341158f86 0x380c0e7808302a6) (w 0x31bc02740838126 0x38ca027c4ef0762 0x18bc01d413788de 0x4f652e8cba8077)) (q (w 0x264404981370429 0x2b4a09bc62f12ca 0xc3c1a8859f0cc2 0x1afc32085f0827f) (w 0x18ac23881458d7a 0x137c4c741518ba6 0xe1a0adc11902a7 0x2320b2c5d3037e)))) (q (q (q (w 0x18e20b3c40509c2 0x150c2d641779a32 0x29fa0c4c1c509da 0x121453f418d8a82) (w 0x32520c9c5390e2a 0x1324229843701fa 0x1fb20dfc3c51832 0x36520e6c4c90d86)) (q (w 0x1bbc56b409f813e 0x7a63018ade83cf 0x13620f7c6031249 0xbd40c541f18b8a) (w 0x173423585a88317 0x15642b0854109d6 0x8362b3844c83e7 0xcdc02d89510499))) (q (q (w 0xdcc1168a450822 0x85618982cf1106 0xf145048ab30275 0x7ec10a85b7154a) (w 0xb7416d802303ea 0x282210ac01105ca 0x1faa09dcaa50276 0xdcc11684111a52)) (q (w 0xb1c1648d590276 0xb3c17282150d92 0x4ee008861b0626 0x382468b8089026d) (w 0x1842e78313059e 0x12ec046813b110e 0x18bc52041378022 0x12ec04682250ffe))))) (q (q (q (q (w 0x1841898cdd0022 0x10040fa8cbc842b 0x299c74e423784a6 0x32fc5a082c70592) (w 0x18bc11b423985b6 0x22640ab84ef042a 0x220c30a808d026e 0x4425d8313024a)) (q (w 0x4ec44380610b9e 0xbd44bb8410826f 0x221c09b8373045a 0x2de209bc3130276) (w 0x8b444884110d26 0x4ee1898373007a 0x2de44f682110ffd 0xc4c448841100b6))) (q (q (w 0x8de1898976842b 0x50613981410605 0x24c3ff82090445 0x8dc0a08111021a) (w 0x85436d86cf1392 0x18ac09b88930626 0x224a0a0c1371126 0x1ffa10ac1370c56)) (q (w 0x2232111cafb14b2 0x16d411182379c5e 0xc4c75881bd1366 0x4dc449813b0022) (w 0x5041148225042e 0x8da111c883042a 0x220c11188870982 0x3412111c1371126)))) (q (q (q (w 0x22fc70487ff057e 0x89410a82231132 0xc4c09b88930282 0x84469d4137859e) (w 0x3344c389650ffe 0x7ac18f81770322 0xb3c5998d170c72 0x506315871d06ba)) (q (w 0xeec2f48bcb0669 0x18ac2e7821118fe 0x147457284f882ef 0x130c0738c091466) (w 0x12b41ba840d10ca 0x1bcc42489610356 0xb3c37d839d0c56 0x16444684870f32))) (q (q (w 0x225c44c871d026e 0x57c19a41919106 0xd240c886030ed6 0x164446889902ee) (w 0x57e09b88491106 0x19b433c8c1516f5 0x2d320c8c899003e 0x180c13382930e26)) (q (w 0x464066876b13b6 0x17846f481171a1e 0x121c6df815f046a 0x1bcc44181410692) (w 0xe740c8884902ee 0x223416788990df6 0x23e2066c13700b2 0x17141048dbf090a)))))))) (q (q (q (q (q (q (w 0x2234379862b019a 0x33644c813700b2 0x375c74282c71941 0x5061958864822f) (w 0x1c046b18e07096d 0x1d0c44785590906 0x202c48280d517fa 0x1bcc2e782cf0a42)) (q (w 0x14744328707111a 0x50444b8a3115de 0x33409b884900b2 0x17144d3415f9106) (w 0x120c38084df0dda 0x13f422741778de6 0x12dc4438e070c6a 0x1ffc4d380e709d6))) (q (q (w 0x1bcc2e786ed0b8a 0x31e431a88128323 0x353472781f5110e 0x173c3cc81910db6) (w 0x10c4327862b18fe 0x57c0bb888f1462 0x50444b8aef0a3a 0x2234066884910ca)) (q (w 0x57e167813700b2 0x12145fc839d1ba9 0x17920c8c62b0dba 0x6440af86e11b46) (w 0x1bcc1678a310c9e 0x50444b862b111a 0x33609b8059019a 0x17ec2ff8287043d)))) (q (q (q (w 0x8565768a4a82bf 0x88e10f82851645 0x8d6144828106d9 0xa74327846b0d71) (w 0x1a241ba8a3110de 0x17f434082350f06 0x7ec3b987bb0446 0x18542db82390406)) (q (w 0x378440c8ce307a6 0x371418642239bae 0xdbc1518337013a 0xb3c441878306ea) (w 0x8de3e581371092 0x11ac44c86030b81 0xa7413f896117e6 0x90e38e81e8847b))) (q (q (w 0x2f1419b833f1132 0x8b411b823d06da 0x375c6f0822306e6 0x212444182e50c5e) (w 0x334449813700b2 0x8f60a088968447 0x137c62942238446 0x1b34163807e848b)) (q (w 0x114c1ba8cf3013a 0x1a1c3c184890b6e 0x14043a18d75159e 0x21bc32b852d09fe) (w 0x338c3838a3115de 0x378440c88010f96 0x8d4344407f9bae 0x85c5ab822c848f))))) (q (q (q (q (w 0x331c142836c8493 0xf32125c5b70bfa 0x92c44280c51c4e 0x91c1248de9046e) (w 0x378440c8ce30c36 0x1c741ae86fb1bae 0x50444b807f1132 0x3344498223110e)) (q (w 0x220c09b884900b2 0x1e045bd407f85ca 0x19a45248919090a 0x18a41d784ef1266) (w 0xf1427b40cd8de6 0x38bc3018898826f 0x220c00f88970a4e 0xc8c4324141911a))) (q (q (w 0xe043a9407f80fe 0x353c0b689f3032a 0xb3c37d8353063e 0x88e28e8d7c82db) (w 0x17b211bc2d11b9d 0x7946ea8b7b0cde 0x150c0d741e584ca 0x24b2124c5d30396)) (q (w 0xbd409f42538ba6 0x25ec0aa413f845a 0x13c4045805d0106 0x258c440405d88ee) (w 0x26b435b408380fe 0xea415e8a391316 0xb3457c42558ec6 0x1c2438583fc84b7)))) (q (q (q (w 0x2b7c04d888e84ef 0x1c744e38337124a 0x1dbc44c888703b2 0x5041948a8711ea) (w 0x147424783231106 0x220416282db0a4e 0x212406c80df00fe 0x17bc041886501ba)) (q (w 0x50624886cc8107 0x1e7c2ac8101111d 0x220409281891bba 0x22342a180d500fe) (w 0x54e37c81528313 0xc5a140c9b3111d 0x26c41cc824f0c02 0x2c343cf81250a5e))) (q (q (w 0x183c10b81d90176 0x1fc4408723138e 0xa2e301802303ea 0x2dbc47e84eb0999) (w 0xcdc56f87550dc2 0x35444680c50516 0x25fc424428b8c06 0x220426f84ed111e)) (q (w 0x25fc4f2428d80fe 0xa345b78925111e 0x354446807f1102 0xa9e2978848852b) (w 0x1fc12488f51106 0x92630185430e46 0x7640ed89250501 0x2234146829516de)))))) (q (q (q (w 0x223a140c02301aa 0x2ec0a9879f12fe 0x271c30781d901ea 0x221c0218281066e) (w 0x150c301828b0492 0x1fc4408083111a 0x76404d42498046 0xf14559809b8f3e)) (q (w 0x8c03f888112fe 0x35c45da87508503 0x1bcc31583370d02 0x76c44989c70bfa) (w 0x1fc44081fb03b2 0x18cc2fe41db83ea 0x9dc44587290b7a 0x1e7c3bb81270212))) (q (q (w 0xb6c011825b157a 0x2c72145c619058a 0xa5603f87230a5e 0x1c9420c86910b19) (w 0x1b3438585d70cae 0x1cec44185b70557 0x44c2ac833712ca 0x183c4498c4d0722)) (q (w 0x1bcc258898f02d2 0x377427180bb017e 0x87414a88490f3e 0x223c37c81db0516) (w 0x223402186190502 0x92401180d50106 0x1fc44082c505b6 0x1db910e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,5704785945),(2,12953510041),(5,128657491853445),(6,1153051262348558529),(7,1144050109400924263),(8,12282175574),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(15,2105597),(16,81002014753200038947930128),(19,85770430505015),(21,1044961019913592985),(23,900820541056540744),(26,900820541056557159),(27,14610384315711792881754),(28,77075773197895704297668673),(29,110514207400032),(30,15638241382),(31,4362584119),(32,38085074460002242498494494),(33,13423403111),(39,527423212563747031865845940357),(40,104465886814294),(43,855785096552431718),(44,864785696656367660),(46,4077219940631305419997483616624725),(47,8560194570494498078865),(49,900803498022609028),(50,8389304365),(52,6789226074075802402952),(54,9408731249698698731588),(55,100615582384214),(60,100615582802046),(62,9076897086833690034331),(63,12282331180),(64,9076897086833958805682),(65,94566389293100),(66,222654191878160),(67,1144045712696524903),(70,14362927207),(71,15369789542),(73,11678236816),(75,53332622319629),(76,7859218300091178885268),(77,17115575223362300678595377345664794628),(79,9076897091780888379494),(84,8560118009301302452357),(85,311992929976338367799290478612),(88,3800421132487614685207),(89,972883632652976273),(90,1062975420436422758),(91,6493974569610130817120),(98,17114718310),(100,1126004371856990355),(102,69219120699707185547124780),(112,9445804952208547586144),(121,950363987261989008),(123,125909316288644),(125,391843406231576596),(128,51682885427219),(131,84023517550922875531362322),(132,563003284903239712),(133,68725181399085),(135,9076770979995400216723),(138,162185079373900),(139,243219671262896132),(141,38388006891180700553871405),(142,819742003801809042),(143,1099004218328031365),(144,121504424173632),(145,1004420376862843026),(150,9445723876418057928800),(155,4021858639060616716361),(156,1144040213661597792),(157,125906363555942),(158,71637267513869819694121108),(159,905329640792842342),(160,4501446957881608257557),(161,8560081975006121369749),(162,77380624446275187211894887),(164,9003002018649833939091),(168,628942758081449613916476596320),(169,9408807868623033122912),(171,1026937271796375576),(172,63475394755841556644831379),(173,74356870965626973914816608),(174,1044931881580167207),(175,88859885128367218314625058),(177,110513872101478),(178,7121298997547969658976),(179,574468561203061794159583101031),(180,9076798002144061595846),(182,77078245354360298584490130),(183,55314001523069623699431497),(187,5071169443949763448276354226954336),(189,633895425966095133300089233584),(190,1807988108997865693200),(191,34636696854536),(192,391858251786084374),(196,348489688669875637765996839898993148469252),(197,118210990202982),(198,5192923331760982445056161855635552),(199,7822320263809011974215),(200,1062975420436734130),(201,77380587534778690275287240),(206,130857253134438),(209,9076870068534930620518),(212,140204712583270),(215,9445723874768790487136),(216,218256078159876),(217,633892403614634591978979000416),(219,140200082071718),(220,88521357631584),(222,95668317397088),(223,20937491124075077819245243300099727385),(226,88521223381088),(227,626468995062080380987152965652),(228,88521223315552),(229,106113677893728),(230,2535558723118159771353828504731670),(231,88520954880096),(232,106113677860960),(233,9445804952206936744094),(234,9076870068534930358374),(237,42540468424320309031815080116371161109),(242,4949474988141352835613008954941484),(243,76473782570673566584815718),(244,1148555356684468320),(245,128654404575399),(247,1148555358362910816),(248,1031441426146427043),(249,9335011878527105228887),(262,314468810054909132747471224908),(266,77380587633857332119339052),(268,32040113293503725050454061),(273,8449568150895828443229),(275,8449509606851800621158),(277,11745419366),(278,12282290278),(279,100616522457190),(280,819750800901554279),(282,7449616431),(283,75566940623002805772673187),(284,468429892221468708),(285,1071984267951915110),(286,11543740460),(287,9445723876418326364256),(289,140200484061280),(290,9003002018100078477408),(291,1648386740300103745),(292,631401409638628011130797465621),(293,4058752127208975245359),(297,1062960025931481184),(298,9408902454660232847463),(300,90066744655911273919430668),(301,30239120072723),(302,1351735),(304,824254399589310608),(311,122606016749714),(313,101167352111254),(315,217711691915340),(325,2535556245424102098782188239863829),(326,5192928273546947974215495078977580),(327,118208037331091),(330,9408614183047830798361),(331,5192925805827967506366335093629092),(338,32947139699608022293979154),(339,631425589077569207374017208364),(340,9445881513402212671661),(341,1393940871913751135493933648753791172182687790),(344,10133889062),(348,77379443800615123703898208),(367,4648863263041232551952),(371,100067035111527),(372,7416419867933875011680),(373,3800475185030400983044),(374,604186074354943536047022768328),(377,11207630870),(378,15638012006),(382,861643747622124462982493208608),(384,57181383196717),(385,855785096552431766),(389,8449626716386238865554),(407,2535571103424877847793002120101892),(419,128108474212454),(420,729663412841750553),(441,16577388646),(447,6778404909),(452,108312768168068),(453,109412279795844),(454,117112149655684),(455,124805442584708),(460,1908838),(462,1108014716319080626),(463,954846692409614360),(464,1783461189855322142),(465,17046683772),(466,8523522113),(469,8449599694788474732692),(470,5172633493307874108342654270357656),(478,954875284611965060),(479,1026932878649892996),(480,16577650790),(483,179226167279687),(484,16913014908),(485,118210990497894),(486,14362935495),(487,17114783846),(488,131407277514854),(491,8389402709),(492,16980295766),(493,3984965150914137309189),(496,138551351279661),(500,1148557008570073190),(501,217706389553168),(502,631423172960117609368279990374),(503,16912449600),(504,68726389776429),(505,5192901044608739778142383453372564),(506,9408965512753544044734),(507,8560320691627378286695),(510,217710416576588),(515,213858098855952),(516,215507366297616),(517,224853215133712),(519,222658218901580),(520,1107986675685179536),(521,73752334039135041998585980),(524,224307486343244),(525,7932955736791659724953),(526,120407396073604),(527,968391031362732128),(529,15235047526),(531,16040943718),(537,80999801004296306214174724),(539,216061149134924),(540,1153052362061488304),(541,633901773896676367115816075366),(543,116561655931021),(548,220459195646028),(550,3911142140323983687756),(551,4021867644610805334060),(553,463922444504809545),(554,224852409786389),(555,3911115109377417396240),(558,1139480531223371831),(560,29319845709387882234544132),(561,1513262256791060496),(562,140203773485158),(563,14027432032),(564,220701673461628944),(565,14027399264),(566,554003234286264358),(568,14026940512),(569,941364485729419361),(573,5704810515),(576,14942268070955837972498),(580,1783495275789672464),(582,9224371956933029175443),(585,5192928282311992406034847274434750),(586,4649079464413601824814),(587,3984965149814021595204),(589,71334482607099954548801669),(590,1062977069368344687),(596,16040452198),(600,990910679573102740),(604,46731391868936),(606,26295833830209098598187012),(610,130306959990909),(614,122610110759111),(618,17114095718),(619,69218862436267560658968708),(621,1071984267951890534),(623,119311441764448),(626,1148536116775272544),(627,119311441272928),(629,119311307448416),(630,119311307055200),(632,119310501748832),(633,977398781112287329),(634,4648867771588662247440),(636,977398780306587745),(645,3911101602428839280644),(646,16912449580),(647,29318849409574664082276370),(648,37782510824076075449327632),(649,32040113293503725050454064),(651,2804112281280459153412),(652,1697253593662961614852),(655,76473229105300961589108937),(658,1031441426146426982),(663,77078318979195458072092697),(665,121510733455456),(666,139103053766752),(667,121510732996704),(671,121510330736736),(672,139103053717600),(673,121510330343520),(674,139103053652064),(675,121509793472608),(676,139103053258848),(681,12953501750),(682,9298154428527721807969),(683,1099004218328064201),(685,1783494180103602273),(690,572010485164548127),(694,3020103685),(695,12913288357932669026334),(696,12913288357382577635358),(697,122610245099616),(698,140202699612256),(699,140202699579488),(700,140202699120736),(703,1004422578033639521),(704,1144036915529629793),(706,1157564759123951713),(713,122610379333728),(714,122610379268192),(715,141302211256416),(716,141304358510688),(717,122610110832736),(718,141302211158112),(719,106115691372688),(720,141302076940384),(724,9445732885817342951520),(725,8191345279406278180960),(726,9445732885817342558304),(727,9445732885816805687392),(728,139103052759124),(729,9445723876418527690848),(732,1103509465343647846),(733,6778445869),(739,1148545463496335462),(740,1783494180103561313),(741,129203757678755),(742,17249050720),(745,17248559200),(756,1062977070777794724),(759,8389361749),(761,563017030409396297),(762,1071984266945257574),(763,8117540287056951681069),(764,76168304069934186304077908),(769,17249067104),(770,9003074083389892231270),(771,9003074083390160969830),(772,140203102093414),(773,3541982045879048273936),(774,8560113499103262998630),(775,4161200150),(776,139103590449254),(779,3800484189480675581997),(782,140204712640614),(783,1099008066819752038),(784,139103590260838),(785,1108014716520022118),(786,129207046316134),(796,140200082071702),(797,549500184615862322),(802,1067482317055213722),(804,9408965507256858460330),(808,463918595274227734),(816,12953460894),(821,1067479020399337619),(834,108308875485229),(835,1648378493627318318),(836,1648386740300103726),(837,9445881511200907837542),(840,1842025578270933025),(841,9076829499850306502758),(843,1108011415703437414),(844,9445881518899972260015),(845,11611168870),(846,15772000358),(867,3837386685926860963862),(891,4990076946455864889185779764576358),(895,1103500119696138342),(897,1031424930250555494),(911,15369535661),(920,118210252169369),(922,9408974501257744490521),(927,17047724158),(933,83023127379993),(934,77380661339771582109180000),(938,1153061708313116862),(939,12953509990),(942,218259836411922),(946,122060489269405),(947,9076766468696171503718),(951,3689546993468761587716),(952,3542067630215893598232),(953,216056316706820),(955,218255339962372),(956,100065961246871),(957,220454363217924),(958,309514329593226966059486396461),(959,3542202739855123136536),(960,73753109117679898526916813),(961,1783461189653897241),(964,3252489),(965,3350793),(966,1765446791144415257),(967,3219725),(969,38387305887873854989656080),(970,3542139695506580029456),(971,4686035998006323847213),(972,9224403478281526370406),(973,3187055),(974,14832083052),(975,3099206139966084235268),(979,3252503),(981,3350807),(982,4686035997458246041645),(985,5704622085),(986,9003069581441411424420),(987,3252517),(988,9003074085041038983270),(990,3252519),(991,572010483352444953),(993,3350823),(994,3219755),(995,1144040207890227285),(996,68725651382317),(998,3579091739247060246597),(999,119688268305301606727295008),(1000,3350833),(1001,1153061708111528038),(1002,828762947354427494),(1003,134155787935846),(1004,3911115109376611991556),(1005,2555846084784310705146827488018448),(1006,3252549),(1007,1648386740300103719),(1010,12885917760),(1011,1837537374759501869),(1014,309521885896230007989437251628),(1015,3219805),(1016,20771662150585680144408009005160874018),(1019,4058752127208773902383),(1020,14610384315711524388909),(1021,900808995714924616),(1023,774708206148550700),(1026,4612163446722233909252),(1029,53330676228116),(1030,1144003375592931454),(1034,1026909785281298532),(1037,89070912028804),(1040,1153052362329661542),(1041,963859390498111574),(1042,864780198695960640),(1043,77380661200134150908846116),(1044,954852191243370580),(1045,1148547663123554406),(1046,1031425482019987558),(1047,1108016365586137190),(1049,76473634987717076188545126),(1050,1144014922679615614),(1051,1130534360635875430),(1052,819744202422255670),(1053,125907370434662),(1054,574464024742419781414476505113),(1055,855785096552530022),(1056,1108016365787439206),(1057,1108014716520284262),(1058,824255499100815462),(1063,729666712316706840),(1065,572025878662717465),(1066,9003002018100078125111),(1069,572025878998425655),(1071,626472017155196422292625195110),(1077,1134996176338190460),(1080,128657491853468),(1090,140201021595750),(1092,1837537375631974445),(1093,1783494179029786700),(1098,1697253593662491852804),(1104,32039855012065095822385156),(1105,1139539363417522260),(1110,140202900504678),(1113,1153061709118423142),(1115,1581229),(1116,1135035763789889620),(1121,140202900643942),(1124,73752592523240602864861316),(1125,990909028023566468),(1126,1053962173800874068),(1127,120407396147332),(1128,990909029164671124),(1129,1130522268021194876),(1131,959351393092796563),(1132,8707894651364685938852),(1133,9371999953267587006560),(1134,140200014717075),(1137,579426064126848921316006887557),(1139,9408938485107660308582),(1142,5152336224192842668082035069796448),(1143,8449599696438547783828),(1144,8449595192838920413280),(1145,130307496837164),(1146,9445723868168767873120),(1147,1148538865957134493),(1148,8560320698775345209508),(1151,35737819275309),(1153,1031445275377049801),(1154,4095668131704727093292),(1155,1153061708849668198),(1157,8449631219985866236036),(1162,1787996129591074853),(1167,1153052362061512862),(1168,124258102992998),(1169,4649079464410648657936),(1170,9445881521097653338208),(1171,110514207752337),(1174,1153051260469248096),(1175,9076653868811560362128),(1177,8449599696438547857609),(1179,436896996973273119),(1180,9445881521097921052768),(1181,17114325136),(1182,140200551833744),(1183,12819243169),(1184,900820541996081253),(1185,8191327264458147430550),(1186,486445391383437357),(1187,1153061708111732832),(1188,15906611325),(1189,70125667436400930001584260),(1190,1067472972682731604),(1191,8560230599291517042833),(1194,15905824890),(1195,9445804952204789031008),(1196,14698307716),(1197,13422788680),(1200,53330676531225),(1201,450580),(1202,1450142),(1203,1058471818124632210),(1205,1044950024864448657),(1207,9224480056518695936147),(1208,26642636804),(1209,9445881521099733975223),(1210,1153061709118423223),(1214,1062975420436652134),(1215,77380660758732454326886425),(1216,1351730),(1218,1099008066820260004),(1220,628945781908712744723743039585),(1223,9076770979996407218326),(1225,9445732883614561083488),(1226,4746650890291373614996738452693138),(1227,8560320693827207323812),(1229,604183656060523896177241456840),(1230,1153052362061512897),(1232,1071986469257093216),(1234,1648386740300103743),(1235,73752592536779443454361757),(1236,77380661420849018107584608),(1237,56631627382820),(1241,463924643527991334),(1242,391858252256043027),(1243,563006585048735789),(1244,9003002020299303198868),(1245,70126147132839679772483746),(1248,7822360849539354624096),(1250,9445881521099733450896),(1251,4161200166),(1255,8560081979953923776648),(1256,3837377684774920232965),(1259,69827377799213),(1260,108312969625746),(1261,140200014856346),(1262,9408744802284324929702),(1263,9445881522748867313884),(1264,2147688453),(1265,95668317429913),(1267,8560248632933829091430),(1268,15053106167432769806381),(1269,1053962173867958469),(1271,125906430828680),(1272,633899053370824349284533289165),(1274,1044936280432205960),(1275,8560320691627378376857),(1276,135255702298726),(1277,3691356195),(1278,783714856452989024),(1279,1022438076189417620),(1281,16845357180),(1283,55617339931267281554931848),(1284,495452590436966473),(1285,3689546994568474542084),(1286,1031441426146336805),(1287,75566866754954021261688934),(1288,2415992837),(1289,67102393575606632236425369),(1291,26642513924),(1293,73752592523266994365243539),(1294,1153052362329948318),(1295,8389361715),(1296,1153061707910348975),(1298,696325),(1299,5704810521),(1300,468414498119122961),(1301,51682885672982),(1302,9003002016999425605715),(1304,8523849836),(1306,25691666068309712209895445),(1307,59380540940324),(1309,35737819283503),(1310,77078245349868794726113470),(1311,77380587633871627314962528),(1313,8449581680390569140357),(1314,855784546460967014),(1315,9003074086690306465988),(1316,1099007517265797316),(1317,9445872513899808071776),(1318,125357748953229),(1319,74357018553099709329178777),(1321,1148557008972873936),(1322,1153060609606852828),(1324,1044961022799683717),(1326,1139531116543770772),(1327,73752924596188818204934349),(1328,1130529415317069972),(1329,100616925110425),(1330,9371675658906017898622),(1331,565253),(1332,972888033585070176),(1333,1144019866924482592),(1334,563009334029361188),(1335,77380661420849021799203048),(1336,38085000704554443385512009),(1337,1139494275386892312),(1338,1153061709118537830),(1340,1144035815682195552),(1341,68726255329325),(1345,140754603065527),(1346,563008784206323785),(1347,8523358263),(1348,9003002018649834406021),(1349,8191327264456065925175),(1351,9335106465116410019864),(1353,8389353557),(1354,50583374045252),(1356,50583374045204),(1359,571991241227903023),(1360,9003002017000365522994),(1361,60480052568134),(1362,463926292795432998),(1363,391847256133091353),(1364,6174711828),(1365,563003285439807508),(1367,450596),(1369,47833453600787),(1371,130855172620390),(1374,3691298838),(1378,26642587673),(1382,213857293451268),(1383,69827377741886),(1384,53332421566534),(1391,1153061709118160998),(1392,9445732870418139185206),(1393,8389361684),(1396,1153027620231119008),(1398,139104127500332),(1399,8523849820),(1400,9445795942809531424944),(1401,8389361700),(1402,47834460635158),(1403,68726255484973),(1405,959367336682528915),(1407,17047232638),(1408,129757741613220),(1409,129757741613093),(1411,17046683692),(1414,140203101831270),(1415,3210102802482041643047),(1422,94568536604716),(1423,38387305910397901178519568),(1424,1417280),(1425,35738289037351),(1428,125908377215149),(1429,1153061708850094270),(1434,9445881518899032973502),(1440,59380608049188),(1441,52230963519519),(1443,572025879401341013),(1444,1076417492459208742),(1446,140203706269879),(1447,423386199232012313),(1453,119687567279481713177509904),(1454,999920078253867162),(1456,8375812720143709257879),(1459,12913288357932669026327),(1460,519994362848713737483528077444),(1462,140204712960220),(1463,1130524467246309524),(1464,117659959255191),(1467,9445881521099733712991),(1469,1053962173263740972),(1471,5704663065),(1472,1053962173263904832),(1473,1062975419631042693),(1474,15905841277),(1475,16980115520),(1476,139648513851436),(1477,463926291855884326),(1480,1053962173263822902),(1481,8560320675683251912867),(1485,1044931881579372553),(1487,75318694191124),(1495,141304223744064),(1497,34636696854548),(1498,77078282319927483605622948),(1502,999917878961954963),(1504,10133946423),(1506,53330676416537),(1507,9076653869361651925015),(1508,139104126992484),(1514,1135035763589218428),(1516,35737819144217),(1517,73752924587170621149184163),(1519,9445881521098123100343),(1521,425883413369146834369548369936),(1524,1157550457016320096),(1526,1153061708850094302),(1529,572025878998425662),(1532,1062977070777917636),(1533,8560190076241860485272),(1534,572024230268117079),(1535,5192928283521803164900276073914438),(1536,572024229194113079),(1537,572025878461554743),(1538,1022435876964696212),(1542,216057726263300),(1544,32040113316027771239383056),(1545,1153047412648313005),(1546,1153060608667246805),(1548,51133398310982),(1550,1135028615890567264),(1551,604183656060523895077528502472),(1559,53330676473887),(1560,73752334255334215747051668),(1561,140754468774108),(1565,9445777926760882086064),(1567,5704704025),(1571,9002970490153102155909),(1573,1220663),(1574,125355869315179),(1575,4058752127208035762198),(1577,9003002018649968648388),(1580,51682885673030),(1581,609131789255712101706524459157),(1584,68726725304412),(1586,42374132442590650273090883088098410644),(1590,1351829),(1592,6789226072975619637384),(1593,4612172464368527310916),(1597,73752444949314399923814450),(1599,1044961021926809733),(1605,8389402715),(1607,1031424381300129846),(1608,391851654649405465),(1609,3800421132487614578713),(1611,463922444504735766),(1612,900805694293991495),(1614,8389484589),(1619,1153052360450842800),(1621,53332622319625),(1624,11953940565911115702281),(1628,11216075287318893994000),(1631,57181383196708),(1635,468430992672432175),(1637,69827377766485),(1638,7969822189595405746312),(1640,7969817686545936883848),(1643,8389492787),(1644,8389435437),(1646,64382716314359581811826824),(1648,68726456885293),(1649,8389484645),(1651,131407411511467),(1652,16845996156),(1653,16980033590),(1655,729669461565677652),(1657,40134322102277),(1661,8117540287056951681060),(1662,122605680648274),(1663,76473782494107421224206360),(1664,1148555360443310255),(1666,8560320675682781962373),(1668,572024229798092847),(1669,1787953793560887300),(1679,4949487368146134812267670362366100),(1682,69827377872990),(1689,138550679928852),(1690,436899746289295377),(1695,130307497607301),(1696,135252279746735),(1697,70125077064031577861980292),(1707,1144042962843959422),(1708,468429893161000965),(1709,15053110669932885622814),(1711,463926292661215268),(1712,59380406493220),(1713,999920078253867165),(1715,130306759041148),(1717,130307497607292),(1719,68726255525965),(1720,1099007517265797284),(1721,10201563160),(1722,69827176415279),(1723,6778363924),(1729,1112518865903722669),(1730,47832917008409),(1733,3099255686709012242450),(1735,995412078767349824),(1736,9335106465120168443968),(1737,572004985794387993),(1739,463922444504834121),(1740,9076798001594171441305),(1741,59380540940333),(1743,9445804950007443751057),(1745,138004078960837),(1749,81915763957782),(1750,292751569643012113),(1757,73753182891143744343056404),(1759,1148552060566388919),(1760,1053962173263970376),(1763,77077470564091997629104212),(1766,8560320691627646886052),(1770,1053968221517553861),(1771,204819),(1773,1053962173935091798),(1774,9003002018100078125204),(1776,218259836313618),(1778,128657693253756),(1780,140200014823574),(1781,3837341646082565283910),(1783,73752592523266994701131924),(1788,9445881518898898723006),(1793,905319193217540233),(1795,619044377030187124733630783666),(1796,1148518522240049296),(1798,9445804952208547651729),(1802,1053967671761666148),(1804,1053962173263577112),(1805,1769948742108233732),(1808,8707894651364685750405),(1809,77078245480485829578776766),(1812,79792941346134117385961476),(1815,116556756066369),(1819,9445881521099197046974),(1821,69218567076679453313663109),(1826,38387896255756103330775116),(1829,68726725288027),(1830,696339),(1832,1148557009576886492),(1834,6789181033131055235208),(1835,2072620),(1836,68726725288021),(1841,125357748199527),(1845,73753109104164151171391636),(1846,9261364529220120412373),(1848,3837386685926861209608),(1851,8449599696438547390597),(1858,1992455546986249207812),(1860,16980279380),(1862,9076897086833690296498),(1867,9335160511064476106930),(1872,8449581680390435315910),(1875,423386199232077855),(1878,8634058127776761315525),(1879,55617339782617703566205001),(1880,55617339782617703767531593),(1884,1053968221181878363),(1889,109413420777604),(1890,10200907800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec4ff84cd1165 0x17cc1cc88ad0e0a 0x3144438b0d1126 0x31942f988928503) (w 0x1b9436886e30e0a 0x271c19b8adf0dc2 0x76c1e78281042e 0x92406a8083111a)) (q (w 0x1fc44082c505b6 0x388c1e641db910e 0x18246b88bb511f2 0xf3c379803d011e) (w 0xa543cf4249818a 0xb1416e80230106 0xda140c07f1102 0x17cc3ae870b065e))) (q (q (w 0x9244498c4d03f6 0x8c12d89c7066e 0xb1404182dd111a 0x7d41e9807f1102) (w 0x1a2c2bb83cc8493 0x180c06283990eaa 0x2a940a9888e8567 0xcdc07a82b30086)) (q (w 0x22041e989c7157a 0xa2c16e415380fe 0xb1444681530492 0x54e0fd807f1102) (w 0x17f444786811c6d 0x1c4430e85b7154a 0x225a124c61b003e 0x271c19b824902a6)))) (q (q (q (w 0x17ca124c07f1102 0x1d5471b85770e0a 0x2dec2a681da8517 0x1c743a9857b05ba) (w 0x2204162828b0d1a 0xa2e37c83d300fe 0xe442ea879d0961 0x138c0b485590556)) (q (w 0xa5405f87091092 0x17cc441828101aa 0xa2c3b1860312c6 0x1fc44082c50df2) (w 0xf4c02181fb0c36 0x11fc140428b8b6e 0xa2c44783c50992 0x28f468f428183f6))) (q (q (w 0x1b8437383cd01aa 0x8ec31189630da6 0xf3c0628399115a 0xf4c03f88810502) (w 0x174c44142818b9e 0x1fc62588808517 0x22043788854852b 0x300c44142b380fe)) (q (w 0x15642bb81d11132 0x1fc44085a90b66 0x1c1c600828a83a3 0x22042ac85771132) (w 0x714432428b80fe 0x7460e8828b0b56 0x17ca145c0c50eb1 0xaee44b88990e0e))))) (q (q (q (q (w 0x10c30783370515 0xf4c4a1816901ea 0xb2e03f88810906 0x1b0c01f82850555) (w 0x17cc0a988830d82 0x15643b18cbf19c6 0x2dbc24782bb0596 0xa5425982c50d9e)) (q (w 0x224c30d82b3112e 0x1fc440848309c6 0x21940ed889882a7 0x225c44182dd150e) (w 0x76e03f8881058a 0x15f468080b30125 0x6540bc88648167 0x76c05985810376))) (q (q (w 0x1aec1e886be8167 0x5a408980430cc2 0x54c0ed80b31286 0x2dbc25986cf03a2) (w 0x293421e8435052a 0x225c27184830722 0x2ce20a83d30566 0x138c05982950961)) (q (w 0x1a3c131829a8167 0x2dec10b8337055e 0x2af4307809303b6 0x3d4089859d0ae6) (w 0xf7c1e1898f09a6 0x120c0e8845908e2 0xe4403f88810d9e 0x2cc4cd82950962)))) (q (q (q (w 0x224c30d82b3112e 0x552089c3d309c6 0x70c43241bb862a 0x44c0a981db0376) (w 0x12c41c883bf005a 0xf4c05982b3052a 0x7c61940b389c6 0x2cc37988548227)) (q (w 0x622059c07f1102 0x174c3ff802303ae 0x220c73b814905b6 0x416e8a8709da) (w 0x220416286f3091e 0x8c04d415380fe 0xf1455789631566 0x21940a988990c12))) (q (q (w 0xf344478125091e 0x1fc44083d30166 0x338c2e887f08137 0x7ec30d87071462) (w 0xcdc19c828082a7 0xc8c05d88830c1e 0x92410b88650f3e 0x8c0fd81531132)) (q (w 0x224c162896305b6 0x1fc44088970136 0x2cc4478125091e 0x29741c8806c8137) (w 0x1bc44ef864f15da 0x2dbc0c9821480db 0x1b444c845d09da 0x224c30d896301aa)))))) (q (q (q (q (q (w 0x1fc4408113003e 0xf4c05983cd111e 0x7b4586406d8136 0x10c1f680d10ffe) (w 0x15ec37c851b075a 0x1fc03683d309f2 0x1c6c24283bb0de6 0x17144658c648137)) (q (w 0x15d428d88cf0de6 0x225a059c71b090a 0x1664441875b0a5e 0x26c05983cf051a) (w 0x1fc03688491372 0x225204dc3bb0de6 0x4c4514847f008e 0x86c10e80fb0992))) (q (q (w 0x223c07f83c51926 0x22041e786f90c32 0x3fc64b404780fe 0x316c246888f0ab2) (w 0x23c2e280430ffe 0x2204036884907a6 0xb72059c48500fe 0x11c05986ed0586)) (q (w 0x1c6c04d80d50956 0xe44379806d1092 0x1d0a023c4850776 0x15643958729120a) (w 0x1bb42e288cf16ba 0x1bcc2e787071b46 0x11c44c895909fa 0x26e11e83bb090a)))) (q (q (q (w 0x15cc4a1877916b9 0x2f8a059c48509be 0x163c1a2868308be 0x15645678d750e86) (w 0x13f408488650eca 0x1fc44088990e0e 0x3ee58e886481a3 0xf4c05980d10356)) (q (w 0x3c03f806d1092 0x3ea007c07f112e 0x223c1e6883d067a 0x395c00783c1007a) (w 0x375402388990136 0x2204036884907a6 0x2a1c441400f80fe 0x1fc44088650646))) (q (q (w 0x85c1e28696808f 0xf4c1e68abd0992 0x1fc440888f01fe 0x2a8204dc4750dba) (w 0x1b4424809b058a 0x3c379807f1102 0x171416a86ec8137 0x3bc07387ff0167)) (q (w 0x26c24186f9096e 0x226438e800f0de6 0x2262007c865008e 0x2f040a540478a5e) (w 0x346041888c8137 0x4c603f825d1101 0xbc20a9c00302ad 0x18f431d41898676))))) (q (q (q (q (w 0x6ee27588f08327 0x18a41d7825d0bd1 0x21920e8c07f1102 0x744443800f0a76) (w 0x2d3c44741d18842 0x33448185591092 0x3c43288870eca 0x1ca439786c30a3a)) (q (w 0x20c44681d10c9e 0x225c03f88810842 0x334153400f9cae 0x240c44780011132) (w 0x395c44b8083111a 0x2192066c07f1102 0x18a45248b7b0a9a 0x1bcc00783af019a))) (q (q (w 0x395c44b8083111a 0x1bcc3158a48819b 0x4de30c813683a3 0xb5c14788e7111e) (w 0x7441dd84a30ffe 0x170c326884903ca 0x2dec2aa81ab0d1a 0x1c2c22784250212)) (q (w 0x193c31b88990e0a 0x173c3978aef0e56 0x20c44686f3001e 0x3344438e57112e) (w 0xcf402341098a3a 0x424036884912c2 0x1fc44080cd110e 0x395c44b8083111a)))) (q (q (q (w 0x14fc3318b7a808f 0x2dec523800f008e 0x1bcc023800f0a7e 0x1b9c18540cd875e) (w 0x1bcc06689330292 0x1822066c04709da 0x251c44783cd026e 0x2264397844f0c06)) (q (w 0x2bbc5bd87090e16 0x1b428e853f0e56 0x395c44b80cd110e 0x3e023800f0b9e) (w 0x342066c603128d 0x3e72b8897001e 0x258c55e80231415 0x3fc2e78dd7155e))) (q (q (w 0x1fc4408849111e 0x137c25940d1801e 0xa5406881098906 0x223437980470a86) (w 0x21941b3800f00b2 0x28840de81ae801f 0x5f2023c46b0c06 0xdb41b7827d0142)) (q (w 0x1fc44089c70c1e 0xce419d846880b3 0x34603f888100b2 0x1d74098815d04b5) (w 0x1843e78963155e 0x1b4443862f008e 0xa740078c4d1126 0x2264297884906d2))))))) (q (q (q (q (q (q (w 0x1fc4408059067a 0x395c44b8083111a 0x14742c88542808f 0xda406880a5008e) (w 0x225c041888d10ca 0x221a023c0591cae 0x150c42488f500da 0x10dc289878d0c06)) (q (w 0x1cac397870b0cae 0x20c44688651126 0x16419e88990672 0x11c1ba800f189a) (w 0x1fc4408e57112e 0x180c0d781da80db 0x2264041888d06ce 0xdd40cf8059067a))) (q (q (w 0x220472b8897008e 0x166036851d00fe 0x16429485210a25 0x3c626804700da) (w 0x1fc4408e57112e 0x6542bf400f81f6 0x120c27c40478a2a 0x1b6380823680b3)) (q (w 0x1fe25b80590961 0x2612041c20903e1 0x1bc439b8d910b86 0x383423940d18e2e) (w 0x34612e80d081f7 0x342098cc6d096d 0x1cda068c66d0e66 0x1c5c37980d1003e)))) (q (q (q (w 0x11ac4e040d18cda 0x5760dc89fc826f 0x6c436281fd05b5 0x29ba0bec7f90e52) (w 0x229a0cac3cf018a 0x87a0e8c6fb0df2 0xa243fb41db850a 0x176a0f6c36d03cb)) (q (w 0x8562db861b03fe 0x14c41b88d350f25 0x205c40186910d12 0x8f621b84490832) (w 0x24dc1ba81ad0a2d 0x64c06084c88493 0x7e41248e8508fe 0x194c31f8a3704e2))) (q (q (w 0xe6c1ca8397047a 0x17ec1438ad1042a 0x186c55285b7078a 0x13240c284528183) (w 0x3a143e0847f010a 0xf142fd828702be 0x303423f81928493 0x24dc10c84090ee6)) (q (w 0x17ec1438ad10492 0x1a4417e4271878a 0x112420c8c111006 0x9c40ec8a370ca6) (w 0xe541cb80c10542 0xa1c56882150736 0x2a942db83c50bf6 0x1ef40af40c18c36))))) (q (q (q (q (w 0x1df451b803703f2 0x2b4414380c10cb2 0x186c1e28aa50bf6 0xde10a83950b6e) (w 0x275c7258c4d0929 0x30613485cf0cb2 0x1a24298856508ad 0x8f440b88030542)) (q (w 0xdba11ec4370892 0xf542c78271830e 0x9f60d28c2f02be 0x6b422f8cab014d) (w 0x15c420480970542 0x25e3dd880704fa 0x303470d80c30325 0x162c1b483d502be))) (q (q (w 0x203c3de85710b1a 0x1dcc341840b07d6 0x9c42c640a79a6a 0x34d401080a7034a) (w 0x25c3c787ef0a62 0xdc1cd8a3703f2 0x30411e863f0d06 0x16dc10a8397072a)) (q (w 0xe5c11e86530c36 0x8610a83950182 0x25e0d281ad0811 0xcec2c783d502bd) (w 0x13fc2c740a7830e 0x8f669a845f0183 0x9c640c84890d11 0xf5436681df1715)))) (q (q (q (w 0x16342c785030a02 0x186c2db855f014e 0x2e2c0ef815e814f 0x163c28083d50d9a) (w 0x1d0439e833d0b1a 0x9c43de80a71246 0x186c11e840d0b6e 0x1f32053c21506de)) (q (w 0x7743668b8b0a02 0x16dc12c826d03c2 0x1c3c3a3836903fe 0x248c28b87c50aba) (w 0x29c0d281ad012e 0xe541cd8021081a 0x140c2c54021842a 0x303410f40a78a0e))) (q (q (w 0x14042c541dd83be 0x1a446ad41e18a0a 0x14c42c8858b034a 0x29c21b87090e1a) (w 0x194c4a240a78fde 0x77436681e1086e 0xf5405385fd0736 0xe5401b80210bf6)) (q (w 0x186c2db8215072e 0x120405f8d7683bb 0x3042c840bf83c2 0x77c16487728183) (w 0x7743e080bf0d9a 0xe6c1ca8397014e 0x17ec1ea85fd006e 0x186c10a85b70042)))))) (q (q (q (q (q (w 0x1df40fc821e806f 0x1022053c65914da 0x25c1ba8c2f0542 0x194c51b81f9043e) (w 0x29c29888030892 0x1eec04b85910182 0x17ec2fe83d5006e 0xe5c2db861b0042)) (q (w 0x7b2010c215072a 0x186c010829f0b6e 0xde30d89d08043 0x29e329865b086d) (w 0x2fe42b84df10b1 0x30624481ff142d 0x1c040b4857710c6 0x1bc42b8859017e))) (q (q (w 0x15dc301849283bb 0xcf424188630df2 0x212c42b8859017e 0x30445841df866e) (w 0x1b8c0f741e18b76 0x139c37c857709a6 0x7b42dd88a683db 0x7740ef833703c2)) (q (w 0x1a1425841dd8086 0xc7c67386ba83bf 0x150c5ea826f0c8a 0x3540ef853f0b2a) (w 0x15cc07a8119025e 0x1c041678169131e 0x9a42e7818d115e 0x263a097c48309be)))) (q (q (q (w 0x63636c88d30e96 0x165c07a8dab03bd 0x22bc3808169131e 0x137c0c6812f0b9a) (w 0xdc060412f8086 0x29ec09740c18b6e 0xf4c2dd80c11226 0xa8414e80210c36)) (q (w 0x137c0b440c1866e 0x180c3888924825f 0x1be42bb812f0e6a 0xf4c02182690182) (w 0x246a060c3370042 0x19cc5254169936e 0x15d43468ddb02d2 0x5a630187530ea2))) (q (q (w 0x1c740b485bb03a1 0x246a0b4c3370042 0x5a448e89d707b2 0xa840ee80c11212) (w 0xf4c01b837506de 0xdd2060c0210b6e 0x29c2060c0c10c2e 0x9220b4c48f1c5e)) (q (w 0xb6c1ba82c70542 0x2a9430d81ff155e 0xde2db80c1006e 0x15a438783410e8d) (w 0x1e5432980a70d12 0x16dc30d85fb146e 0x1e6c3fa829f078a 0x841ca84630fe6))))) (q (q (q (q (w 0x2d6c23e8452831b 0xe543c38789014e 0x3f422b41d18ca6 0xf1422984cb08fa) (w 0x205c2b480a683bb 0x77458f82471246 0xf9432981d10096 0x16dc30d85fb146e)) (q (w 0xe6c1ca829f078a 0x1322053c9ab031a 0x1e243bb804b01f2 0x12c5ad84528097) (w 0x12e1ca83c50a16 0x11fc3bb810307d5 0x3e61e284530996 0x1ddc178833b07d5))) (q (q (w 0x636365847f097e 0x6340c980b10991 0xf142fd804b01f2 0x186c2db8aa50492) (w 0x61470d87f48097 0x1e5407c8463030e 0xe54124804b07ca 0x16dc30d8aa5078a)) (q (w 0x8040fc826b0bae 0x16dc30d829f014e 0x28c099404b8042 0x3a051c04907ca) (w 0xadc00740a78642 0xf145ff8d9681f3 0x89c11686f6831b 0x74638b843a8327)))) (q (q (q (w 0x77638e893b0eb1 0x1df40efc5290f91 0x7b664581e191fe 0x5a0f7cc8b0431) (w 0x180c2d441f9837a 0x2c3c4d9421588d6 0x89e1e286c10d86 0x20fa11ec5631d4d)) (q (w 0x15244384249905a 0x151460e425997aa 0x27d4118425984b2 0x11cc4b5808b015e) (w 0x83e107800e815f 0x222438589e90a25 0x4c1c5426d993a 0x3a137c0150016))) (q (q (w 0xccc007420b8416 0xf041e6823a84fb 0x96211dc623084e 0x32c41ef42818a6e) (w 0x18ac6c1428987ca 0x1bc42a58e50851b 0xa562e68a4a851f 0x1bb20fcc46b03f1)) (q (w 0x19c4007429b92b2 0xf3434981f0854f 0x7c62418487071a 0x1132155c701025d) (w 0x13ac42842af89fe 0x7fc5a08cfb0c36 0x193c33a800f073e 0xe7c2a085cd1496)))))))) (q (q (q (q (q (q (q (w 0xacc67f885c8567 0xace38b839f0a82 0xade15f84710d71 0x1f6215dc4eb1265) (w 0x7d40fe8d711d72 0x35416482c705c6 0x1bcc25784b318f6 0x4143d587e68597)) (q (w 0x132c60c83410186 0x46c1e28acf08a6 0x137c05f83cd1076 0x18ac15d88510596) (w 0x14741cf848f0322 0x217464e87070e56 0x28c432e864f13ae 0xb3c17282b310c2))) (q (q (w 0x300447f877e817f 0x1c1c05f884b067a 0x2fca05fc2b310c2 0x30e3838d09067e) (w 0xdd205fc0bf1d89 0x1c1c3cb88890d22 0x18cc69242b38186 0xdd40d685890f26)) (q (w 0x3a166c52906da 0x211c15982e1864e 0x22ca178cd73017e 0x386217bc6030aee) (w 0x1bec48342f98a8a 0xbf633789f085f7 0xcc442342ff807a 0xc361e28aa28613)))) (q (q (q (w 0x1a8c2d7819f0182 0x15d429a874f0d02 0x1994339800f1c32 0x1c4417d86fb0cea) (w 0x3a12060c309109a 0x7ec34085fd1646 0x176c6ac874f066e 0x21642bb892508f6)) (q (w 0x292c42b839714e2 0x1c44184884d0182 0x186437d873905ca 0x3b12060c2fb0b6e) (w 0x30443082fb07e2 0xc7e0ae88468183 0xbec30c8ce11d89 0x3c19988468643))) (q (q (w 0xbec184884d0042 0x30619088610182 0x8e217cc53505f1 0xbee30a802103fe) (w 0x217433a85bb001d 0x152442343098cda 0xc9e2338a1c8643 0x1aac496845310a1)) (q (w 0x215c23b8327018a 0x216470c8673051e 0x15642bb85750af2 0xc7c2d7428f8b9a) (w 0xa3c3a786950d52 0xa3e2e687110642 0x1bec72883091095 0xa3e190828f0d9e))))) (q (q (q (q (w 0x15e4049896512ad 0x19345f687510522 0x1a344ef86d30d9e 0x1734190828f0cca) (w 0x24fc2d7428f8e22 0x1afc4b285790ea6 0x1c4414789df0d9e 0x29cc42542918b9a)) (q (w 0xa4423588510182 0x17343888a5510ba 0xc244ba884a8523 0x38642ba85cd0e22) (w 0xa4614886730cca 0xbb430c8a7110b9 0x21445f686db0d9e 0x65442c846b0b2a))) (q (q (w 0x215c33280cd14a6 0xa442a2854105f2 0x173439c8711051e 0x656192884c819b) (w 0x2fe0668863017e 0x28aa066c13f0491 0x7d402f413f978e 0x25944e2862f104e)) (q (w 0x17f410b8de90332 0x30430a85b710a2 0x1d443408753120e 0x17e178886306ba) (w 0x21746198a8f108d 0x1d6c3a8868d00be 0xbc4431835d0e22 0xbc4426405f832a)))) (q (q (q (w 0x65664c88748183 0x242a0cccbdb001d 0x92637986e7188e 0xa3e23586290d7d) (w 0xfda148c0111135 0x61c5a142ed8c5a 0x524544838885f3 0xc26271848318a6)) (q (w 0x16b218fc32d001d 0x5f2190c4df0aee 0x7dc06b84550fce 0xb1416d8c8b05ba) (w 0x12e400e846081af 0x7606e8aab0a4e 0xc9e45b8065001d 0xaea194c3730325))) (q (q (w 0x28c428e864f17f2 0x9da15dc3af15de 0xffa196c65d0362 0xad400743339c06) (w 0x9d613a800e856b 0x3a109c213001d 0x19ec0074207840e 0xcfe33a800e866b)) (q (w 0x3a1a2c677001d 0x19f4007434f8cce 0x1ce039800e86a3 0x3a03ac075001d) (w 0x9a4133427984f2 0xd66134867e84cf 0x3a12fc25f001d 0x27bc007406b80d6)))))) (q (q (q (q (q (w 0xda6590800e86b7 0x3a1b8ca63001d 0x9a40f5437792ce 0xde66b3800e83d7) (w 0x3a1bdc7d7001d 0x3954007437d9b9a 0xe16310800e8703 0x3a1cdc995001d)) (q (w 0x1c7c007439f9652 0xeb63da800e8753 0x3a1d8c2690a5d 0x19ac00743d19826) (w 0xf66638800e87ab 0x3a1f2c821001d 0x20ac00743ed8d3a 0xaa6154800e87ef))) (q (q (w 0x3a1fcc69b001d 0x2d4007440189ae 0x102e1348734816b 0x3a20ace21001d) (w 0x74c0074425929a 0x1a6034800e83a7 0x3a09ec2690279 0xa3400740a98152)) (q (w 0x10f422084ae801f 0x2c1a4884e84d3 0x1dc13c428d8026 0x2294001884a80ef) (w 0x18ac6b8442f9136 0xb1411387f08877 0x21d443385b70c2a 0x54146422790da)))) (q (q (q (w 0x92c08b85fc851b 0x201440c879f048e 0x299c16380bd12e2 0x26ac17182db0cae) (w 0x338c2db8aaf146e 0x76c2fe40bd8c2a 0x28465c41db934a 0x92e1b6836f198e)) (q (w 0x1f2c40c87bb03b6 0x185416489710ee6 0x10f60fd82030b6e 0x92e30a85b70495) (w 0x24720a2c145070d 0x2af2221c91b0e0e 0xc46f444781fe 0xc488444990a2))) (q (q (w 0x77c10c444b90c2 0x113e4ec85e48433 0x9b2228c011114d 0x40c0c4426d8d22) (w 0x235c0b58e068207 0x9da0b5cda305ae 0x154a0c4c5c91ade 0x37840c44457858a)) (q (w 0x1bcc476445d9bae 0x234337860688bf 0x6ec22f8a491aae 0x1bcc31483af1d42) (w 0x1d222fc4eb08d6 0xa407882e303fe 0x12c4222848701aa 0x49446d8d57095e))))) (q (q (q (q (w 0x174c14e8a6a8053 0xa421386b50d72 0x11ac202845f1256 0x29e4258402989d6) (w 0xd3c6ab407581aa 0x1d417181ff068a 0x117c49584eb0052 0x11861b989f88053)) (q (w 0x3544f38a790965 0x27ac23088b112c6 0x231a014c4eb0052 0x1eec12981db0496) (w 0xad407f881f0f96 0x11543bb8773069e 0x7fc6eb81350266 0x26ac31881fb0406))) (q (q (w 0xfec022839113d6 0x23430a85b70806 0x117c49584eb08d6 0x8b44584253923a) (w 0x100e3118217088e 0x27ac2028075173d 0x94c01486cf0806 0xa648e84eb08d6)) (q (w 0x21fc129ccd91711 0x117c202c92b0807 0xcfc32785f6888f 0x111c498801f182a) (w 0x24ac27580290a66 0x174c18b402988be 0x85c17286bd049e 0x17ec2ff815f0d02)))) (q (q (q (w 0xad43f087bb078e 0x7ec10181ff0ee6 0x16dc6eb823903ea 0xa425d841f0c2a) (w 0x11ac22f892b0c5e 0xa6247812507a6 0x4d403ac39100e9 0xa8c052809d07ce)) (q (w 0x186c1ba836f04fe 0x375c3ae87cb03fe 0xf1e18f887e8547 0x23ac0ff82a3118e) (w 0xb8a151c4df0052 0x137c1518cbf00ea 0x1d601488eb0c36 0x4d45d9804908d1))) (q (q (w 0x7c51f413584fe 0x280c32783990b72 0x2d0445880371262 0x2c1c0ff85bb19c2) (w 0x1d41e688eb0c36 0xc9449840378052 0xdc46383c714f6 0x1e6201bc02911d6)) (q (w 0x424530891d0ca2 0xb3c43f81910a86 0x2ecc458811701aa 0x1d63798bd90306) (w 0xa8e16f89fb0a31 0x1b0422189b30f31 0x1ca40848a61090a 0x198c49888db051a))))))) (q (q (q (q (q (q (w 0x354327866d0cde 0x2ecc03a88b1022e 0xdbc67982a317b2 0x4941ba82a1053e) (w 0x24ac379802911d6 0x592014cb07006e 0xaf4315830f17f6 0x231a03ac34b006f)) (q (w 0xa6014816595fe 0x20ba151c4671875 0x5921a5c4a90456 0xa601489130006) (w 0x32740d8832d0ab5 0x6c43e7416582fa 0x253c239432d993a 0xf4415383b5052e))) (q (q (w 0xcb41cf83a9041e 0x24ac06d86f30c56 0x11744058585053a 0x244c1b3837512c2) (w 0x1cfc4988dd7003a 0x594053401d8052 0x7446389e11916 0xa439f89311bae)) (q (w 0xa653c8912803b 0x1cfc49883670242 0xa60018028852f 0xa60148297118d) (w 0x3744b180751161 0xc463812507a6 0x58c187814480eb 0x18a461f88b1057a)))) (q (q (q (w 0x67c03a88eb08d6 0xc46385d3003a 0x49c1798d4280eb 0xc5c557896303ea) (w 0x2bfc43f862b18fe 0x244c22f801d05ca 0x1f6a0a2c12500ea 0xf1454283e30256)) (q (w 0x24741e6883b0c32 0x58e0d081a711d6 0x37540b1872102ed 0xe3a0bbc87f0722) (w 0x17ac37385c51436 0x1cfc498843b02ee 0x20d422f86f30052 0x21fc03a891318fe))) (q (q (w 0x514458862b003a 0x12dc1c8816282ef 0xe344d380d509be 0x5dc0fa820905c6) (w 0x1cfc498862b18fe 0x244c22f86f30052 0x21fc0a288b100ea 0x82c0cc4029803a)) (q (w 0x167c0a8832882c7 0x231c15e830f006e 0x117c0a288b10052 0x49403a89130de6) (w 0x1cfc20189308053 0xa6014892b006f 0x21fc0d58323118d 0x21f200ec01d0052))))) (q (q (q (q (w 0x502014c325064e 0xb14726896305d6 0x1c94291852b144a 0x1564278821480eb) (w 0x21d45158af51932 0x211c31c841b01ea 0x38bc43f835d0006 0xa443482cf091e)) (q (w 0x147400188470626 0x219c01488690a4e 0x614020407580ea 0x1d603a85ee8283) (w 0x61429587090081 0x2bd439787291526 0x1d44368c991b2e 0xa4434848f1c5e))) (q (q (w 0x12ec046803b0083 0x39640018847020e 0x37c10281d90f4e 0x9dc3ae87b705ba) (w 0x194726872f0a56 0x1d439486c505b6 0x172083c02910d2 0x38240de80410112)) (q (w 0x1bec1898d410022 0x21fc0838867059e 0x123c03a8e2f1cb2 0xa44348003108e) (w 0x16f451a80aa8083 0x63457a81850b7e 0x21b464c803508a6 0x21fc3ad86fb0e2e)))) (q (q (q (w 0x4423b804110fa 0x21a4001884710ce 0x12ec046803b0052 0x219c00188470022) (w 0xa4434848f1c5e 0x1d637d89a880bb 0x1b242df8a3505b9 0x114c0c68af50ac6)) (q (w 0x1c5c00184771932 0x219c37d804110fa 0x21a42478e2f10fe 0x21b430c805d0052) (w 0x21a400188470022 0x21f400f88670052 0x8f420440ab8082 0x41e1ba836f04fe))) (q (q (w 0x52c08889270125 0x2aa454a80d50722 0x41413d8a2b0b12 0x41c0cf81a5012e) (w 0x11dc03083130f4a 0x2ac00884bb011a 0x211c4338e4d00ba 0x17601488690006)) (q (w 0x21e440d83351705 0x7d40fb81fb0072 0xb1c16e82db01aa 0x2dda01cc06103ae) (w 0x41449e8a2b0eb6 0x1ea402e807b012a 0x4401c877b0ee6 0x211c7268a250156)))))) (q (q (q (q (q (w 0x10443e87170006 0x38bc43f88670df6 0xe60148869091e 0x7d429a843b04b1) (w 0x21f401c8aaf0dde 0x1d6c38b8a550082 0x21f42478e2f10fe 0x17601488690082)) (q (w 0x10403dce5710f9 0xb1402e887906fe 0xad4496405d8072 0x21a401f80388157) (w 0x143c72b41078052 0x30bc19c8e4d155e 0x10443e803900ba 0xe6083802910d2))) (q (q (w 0x29d2020c32510d1 0x54c43f801f067e 0xe424785cf0b76 0x187a020c0410e2e) (w 0x1bbc16d81f51792 0xe4162804110f2 0x21fc01388748083 0x21a202ec3cf0782)) (q (w 0x6a443f41078eae 0x1044338039074a 0xe40208867020e 0xd1423381d28083) (w 0x1d5438d88710af2 0x180c0628adf0fa6 0x1f4c38d8870820f 0x11c449d414595be)))) (q (q (q (w 0xad408380c50d7a 0xf5c032887f0c06 0xe6401488691c5e 0x10443e8039091e) (w 0x62c3b3894a8053 0x219a01cc2f500c2 0x1a1c3a1404180ba 0x1e4c04284ff103a)) (q (w 0x1c1c0618aef0682 0x1354543887e80bb 0x54627f8742810b 0xacc3d68aef0e0e) (w 0x120c1fc885f10fa 0x24014887310ea 0x24841b984d510fe 0x219c2fa86810846))) (q (q (w 0x5de1cc8869010a 0x7cc2b387ad10f9 0xa44398bfd0e86 0x37940898878830b) (w 0x1b14383837f10fa 0xfe40148873030a 0x1a040bb84bb079a 0xdcc49089f90bea)) (q (w 0x135443f808510ce 0x21621188690732 0xa6a0bbc2a70c3d 0x1ca443f8705079e) (w 0x21f4438838d1462 0xeb452c837d0c9e 0x23c01e80b5070a 0x21401488730de6))))) (q (q (q (q (w 0x1d74110825a816b 0xdcc02041858f7a 0x1a1c0a8832e8083 0x1c1c0618a3115de) (w 0x21fc1ae824282a3 0x21f4671845d02a2 0x206410181fb1cae 0xc4c4238dd70eba)) (q (w 0x7d41cc82b5049e 0x5dc43c8151845a 0x6220c5c1f510d2 0xce40fd8107030a) (w 0xfc43f8879066e 0x258c0fa885b016a 0x219c03d80b590d2 0x54443341078316))) (q (q (w 0x1bcc43e8879016a 0xa443981070de2 0x10541c640b590d2 0x1474530864f0dda) (w 0x1b1450f80d50e52 0x21f416d82e30586 0x21cc379808f1cae 0x2d402080850052)) (q (w 0x11140c48466820f 0x641db807312e2 0x21cc242838d10e2 0x193c50f851d0052) (w 0x1612039c6c50e52 0x37bc1f984eb110a 0x32fc30d886d056a 0x1cc25984b70722)))) (q (q (q (w 0x1ca428e83ed0c9e 0x1b1450f886701aa 0x1c8c16d8aaf05c6 0x2d4042802910e6) (w 0x1ce03d810710f2 0x12c426f83cd1241 0x32fc1e985f30722 0x1b1401488730472)) (q (w 0xb8c06a8aaf10ce 0x54616d8a1f0a3a 0x1a043a18bfd0419 0x1bfc43f81d510ea) (w 0x186c43688c3045a 0x1ca421881510c26 0x2abc3628a1f10ce 0x1bc443e8ce305b6))) (q (q (w 0x41c43c80730da6 0x1040148873016a 0x21f466c887880e7 0xa443986f10de6) (w 0x187c243844e816b 0x23c53086ed007a 0x1ca443c851d0c9e 0xa44398cd9143e)) (q (w 0x1b1416180b50082 0x41e17180d505b6 0x79c1c683bb0c21 0xb0c020802910e6) (w 0x41c43e871705b6 0x21c41c8813c82a3 0x193c33986650bba 0x4f643c802910e6))))))))) (q (q (q (q (q (q (q (q (w 0x20cc3cf80190719 0x1cdc52588a30f7e 0x7c483887f027a 0x41c43e871702a2) (w 0xb1c164886701aa 0x2abc17182c30d92 0x104014887305b6 0x2f241f04041816a)) (q (w 0x21e40fa80b50c3e 0x21a4042804103fe 0x16c4089404180e6 0xe84562877080e7) (w 0x2d656283ea810b 0x1cc1f041078c16 0x379408940738052 0x202c06d832d10fa))) (q (q (w 0x375c0d5836f06ea 0xebc1768a49108e 0x104309861910da 0x21a401488730de6) (w 0x44c1f0413d80e6 0x21d42b0845282a3 0x3a5c6df870110fe 0x2abc16186cb10ce)) (q (w 0x7d4251886d05b6 0x10ec52485550a3e 0x10420b84210b86 0x18ac01488730de6) (w 0xdd40f28096830b 0x1974135843706da 0x287c39786c105b6 0x10464e8c8b0e56)))) (q (q (q (w 0x6146f2418b90d2 0x4f40a8851d0316 0x1ce014887300e6 0x37aa09ec45310d9) (w 0x54660c844d0852 0xac20a0c1410991 0x2e43b7816b0436 0x8c37385c5071e)) (q (w 0x2abc4b185e70776 0xa9c31583a9001e 0x21cc37985cf0082 0x616039820f0052) (w 0x46443a8c990399 0x395c0b5887d01ea 0x186401488730b9e 0x17141c784fd10da))) (q (q (w 0x179c6ea83bb0dce 0x18ac21d83a9001e 0x1bcc020839f054e 0x1cc107802910e6) (w 0x11a20b5c18510ce 0x326426441858342 0x12841cd80f08317 0x10041bb8487094a)) (q (w 0x1bcc20a8dbf090e 0x21d2078c02910e6 0x21b4021898f1366 0x9042f483af0956) (w 0x9d431c8de9042e 0xa443980c9018e 0x3792063c35d0df6 0x6fa0c6c51d15c6))))) (q (q (q (q (w 0x21d44368431150a 0x1b2c26f84eb0e52 0xb74571880b0d8a 0x63472b8a8910fa) (w 0x31c40d80ed108e 0x1b8437385c30b8a 0x10439c80f10b6a 0x21a401488730de6)) (q (w 0x31e0b580d500e6 0x18644c781950fd9 0x21b40218b6109fa 0xea41cf84ab1baa) (w 0x63472b887d0e0e 0x10436d85c30b8a 0x1cc01488730b9e 0x3c643f816b01aa))) (q (q (w 0x1bcc17181f51309 0x5ac06a802910e6 0x13fc48240f181e2 0x28c43838745159e) (w 0x31e06380f0831b 0x31c4338c4b02d5 0x36b2039c073054e 0x92c24480c30f06)) (q (w 0x10f4164875d0f96 0x258c17182dd19c6 0x104039887910d2 0x14401d818a818f) (w 0xf0c0638847020a 0x92c0af83370682 0x1f2c2ad87a50f76 0x80c3ae8773087a)))) (q (q (q (w 0x1b1436582c70592 0xb741718ce310ce 0x1042db861512c6 0x146434807310f2) (w 0x21d2063c0d500f6 0xe4422984b109be 0x1b3416c89ab0472 0x1cac28e84ff0a02)) (q (w 0x185401488730e16 0x1cc43c80410b6e 0xb9411340f180a2 0xcdc0ed89250156) (w 0x1c14125860303f6 0x1f4440b887f017a 0x10dc577872b0f86 0x193c32b844d0832))) (q (q (w 0x1042db86150052 0x1cc43c886919c6 0x2f6063807b01e2 0x175c397842d0899) (w 0x185401480f1017a 0x338c06380410b6e 0x2f6039887900f6 0xf4c271818b10e9)) (q (w 0x228436180bb0962 0x175c394875d0722 0xa443985d907b6 0x14402085b70c2a) (w 0x146039887919c6 0x1c942f989150471 0x1854014851d00a2 0x35bc64581890082)))))) (q (q (q (q (q (w 0x1cc43c845d108e 0x1644052851080a3 0x7940ed86910a26 0x287c16d81fb0496) (w 0x1f4440b805115de 0x35bc3de8419086e 0x338c05e81891916 0x185443480c700f6)) (q (w 0x1cc43c80410b6e 0x6bc09e887480a3 0x180c01488730642 0x21f43788e5080f7) (w 0xa4439864f0cb2 0x296028807310f2 0x1cc43c8d9b0081 0x2ee28e80a500a2))) (q (q (w 0x21f42d880a51b35 0x21e4020802915ee 0xbec05d805100e6 0x21e402088690052) (w 0xbea052c05100e6 0x10443480510052 0xa5205dc07310f2 0x21cc38b8d9b0c9e)) (q (w 0x275c43e80410052 0x21e4052887f00a2 0x14020c0bb00e6 0x375c2b6816480a3) (w 0x322c028884700e7 0x2abc506884680a3 0x219c014887301ae 0x18ac12a405180a2)))) (q (q (q (w 0x1d8c304897f108e 0x9e020802710fe 0xa24006c4590019 0x1d8c30486191932) (w 0x173c020802910fe 0x29625d83cd10da 0x11d436584f918f5 0x391475784530622)) (q (w 0x219c05287070ac2 0x19741fe87dd004e 0x21cc37980410c9e 0x21b464e8c8b0052) (w 0x9e25d8051079a 0x18244d987df1411 0x1b04294840f103a 0x28c4394872f10fe))) (q (q (w 0x14443683cd004e 0x9e64e8c8b0976 0xc244238dd702f9 0x1c1428e86f90166) (w 0x28c4394872f10fe 0x21d42418c8b0de6 0x1460148873004e 0x1d4c2ac800d0b15)) (q (w 0x193c3828725069a 0x5b2006c0410ec6 0x35c25b88670192 0xc242bd88471baa) (w 0x2cc595875304ce 0x21cc24186f3069a 0x1be468087630052 0x1cac28e871d0082))))) (q (q (q (q (w 0x9c43a86f9001a 0x18ac165400d80a2 0x3274429884709c6 0x1c1c01488730906) (w 0x3443f8aef0a3a 0x14432e802710ea 0x340538040801b 0x1041a68242801b)) (q (w 0x1a044d04027801a 0x1eb427f8743007a 0x2bbc518864f014e 0x104013887f0e0e) (w 0x115a013c00d0052 0xc6c63d86ed0e02 0x21d4326848309be 0x1d0c22985c30d02))) (q (q (w 0x13f427f85011baa 0x1bcc02087ad1b46 0x2bbc3838027001a 0xebc4368a310c9e) (w 0x104053802910e6 0x21b431482ba80a3 0x1eb427f850108a6 0x1441228875014e)) (q (w 0x1bcc0208aef0a3a 0x9c006802910e6 0xe0c147886c80a3 0x13fc280807b08a6) (w 0x1664014851d089a 0x2c0c16d407b8082 0x193c32e807b143e 0x249443a8c9d004e)))) (q (q (q (w 0x21fc2cc871d069a 0x1ee006804100a2 0x21b464c861302a1 0x12c425b83ab132e) (w 0xb7416d80d503ea 0x1ca439786c50a3a 0xd34492887500f6 0x21cc3798c9d0e3a)) (q (w 0x21fc2cc80270052 0x29c006804100a2 0x6c4053407b8082 0x10ac00d8ab304ee) (w 0xf8c397872b15c6 0x3264542815107be 0x10c30c84e510ea 0x1ec1c883af10da))) (q (q (w 0xa4439805110fe 0x36013800d0082 0x3443e83250081 0x6e1a68040801b) (w 0x29c00683f110f1 0x9e020832510fa 0xe6421c801b0289 0x10415e8763018a)) (q (w 0xa637c8df88037 0x29a00dc0270035 0x275c43e40278b76 0x21e40208325014e) (w 0x3600d887f001a 0xf140a8401b8396 0x14600e88628083 0x5540a7805b04c1))))))) (q (q (q (q (q (q (w 0x714006407b837a 0x2ee2a1800c814b 0x1ec6a086dd0966 0x2f618984ed0de6) (w 0x35405e87c71225 0x3205ec8b11262 0x32666c80c785c2 0x2f649880bd0809)) (q (w 0x452078cd77018d 0xf14542815f1832 0x3c4495813b006a 0x1b2416387290862) (w 0x23ac16e8ae30d8a 0x2f4458806f1262 0x244c03283d880df 0xba466880eb14ca))) (q (q (w 0x13c4030800d038a 0x24c4458831300de 0xcac006406f80a2 0x1be39f806e817b) (w 0xdcc3cc8a5903e1 0x20ec01e822d011e 0x456198800c81e3 0x4f639f82531261)) (q (w 0x18ac0158c7f1019 0x4f449580791162 0x34458801d10c6 0x741eb8912803b) (w 0x76037873f1262 0xa9c1be82e700ed 0x96c0b2837b063e 0x95c127805b042e)))) (q (q (q (w 0xb9418a82bd1a0a 0x18ac16e80231916 0x1bcc16282db03ea 0x24ac00e83d71226) (w 0xf444c486b680df 0xdec15a82a706fa 0x784379843b0c56 0x27dc03788c70b0a)) (q (w 0x7d41eb862b1226 0xb144958c8b05b6 0x72037c723003a 0x29a03bcb0703da) (w 0x264475861b19c2 0x1dc46383150386 0x341eb891301d6 0x16c04d406f80de))) (q (q (w 0x1be03783a280ef 0x273a01cc3c10071 0x121c61840798412 0x1bcc1d7830b01ca) (w 0x150c21d8e6a8137 0x24ac09c86f309da 0xb6c0fa806f006e 0x744b180d5058a)) (q (w 0x146200ec051001a 0xe344d340378436 0x3ac0064051801a 0xe452788e280df) (w 0x18bc31283c10796 0x7201cc4e900c2 0x6ec0b140eb9272 0x19745184139875e))))) (q (q (q (q (w 0x1a3c4f1413d8f26 0x4518891a828b 0x53c6cd88aa829f 0x193c210834f1a7e) (w 0x311c0218d990656 0xb3c37586df0dae 0x1b9437481450c9a 0x1ce42c089e304c6)) (q (w 0x53e21081b5038a 0x55c4628b471175 0x4940a786651a7e 0x193c21081c50386) (w 0x1b9437481450c9a 0x24320a7c9e304c6 0x24a20afc3f11cb2 0xd3c69f815f1b36))) (q (q (w 0x1ba4326864f0842 0x7742bf8ddd0dca 0x6d421086df028a 0x740b880e9038a) (w 0x278c13181c1029e 0x24ec34c875b0dae 0x70436f814f003a 0xe640ea414f93c6)) (q (w 0x57e36f86e90456 0x5164f18145029e 0x38ea0a7c3511199 0xf5c45d416380e2) (w 0x5ae462862b18fe 0x5b645281ed1221 0x39644748d971235 0x5c46b1855902da)))) (q (q (q (w 0x31fc0a3864f149e 0x18ac0218d050bce 0x1bac36f834b12ca 0x58c005811f13c6) (w 0x5ac07480550422 0x1b5c16781c3028a 0x6d40e2832b0dd2 0x51e254815e828b)) (q (w 0x7fc1f88aaf115d 0x7b4494415f859e 0x57c46088ab02d7 0x70c1678145028e) (w 0xb8419589e3038a 0x51e18e8178828b 0x5540a584cf0245 0x55608588ba8247))) (q (q (w 0x57e2a184ed134d 0x1bac36b82c302aa 0x40445e4171918a 0x2304521816509c6) (w 0x42c45d85bb1916 0x226c19588c502e2 0xb5416786eb0586 0x4062ac82e10032)) (q (w 0x48e18a80550245 0x4020b8c37f11c9 0x3a416b82cf0246 0xacc4574101828a) (w 0x1b5c0af8a870247 0x14240bc417d8dd6 0x10ec2f5800b0066 0x844315805502c6)))))) (q (q (q (q (q (w 0x7418e817d02ae 0xb5436b86e9024a 0x404170814501d2 0x17aa0b1c32b059e) (w 0xc4019817d8c56 0x1ba412e85ec8313 0x1924756418b8dae 0x34fc0c583b30772)) (q (w 0xc7418d81790a12 0x22920c5c6e50dd2 0x62a0cac8af0216 0x3a436b86e90312) (w 0xcac0b18195028a 0x58e16182cf05c2 0x62e161837f1219 0x62c03285bb1251))) (q (q (w 0xcac161819502c6 0x17b20b1c2cf05c2 0xeec108818b8cc6 0x7ba0cac6d70dd2) (w 0x162c49488ab08b6 0x6540b8c17106fe 0x14242a6800b0c62 0x156416181470a3a)) (q (w 0xcac167810105c2 0x57c62380e9028a 0x1b5c37582d502c6 0x2c3188170832b) (w 0x624468851d0a12 0x57c0ca80710066 0x4041958163188e 0x1b5c16186e90ab2)))) (q (q (q (w 0x3a416a82cf0dd6 0x1c424d410185c2 0x1a84356868d0016 0x1b7c18c87530eb2) (w 0x246a0b1c7650dca 0x2a2a0b8c01d0566 0x419e817109c6 0x4040b1801d0246)) (q (w 0x2442091c2cf05c2 0x24a20b8ce2f0566 0x179c486818980ca 0x1ba41bf82db03ea) (w 0x1a9c35086d70586 0x7418c87530eb2 0x1b9436f812302e2 0x48e195810105c2))) (q (q (w 0x55c00e868d03b9 0x1c400580670dbe 0x62c3758d63028e 0x1c401880330016) (w 0x1ba40928d63028e 0x57c080814501d2 0x1b5c37582d50246 0x19e108843a8063)) (q (w 0x7418c86030ea5 0x2c36b806680e3 0x48c01885370a8e 0xc40ab80708063) (w 0x1b5c092812302be 0xb5437586e50dbe 0x55446240318202 0xb8401882c30646))))) (q (q (q (q (w 0x1c66c788c480cf 0x16ec57782231181 0x226c4628163003a 0x3a40338323059e) (w 0xcac018810105c2 0x19e195886a8063 0xb5401882c30216 0x144a080c2e105ae)) (q (w 0x20546b7803f0a22 0x1c240fa864f11b2 0x322c39582db0e5e 0x2092091c3891a6a) (w 0x1fec28e81230646 0x33bc61888c90826 0xb0c37481011052 0x20e41c486eb0dae))) (q (q (w 0xb5c16a8031059e 0x20a403282e08203 0x40436b86eb02be 0x19c16a82d70062) (w 0xc601882d705aa 0x2182033c0651175 0x112445a410180ca 0x5160ae800c8247)) (q (w 0x4c146838b0075 0x24320a3c0150016 0x54c48641558b76 0xf041e641579182) (w 0x320aec84109b6 0x15cc15c415f8372 0x11c40e485b282c7 0x62e22588c482e3)))) (q (q (q (w 0x65606a80bb0211 0x666379853f14bd 0x2ff20d4c53b0019 0xb3c74641b18e0e) (w 0x6fe140800c8373 0x2fcc32e865500b9 0x7164828a3080bb 0x187a0e4c53d0019)) (q (w 0x12ac5de41cb92aa 0x120c03e808101a6 0x59c1ff407d8232 0x34e5b8814c8103) (w 0x121427685330965 0x6dc0f589da8233 0x3ee07d86b482cf 0x6620dbc5770039))) (q (q (w 0x292413787810dce 0xebc23586291d42 0x66637981bb09d6 0x24a05ac0b508d1) (w 0x8a411286e716d2 0xd6c12885e7062e 0xeec031862b041e 0x25415082a70752)) (q (w 0x3406a8183016a 0x6641ba827f053a 0x18e1b7812506ce 0x1b24394826b05b5) (w 0x1ca20ddc5fd08da 0x1e2c361847d0fce 0x1864470804d098e 0x327413881170376)))))))) (q (q (q (q (q (w 0x7430482e1158a 0x2d45ec8341030e 0x9fc0318133013a 0x3406d837506de) (w 0x18e0cc8195079a 0x15d42638dd51459 0x1bec59587530ab2 0xce400e889f0c06)) (q (w 0x298456281070912 0x6540cc80d511c2 0x6840d3800d0a86 0x64204ec337024e) (w 0x229c6df864f059e 0x11b436385b50e52 0x8d419c828503ca 0x18640d081a7020e))) (q (q (w 0x2745628489003a 0x2760ca8127034e 0x68404e808506d9 0x7402e8a30810b) (w 0x6541e680850c12 0x17603181a70332 0x18e296840d0cbd 0x7202ec05d018d)) (q (w 0x3a2448840858c06 0x2d62c482ae813b 0x1c1c39582cd0f59 0x23401d88de8267) (w 0x4409d873108a6 0x2d40998c8b0a02 0xcdc1ba872b0862 0xbc4063865506da)))) (q (q (q (w 0x2d604e87070e52 0x9cc00680f302b1 0x1a040868c8b056e 0x1d0c4148337027a) (w 0x2c7c5c98d05159e 0xa8400883130c56 0x10c432780c30caa 0x27438387290e56)) (q (w 0x25449740f3853a 0xcdc1a08469001e 0x2d4079818d059e 0x1ca4061864f0e56) (w 0xbc42e7809d0e0e 0x25454388a4812b 0x6340d08106812b 0x2d6383872b06de))) (q (q (w 0x2b143fe881100c5 0x2d41a08489080e 0x1c1c394872b0862 0xdd415080c680c7) (w 0x2542e78063034e 0x30c04e40b5813a 0x2d43df80c681e7 0x243204ac0f3012a)) (q (w 0x27404a80b58192 0x2d472b8910812b 0x2f41f88910813b 0x102a05ac09d121a) (w 0xc4c079c8571d12 0x221437483cd13ba 0x12ec05a88c3045a 0x2d604e8095003a))))) (q (q (w 0x7405a801101e5 0x27205ac09d012a 0x27605a88a502aa 0x25405ac71d0039) (w 0x23fc136837481e7 0x41e006832b1222 0x271a086c75b03a1 0xa8408689110a22)) (q (w 0x230c10b88a5020e 0x25400e8b0d06f6 0xf32083c09d011e 0x41c086c60905ee) (w 0x3cc04a801d013a 0x7425d8dc6820f 0x4ce04e8107012a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69825498636343),(1,5704785945),(2,12953510041),(5,128657491853445),(6,156),(7,135805525598252),(8,12282175574),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(13,12953329760),(14,2080894),(15,2105597),(16,3800484196077745479725),(19,12952838199),(20,1153061707037991102),(21,1044961019913592985),(23,900820541056540744),(24,12013772953),(26,900820541056557159),(27,255032272520084149441470267396),(28,968384433689403494),(29,110514207400032),(30,15638241382),(31,4362584119),(32,262474724200272274518681747529),(33,13423403111),(35,122609909063777),(37,255046176679795873351557554192),(39,527423212563747031865845940357),(40,9003002018649834012804),(43,855785096552431718),(44,8006846310722475065441),(46,604183958033314489805635264533),(47,1139545957937119256),(49,2576175534900271132476013210181648),(50,8389304365),(51,954868682507943981),(52,6789226074075198193708),(53,86321394720812),(54,75566866768464819942514851),(55,14295441557),(56,1135028616360886336),(57,563003285775425561),(58,9445881521095505600608),(59,55616491349508645672435767),(60,8560320671284668424328),(61,65288783485263500138414176),(62,40878710337944548478050622164568522899),(63,604181237950558181843465830497),(64,70125556787483128968052839),(65,125908377215139),(66,17248010336),(67,1144045712696524903),(70,14362927207),(71,15369789542),(73,11678236816),(74,116556756058177),(75,1765464384605634593),(76,7859218300091178885268),(77,1031448573777617049),(78,125358553333825),(79,9076897091780888379494),(81,3837251568588969656337),(82,10805780576),(83,1581100),(84,8560118009299960111148),(85,1153051260468592684),(87,4706036548646205154048640669245537),(88,3800421132487614685207),(89,9224480056518897189027),(90,2056318),(91,6493974569610130817120),(93,14832803936),(94,253),(95,139098422247448),(96,105563317854232),(97,69827377504303),(98,17114718310),(99,44),(100,1024101),(102,8449514115399297720422),(104,9335083942722574745655),(105,534854781217969165410344534152),(107,563003283426615321),(112,9445804952208547586144),(117,9445858986051112845408),(120,1126025815219691622),(121,138002937053249),(123,125909316288644),(124,12953460780),(125,77380034168492422027870305),(128,1134990674685698072),(129,391848905400533023),(131,9002965981049272303681),(132,9003002018100078084192),(133,68725181399085),(134,9408965503406217936992),(135,9076770979995400216723),(137,16980418780),(138,2072769),(139,243219671262896132),(140,9002997513396912554080),(141,38388006891180700553871405),(142,819742003801809042),(143,1099004218328031365),(144,121504424173632),(145,954873085051469896),(150,9445723876418057928800),(151,9076798001594171441248),(152,9003002017000365523109),(153,9002979498445224181825),(154,22065220718420842986545172),(155,954878033189175392),(156,73752924564655371119755308),(157,125906363555942),(159,609123930094064865855935275093),(160,2555846082366163931532538006831174),(161,8560081975006121369749),(162,11678261344),(163,8634058123378512625729),(164,9003002018649833939091),(167,71637488919837450334535724),(168,262474723942004343389129613382),(169,1026937271796539457),(171,1026937276158959716),(173,74356870965626973914816608),(174,1071984268086108262),(175,10805829728),(177,77379370009135229238321248),(178,4612122917072286138372),(179,9408893421072027959341),(180,31435871794170939535073345),(181,76170738801432542975549485),(182,76170148874917354989428781),(183,55314001523069623699431497),(184,9445723876415105015904),(187,1099004214166470700),(189,633895425966095133300089233584),(190,1099004218327990436),(191,34636696854536),(192,391858251786084374),(194,19646852556846721954684944),(196,1135032457134514221),(197,1135023667216056444),(199,7822320263809011974215),(200,1062975420436734130),(201,609140252252913194481826857062),(202,1098996520873361429),(204,125908377215072),(206,130857253134438),(209,9076870068534930620518),(212,14832853205),(215,9445723874768790487136),(216,572025879535558743),(217,633892403614634591978979000416),(219,122609975935072),(220,9076897086833690296503),(222,95668317397088),(223,128657692524640),(226,38388006958737444146200620),(227,626468995062080380987152965652),(228,16980353243),(229,9003042522453272117350),(231,88520954880096),(233,9445804952206936621100),(234,9076870068534930358374),(239,68725986926637),(242,468430992672546863),(244,1148555356684468320),(246,563003284097785901),(252,77379443782593026330927200),(259,11074297900),(261,125905155678252),(263,15369281580),(265,125905155432492),(268,37782843009599434375225389),(278,12282290278),(279,100616522457190),(280,819750800901554279),(283,75566940623002805772673187),(284,468429892221468708),(285,1058473469204021350),(287,9445723876418326364256),(289,140200484061280),(291,1648386740300103745),(292,1031449123533430937),(301,30239120072723),(302,1351735),(303,15771983916),(307,1053937981793255469),(308,9003078579843499704525),(311,128657491853511),(312,119687751796449950673780752),(315,217711691915340),(316,8707655929794820931628),(318,16979828780),(325,9408965512753543888998),(326,1053962173263577153),(328,864775246866546742),(337,9445777926760680521824),(338,32947139699608022293979154),(339,15906676780),(340,9445881513402212671532),(341,8191322759758202986592),(345,572025878662881325),(346,1450028),(367,4648863263041232551952),(368,1286188),(371,100067035111527),(374,1031441426146336871),(376,83571407069208),(378,15638012006),(380,6375792671),(381,3800484196078483677229),(382,77380255538428507475165389),(383,77380255538426858006224998),(384,57181383196717),(385,855785096552431766),(390,495452590638293065),(406,309514328596981177892571594756),(409,574467049787519346391555227801),(418,15906480172),(419,128108474212454),(420,729663412841750553),(423,15906725932),(428,9298226494919463764013),(429,125906430525484),(436,524332),(440,100616253939756),(441,16577388646),(444,130306758639660),(445,134155787354156),(447,6778404909),(448,6789149506284060475436),(452,108312768168068),(454,117112149655684),(460,1908838),(462,1108014716319080626),(463,125908377215020),(464,1783461189855322142),(466,8523522113),(468,15369535532),(469,8449599694788474732692),(470,9003069581441411350572),(472,77078318979169615522144281),(478,954875284611965060),(479,1026932878649892996),(484,16913014908),(486,14362935495),(487,17114783846),(488,1153047412648312876),(490,1067479020399124524),(491,8389402709),(498,1153052362329079852),(500,1148557008570073190),(503,16912449600),(504,68726389776429),(506,9408965512753544044734),(507,1148547663122972716),(517,9408974501250563678233),(520,1107986675685179536),(526,120407396073604),(527,968391031362732128),(530,1067472972682002476),(531,16040943718),(535,954868686333870134),(537,80999801004296306214174724),(540,1153052362061488304),(541,134156191047844),(543,116561655931021),(552,117658012532790),(553,463922444504809545),(555,12953501747),(560,15772082278),(562,140203773485158),(564,220701673461628944),(565,14027399264),(568,14026940512),(569,941364485729419361),(580,1783495275789672464),(587,3984965149814021595204),(590,1062977069368344687),(600,990910679573102740),(606,26295833830209098598187012),(610,130306959990909),(618,17114095718),(623,119311441764448),(627,119311441272928),(629,119311307448416),(630,119311307055200),(632,119310501748832),(633,977398781112287329),(634,4648867771588662247440),(636,977398780306587745),(646,16912449580),(647,29318849409574664082276370),(652,1697253593662961614852),(658,1031441426146426982),(665,121510733455456),(667,121510732996704),(673,121510330343520),(675,121509793472608),(683,1099004218328064201),(694,3020103685),(695,12913288357932669026334),(697,122610245099616),(698,140202699612256),(700,140202699120736),(703,1004422578033639521),(706,1157564759123951713),(713,122610379333728),(714,122610379268192),(716,141304358510688),(717,122610110832736),(720,141302076940384),(724,9445732885817342951520),(725,8191345279406278180960),(726,9445732885817342558304),(727,9445732885816805687392),(729,9445723876418527690848),(733,6778445869),(739,1148545463496335462),(741,129203757678755),(745,17248559200),(756,1062977070777794724),(759,8389361749),(764,76168304069934186304077908),(769,17249067104),(770,9003074083389892231270),(771,9003074083390160969830),(774,8560113499103262998630),(783,1099008066819752038),(816,12953460894),(836,1648386740300103726),(841,9076829499850306502758),(867,3837386685926860963862),(897,1031424930250555494),(920,118210252169369),(934,77380661339771582109180000),(938,1153061708313116862),(939,12953509990),(942,218259836411922),(952,3542067630215893598232),(953,216056316706820),(955,218255339962372),(958,309514329593226966059486396461),(960,73753109117679898526916813),(961,1783461189653897241),(964,3252489),(975,3099206139966084235268),(982,4686035997458246041645),(985,5704622085),(988,9003074085041038983270),(990,3252519),(991,572010483352444953),(1002,828762947354427494),(1004,3911115109376611991556),(1006,3252549),(1010,12885917760),(1029,53330676228116),(1034,1026909785281298532),(1041,963859390498111574),(1042,864780198695960640),(1044,954852191243370580),(1051,1130534360635875430),(1052,819744202422255670),(1053,125907370434662),(1056,1108016365787439206),(1057,1108014716520284262),(1058,824255499100815462),(1063,729666712316706840),(1065,572025878662717465),(1077,1134996176338190460),(1093,1783494179029786700),(1113,1153061709118423142),(1116,1135035763789889620),(1125,990909028023566468),(1126,1053962173800874068),(1127,120407396147332),(1128,990909029164671124),(1131,959351393092796563),(1132,8707894651364685938852),(1134,140200014717075),(1143,8449599696438547783828),(1145,130307496837164),(1147,1148538865957134493),(1148,8560320698775345209508),(1151,35737819275309),(1155,1153061708849668198),(1167,1153052362061512862),(1168,124258102992998),(1170,9445881521097653338208),(1174,1153051260469248096),(1175,9076653868811560362128),(1177,8449599696438547857609),(1183,12819243169),(1184,900820541996081253),(1188,15906611325),(1189,70125667436400930001584260),(1197,13422788680),(1201,450580),(1202,1450142),(1207,9224480056518695936147),(1208,26642636804),(1209,9445881521099733975223),(1214,1062975420436652134),(1216,1351730),(1218,1099008066820260004),(1225,9445732883614561083488),(1230,1153052362061512897),(1235,73752592536779443454361757),(1237,56631627382820),(1241,463924643527991334),(1242,391858252256043027),(1244,9003002020299303198868),(1245,70126147132839679772483746),(1250,9445881521099733450896),(1251,4161200166),(1259,69827377799213),(1260,108312969625746),(1261,140200014856346),(1265,95668317429913),(1279,1022438076189417620),(1281,16845357180),(1283,55617339931267281554931848),(1284,495452590436966473),(1287,75566866754954021261688934),(1288,2415992837),(1289,67102393575606632236425369),(1295,8389361715),(1298,696325),(1299,5704810521),(1301,51682885672982),(1304,8523849836),(1307,59380540940324),(1309,35737819283503),(1313,8449581680390569140357),(1314,855784546460967014),(1316,1099007517265797316),(1318,125357748953229),(1324,1044961022799683717),(1328,1130529415317069972),(1331,565253),(1332,972888033585070176),(1336,38085000704554443385512009),(1345,140754603065527),(1347,8523358263),(1348,9003002018649834406021),(1353,8389353557),(1354,50583374045252),(1356,50583374045204),(1359,571991241227903023),(1361,60480052568134),(1362,463926292795432998),(1363,391847256133091353),(1367,450596),(1369,47833453600787),(1371,130855172620390),(1378,26642587673),(1382,213857293451268),(1392,9445732870418139185206),(1393,8389361684),(1396,1153027620231119008),(1399,8523849820),(1400,9445795942809531424944),(1401,8389361700),(1402,47834460635158),(1405,959367336682528915),(1408,129757741613220),(1414,140203101831270),(1429,1153061708850094270),(1434,9445881518899032973502),(1440,59380608049188),(1444,1076417492459208742),(1446,140203706269879),(1454,999920078253867162),(1459,12913288357932669026327),(1462,140204712960220),(1471,5704663065),(1472,1053962173263904832),(1474,15905841277),(1475,16980115520),(1480,1053962173263822902),(1485,1044931881579372553),(1495,141304223744064),(1506,53330676416537),(1514,1135035763589218428),(1519,9445881521098123100343),(1524,1157550457016320096),(1532,1062977070777917636),(1538,1022435876964696212),(1551,604183656060523895077528502472),(1559,53330676473887),(1561,140754468774108),(1567,5704704025),(1573,1220663),(1575,4058752127208035762198),(1580,51682885673030),(1584,68726725304412),(1590,1351829),(1593,4612172464368527310916),(1605,8389402715),(1607,1031424381300129846),(1608,391851654649405465),(1609,3800421132487614578713),(1614,8389484589),(1619,1153052360450842800),(1635,468430992672432175),(1637,69827377766485),(1638,7969822189595405746312),(1640,7969817686545936883848),(1643,8389492787),(1644,8389435437),(1646,64382716314359581811826824),(1648,68726456885293),(1649,8389484645),(1652,16845996156),(1653,16980033590),(1662,122605680648274),(1666,8560320675682781962373),(1669,1787953793560887300),(1689,138550679928852),(1695,130307497607301),(1696,135252279746735),(1711,463926292661215268),(1712,59380406493220),(1717,130307497607292),(1720,1099007517265797284),(1723,6778363924),(1730,47832917008409),(1733,3099255686709012242450),(1737,572004985794387993),(1739,463922444504834121),(1741,59380540940333),(1743,9445804950007443751057),(1757,73753182891143744343056404),(1760,1053962173263970376),(1770,1053968221517553861),(1771,204819),(1774,9003002018100078125204),(1778,128657693253756),(1795,619044377030187124733630783666),(1796,1148518522240049296),(1802,1053967671761666148),(1804,1053962173263577112),(1812,79792941346134117385961476),(1815,116556756066369),(1830,696339),(1835,2072620),(1841,125357748199527),(1846,9261364529220120412373),(1848,3837386685926861209608),(1879,55617339782617703566205001),(1880,55617339782617703767531593),(1889,109413420777604),(1890,10200907800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c06780cb0299 0x6f4278806105ae 0x171c205816d10ae 0x11944208829033a) (w 0xd1c04a801d079e 0x41c04e808f023e 0x18141d6814e813f 0xfdc46640cb868e)) (q (w 0x82c41483d50c0e 0x27a065c0cb0426 0x7404e813307d2 0x1354414409f812a) (w 0x23344b7808f023e 0x155c07983cf013e 0x7404e8107011e 0x25bc4ec409f812a))) (q (q (w 0x5dc06587b90416 0x741e7809f054e 0xd1c079808f012a 0x22ca04fc09d020e) (w 0x180c0f4846b0e9a 0x4ec1a380f302da 0x25400e840b10ae 0x32e04e809f0dde)) (q (w 0x23fc617850f155d 0x43410b82dd04b6 0x4ec45282c5161a 0x74065840b10ae) (w 0x27c37780f3012a 0x63a04fc0c7013a 0x24240468ab30076 0x7dc19b879f124a)))) (q (q (q (w 0x258c557803f0046 0x180c20588570e3a 0x25400e80bd013e 0xb411882508197) (w 0xaa415183bd0012 0xa9c15a83a90156 0x32c107862b0c06 0x27404a801d05ca)) (q (w 0xa8c4664009813e 0x1d43a989650aea 0xd7431586031656 0x1c7400488a50df6) (w 0x2604e8095003a 0x102c133802b10ad 0x11c5b689db018e 0x1d4c0148b350d2a))) (q (q (w 0x1c7437d80091506 0x18ac04a801d06ba 0x102c42b4029813a 0x25400e81670626) (w 0x254205801c805b 0xac68288ce808f 0xb402388570626 0x2334014875b018e)) (q (w 0x2743158095003a 0x1cc4044857e8053 0x1d6c0238857125e 0x19345958b4d04be) (w 0x10842e186630d1a 0x1c7437d8009013a 0x25400e835d059e 0xac6828828805b))))) (q (q (q (q (w 0x22631588dd0626 0x19bc3ad8af116d9 0x27c02380c6813f 0x74014808910ae) (w 0xb404e862b012a 0x38245e288568053 0x74014829d057e 0xa61678009012a)) (q (w 0x9e2016cd0b0741 0x5b4004404785ce 0xb84006832b0052 0xa61eb8009801a) (w 0x72044cd0510d5 0x143c13e4095874a 0xbe44b1800d01b2 0x22cc10e809d955e))) (q (q (w 0x1c5c04a8559003e 0x271c19c809c813f 0x2760048ceb013e 0x27437d801f12e5) (w 0x15640048717012a 0xe441e18332803f 0x841808aa311d2 0x237404440218c2a)) (q (w 0x8449483130056 0x1a9c35789e31426 0xfd414586810d2a 0x1bec1ae8b4d0ea6) (w 0xc4308559001a 0x28ea010ca03003a 0x226557850f005a 0x393401088af05f2)))) (q (q (q (w 0xb8400487b31c5e 0x7e014801f001a 0xd74189813f0021 0x30bc04440218df6) (w 0x22401088ae8113 0x38bc726801d0062 0xc43080c70f66 0x7c004800d0052)) (q (w 0x25c14184328043 0xe841ba836d035a 0xb1c4b887730f22 0x28ac008402985b6) (w 0x1dcc3d281050063 0x17c172802903ee 0x1ecc00180950df6 0x60c01840979c9a))) (q (q (w 0x17c04b81a506de 0x2400180950df6 0x7e010801f1cae 0x33aa018ce570041) (w 0x2472687b30112 0x7e010801f0062 0x1ecc7268d0b05b5 0x1bcc20b87808063)) (q (w 0x3bc073886a80bf 0xc00f80be812b 0x2f449440978012 0x5c437d89c4813b) (w 0x22ac38e807580ea 0x122447f801d17d2 0x150c1ba81a70f06 0x3456280030012)))))) (q (q (q (q (q (w 0x18a04fc36d018e 0xa8405e89290006 0x27e063809f053e 0x2fa438e80750761) (w 0x2f4494809f003a 0xc0048543018e 0x5443954075801a 0x398c50483c50d82)) (q (w 0xcdc6c288aa813f 0x27c1e78243120e 0x13ac4728603048e 0xc00484df122e) (w 0x31c5628819193a 0x9c203ac73900ea 0xdd41b787430542 0x2bbc3d6878309fe))) (q (q (w 0x1d400e80c30e0e 0xc0638ac5193a 0xcac4944075813a 0x375c40580db065a) (w 0x1d40d5837506de 0xc0203ac0c7001a 0x1342c7861b07ba 0x2b340bf81870f0a)) (q (w 0xdd415081ff0052 0x36c0d58dd706de 0x1d41bf82c71aee 0x12f40c04029818e) (w 0x136150829f0742 0x280c2ac860317bd 0x49c24484c7003a 0xcdc0268375034e)))) (q (q (q (w 0xb1c36585bb115e 0xa405e837f12e2 0x1d46bb80db0192 0x6841d0404d818e) (w 0x25c4026836d06de 0x1d46bb80db06fe 0x107c474404d818e 0xe442ed89ab0c36)) (q (w 0x13448d84df0962 0x242a181ff0192 0xa405e800d0006 0xdfc3648d7701aa) (w 0x335a014c0c700ea 0x3546dd82dd0c9e 0x13ac49988ef0dce 0x2405d80290de6))) (q (q (w 0x129c46c404d8006 0x1bcc4c240758dce 0x7204ec0030012 0x269c006409f8aea) (w 0x7d403a809d0b8a 0x1b14394864f05c6 0x2ec01486f305ba 0x8ba03ac0030012)) (q (w 0x172c32682171692 0x3704309838d04ca 0x26e42f383b50776 0x1d44ff84b10966) (w 0x2ec01486f31cda 0x7d436480030012 0x1344b1889f05c6 0xb7436287290c9e))))) (q (q (q (q (w 0x1b9c24f88d880eb 0x235c67e8b5c8187 0x17147038389119e 0x12dc04e83bb0db6) (w 0xb0c05d86f314c2 0x13426f88e10d96 0x1ca432780750186 0xb8c0fa82dd0d8a)) (q (w 0x13600180090052 0x1d402684ab1601 0x1ca432780030012 0x7d401482dd0d8a) (w 0xa4379805d05c6 0xdba026c0030012 0xb8c135804d026a 0x17416e86c50e52))) (q (q (w 0xa400180090de6 0x1d40d3818480eb 0x1ca4364826b198e 0xb8c0fa81cb0c32) (w 0x1bcc02e82dd0d8a 0x13400180090052 0x79403182de80eb 0xdd41b681a70342)) (q (w 0x7d40e5861900ea 0xb8c4b186c50d92 0x173c026805d05ba 0xc00480290de6) (w 0x176379837a809b 0x202c06d8165018d 0x1360268dd71916 0x44c031c54f0019)))) (q (q (q (w 0x1d601480030012 0x27603a804d0a19 0x12dc258808100b1 0x26e447b84f880b3) (w 0x116402c83af1baa 0xe74022858f1172 0x1bec167817f030e 0x35445782df01e2)) (q (w 0x15b4405862b0112 0xa7c38e836f1bae 0x1efc1ba801d0542 0xa437981250356) (w 0x13403a80030012 0xda02cc09d001a 0x1b2c08b8aa70676 0x1b1c62784c9050e))) (q (q (w 0x664474856d0c32 0xc004802900b2 0xde04e8075009a 0x1b241b581e50a31) (w 0xb8c16e802d03ee 0xdc095812901fa 0x2742b68dd70c32 0x1640cc88e90092)) (q (w 0x13400180090052 0x1b4457402d80ea 0x137c0ca89a712c6 0xde2a186f30906) (w 0x246c1e2802d07c5 0x23a40068619006e 0x2401480590332 0xb603a804d0006))))))) (q (q (q (q (q (q (w 0x240788d93115d 0x7401b891b0006 0x13403a802d021a 0xa402c8199001a) (w 0xed467480030012 0x2402680290722 0x7d40be402d8006 0x35404a82e30b8a)) (q (w 0xc00480290de6 0xb40068075009a 0x12146b58190806f 0x1bcc01b84b711a2) (w 0x1642a1804d0052 0xb400680030012 0x20ec25d83cc8053 0x92404d402d8022))) (q (q (w 0x16542cd8c1e806f 0x22ea024c6dd0d9e 0x38bc004404d8012 0x1b60a9800880b3) (w 0xf42007c2a7001d 0x18ac0154075856a 0x20618780cc8057 0x26ea044c6f30271)) (q (w 0x14c027409585a2 0x14e27881f8809f 0x1ea04dc08f05fd 0xa84025407b8626) (w 0x27601681928097 0x1f2061c343153d 0x1bec00e407d85a6 0x32e37c801c8193)))) (q (q (q (w 0x72066c7190039 0xf3c00e40cf8e36 0x36e3ad801c81b3 0x72079c7630039) (w 0x31400e40fd86ba 0x416346801c818b 0x72083c6950039 0x15ec00e410d86a6)) (q (w 0x49e1b2801c822f 0x72094c3630039 0xd5c00e412b86aa 0x4d61b0801c8267) (w 0x7209cc35f0039 0x15e400e413b8b32 0x4fe3aa801c827b 0x720a7c7510039))) (q (q (w 0x1d3c00e41538ea6 0x21e39c8086803b 0x320aac7390b09 0x1544006415982c2) (w 0x59e2a6800c82c3 0x32073c0e70019 0xc8c00640e381c6 0x5c60e1800c82db)) (q (w 0x320bec1c10019 0x5cc006417582ea 0x3be077800c82e7 0x32074c0e90019) (w 0x6d4006406b80d6 0x60629b800c82ff 0x320c1c5470019 0xc34062400d82f2))))) (q (q (q (q (w 0x41c0a741798d02 0x6364b28ca6830b 0x38e07480e31049 0x15640db8d971179) (w 0x63e0e48b8081d3 0x1f620c8c0fd1489 0xb8c16d80df058e 0x5860b0818e81bf)) (q (w 0x63e03780bb0961 0x20920c9c1a91371 0xe320d0c0e701de 0x1bc6ee41a581de) (w 0x38617a80e0834f 0xc0a0d5c0c5156d 0x9340888cd1127e 0x89427780610702))) (q (q (w 0x6b617a8d9e8223 0x3340dac26f0345 0x6ee06c86e1019e 0x38520e0c0c90039) (w 0x2e020e1c0cf019a 0x2140e041c9851a 0x3ac06c81b48383 0x247a0dac0850376)) (q (w 0x740a785950336 0x26720cdc39901b2 0x72e317846b0ba6 0x4ae099812b0125) (w 0x4ba0e6c0850335 0x26d2097c1b70196 0x1ef43bb821f08fe 0xa1c34482011032)))) (q (q (q (w 0xf145048a3703b2 0x16dc097891b154a 0x2f4474819b0086 0x114a0e8c0850c9e) (w 0x5061e283950282 0x190c320894903a1 0x2f422083590c62 0x744397892883a3)) (q (w 0x74605e864f0a3a 0x175c0a080c50335 0x1b0436187090e16 0x208c30d872d0e0a) (w 0x540098dc1025e 0xde470a826f0016 0x193c28e81d1069e 0x50629980850882))) (q (q (w 0x7460db80cb0039 0x244430d8397092d 0x31ca0ecc8e91252 0x31820edc64f0a3a) (w 0x10920eec64f0a3a 0x7742ec81ff0302 0x76432781db072e 0x2f428e864f0282)) (q (w 0x33c0668dc083b7 0x11040c08dc083bb 0x1941a741e183b6 0x7640ed88df03c2) (w 0x2f428e864f0282 0x3140dd819a83b7 0x11040ed86131cc6 0x9dc39341db810a)))))) (q (q (q (q (q (w 0x2c4177821b0eee 0x4fc0e083371156 0xf142ac84c91566 0x941c981cd1b2e) (w 0x245c54c8477152a 0x214327851d03a2 0x2f428e864f03b2 0x70c0a0890d11ca)) (q (w 0x3852012c44103b6 0x76c01286410302 0x6046b540258882 0x472012c0251292) (w 0x4fc0cb81c9021a 0x32c26984dd09ce 0x2c6009826f036e 0x2b409f812b0391))) (q (q (w 0xfec1ff859309e2 0x5400986bd0712 0x198c3148d3f04de 0x9423580850882) (w 0x3e427881c8815b 0x9bc23586bd07f6 0x54009800b0712 0x21422083590c5e)) (q (w 0x2e05e80ad004a 0x4e0648129029d 0x62a00ac62f0049 0x24fc00b84eb0e5e) (w 0x2140c6813d027e 0x23401d80bd08d6 0x21435e864f0a3a 0x2140cd802508d6)))) (q (q (q (w 0x4f409f40ad8c86 0x2b416086610256 0x21400580150d7a 0x2e0c0802508d6) (w 0x1b8c06780cd0161 0x214220800b03a2 0x233414681208017 0x2f540bd84eb09e2)) (q (w 0x11ac0428441017a 0x1a94320869f004a 0x22005c1810016 0x5617880098006) (w 0x762012c4c50015 0x35ac327851d0176 0x2b605e8181004a 0x945ea86410395))) (q (q (w 0x2b405e84410302 0x231405d806c815b 0x6040128d6b015a 0x1ae2056c0bd0016) (w 0x2c605686b70b42 0x40c06185bb08d1 0x28442288af058a 0x1841b7836d053a)) (q (w 0x186c47480391236 0x18541b3802910c2 0x22bc1678a448073 0xe4061c337067a) (w 0xe601488610c2a 0x8b4208805b1089 0xdcc1b6829d0626 0x3abc2b5846881f3))))) (q (q (q (q (w 0x4442fc404b8096 0x8e404c81f503fe 0x16dc663804b11d2 0x67c0508afb01f2) (w 0xc4c008836f06da 0xe454388af091e 0x24a025c02910c2 0x17e44358ccd009e)) (q (w 0x7fc66e806906e2 0x8e4277806103ea 0x13e189848f11d2 0x13c75787411411) (w 0x12c06185b7011a 0x22bc00883130976 0xa44308039150e 0xe603680bd1252))) (q (q (w 0x3cc0a7404b87de 0x7441e6404f818a 0xa445e40698346 0x286014886080db) (w 0x31409581bb009d 0x3240a740c381b2 0xcdc0a740f9821a 0x7b408180850ee2)) (q (w 0x22aa088c029058a 0x217416182c50322 0x864455411d8052 0x2e440a80550c1a) (w 0xa442e8c8b02ca 0x44448b4121993a 0x48404280b503a2 0xe6406c80c51082)))) (q (q (q (w 0xb6c16e802303ea 0x4c03d4111823a 0x21408888ab106e 0xe64420812109da) (w 0xb6c06a802303ea 0x194486811d05ba 0xa442e80d9018a 0x32407e83068027)) (q (w 0x10e423880c28047 0x712088c0c50d7a 0x1c1c0d8872b1916 0x48608580c6823b) (w 0x22ac16280bd1252 0x1dc0954141921a 0xc5415e8387066e 0x1de037817101e6))) (q (q (w 0x6dc006805501a5 0x8fc2d68a4d077e 0x2ec0c78be9035e 0x50403780a509da) (w 0x22ac05e816a801b 0x50403b88c1001a 0x442006c8ab018e 0x1de15e83990276)) (q (w 0x2174014816d1181 0x2a1c460400d801a 0x3600688ab02da 0x34e06380bd0311) (w 0x6c086830f15d1 0x3504049401b8276 0xc4c064817d02fe 0x2304006802910ba)))))))) (q (q (q (q (q (q (q (w 0x3d410b86c6821b 0xb3c07e8023060a 0x239473180238192 0x1bc009810d0132) (w 0xa442e80110626 0x2f449480c71182 0x5b4069890d001a 0x34e429885c8027)) (q (w 0x2394490811b1d5d 0x12ec04c89ff079a 0x44189806f09da 0x123c05d885d014a) (w 0x31c46081570052 0x2f44948013001a 0xacc494409982da 0x26400980c7017a))) (q (q (w 0x230400280d2821b 0x24a40098099021a 0x1600680c7017a 0x16ba006c13d00a5) (w 0x3f402b4013827a 0x6b421c80c280a7 0x61202bc0f305ea 0x24a04cc0b50272)) (q (w 0x3aa061c299026a 0x4140e940d3819e 0x27c0c180ad028e 0x11ac00b85b3027a) (w 0x358445a4017810a 0x12404c809281fb 0x16cc2d68471027a 0x4fa024c085047e)))) (q (q (q (w 0x2fc43040938252 0x2fe278812c8133 0x742006c0910019 0x24a048c0cd020a) (w 0x27c2d44093820e 0xf92005c00b06f2 0x8b40d540cd818a 0x4361168ab6820b)) (q (w 0x2d40e880c302a5 0x12061c1b70196 0x340c641118b76 0x31a08dc46b018a) (w 0x2f4033c8c500ce 0x11ac0af818c8253 0x3f451b80c5035e 0x231432c80bb03fe))) (q (q (w 0x2f400280c70252 0x14ac13b40fd810a 0x2d0439787290eba 0xa9455741299c9a) (w 0x227a096c8a70257 0x3340968a710256 0x4a432786570156 0x2ae7268ce31526)) (q (w 0x294035805b016d 0x3ac6e0405b856a 0xd3c1a280bf03ba 0x185430d80cd004a) (w 0xde2012c0a50156 0x5e40b483e501a6 0x294278801680d7 0x23a430d806a802f))))) (q (q (q (q (w 0x11ac005892c80d7 0x2e03582b509e2 0xba012c0251236 0x4a432780cd14e2) (w 0x25040d5406b8022 0x5c1e6806b0c2a 0x13401280110016 0x37c0fd87d88017)) (q (w 0x14ac7268a2519c6 0x5e04c85ef0a46 0x21402680030016 0x9602d80c28017) (w 0x9202dc1cf1325 0x1407e800b010a 0x1340018005002e 0xbc082400b81fa))) (q (q (w 0x21408d4017879a 0x1ae2dd88ae804b 0x357c0bc83cd0219 0x2343ea409987a6) (w 0x23a4030803b001a 0x246c0ff80850132 0x14032806b0626 0x21402d80c280d7)) (q (w 0x13403584e7036e 0xc080405b8016 0x3f402d804d0016 0x6bc0244003817a) (w 0xc27680a50176 0x444762800b810a 0x1b9c13483588093 0x75427580e10da6)))) (q (q (q (w 0x8b4230808510a2 0xfc4309861b018a 0x212c76280c919c2 0xc00588610092) (w 0x2f407e8029000a 0x19646cd80768007 0x2e0018005014e 0xc0058027115d)) (q (w 0x2f4001801b000a 0x39c07783488007 0x6e1eb88c48017 0x31c0028cd91189) (w 0xc4c1168052804f 0x336417d85bb115e 0x42010c021091e 0x5e44f80170976))) (q (q (w 0x9c06380210009 0x23fc3be40038006 0x126014884a8043 0x9c0018cd90141) (w 0xe05e80c7000a 0xa00bc1ed002d 0xfc41e44027822a 0x9e0018005004e)) (q (w 0xb6a029c2bd00ad 0x3140ff80f908ae 0xc0798005004e 0x14e0628052804f) (w 0x227a013c0b5004d 0x15c42888e901ae 0x13c07c81330cc2 0x13e06280f301b2)))))) (q (q (q (q (q (w 0xe0018027014d 0x9e00180390fc9 0xc01381150095 0x9c4eb8004804f) (w 0xa4c04340038006 0xe00180c6800b 0x9e0b381a91c31 0xe607780e7109d)) (q (w 0xa025c5cf0005 0x210c0da405780ba 0x23c01e805f018a 0x35c202dc00301b2) (w 0x27201ec003007a 0xc1b98081061e 0x1ae24281b880bb 0x1fe00186f300fd))) (q (q (w 0xa040c6f30005 0x19b40014099875e 0x2863158002813b 0xa053c2a70005) (w 0x171400140ab8b86 0x2fe2f48002816f 0xa061c5e70005 0xeec00140cd8bca)) (q (w 0x37e1da800281a7 0xa070c5df0005 0x12c1d340e78cde 0x3e61d9800281d7) (w 0xa07ec2110005 0x198c00141058412 0x4461ad8002821b 0xa08aca590005)))) (q (q (q (w 0x30cc001411b91b2 0x4ae34980028253 0xa096cbf90005 0x23cc00141339ad6) (w 0x4e66ea8002826b 0xa09dca430005 0x35c4001413d991e 0x5061cf8002827f)) (q (w 0xa0a3c3a90005 0xeb40014095812a 0x54e7038002829f 0xa03ac0750005) (w 0x149400141579a7e 0x23e047800282bf 0xa0b3c61f0005 0x292400141699076))) (q (q (w 0x5c6176800282d7 0xa0bccd050005 0x1c0c001411f823e 0x5f60e3800282f7) (w 0xa0bfc3ab0005 0x674001418191f2 0x61617e80028307 0xa068c0d10005)) (q (w 0x20c001418992fa 0xae01580028107 0xa059c0b30005 0x44c001418b846e) (w 0x26e04d80028227 0xa007c00f0005 0x1e4001418d841e 0x226044800280f3))))) (q (q (q (q (w 0xa0c7c2a30005 0x3c40014037806e 0x5de0bb800281e3 0xa0c8c43b0005) (w 0x664001402d805a 0x17e02f8002832f 0xa025c04b0239 0x2e1408d400381ee)) (q (w 0x28c4327816681ef 0x47612e811b8102 0x304014889b118a 0x2a1c45e416782da) (w 0x66604081a9034e 0x3dc0cc803d0271 0x974000808f0102 0x229a01ec16702da))) (q (q (w 0x1cac28e81a70096 0x20401e889b0566 0xf60b6870702ce 0x8cc41c80b10291) (w 0x8ec21380d303c6 0x17c0cb8b9102d6 0x13b404780810732 0x4f2025c0810232)) (q (w 0x47408d804b01ca 0x231201ec167007a 0x5b401e88af150e 0x12e0408176807b) (w 0x2e442780c502b9 0x322c0b28399022a 0x12c55780d703fa 0x12e01e808f02be)))) (q (q (q (w 0x13e40ac81170a35 0x33c0d48193083a 0x12a06bc38d0102 0x322c039404b84ba) (w 0x12c425805700e7 0x6d404883cc8097 0x17c062808500b6 0x12c1cc8197011e)) (q (w 0x226a025c723007a 0x2f40b3405781a2 0x17e09a818880b7 0x231409980cf009d) (w 0x62402f88610052 0x45c1e6404f87a6 0x3ec00e81a30266 0x3141cc809b0376))) (q (q (w 0x13c06c808f01e6 0xa4462805b0102 0x231403b804b10c2 0x16c02588610052) (w 0x174060401d817a 0x13e03e81388097 0x16e06980ef00fd 0xf3202ec05d1189)) (q (w 0x23c0c480cd009e 0x191c5c283730102 0x46c0b480f10256 0xdcc11681830732) (w 0x74040802900ba 0x12e00e80810096 0x74025871701e1 0x13e06281828097))))))) (q (q (q (q (q (q (w 0xb200ec04b003a 0xf601e801d006e 0x21041e68ec3141d 0x740408037022a) (w 0x3141cc808f0346 0x2f401e80b501b2 0xf61c880be803b 0x2312025c6d7023d)) (q (w 0x226c162804d0242 0x2f40b6801d003e 0x7402c806680bb 0x14e029805f82da) (w 0xb140638b7f0201 0x9400e804d085e 0x9602e805f00a6 0x1a2029c2c50215))) (q (q (w 0x36404780c5010a 0x14e029889a80d3 0x31404281850375 0x17c03486d1011e) (w 0x2f402e8399004a 0x31a02ec757004b 0x174033405f80ca 0x92033c01d002a)) (q (w 0x5ea027c067009e 0x2bd2016c02d00c2 0xb4027406796ce 0x25c5c3804f804a) (w 0xb400e805d009e 0x3f41c6401d804a 0x264040817f096e 0x69425740258106)))) (q (q (q (w 0x13ac05d80890962 0x30a016c0810132 0x142027c0b7040e 0x602028c05b0102) (w 0x2040ca405d820a 0x19e0338c5880d3 0x28c10e818709e9 0x3fc6498c910996)) (q (w 0xad421a80ae80ef 0x2840a08075028e 0xa445a407d803a 0x214c03e407f82da) (w 0x1c8c18b80c102aa 0x258c44d407d82da 0x30403e802900d2 0x114738406982da))) (q (q (w 0x740a381110722 0x2bbc64e8150808b 0x1a403683c5008a 0x1fc30c848f062e) (w 0x5b4060807d032e 0xa44624069803a 0x5b402b407d82da 0x304034807d0052)) (q (w 0x30fc217405782da 0x5b402b804d0182 0x11cc045808680af 0x50406f81910d6e) (w 0x1d40a3818d056a 0x740508081014e 0x3040aa807300d3 0x26ca043c16d0e46))))) (q (q (q (q (w 0x56c0368e711736 0x34c06183890b6a 0x63415a804f0722 0x2040538147001e) (w 0x65c03f86190086 0x3e0b6801d0142 0x15cc63680030301 0x137c084815b1512)) (q (w 0x20438084830556 0x22600e81970086 0x1474044804100d9 0x2842478aef193a) (w 0x65c03f8619001e 0x21c02b816d003a 0x44a020c16d0182 0x10403e805780c6))) (q (q (w 0x1f92020c16d0182 0x104026801500be 0x27c28d401582da 0xc0d480d702b2) (w 0x4e40d086e10dce 0x53c02780c301a6 0x2840c681470282 0x5b404080a7002a)) (q (w 0x51c1c88a268083 0x5b44268041009a 0x5b4039884c8083 0x2ebc031812880bf) (w 0x21c02f88c4810f 0x17e0b68041002a 0x741e2861900ed 0x4b409880be80ef)))) (q (q (q (w 0x51400940878102 0x1afc009c2ad12ca 0x21c1c883df08b2 0x22f41e28619010a) (w 0x65c45a8043025e 0x21e0b6801d0176 0x1bb40d080e1096d 0x33c24280950316)) (q (w 0x21c073810d0392 0x5406480810142 0x1dc44d816d0176 0x22d4021812f117a) (w 0x54426805f032e 0x5f202fc16d003a 0x27428e81610156 0x1cc03e80dd0226))) (q (q (w 0x17c02680a102da 0x1060b6884d0082 0x6ca009c0850025 0x41c04f8163028a) (w 0x63c35e810d0392 0x21423580130d7e 0x2b82009c16d002a 0x4c09180e912c6)) (q (w 0x134426807101ba 0x5b400a8085017a 0x10402f80a1003a 0x4e400580d68027) (w 0x50409f804f01a6 0x54050818d028e 0x2e05380810026 0x34c09c803901ad)))))) (q (q (q (q (q (w 0x51c0a0804f0322 0x20400a80a1031a 0x2182005c00b014e 0xc5c022404180fa) (w 0x740b68619001e 0x54021812f00da 0x74005802d00fe 0x4a005cec502da)) (q (w 0x9c012400f8052 0x264041816b0072 0x35c0a940258102 0x2cc25b805b1196) (w 0x20400a80cb016a 0x26040c8402d8906 0x20428e8027143e 0x2cc01c802c804f))) (q (q (w 0x540658081016a 0x324035402d8906 0x2dc08280490302 0xb427c805103da) (w 0x540508025004e 0x4c007800b0102 0x18c06d8128801f 0x3c012c041002a)) (q (w 0xb6c5598d8a801f 0x32740a88a1f15c6 0x4bc30c8859078a 0xa40cb804310a2) (w 0x2c2478013002a 0x2e012801d001e 0x240268101018d 0x5b4009800b012e)))) (q (q (q (w 0x226a005c1250013 0x22f4000856102de 0x22d4577851d034e 0x74004808102e2) (w 0xacc034400182da 0x5b439181550002 0xc0fa81808003 0x4ec0878193155e)) (q (w 0x32c24184e30522 0x5c402180810976 0x3e00e816d0012 0x258c0fe8ab302c9) (w 0xc4c0114013955e 0x22f41e280131136 0x5c445a8619001e 0x322c00e816d0012))) (q (q (w 0x3e00080a1018e 0x16d422c849d1411 0x6341c880c307be 0x29c05082b5028e) (w 0x4e00e83c50c32 0x12d4001805d0711 0x138c09d810f0326 0x10c04080cb0906)) (q (w 0x5600e8009006e 0x114200bc0170011 0x2842010c0090042 0x2c1f18e2903fa) (w 0x2c53380ea8017 0xf1444587dd0f12 0x5c30c81df0042 0xdc24780a1002a))))) (q (q (q (q (w 0x2400e8c9d1916 0x1bc00780c70002 0x15c46240018012 0x246a007c16d0002) (w 0x4fc6f28013034e 0x395c47480a1031a 0x2401b80010102 0xdc02b88e88027)) (q (w 0xf1455940178012 0x5419c891b0a1e 0xfc5578963185e 0x74000806f150e) (w 0x3ac401140158012 0x5445780110626 0x3c30c80130142 0x2400e8001002e))) (q (q (w 0x4e4602400180ae 0x46427681910302 0x28400480010102 0xab434780b0801f) (w 0x2abc57988af00f6 0x12cc25a851d0272 0x7d408280fd071a 0x46427680a1001e)) (q (w 0x2f400480010102 0x193c0fa80c28003 0xb74362872905c6 0x3b400180d50102) (w 0x24050800101ca 0x17e40158d328007 0x39406a848f0006 0x605e80090002)))) (q (q (q (w 0xe000816d0099 0x5b4000801f0035 0x11c128400f8006 0x740c680550066) (w 0x105c00240138012 0x7421f83bd04f2 0x1c42d540058002 0x6f40a684d100b2)) (q (w 0x13c401d8079011a 0x1ae4042800500c2 0x4c1c4813700ea 0x63415a8147001e) (w 0x5b400080a70142 0x1672b801d0012 0xc4c01580a90711 0x2405082b5028e))) (q (q (w 0x3e45344005800a 0x3e004805509e2 0xec2d481b70119 0x74042846b09e2) (w 0x14c00240138012 0x5b4462800302da 0x184007894a802b 0xa007c00909e2)) (q (w 0x6fc2d6401780ca 0x21427381b70122 0x2fa00dc009014a 0x19c1c884fd02ae) (w 0x6c48d83c50016 0x39344048acd0f0a 0x3f455781f70062 0x21ac30c82c50032))))))))) (q (q (q (q (w 0x3c00b895b115e 0x7400180a100b2 0x2b4496400f8002 0x214006801312ca) (w 0x4cc01e400d8012 0x15bc3c284fd0016 0x40c2298809159a 0xc47268477078a)) (q (w 0x2abc00d81fd1236 0x22bc4ad82c50c32 0x75c082800d002e 0x7402c80a1001e) (w 0x7c007c0010006 0x4e0008005002a 0x24bc27986e90095 0x259415f8127199a))) (q (q (w 0x2094064805502f2 0xc4c01584bb1996 0x231400980a10022 0xc0b680090002) (w 0x25940de8a06802b 0x209402a8179055a 0x2405083130056 0x56009801502da)) (q (w 0x52c02a801710d5 0x24c57a81bd01ea 0xbc22983c50ab2 0xc4c015800d08ee) (w 0x7c02c80850022 0x400e80030012 0x2f40028013002a 0xb9c0b98278800b)))) (q (q (q (w 0x29c0c682b50286 0x12009c009003a 0x560b6889b1896 0x54002802b01c5) (w 0x4a00ac16d0012 0x7c00780050142 0xba007c001002a 0xc4c00680350046)) (q (w 0x164004801d0022 0x5400f800f0023 0x5d4089400f8002 0xda2002c005001e) (w 0x3e0b688c5002e 0x1d2009c00100b1 0x560008147026e 0x2427380cb021d))) (q (q (w 0x4c04280148013 0x3c00f8005000e 0x4cc05f40078002 0x2c033839109fa) (w 0x2b343b98785100e 0xb6c0fa81f703fa 0x246c1628619078a 0x5c00488af12b6)) (q (w 0x2e4050800d0086 0x400e800300b2 0x3c00f8005000e 0x3c00f80110002) (w 0xbd0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h33 h44 h56 h58 h59 h60 h64 h84 h93 h94 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,Z1868,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z315 7),Z4000,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R Z2086 u33 33),Z2806⟩,⟨⟨Z509,Z4128,Z509,Z509⟩,Z1387,(R u37 Z2281 37),(R u121 Z3041 121)⟩,⟨(R u7 Z714 7),(R u94 Z1645 94),Z2432,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1901 101),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,Z2147,(R u120 Z2887 120)⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,(R u94 (R u93 Z1528 93) 94),Z2332,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z764,(R Z1734 u33 33),Z2475,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1005 84),(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z401 1),Z4073,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1228 120),Z2185,(R u57 Z2923 57)⟩,⟨Z581,Z1563,Z2367,Z3231⟩,⟨Z795,Z1763,(R u121 Z2516 121),Z3505⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3958,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u93 Z1060 93),(R Z2034 u56 56),(R Z2777 u56 56)⟩,⟨⟨(R Z462 u14 14),Z4106,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2251,(R u121 Z2939 121)⟩,⟨Z632,(R u93 Z1595 93),Z2388,(R u120 Z3298 120)⟩,⟨(R u1 Z828 1),(R (R Z1840 u44 44) u164 164),Z2577,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z894 84),(R u37 Z1879 37),Z2642⟩,⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R Z2830 u56 56)⟩,⟨⟨(R Z519 u3 3),Z4132,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1391,(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),Z2439,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3898 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z948 84),(R u37 Z1907 37),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 Z1212 120),Z2157,(R u120 Z2891 120)⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,(R u94 (R u93 Z1535 93) 94),Z2343,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z776,Z1749,Z2482,Z3427⟩⟩,⟨⟨⟨Z159,Z3941,Z159,Z159⟩,(R u84 Z1009 84),(R u37 (R u7 Z1962 7) 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),Z4080,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u26 Z1245 26) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨Z592,(R Z1579 u29 29),Z2371,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z799,(R (R Z1788 u3 3) u33 33),(R u121 Z2529 121),Z3545⟩⟩,⟨⟨⟨Z285,(R Z3965 u14 14),Z285,Z285⟩,Z1076,(R u120 Z2053 120),Z2784⟩,⟨⟨Z477,Z4112,Z477,Z477⟩,Z1353,Z2258,(R u121 Z2943 121)⟩,⟨(R u93 Z641 93),Z1614,Z2395,(R u120 Z3305 120)⟩,⟨(R u65 Z847 65),Z1845,Z2590,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z906 84),(R u101 Z1889 101),Z2646⟩,⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2124,(R u120 Z2837 120)⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1426,(R u101 Z2313 101),(R u121 Z3132 121)⟩,⟨(R u71 Z742 71),Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3914,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u37 Z1913 37),Z2700⟩,⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1219 84),Z2165,(R u120 Z2902 120)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4167,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u94 Z1542 94),(R Z2354 u14 14),(R u94 Z3199 94)⟩,⟨(R Z780 u14 14),Z1753,Z2486,Z3471⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3948,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1019 84),(R u101 (R u71 Z1988 71) 101),Z2758⟩,⟨⟨(R u65 Z430 65),Z4090,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1276 121),Z2214,(R u121 Z2931 121)⟩,⟨Z596,Z1585,Z2375,Z3259⟩,⟨Z803,Z1817,Z2548,Z3551⟩⟩,⟨⟨⟨Z291,(R Z3970 u14 14),Z291,Z291⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2057 120),(R u120 Z2792 120)⟩,⟨⟨(R Z487 u90 90),Z4116,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2267,(R u121 Z2978 121)⟩,⟨(R u94 Z694 94),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2408,Z3318⟩,⟨(R u65 Z856 65),Z1853,Z2594,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3821,Z35,Z35⟩,Z928,(R u101 Z1895 101),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z338 7),Z4016,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2847⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,(R u94 (R u93 Z1474 93) 94),(R u101 Z2322 101),(R u121 Z3142 121)⟩,⟨(R u71 Z749 71),Z1727,Z2465,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1000 84),(R u101 Z1934 101),(R u37 Z2710 37)⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,(R u120 Z1224 120),Z2169,(R u120 Z2908 120)⟩,⟨Z574,Z1558,Z2361,Z3211⟩,⟨Z788,Z1757,(R u57 Z2493 57),Z3495⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3952,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1049 u5 5) u29 29),Z2011,Z2771⟩,⟨⟨(R u26 Z450 26),Z4102,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u26 Z1296 26),Z2220,(R u121 Z2935 121)⟩,⟨Z626,(R u93 Z1590 93),Z2382,Z3263⟩,⟨(R u1 Z814 1),Z1828,(R (R Z2563 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3974 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,(R u57 Z2070 57),Z2796⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,Z1381,(R Z2274 u124 124),(R u121 Z3037 121)⟩,⟨Z700,(R u94 Z1635 94),Z2418,Z3322⟩,⟨Z871,Z1861,Z2613,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3746,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z884 26),Z1869,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z316 7),Z4002,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),(R u121 Z2093 121),Z2817⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1388,(R u37 Z2284 37),(R Z3050 u124 124)⟩,⟨(R u7 Z722 7),(R u94 Z1646 94),Z2434,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z944 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1205 u20 20) u56 56),Z2148,(R u120 Z2888 120)⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,(R u94 (R u93 Z1529 93) 94),Z2335,Z3158⟩,⟨Z765,(R Z1735 u33 33),Z2476,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1006 84),(R u101 Z1940 101),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z402 1),Z4074,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1235,Z2188,(R u57 Z2924 57)⟩,⟨Z586,Z1571,Z2368,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z796,Z1765,(R u121 Z2519 121),Z3506⟩⟩,⟨⟨⟨Z189,Z3959,Z189,Z189⟩,(R u93 Z1064 93),(R Z2035 u56 56),(R u120 Z2780 120)⟩,⟨⟨Z467,Z4107,Z467,Z467⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2253,(R u121 Z2940 121)⟩,⟨(R u93 Z635 93),Z1597,Z2389,(R u120 Z3299 120)⟩,⟨(R u65 Z840 65),(R (R Z1842 u44 44) u164 164),Z2586,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u37 Z1880 37),Z2643⟩,⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),(R u121 Z2106 121),(R u120 Z2833 120)⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,Z1392,(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z950 84),(R u37 Z1908 37),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1213 84),Z2158,(R u120 Z2892 120)⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,(R u94 (R u93 Z1536 93) 94),Z2346,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z777,Z1750,Z2483,Z3430⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3943,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z1012 84),(R u37 (R u7 Z1971 7) 37),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z422 65),Z4083,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1250 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨Z593,(R u93 Z1580 93),Z2372,Z3255⟩,⟨Z800,Z1799,(R u121 Z2532 121),Z3547⟩⟩,⟨⟨⟨Z287,(R Z3967 u14 14),Z287,Z287⟩,Z1089,(R u120 Z2054 120),Z2786⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,Z1355,Z2260,(R u121 Z2944 121)⟩,⟨(R u93 Z644 93),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2401,(R u120 Z3310 120)⟩,⟨(R u65 Z849 65),Z1846,Z2591,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u101 Z1890 101),Z2647⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2126,(R u120 Z2839 120)⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,(R u84 Z1428 84),(R u101 Z2316 101),(R u121 Z3136 121)⟩,⟨(R u71 Z745 71),Z1723,Z2462,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z997 84),(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),Z4066,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1220 84),Z2166,(R u120 Z2903 120)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 Z1546 94),Z2356,(R u94 Z3200 94)⟩,⟨(R Z782 u14 14),Z1754,Z2487,Z3472⟩⟩,⟨⟨⟨Z180,Z3949,Z180,Z180⟩,(R u84 Z1020 84),(R u101 (R u71 Z1997 71) 101),Z2760⟩,⟨⟨Z436,Z4092,Z436,Z436⟩,(R u121 Z1277 121),Z2217,(R u121 Z2932 121)⟩,⟨Z597,Z1586,Z2378,Z3260⟩,⟨Z804,Z1818,Z2557,Z3608⟩⟩,⟨⟨⟨Z292,(R Z3971 u14 14),Z292,Z292⟩,(R (R Z1102 u30 30) u150 150),Z2059,(R u120 Z2793 120)⟩,⟨⟨(R Z491 u90 90),Z4117,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2270 u124 124),(R u121 Z2980 121)⟩,⟨(R u94 Z695 94),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3319⟩,⟨Z859,Z1855,Z2600,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R u101 Z1896 101),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z339 7),Z4035,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,(R u94 (R u93 Z1478 93) 94),Z2325,(R u121 Z3143 121)⟩,⟨(R u71 Z751 71),Z1728,Z2466,Z3388⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,(R u84 Z1001 84),(R u101 Z1936 101),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z389 1),Z4070,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1225 84),Z2170,(R u120 Z2909 120)⟩,⟨Z577,Z1559,Z2362,Z3225⟩,⟨Z790,Z1758,(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3953,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1050,Z2022,Z2772⟩,⟨⟨(R u26 Z454 26),Z4103,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2221,(R u121 Z2936 121)⟩,⟨(R u93 Z628 93),(R u93 Z1591 93),Z2383,(R u120 Z3292 120)⟩,⟨(R u1 Z821 1),Z1830,(R (R Z2565 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3975 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R u57 Z2074 57),Z2797⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,Z1384,(R Z2275 u124 124),(R u121 Z3038 121)⟩,⟨Z705,(R u94 Z1636 94),Z2420,Z3323⟩,⟨(R u26 Z873 26),Z1865,(R (R Z2615 u59 59) u179 179),Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u20 20),Z1870,Z2626⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4004,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z2824⟩,⟨⟨(R Z514 u3 3),Z4130,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1389,(R u37 Z2287 37),Z3105⟩,⟨(R u7 Z723 7),(R u94 Z1647 94),Z2435,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z945 84),Z1905,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1206 u56 56),Z2150,(R u120 Z2889 120)⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,(R u94 (R u93 Z1530 93) 94),Z2340,Z3166⟩,⟨Z768,(R Z1736 u33 33),Z2478,Z3424⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,(R u84 Z1007 84),Z1957,(R u101 Z2736 101)⟩,⟨⟨(R Z410 u137 137),Z4077,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 (R u26 Z1239 26) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨Z589,Z1572,Z2369,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1773,(R u121 Z2523 121),Z3519⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3961 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u93 Z1067 93),(R u120 Z2049 120),(R u120 Z2781 120)⟩,⟨⟨Z470,Z4108,Z470,Z470⟩,Z1341,Z2254,(R u121 Z2941 121)⟩,⟨(R u93 Z637 93),Z1598,Z2392,Z3300⟩,⟨(R u65 Z843 65),(R (R Z1843 u44 44) u164 164),Z2588,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),(R u37 Z1885 37),Z2644⟩,⟨⟨(R u71 Z327 71),Z4008,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R u121 Z2109 121),(R u120 Z2834 120)⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1393,(R u101 Z2310 101),(R u57 Z3116 57)⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z952 84),(R u37 Z1910 37),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 (R u84 Z1215 84) 120),Z2159,(R u120 Z2893 120)⟩,⟨⟨Z557,Z4160,Z557,Z557⟩,(R u94 Z1540 94),(R Z2351 u14 14),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z778,Z1751,Z2484,Z3443⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3945,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z1017 84),(R u37 (R u7 Z1973 7) 37),Z2748⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),Z2201,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z594,(R u93 Z1583 93),Z2373,Z3257⟩,⟨Z801,Z1813,Z2537,Z3548⟩⟩,⟨⟨⟨Z288,(R Z3968 u14 14),Z288,Z288⟩,(R (R Z1097 u30 30) u150 150),Z2055,(R u120 Z2790 120)⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,Z1358,Z2262,(R u121 Z2945 121)⟩,⟨(R Z647 u69 69),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2404,(R Z3313 u124 124)⟩,⟨(R u65 Z851 65),Z1848,Z2592,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z915 u90 90),(R u101 Z1891 101),(R u60 Z2649 60)⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,(R u71 Z1172 71),Z2135,(R u120 Z2841 120)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,(R u84 Z1437 84),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨(R u71 Z746 71),Z1724,Z2463,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z998 84),(R u101 Z1932 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u84 Z1221 84) 120),Z2167,(R u120 Z2906 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 (R Z1552 u90 90) 94),Z2358,(R u94 Z3202 94)⟩,⟨Z785,Z1755,Z2488,Z3488⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3950,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1021 84),(R u101 (R u71 Z1999 71) 101),Z2762⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,(R u121 (R u93 Z1279 93) 121),Z2218,(R u121 Z2933 121)⟩,⟨Z598,Z1588,Z2379,Z3261⟩,⟨Z808,Z1819,Z2560,Z3609⟩⟩,⟨⟨⟨Z293,(R Z3972 u14 14),Z293,Z293⟩,(R u94 Z1107 94),Z2064,(R u120 Z2794 120)⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2272 u124 124),(R (R Z2998 u90 90) u124 124)⟩,⟨(R u94 Z697 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2411,Z3320⟩,⟨Z864,Z1858,Z2604,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,Z935,(R u101 Z1898 101),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z340 7),Z4037,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2858⟩,⟨⟨Z540,Z4146,Z540,Z540⟩,(R u94 (R u93 Z1479 93) 94),Z2329,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z754,Z1731,Z2469,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1002 84),(R u101 Z1937 101),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z395 1),Z4071,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 (R u84 Z1226 84) 120),Z2181,(R u120 Z2910 120)⟩,⟨Z579,Z1560,Z2365,Z3226⟩,⟨Z791,Z1760,(R u57 Z2499 57),Z3501⟩⟩,⟨⟨⟨Z185,Z3954,Z185,Z185⟩,(R u93 Z1054 93),Z2026,Z2773⟩,⟨⟨(R u26 Z456 26),Z4104,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2222,(R u121 Z2937 121)⟩,⟨Z629,(R u93 Z1592 93),Z2385,Z3293⟩,⟨(R u1 Z823 1),Z1831,(R (R Z2566 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3978 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z2798⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,Z1385,Z2276,(R u121 Z3039 121)⟩,⟨(R u7 Z710 7),Z1641,Z2427,Z3324⟩,⟨(R u26 Z881 26),Z1866,(R (R Z2616 u59 59) u179 179),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),(R u37 Z1873 37),Z2641⟩,⟨⟨(R u71 Z319 71),Z4005,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R Z2829 u56 56)⟩,⟨⟨(R Z515 u3 3),Z4131,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1390,(R u37 Z2290 37),(R u57 Z3106 57)⟩,⟨(R u7 Z725 7),Z1657,Z2437,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z947 84),(R u37 Z1906 37),(R u84 Z2683 84)⟩,⟨⟨(R Z360 u136 136),Z4042,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u84 Z1209 84),Z2152,(R u120 Z2890 120)⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,(R u94 (R u93 Z1534 93) 94),Z2341,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z775,(R Z1737 u33 33),Z2479,Z3425⟩⟩,⟨⟨⟨Z156,(R Z3939 u14 14),Z156,Z156⟩,(R u84 Z1008 84),Z1958,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z415 65),Z4078,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u26 Z1244 26) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨Z591,(R Z1577 u29 29),Z2370,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z798,(R (R Z1787 u3 3) u33 33),(R u121 Z2525 121),Z3525⟩⟩,⟨⟨⟨Z284,(R Z3963 u14 14),Z284,Z284⟩,(R Z1072 u69 69),(R u120 Z2051 120),(R u120 Z2783 120)⟩,⟨⟨Z473,Z4109,Z473,Z473⟩,Z1352,Z2256,(R u121 Z2942 121)⟩,⟨Z638,Z1606,Z2394,(R u120 Z3304 120)⟩,⟨(R u65 Z845 65),(R (R Z1844 u44 44) u164 164),Z2589,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z903 84),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2645⟩,⟨⟨(R u71 Z328 71),Z4009,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2117,(R u120 Z2836 120)⟩,⟨⟨Z523,Z4135,Z523,Z523⟩,(R u84 Z1425 84),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3910,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u37 Z1911 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u71 Z367 71),Z4048,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1217 120),Z2164,(R u120 Z2894 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4161,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u94 Z1541 94),(R Z2353 u14 14),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z779 u14 14),Z1752,Z2485,Z3469⟩⟩,⟨⟨⟨Z178,Z3947,Z178,Z178⟩,(R u84 Z1018 84),(R u37 (R u7 Z1974 7) 37),Z2753⟩,⟨⟨(R u65 Z428 65),Z4088,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 (R u93 Z1274 93) 121),Z2203,(R u121 Z2930 121)⟩,⟨Z595,Z1584,Z2374,Z3258⟩,⟨Z802,Z1814,Z2541,Z3550⟩⟩,⟨⟨⟨Z290,(R Z3969 u14 14),Z290,Z290⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2056 120),(R u120 Z2791 120)⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2264,(R u121 Z2977 121)⟩,⟨(R u94 Z690 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2406,Z3317⟩,⟨(R u65 Z853 65),Z1852,Z2593,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u101 Z1892 101),Z2650⟩,⟨⟨(R u7 Z336 7),Z4015,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1174 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R (R Z1443 u90 90) u124 124),(R u101 Z2320 101),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u71 Z748 71),Z1726,Z2464,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z999 84),(R u101 Z1933 101),(R u37 Z2708 37)⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,(R u120 Z1223 120),Z2168,(R u120 Z2907 120)⟩,⟨Z573,Z1553,Z2359,Z3205⟩,⟨Z787,Z1756,(R u57 Z2490 57),Z3491⟩⟩,⟨⟨⟨Z182,Z3951,Z182,Z182⟩,(R u84 Z1022 84),(R u101 (R u71 Z2000 71) 101),Z2770⟩,⟨⟨(R u26 Z443 26),Z4100,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u121 (R u93 Z1280 93) 121),Z2219,(R u121 Z2934 121)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1589,Z2381,Z3262⟩,⟨Z811,Z1822,(R (R Z2562 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3973 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u94 Z1119 94),(R u57 Z2067 57),(R u120 Z2795 120)⟩,⟨⟨Z496,Z4119,Z496,Z496⟩,Z1378,(R Z2273 u124 124),(R u121 Z3036 121)⟩,⟨(R u94 Z698 94),(R u94 Z1634 94),Z2414,Z3321⟩,⟨(R u26 Z869 26),Z1859,Z2606,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1899 101),Z2676⟩,⟨⟨(R u7 Z341 7),Z4038,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1184,Z2145,(R u120 Z2886 120)⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,(R u93 Z1499 93),Z2330,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z758,Z1732,Z2472,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1004 84),(R u101 Z1938 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z396 1),Z4072,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 (R u84 Z1227 84) 120),Z2183,(R u120 Z2911 120)⟩,⟨Z580,Z1562,Z2366,Z3227⟩,⟨Z794,Z1761,(R u57 Z2503 57),Z3503⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3955,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u93 Z1058 93),Z2029,(R Z2776 u56 56)⟩,⟨⟨(R u26 Z460 26),Z4105,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2250,(R u121 Z2938 121)⟩,⟨(R u93 Z631 93),(R u93 Z1594 93),Z2386,Z3294⟩,⟨(R u1 Z825 1),(R (R Z1839 u44 44) u164 164),Z2573,Z3641⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3979 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z2804⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,Z1386,(R u37 Z2278 37),(R u121 Z3040 121)⟩,⟨(R u7 Z713 7),(R u94 Z1644 94),Z2430,Z3325⟩,⟨(R u26 Z882 26),Z1867,(R (R Z2618 u59 59) u179 179),Z3743⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
