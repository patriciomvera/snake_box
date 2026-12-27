import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2469536 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 786511) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 15705161922) (lf 8523800663)) (node (lf 1187975) (lf 62126769446959) (lf 119311441666201) (lf 3326221)) (node (lf 7895918115861830975622) (lf 135802505322647) (lf 9076870068535266394278) (lf 3219847)) (node (lf 53330676293649) (lf 35738289143856) (lf 1957999) (lf 12215222326))) (node (node (node (lf 2483101701) (lf 15435874400) (lf 2483101701) (lf 2483101701)) (lf 101716168335497) (lf 62128917192781) (lf 1007723)) (node (lf 5436088337) (lf 106114751766673) (lf 140202699579551) (lf 3178789)) (node (lf 972878685320454294) (lf 106115288604825) (lf 7584161893) (lf 16107233392)) (node (lf 11476983971) (lf 1630403) (lf 140203773452463) (lf 12080242740))) (node (node (lf 1630343) (lf 128654538801323) (lf 14430134419) (lf 572022031244836926)) (node (lf 5570207763) (lf 3691405331) (lf 15504023779) (lf 3178821)) (node (lf 2214846487) (lf 4362592311) (lf 128108474212521) (lf 131951596797976)) (node (lf 125905692565667) (lf 1468220762757857351) (lf 9445818464107210014896) (lf 126456051843126))) (node (node (lf 92919001325701) (lf 4228243495) (lf 9076770979996205891734) (lf 3162371)) (node (lf 30238650343447) (lf 101167217918116) (lf 1062977070778040484) (lf 3277139)) (node (lf 14966841503) (lf 106115691372719) (lf 9224444023324234498218) (lf 17046683676)) (node (lf 30239321546787) (lf 128106595147973) (lf 2023651) (lf 14362894422)))) (node (node (node (node (lf 1204357) (lf 15435874383) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 7315497029) (lf 7986667575)) (node (lf 1302663) (lf 62126769446929) (lf 8255168603) (lf 3260687)) (node (lf 18143619768329) (lf 9076626847213796245654) (lf 9076870067985174806694) (lf 1409159)) (node (lf 106113677861009) (lf 35738154827808) (lf 62129856897071) (lf 1409103))) (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (lf 128104984289417) (lf 62128917192721) (lf 17114816747)) (node (lf 11879456909) (lf 132504104607913) (lf 53332622901328) (lf 3211559)) (node (lf 1269787) (lf 279256165601591322) (lf 7584161865) (lf 11543969816)) (node (lf 55528088969251) (lf 55530505183301) (lf 9372022478413690945710) (lf 125356405981236))) (node (node (lf 40133852209157) (lf 792728653582860428) (lf 14497235140) (lf 140204578693311)) (node (lf 15944596496403) (lf 12148170899) (lf 15504007331) (lf 3211591)) (node (lf 6375596059) (lf 35738356211759) (lf 1080992018976014504) (lf 12080021532)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 9445818463007429755056) (lf 109964048269376))) (node (node (lf 110511187435657) (lf 11879702695) (lf 53332287348809) (lf 3252619)) (node (lf 47832447049751) (lf 34638307581975) (lf 1892455) (lf 3178861)) (node (lf 35736342749209) (lf 140200686117023) (lf 1639371844329750604) (lf 105564391079976)) (node (lf 56628540137507) (lf 8560262142083443769540) (lf 2056403) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 17046683727) (lf 1335431) (lf 1335431)) (lf 468400752277372964) (lf 778319) (lf 16577781975)) (node (lf 1695919) (lf 97318524526761) (lf 53332690034775) (lf 3227925)) (node (lf 396334361072549896) (lf 101717107974313) (lf 57731273498697) (lf 1597575)) (node (lf 2617548835) (lf 141300197630113) (lf 110620845065368920025317422) (lf 15302230116))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 114912791167120) (lf 2089087)) (node (lf 14026940553) (lf 8855301943827497320592) (lf 53332220182560) (lf 3195179)) (node (lf 1294491) (lf 549472143243821082) (lf 132506789404901) (lf 13087473688)) (node (lf 55528894275589) (lf 1459221259950268420) (lf 62129856716849) (lf 105565330604086))) (node (node (lf 40134926016521) (lf 1062944631225090188) (lf 4353854988144777773126) (lf 9445881521099197104318)) (node (lf 29139004497941) (lf 33538661720085) (lf 59930162274341) (lf 3162443)) (node (lf 3468267126628559306774) (lf 69823350956063) (lf 7449960547) (lf 13422362652)) (node (lf 99517413499013) (lf 40136939708425) (lf 1007715) (lf 12885688384))) (node (node (lf 1207006482650996740) (lf 12819226795) (lf 48934106505241) (lf 3326211)) (node (lf 100615582834835) (lf 531454995955236886) (lf 61029808136231) (lf 3342701)) (node (lf 35736342732825) (lf 1144019871287591070) (lf 132507057873069) (lf 13892911144)) (node (lf 100616656707747) (lf 8560262142083443769480) (lf 1728691) (lf 117661166649416)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 1827023) (lf 2056315)) (node (lf 2214731785) (lf 132504104607919) (lf 53332690001951) (lf 3326231)) (node (lf 119307280507017) (lf 101717107875993) (lf 62129454243881) (lf 14362402902)) (node (lf 2886000675) (lf 1153027620231053472) (lf 140203907735787) (lf 100067638165556))) (node (node (lf 882795696314450053) (lf 1342130966160039970) (lf 5839151123) (lf 572024230805094494)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 6778806307) (lf 3244337)) (node (lf 270233571774644236) (lf 4094074909) (lf 132506789404841) (lf 117657945423896)) (node (lf 95119098552483) (lf 15369543813) (lf 508967238012370992) (lf 13893025846))) (node (node (lf 9740205152083120300036) (lf 3288719399) (lf 122610110881991) (lf 17249067201)) (node (lf 10182836931262867980292) (lf 29140413874196) (lf 486444291670442020) (lf 3293515)) (node (lf 12819095707) (lf 8523341871) (lf 16040960235) (lf 786460)) (node (lf 8412526040113757855906) (lf 3837283095438648967176) (lf 811059) (lf 139650862661696))) (node (node (lf 647185) (lf 8781505959783715651750) (lf 6510288921) (lf 3227913)) (node (lf 118209782161559) (lf 105015642841239) (lf 4353927054535982366758) (lf 3309935)) (node (lf 53330676293661) (lf 35738356260897) (lf 16175177957) (lf 126455112319016)) (node (lf 127005875314855) (lf 876623) (lf 974951) (lf 131954818023496))))) (node (node (node (node (node (lf 286739) (lf 1695840) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 5436448837) (lf 8523800631)) (node (lf 1302673) (lf 35737416572945) (lf 14564270233) (lf 3162383)) (node (lf 1253401) (lf 7010591510958326464662) (lf 8781695141208057757862) (lf 10201653272)) (node (lf 87045020344130017658339344) (lf 35738289143840) (lf 62129856929895) (lf 12886310976))) (node (node (node (lf 4630585349) (lf 16107044960) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 53331750395921) (lf 1007707)) (node (lf 5436219409) (lf 132504104607917) (lf 122609909481630) (lf 3195173)) (node (lf 972878684850667656) (lf 864792845495894168) (lf 62129454227497) (lf 17046757502)) (node (lf 8338730055520019054755) (lf 1728707) (lf 8855513644349823500462) (lf 13893009460))) (node (node (lf 1122313) (lf 128654538793122) (lf 14564352197) (lf 4686022498755334094910)) (node (lf 1812127763) (lf 417827) (lf 15772459235) (lf 3195205)) (node (lf 4228128799) (lf 4362592303) (lf 132506789159081) (lf 139648178307096)) (node (lf 125906229436579) (lf 1468229558850879559) (lf 8892402629997261095088) (lf 131953610063926))) (node (node (lf 110511187370117) (lf 7449468967) (lf 9076798002144061472918) (lf 3187075)) (node (lf 47830836387863) (lf 12148162724) (lf 1044961022799544484) (lf 3342675)) (node (lf 1318945) (lf 106115691372703) (lf 1941613) (lf 11544100904)) (node (lf 30239724216359) (lf 110514274869385) (lf 2023635) (lf 1597536)))) (node (node (node (node (lf 1335429) (lf 15436734566) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 1695823) (lf 17114783975)) (node (lf 1433735) (lf 11215908654132681310224) (lf 6376087579) (lf 3293455)) (node (lf 18143619751945) (lf 9076653869361651826838) (lf 1908841) (lf 12080701492)) (node (lf 88521290481808) (lf 106115691389105) (lf 69826572574767) (lf 1695916))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 2056429)) (node (lf 14026940557) (lf 132503030800529) (lf 53332622901280) (lf 3227943)) (node (lf 1946378259) (lf 549473243426603050) (lf 7584161833) (lf 98966247473176)) (node (lf 55528894275619) (lf 55530236715013) (lf 1974385) (lf 126455917625396))) (node (node (lf 40134925950981) (lf 1062946280693907620) (lf 1761367) (lf 9445881521099734106334)) (node (lf 29138736029715) (lf 12282388643) (lf 15772442787) (lf 3227975)) (node (lf 4228112407) (lf 35738356211743) (lf 1925227) (lf 12214255644)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 1007735) (lf 12885549120))) (node (node (lf 110512261177481) (lf 12819243183) (lf 6510288983) (lf 3260675)) (node (lf 10256632915856673923090) (lf 279253416822489110) (lf 57731273252903) (lf 3195245)) (node (lf 53328528793625) (lf 140200551833775) (lf 1639370194860933196) (lf 13087604776)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 2056371) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 17047347326) (lf 1335443) (lf 1335443)) (lf 468396903785332744) (lf 909391) (lf 16577781943)) (node (lf 927837191354318982) (lf 106114751783085) (lf 69825498701915) (lf 3211543)) (node (lf 396334361072533512) (lf 101717107974297) (lf 57731273498665) (lf 13422878792)) (node (lf 2885984291) (lf 869299194036617376) (lf 110621361578709332567638062) (lf 15436447846))) (node (node (lf 11074117765) (lf 8560118009301034123400) (lf 131955422773392) (lf 69827243663455)) (node (lf 11879587985) (lf 1466419) (lf 1859683) (lf 3244331)) (node (lf 18143888236565) (lf 549473242755448858) (lf 128108608659657) (lf 109961363914776)) (node (lf 10773132748219717271556) (lf 15369576645) (lf 62129722499121) (lf 13087719478))) (node (node (lf 40134926082057) (lf 1062946280693858444) (lf 4353854988144777773078) (lf 9445881518900173848766)) (node (lf 29138736029701) (lf 270245118056103956) (lf 486445941139456068) (lf 3195211)) (node (lf 10805829783) (lf 4228309039) (lf 8255299691) (lf 647196)) (node (lf 125906229502117) (lf 44535120453641) (lf 1007699) (lf 125357211287616))) (node (node (lf 95117487743109) (lf 12819226791) (lf 5973401625) (lf 3350935)) (node (lf 118207768879251) (lf 531458844581478422) (lf 4353927054535982596166) (lf 3211631)) (node (lf 53328528777241) (lf 1144019320927797406) (lf 15906726117) (lf 117659019165736)) (node (lf 127004935774371) (lf 647245) (lf 1126035161941164210) (lf 13422559304)))) (node (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 1958095) (lf 8523833451)) (node (lf 3288473609) (lf 106114751766697) (lf 69825498701855) (lf 3195163)) (node (lf 119307817394313) (lf 106115288703145) (lf 7047274569) (lf 1106016)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 140203907735783) (lf 105565196386356))) (node (node (lf 1122439) (lf 129204361732267) (lf 1522266157846519826) (lf 572024230805094462)) (node (lf 1204243) (lf 3557187603) (lf 7181492323) (lf 3326257)) (node (lf 270233571774595084) (lf 35738221977629) (lf 128108608430249) (lf 10201333784)) (node (lf 99517145063587) (lf 1026930679425286276) (lf 508966138500743216) (lf 117659958689846))) (node (node (lf 84122371432581) (lf 4228259887) (lf 9076798002144061571270) (lf 141304358904001)) (node (lf 1237015) (lf 32988905898004) (lf 486445941139210276) (lf 3342667)) (node (lf 14966579355) (lf 8523341855) (lf 15906726115) (lf 15301640220)) (node (lf 8412526040113556504708) (lf 3837319124235667931144) (lf 679987) (lf 13423370312))) (node (node (lf 647199) (lf 1450033) (lf 5973286937) (lf 3326217)) (node (lf 100615985488019) (lf 100617327796375) (lf 4353927053985891008550) (lf 3342703)) (node (lf 35736342700049) (lf 35738356162593) (lf 132507057823917) (lf 131952670539816)) (node (lf 127005338427555) (lf 1486246157188972620) (lf 974935) (lf 139651399532616))))) (node (node (node (node (node (lf 141839281831940) (lf 15301640271) (lf 141839281831940) (lf 141839281831940)) (lf 8486322024707295297670) (lf 7315529805) (lf 7986798679)) (node (lf 1433745) (lf 62126769446953) (lf 119311374549144) (lf 3211535)) (node (lf 18143619768341) (lf 9076653869361651925158) (lf 9076843046387410583718) (lf 1105948)) (node (lf 87046200935750735069642768) (lf 292768064666468384) (lf 69826572574827) (lf 1597612))) (node (node (node (lf 1409392645) (lf 17046683744) (lf 1409392645) (lf 1409392645)) (lf 128104984289445) (lf 62128917192777) (lf 2089211)) (node (lf 9731940489) (lf 132503030833297) (lf 139652943691934) (lf 3227941)) (node (lf 7969822190145161576584) (lf 864792845361676440) (lf 7047258185) (lf 10200776728)) (node (lf 1351717) (lf 1859779) (lf 9372026984762365821102) (lf 117659824472116))) (node (node (lf 22541129293829) (lf 97318390292645) (lf 1728709) (lf 141304358887615)) (node (lf 5570224147) (lf 12282405043) (lf 15369789603) (lf 3227973)) (node (lf 6375612447) (lf 4362592287) (lf 1080992019110461640) (lf 11274616860)) (node (lf 99517413531813) (lf 1468229559387799623) (lf 9445818464107209818288) (lf 139650191573046))) (node (node (lf 110512261111941) (lf 7449600047) (lf 9076798001593970114710) (lf 3195139)) (node (lf 47832447000599) (lf 12349513892) (lf 1062975421309026468) (lf 3318163)) (node (lf 35736342749213) (lf 140200686117047) (lf 62129722712165) (lf 98967321215016)) (node (lf 56628003282983) (lf 128107668906183) (lf 2023603) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 16107044943) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 663631) (lf 17114783959)) (node (lf 1433759) (lf 11216124826914795094032) (lf 549490837693284378) (lf 3326223)) (node (lf 396334361072549908) (lf 9076653868811560468630) (lf 62129454243941) (lf 12214919222)) (node (lf 105563922088080) (lf 141300197744817) (lf 69826438324327) (lf 14362706006))) (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123428) (lf 132505178546321) (lf 2105581)) (node (lf 10805715081) (lf 132504104607889) (lf 53332622835744) (lf 3309863)) (node (lf 6107144219) (lf 549473243426603034) (lf 62129453998121) (lf 100065759117336)) (node (lf 29139809902597) (lf 1459208065542299652) (lf 62129856946257) (lf 131953475846196))) (node (node (lf 22541666230281) (lf 8707655931444491223180) (lf 47834326425623) (lf 9445881521099734106302)) (node (lf 29139004465171) (lf 12282388627) (lf 1876069) (lf 3293511)) (node (lf 6375596055) (lf 69823350956087) (lf 7449976939) (lf 12885426204)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 974947) (lf 13893107776))) (node (node (lf 110512261243017) (lf 16040468655) (lf 53332287348761) (lf 3285391)) (node (lf 10256777031044749778962) (lf 531458844581576742) (lf 61029808365639) (lf 3244397)) (node (lf 53330676293663) (lf 140200551833759) (lf 132507057873125) (lf 109962437656616)) (node (lf 10846928735012546469922) (lf 8560226109437932765320) (lf 1859795) (lf 13422420040)))) (node (node (node (node (lf 1597587) (lf 14362083414) (lf 1597587) (lf 1597587)) (lf 468400752277372936) (lf 1712335) (lf 16577650871)) (node (lf 1187857) (lf 106114751783081) (lf 53332690034719) (lf 3227927)) (node (lf 88520954929289) (lf 106115288719529) (lf 7584161895) (lf 1105999)) (node (lf 3422855203) (lf 1153027620231119024) (lf 110621361574202983892762670) (lf 16107536496))) (node (node (lf 13221601413) (lf 8560118009301034107016) (lf 1728595) (lf 69827243663423)) (node (lf 14027071633) (lf 3691421747) (lf 6913040483) (lf 3309867)) (node (lf 33537319477269) (lf 4362575925) (lf 128108608659625) (lf 10201194520)) (node (lf 10773348921001831055364) (lf 13490495621) (lf 508967238281003088) (lf 109963377180726))) (node (node (lf 9740061028098951421956) (lf 1433647) (lf 4353827965996922093590) (lf 9408965512754617893054)) (node (lf 29139004465157) (lf 32988906012708) (lf 486445941139456036) (lf 3244363)) (node (lf 12819112095) (lf 4228309023) (lf 7449960491) (lf 1695772)) (node (lf 125905692565637) (lf 44535120437257) (lf 1007667) (lf 126456722931776))) (node (node (lf 9664831620) (lf 16040452263) (lf 6510288969) (lf 3178761)) (node (lf 100615985504407) (lf 105015777091763) (lf 4353927054535982596134) (lf 3244399)) (node (lf 35736342732817) (lf 1581121) (lf 130307900350637) (lf 11275075624)) (node (lf 100617059377319) (lf 745549) (lf 2023543) (lf 125357748158536)))) (node (node (node (node (lf 872488965) (lf 139652339056726) (lf 872488965) (lf 872488965)) (lf 128104447402149) (lf 1712209) (lf 8523833435)) (node (lf 5435957257) (lf 97318390276241) (lf 69825364451415) (lf 3277083)) (node (lf 828750302635278472) (lf 106115288703129) (lf 7047274537) (lf 15301927012)) (node (lf 11476967587) (lf 1153027619828400288) (lf 140203907735727) (lf 13087703092))) (node (node (lf 1237127) (lf 129204227498147) (lf 1761491) (lf 572024230804963390)) (node (lf 1543675923) (lf 450611) (lf 6913024035) (lf 3195197)) (node (lf 1302559) (lf 1423172670715232284) (lf 132506789388489) (lf 125354526933016)) (node (lf 125905424130211) (lf 1630279) (lf 141303419314353) (lf 12214599734))) (node (node (lf 92918464454789) (lf 7449485359) (lf 8191327264458147414166) (lf 17248952513)) (node (lf 30238247673875) (lf 101167217918116) (lf 130307497435301) (lf 3178833)) (node (lf 12819095703) (lf 69823216672815) (lf 15906726059) (lf 15435874332)) (node (lf 8412526040113757855876) (lf 3837319128084159971336) (lf 549504032302579762) (lf 1597519))) (node (node (lf 647215) (lf 35737416622121) (lf 14564384969) (lf 3195149)) (node (lf 118209782145171) (lf 105015642742935) (lf 128108608413863) (lf 3252619)) (node (lf 53328528744465) (lf 35738221944865) (lf 16175177901) (lf 139649252048936)) (node (lf 127005875298467) (lf 1925327) (lf 974903) (lf 14362001487))))) (node (node (node (node (node (lf 1106053) (lf 15302516836) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 5436448781) (lf 7986798647)) (node (lf 1695889) (lf 62125695639569) (lf 6376087635) (lf 3244303)) (node (lf 13745439023113) (lf 9076653869361651925142) (lf 9076870068535266164902) (lf 11275395112)) (node (lf 106113677910169) (lf 35738289045536) (lf 69826572574823) (lf 13423181896))) (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 128104447385737) (lf 53331750363153) (lf 2056427)) (node (lf 10805715085) (lf 106114751733905) (lf 53332689952801) (lf 3309861)) (node (lf 972878685320454280) (lf 4228358171) (lf 7047258153) (lf 92369177608216)) (node (lf 29139809902627) (lf 1613893) (lf 9372026984762097385646) (lf 12080382004))) (node (node (lf 22541666164741) (lf 130304007577741) (lf 1777861) (lf 140204578824415)) (node (lf 945853788618670227) (lf 12148170915) (lf 15772475619) (lf 3342661)) (node (lf 2080595991) (lf 8523358271) (lf 1080992019110232232) (lf 1409052)) (node (lf 95119098552453) (lf 127008023060679) (lf 9445818464106941382832) (lf 13087801408))) (node (node (lf 92919001391241) (lf 11879702699) (lf 1777753) (lf 3227907)) (node (lf 47832446984211) (lf 1499191) (lf 1062977070777794724) (lf 3309923)) (node (lf 53328528793629) (lf 140200686117039) (lf 62129722662989) (lf 100066832859176)) (node (lf 56628540153895) (lf 119311039013061) (lf 2056419) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 16107823216) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 647239) (lf 17114783927)) (node (lf 1695903) (lf 11216124835161333678096) (lf 1826911) (lf 3178773)) (node (lf 396330512580509704) (lf 106115288719541) (lf 7047274597) (lf 12886007872)) (node (lf 1335331) (lf 141300197695665) (lf 69826438291503) (lf 1409120))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 131955422773448) (lf 17181917420)) (node (lf 11879456905) (lf 8855234388183685070992) (lf 436900846807679008) (lf 3326247)) (node (lf 10404368998033204142098) (lf 549473243426537498) (lf 7047028777) (lf 105563317338136)) (node (lf 55528894308389) (lf 11953940561512800755716) (lf 62129856946225) (lf 139650057355316))) (node (node (lf 40133852274697) (lf 1062946280693907596) (lf 52232641372183) (lf 9445881521099733975230)) (node (lf 15944596496389) (lf 1482805) (lf 59930162520101) (lf 3342663)) (node (lf 6375858207) (lf 69823350956079) (lf 7315742819) (lf 1597468)) (node (lf 125905424130181) (lf 1646665) (lf 974899) (lf 117660629778496))) (node (node (lf 7379454313395251101828) (lf 11745452199) (lf 5973401673) (lf 3293443)) (node (lf 10256777044239291965458) (lf 531458844581576726) (lf 56631493189671) (lf 3309933)) (node (lf 18143888220177) (lf 864796144030826654) (lf 16175177963) (lf 11274936360)) (node (lf 10847144907794660253730) (lf 8560262138234951729288) (lf 1859763) (lf 13893173320)))) (node (node (node (node (lf 1597603) (lf 125358687682646) (lf 1597603) (lf 1597603)) (lf 468400752277356552) (lf 1695943) (lf 1144050110474928310)) (node (lf 1140957193) (lf 132503030849705) (lf 69825498701911) (lf 3277079)) (node (lf 119307817394327) (lf 106115288719513) (lf 62129454243913) (lf 1695879)) (node (lf 6644080675) (lf 1153027620231119008) (lf 132507192090855) (lf 17047060606))) (node (node (lf 13221798021) (lf 1400875) (lf 6107619411) (lf 69826438225983)) (node (lf 14027202705) (lf 434227) (lf 7181475939) (lf 3178801)) (node (lf 270233571774644244) (lf 4362575901) (lf 132506789404873) (lf 13892780056)) (node (lf 10773348927598900822020) (lf 125907571875973) (lf 508967238281003056) (lf 12214460470))) (node (node (lf 9740205143287027277828) (lf 3288719403) (lf 4353854988144777674774) (lf 17249067249)) (node (lf 10182728842672787832836) (lf 32988906012692) (lf 468429893160960036) (lf 3260747)) (node (lf 14966595743) (lf 8523341879) (lf 4501501009324950700074) (lf 14362001436)) (node (lf 125906229436549) (lf 3837319128084159971396) (lf 811091) (lf 131954281152576))) (node (node (lf 11543904397) (lf 16040583343) (lf 53332287234073) (lf 3211529)) (node (lf 118208171548823) (lf 105015642841255) (lf 4353900032388126785574) (lf 3285391)) (node (lf 53328528777233) (lf 35738356260913) (lf 15906726061) (lf 125355600674856)) (node (lf 127005338443943) (lf 745551) (lf 1040503) (lf 126457259802696)))) (node (node (node (node (lf 1409359877) (lf 15301640288) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 53331750395977) (lf 1040507)) (node (lf 3288604689) (lf 132503030833321) (lf 69825364418591) (lf 3178785)) (node (lf 972865490711134344) (lf 101716973658265) (lf 57731273269289) (lf 15436144742)) (node (lf 12013838499) (lf 1614019) (lf 140203773485287) (lf 109963242962996))) (node (node (lf 1368199) (lf 95669055742114) (lf 1728659) (lf 572024230268092478)) (node (lf 1812111379) (lf 3691405347) (lf 13060772241828668530722) (lf 3350935)) (node (lf 2214846491) (lf 1564735) (lf 132506789388457) (lf 126454038577176)) (node (lf 99517413499043) (lf 56630687899719) (lf 9445818464107210014928) (lf 125356540198966))) (node (node (lf 110510650499205) (lf 7449468971) (lf 9076798002144061571222) (lf 141304291786944)) (node (lf 47830433718291) (lf 12349513906) (lf 1062977070778040516) (lf 3227987)) (node (lf 14966579351) (lf 69823216672799) (lf 16040943843) (lf 16107044892)) (node (lf 1368103) (lf 3837319128084159954952) (lf 2056439) (lf 1695939))) (node (node (lf 1216014783430770704) (lf 62125695688745) (lf 14564384921) (lf 3244301)) (node (lf 118209782210711) (lf 135802505322663) (lf 9076870068535266394310) (lf 3187075)) (node (lf 53330676293657) (lf 292768064666468384) (lf 15906676909) (lf 12081004596)) (node (lf 127005875364007) (lf 1925315) (lf 8523800679) (lf 14362992726))))))
set_option maxRecDepth 524288 in
private def p2469536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12744434a01891e12a24ffc65b0b3617024fec4c509c927ee4fd807e830701fc0c189fb8d061bfc34f49f98b3e1932231c1e70b0e13e222ec45d0bc6118a351c7010d4527de30883c708c527d633186c08d131bdc34449f3889e13da4f8c56304a525a62fb896893df077c0d2822e93db06bc3c849eb856a21aa4f4c5fb0bfa1eea4f3c2b505d9279629b859b0b8d15c62cc85710b89278e15a886493c3010c1f84855867e21524efc1af05b123be183830501ea23ba4eec0f10239276e28a85290fed25762fb895c93b30d8c1b0809293af17a432548b1854e22c24eac36b06da024a329c0f90249194632985df0ca1274e21285ba93a3173c16b49cf81b6117a4dfc4c1137d273606d848f08bd272e0358232939310dc2488450938f1bfc33080048d8b1bf436249c584b216da4e1c1f9138301b411946798dfa19e24dfc60b0b3613fa45fc315117d26f6252846293770a6c1ca49b986360b9236dc6db07f526de06882d68a4706bc2918216936b0adc19a82d693670ad417849b181a22612110c30704420c324d7c42707b922de184830704e622da4d6c341070526ae181821b05c126a622485f105c5269e2f68508934b0b1417149a385c217c422449a181a2044a4cfc1a50455267603683ee933712ec25e884e932b010c4ca499981c203743344997835e214a4cac1df0429264e072860905dd26461df84f6931f0a841498092931b113c1ee484d8516213403f498b88ee25ba4b0c47712c126261a0885c930f1fac200498586720b5a342c68500fd0b4e15b81af05a523d631288130fd623d24c1c4b509e5260606882d892ff06bc48e42af855e0e624bec1e7057a0d042fe82ec92f7099c120497983f20c124bbc179071125d60e6831b05b925ce0e982e292e314c4270496f884a12c24b6c1c50f2d25ae07e830890bb0cdc42e49698bfa1f1236ac6d507f521760b883828da30fec42e86d092cf03e4230496581f20c1a4b1c33f060925860b9895f80a6044a4aec5f9105d256e29a84e092b3045411546d783e20c12336c3fb0cda1b5a4abc1e306a60bb24aac1e709ed254e13781a1048525461db84e2929f174426a494d8a5a10941ee494b81f20c224a4c4c10c220f1c299850490d7181c43549478a6a08b24a2c5131287079c108494183ce147c10941dd91ea18ba0ecc1d90016077249fc189054e0c841cd493d839e08c249dc1570166024a49cc00501ae198437f868e926f13041d9853309c524d63a885290ebd24ce0e783b909c524c631284c10b3e15cc280856109c207cc0fb81c9047d24be07a8092925b058c1c14297852e024a495c56d1253130c26f492780c60ed41f749258b3607e428048d78c4a235a14cc2ad0532024a491c42d01252486059826d0125198e33186d107f5247e07c83c708c1247615b833505a9246e25a84d492330bbc17680e703d607a433449178e02199248ac3cd0a760f22489c09b01320e1a488c54d0aa2134a0adc15b094919061ed809d07ad18fe32085cb0c7d243e30f832a921b173c2ea863c921709d413682329213180c1ab82ee920f0ecc26f49058b0e16d2441c6591105240e1e3846492031b4c1fd48ff858a0b7a47ec60f060d23ee1ab87d891f3125c31e48f7866a0e2247ac627080123ce1b38369012523c6119819b046923be0fa809291db0a7c0e4823491d706f411848e9887a183423048e78982137a472c1bf05c5238e0e988e18afe138246fc5f90bf61de41e3877291bb06fc16e48db8af2138246cc1f90461235e2cd864c91ab0d041bf48d386820e1a468c3c70c221182467c43f089123361d984e2919723143e948c983e20b2c18448c786ca183c32648c5896a143c26b48c380320e7c1d083ee91830b1416e48bf83ea22d645a8361117b179418548bb83e20b2c18148b984d622de0aa8092916b0d8418148b3852a07d411948b1852a024a457c1bb05b922b616382dc915715f431748a98bda1122453c60d08bd22961e3850491471a4c34dc7010d352286450829b053e1f5a450c78305521e5244fc2390d621aa244ec57f0c5d226e0e48541045d1ac638086b091330c7c190879a912f10fc06348498fb61c4c42448958eda1fd429f87f89127120c0914891863a0c7c3b4488f8552171a446c5e505bd222e1ab863c911316242c1888780fe0fec34287010da522161d38448910718943174881887a118243fc2c905bd21f626085350a0121ee24b84aa90f305c41c4487783ce13d243ac43d08b521ce03f80590d061bfc33a48718c0e13d42ec82f090df0af4178468d8d9e19ce03f86730d1908160d0820490db0a7c3c3486b83ce0bb2434c1a505a9219e2bd81d309c12116303884490cb06bc16a4863856e0b5a430c253049e0674121485f82fe0e0a42ec6630dd31ba42b4485b82f20e0a334c00500fe199438086848ccf0014334866690b30adc16a4857856a0b5a42ac0db05dd214e15a82d890a3020c042836e909f00141fd86670dfa1b52146c07f051a213634186ff0d6d212e0e282dc909306ec0e58018908f14e40fc823287ff0ffc00c484583ce13d42ec82ec90871824072846d08a921060f5858909e920fe0748499069620f622985db05dd20ee21084b0907312442554837906e11ac23a87f0906f205423787f2906b11ac23c8738906720cc4138515105120ce290850f1059) (q (ReplayFast.packedGroup 6 0x299257dc8a315f315f45774af78af22bbe4078017001a005400c4a69900e005c0068a68958b2b145774af58f5a15e43d44ac58afa2b12579c7ad15e315f43bf4aef8f2a15e43c84aed8c4e299a575c45301b60c1a574c17f07112b9e142878295cb0d7c1ae8684942306bc5084ae383521352570c2c5061e0b7256fc14b0219293639b862714992b760bb84b094eb16ec53a84290d092b6e19b885a95b30844010821495af0cdc4bb4ad580a6084a569c4bd09ed2b46162830f05bd125624a84aa959f0b8c17282c506452b3632c882495972094564c65710452b1e20684130b712b162bf8828958705fc55f4ac187460e942f94abf881a10442574abd902219643e54abb880612c255cc169156f0d141c14ab584fa0d0c1c04ab395621f6432b87d69563196432e8830955f1ebc32c879a955b050c0a2863c9557104c2088638952b187c24d8a9494eb16ec2db842114e92aa630f83590b1618ea54fc771153d2a9e2c08500954b07441724aa38ace1b52550c3470c792a7e0068017002a1b9a54ec34715012a6e2c385ff0c712a662b284b709a92a5e2c285650b6d2a561ad863c95270d1c42e4a91873a0e5c1b1898e951f077c06d830c94cb1f345324a8d8a12202a525c00d14952a1654284608dbb0d3c1a8866e885710ac33186dc9517187c1a38a7294cf1e8c53345a38ab2168a544c17f02e21d62543c7b9002e003400a874e950b03fc252845a840709cc1014a838c3e29ca540c61f143929fe53987ba94fb0e9c26b4a7b84da168a53cc347070129de213841f14d929d62c286de94e7180447c4a1d8bfe2872538c66f0d960f0a537c60703ce144c35ac4b509ed1a7603f86890d6a1a7411c812f066529b6249849b110d29ae026817d0225269e4d3846491471e2c00688a294d3005437b4a67802e0054006870494cb005c00a800d0e2d298e2aa8a6180fe1be42c84a5f8842221a52ec48f14b70ef422e4a598aaa295e00286b50471228e00a80170dc9030e061812f114603b252ac5ed08b5294e2b185ba94a30a141c34a4f86ae180c15e8909148e0bb2526c017002a1cc2525c017002a1bf2524c05308ee2532523c1e303c22662522c40f0d1a0f12521c3370e8d290630182ec947f182c2cf84fe947b207c293877494771dbc3344a39903e06ac51bc8010cd128d62cf84c70ac128ce35f866894630a6c19083929263200c23c87369203240440149158e8611e44124473906a2054239873a920311ac3ff47eb8fd21cec23d87f28fd311e423a87328fcf117422f861107951f9626185f28fc70ae415d86668173017405c47e18926125c36d866d0d0e19c43efc4b90bb91f762f484488fb71d140d7875a8f8f0ad417745038a06178428347b3806a01d23cec53512611e1623a896e80331c8400c476b8e361e72398c7030e611d3e38687848e2f1c3c3b547058e161d3a380c7190e011bfe38f86fe8dfb1c1437e46f78e3a1bda375c7230dd51b9e38386e68dcb1c2437246e38e261b8a388c4171229100638b84008d7f1c5435f43a180820e82102c03f04090f3620b83cc8793105c1e443cb882e0f2a370c7170dc10f1620783c48787103c1e143c1881e0f02200c7110801005e00b8400801b00342004015802a100200cc7e900311e763f180188e631cc400c47858f6600623b5c7c700311d3e3ce80188e031f8400c46ff8fce006237ec74f00311bde3f280188dd71fac00c46e78ed60062372c78500311b8e3ed80188dc31f7c00c46bf8fba00621d0c3a100310e8e1d18018873f0e7c00c43a5874a0062338c6bf0ce11aee35f86ba8d5f1afc35746998d7e1a62340c6bf0d0119ee35f867a87f71b941fd407f8dca01fa002c6e500091b3637286cc8cd71bdc335443b8dfa10ea355c6fd0d551a9637e86a48d2b1bf434a46918dfa1a42365c6fd0d951b7e38089008ccb1c0433246d98e021baa361c7010d851af638086bc8cfb1c0433e46838dfe1a0a25fc6e7097d10ee36f843a8d171b8c21d46878dc210ea1fdc6d907f501fe345807e8d071a0c03f466f8d0e01fa002c66f000919ae33580048ce319c400249198c0a2462477c31911dd24c63058930907f182441f46d388261b4a0eec39f03b921063038840924f120c493491b8a1e246a48ac3a11229239616388e492130af448448ed8a7e23b2459c3151165164e2098592885710342154591882616422cac4130b29248620d89209277106449d48dd858e2372037c03b00dd10c620a843088671054219442f882a10ba080c03d020108161378204840700fc10145a38836168a100c03f0401129620c84a487770e7c1dd45a5883616922d3c41b0b4d128e20c84a2879b0e841e643c987420f222d4c41b0b510f2e1d083ca82b710640ad4a2f86ca196c1cd4a2d8b0e28ae25a84f4945318441e384fe933b0f1c4ce46898d1201fa513c0ed122f001448b8692944b0aec15c81ad0ccd288e07282f0944308dc48746658cca001250fc05d045528762c3863a9437079c1094a198a4e14ac4144a178b6a16ec2c28287110d285611e824a917302cc45c41a3898a068a509c5d909a9198607e8306836b00140da86610dfe1a82508c4d50bb20b62507c23d03451bce247863c8da70fec2c886d30e021bca506c61501fe0c1a505c5eb0c9d282607c845c940f16643264a058e4e06bc39e4a03893e) (ReplayFast.packedGroup 6 0x7e429d8c3698d7150426f4c69876624a62a0892898cf0ee427284c300192dce29a8b7298cb189c2b9862e98c717c417d8464941b17bc50643c980820f22506c9d9141a024a630c5f108b51ad628b8587182d144628886b498bf110407e846498bb109c0c084b098b7109c25749918a2212d44c84c59884e0f7a62bc3a90756213a0aec30902ba0c1262ac64d0c96314e0b084a298a306ec0e583a2989f0eec2244c4d807a00fc1844c4b85920b82158c22d015e0ac2624c1f506d60c12017c22d005e08ca02ec29d00ba311e0e382348daf0b2c36b4b2f965e1152032c065076e0fb261bcc37060a08cc03589d8988b161c5a24c438bfe0d3c2c7863a9883019461fc1cf046930f60dd81cb0dd522be16388ae98770b2c166871698730d5c5404c37807600fc1194c3586ce16743264c338bfe28b207dc2cd13b203ea618c2c90dd530be164871681f703ec0494c2d88361064325450d896a143427a40fb81f60c1a615c06d046930a60358234984f297c2d88556984b06041bd832b0326095c33441dd8af2077431785e709c9308e0bf8c14984314041f28508983f034c0248112983b0b2c0fe830898370b2c1d040af845a02bc118496b859a25aa60cc4c1039e06f41d0850494971d5452548bd850a0e02181c8bd0605305e1df8601092e13cc2e88638911f197444745078c2214ec1e38506982b014c23b8112982715fc44149d7882e106420d860d13ae1192456c1c3115930461648c0f863a0b7a606c3b51351302e0d782bb01960b62604c4930955301e0ef822a980b109425444b9896e12e2185c321054e0a544ec809301ea0c2a601c0f11125300607c861508fe22025fcc60b17f12ffe09a84b097fb124c254492f8c2624ba5fdc9c70d820eb25fcc5a106ce193246cc31911b12fde18c80f502492fd618c884697e7049c0a9812297e3096c25884ab0146053c3374bef84ba096427a43d987be0f6423783c491af195c30588d697db17644324be7835606c43f18be697d7033416b4be98356199a5f3c2d7019a19925f2c53111cd219e298886697c7165c2638a2893cb165c2638500924727945ed892297c3026c04e85ba97bf0d943078397072a282c4904bdd80460ec24dfc531137d2d3e1e38b4e97b7166c305864b02c219325ecc09d013212ba5ebcb2f08a12f561df845097a70ad416a4bd18daa06443334bcf82d604425e6c3bf08ad2f2e0be81109793078c0f08668978b0bc427b80db077a1182238c60701ca11c41df8bc4978f2d2c3424bc585e2176c22a42e985d204425e1cb4b05e12f061a6860313cd2efe301850503be279a5dec5e308912eee19f816307252ee6141818107112ede0b1811c976b126424888869767034416d4bb18d0a19bc33287e301960b5a505c15302ae282a5d7c0b507d52ea628c8ba8975b162c2c28886944b0b6c51282d69757077c27c4ba98b1216e25d3c0bd01d52e9628b83bf07b92e8e21c869501d5260e28685ff0b0e260a516c50d1459282e5058306974306941714b9f884a12ba5cec33b07052e6e50e85d109e52e661c3863f14e605b42c585850c3a297c25449bd88ba11844de85f102c228325cac61b17292a8e2b28aa2972f161c50e863f0c3629b25cac61d110d2e4e1d483d69723010c1ee4b8f80961f8c16c4b8d81b611725c5c5d709e52e2626385f2970f1124018c03102452e1630e863897070ed42244a5f8852297a5c0c0e508da264c2ed845296ff03444b04b7d877e13ca296c4250a5a16e25bdc49709512de60bf838692ab0efc4aa4b778af218bc0ee85e709bd2dd60e081d507fd2dce260850496e3036c24787e696df07344dc4b6d88fa11225b5c53f11b52da62418448804b122c09c8137004a01c21a5c34b16cf05b41c14b6585e20bb4335814b0d2e03b25b1c163024d2d863328b5f8d920f025aec1b105b10a5e1558296964706b45914b5b87821b2c36a468d89ea13cc0f2868c96b304344e684aa8d1b1a341e04b57808e033c0894b558baa18ea497c31713b20c1418381ff125d2d4e162831306112d4621b8439109d2d3e30a80f911012d3616582cd073d2d2e15f82c10cc9255628f89550bb221aa4aac60712a9138e1d988a909c52d260f38214968f0d34301863c968b180424b8638968709d41004b4185be0b9416482c703a6075c3724b3f90fe1b9259ec0fd0882234243cc28510f12cee2a885dc911316ec2db84290842222259cc35715052cde15e835710d50d4e1aa83530cdd219e26088668fbf05040a684aa827f0d1409f838285870b0c3ef4b3584c609741084b33836e084a09fc13f06592cc625b84d292931fe440d89491059255e15e895696070af40708b02965f175c27b46a1938e1a82596c5990c52192a25cc6d50972199a595c4c309c92ca61de846485d30ba410a4b2784fa0d3c1c046b18d621a12592c613099207f42804b238d0a2c860d38664963f0d5c31d417b850605ec1c44b1d82d603840884b1b8b0a18ea47ec36511f92c6602983dc962f103420884a8962b0b243a74b13881a104c2da4ae389722b8a588c805110d2c3e19f8382961b29141ee49038c22240a147c6b7051d291e1768a4705dd2c2e4e382170d431a840db4b098bd60b8a583c17b0cdd2c160b9810c96070d541774b01868e0cd442f4a4d8c4e1cdc0068a4c95ff0e9c2724afd8c4e))) (q (q (ReplayFast.packedGroup 6 0x1dc2672c02708160e0c3e389e7017a0504334c1910cd133761a08380951b2f2417849a7882e106420d89a6901f33743e6880f0f72200c2fe82bd1a0e21ac1768ce510161ffc54188130cb22a346644d078832106c19f8357198e204a516c1e71459339e09a84aa901f33743e685bd101e17ac2f485df0c32189440985f71a0e0c5c67387ff1006282424b8a83067e0d641ad830701b6114c5a284370b0a297c2544ce7882e10646734d0799ba341c3e649859a0a1cda407c985101d341e6838736930b183c4098613101618543ff85bd0b0e187c5a28802901f0ff45258d090e6e33743e68cc51026200c5048d0d101e0adc4c24d0d8bee16f420b840b199e1e8c15b8339019a035416a81a7180219943ff8aa9152a1a1424b8d0b885205dc2574d0999ba1f34683cd0515a21e8a682c3fd1912292a680c173095533fe67f87b8996b32d416d4cdd99ba1ee42de82851a0233fc1c08335101d33fe19f8cff1a07106420d8d029a0316f440182850832106c39b8b79067e3404681c6250c1e1952680c5bd050a200c39b8b7919ff0d1c4094cdd99ba204c1a688030b7a0ff4525817914a133f621e844899bb0d0417382bd0c4a0dd4048808f0832106c435880b0c16337267dc5d3153533e60e181d719db10fc1d141a183420802671c173134133861b7865099bf036c22b4ccd882e10642338875120129e60788308901f333c3d145bd8b7a333440784150836170c2df865d0cae200c40987cd04f602441a38a79066a1e2c3d1829f0ee22de439b88e5199e1ee410082bd184e21ac4054ccf858a33b2616c5d109e9259630a89648b7b203c6678ccd0f1630b466f87a30b7a204c31286570c5d16f640787b919f2200c6718ccd19c218bc2de809107fa0af454587ff19ca23943b88243038a092a670c417083217a42ef861914e61ffc670890899f3106420d833f069a204c32b865099ef0d0456d4cdf999e203c67188030f1630b43dc8cdf199a0ff431786571026292c1a68cf58676216a66fc62519ea204a616c80f19c6200c616881319be1e8c67ac40b056e2a5448e89b5066a0d1c30f832d004e0e041c180bf1849337e4078c2d19be204a616c60f1859337e1628803082e106454587ff18be337c1714cf380ae19e43374a09941224c242fc33f10bd295652a850899e30c443c58cef838a0b92676c31305bd33ae0c0867299d3079c1754ce781f21192546c5df0bce105c20d81df03ce2a32672c4170832106c43582ed05de202c0ef80db134d337e0df81d10dc1333e3e68ccd101e105420d865d199d2eee24b8a73177612aa504c4170832119c5044ccf99be17124ebc4170832106c2fa85f70bf217f42fd881310161ee43ff8651199e275c2f382fd0a11338e2fa85f7185a204a670c0db08c9337e151878a99bb0dbc32a4a099412240266dc1af042533660d2891a99ab17e42fe8cd499af02f41784cd5901607e43dc4cd38ca2204a616c6250cae30b2668c31111fd333e3078c2c999b0ff457d4ccb858203741784cc98c1630b24d3c611134d290615e8a40998f19643284cc58cb230b2661c31b115d330650c877a85e7209c0d787aa85d70bcc2e782ea997f18043d24cbd8bb2173417649cd939a18f248bc917174d32e612782490ac6069426a4251838232e41284cbb8eea0a144114cb98aea005a65bc7ad143a1eaa53fca7f0f7926be02889ae94830d5c5204cb581aa1f8a659c28704fe29b2658c1a505c930d62f58c34962b0b1c58a4caf8c7a099431c4cad809a044237cc07f0df12cd60d28b34940f18a4503456d8ada1382655c56f150d32a62b7862e994f0b1c16f4ca58d121a5c0774ca3835a069c3334ca18c16140c27f85e70992231c5fc8200993f19ec3674c9d862e0c1a4fdc9fb0309326e486886a99330ad430381e705e12a9e0ef8aa6992f0ecc24188a8992b14842dc4c938642019c08e4bcb809a2f2a646c04f1919247e30a891e9417183c5054c91807e01042814c27882e106c28147e188221f825ccc4971731285e5898a16958f10346134889958e22225f8cabf17e1323e19d8976991b11dc4d74a77882229da5d6c4131759297e2068a5e976b10445da483d8c1220f25c0c6091701280e2088a0294db10445364b8b8c0a2e2a452c31511492d6e2088b5a81f7003c07d4bb386762eca645c753110d2a1630a8a84916f313445b491f8902247a60cc53518312ea613f8ba894170db45054c89856e26c250ac5751429283614e8a0c98c7179463140658a820192620c541188130d632d8c349893183c62449678c2a259a4b8c4c112e125ae30a896a98bf185462f4be38a6e2f8a5f2c57917c92be62bb8af895ef15cc57b4acd959a1f4251ac629146928fe2638a3e8e23010438843cd80820f321e5c041079528560e08a14990f0e041c48343030219ba4c3c813130d2f1e0268047178d321631185dc9907072c170406f815a01ba640c3b3089131fe2bb862e98fb03942368b0498f7109428b83d698f310941eb4b2185ae0b5406a8b2098ef035406681a7050619a263ac3ab0362135a639c79f0d6a1e92613c5b3184d2e2e5c5845498e317842704c6f83f2184c5b94c6d854e30a261bc57f04a5287e1538a1e941b071c50f48a58a76184c0fc83c7114a14141538295141922960fc853b186e22925adc49709262d6a61bc5ef0bc2) (ReplayFast.packedGroup 6 0x24dc29981a5120e0b642b98a3b81a2292a48ac5f70bf620740818915104a25744b48a3b0ff6014c6718760950b17dc53ecc890ec128ee21e847d078e2a12504c4c50be526fe32d83c70b3614dc650492f8a7a1e8a114c865102d03be1e48819137e206a048c0170dc5019649781030c4a024407787690eea1db40bf85f90fd61de4114877714121dec46b833f00c928260bf8c1f173e0cd40bf85cf07120b5c1c182d508160a04065814f035628ea114c5fb0ee610f42fe87670bf21de42fa84c10be60b2c16686e707722f943c2877a81df03bc04885f90faa20840bf886081df0244497822901de207c3e881af17661d62077c92f0122040c3f580ef0f92014c671874c93bf1f5c2b78a6481df040c3f586250bea05fc07786570b36192c498c48f095508a608187eb12621f443f9805304521d62498c93113b332243a6493181de195c49840ef81de1fe461189d781a21d7a077c17f01de1e143a849a78a5e14ac3fc4091925e17d404887690eea17e42fd88df08f205fc3bc8773087a11f423080db131e26842858a3f153d024604885f9134e263c4eac827048626f6068875c934f17f4497809108fa10f42e783c711a2036c4c789a713aa26f44c0c81f035e26043ac49d58c4a17d43d88a650b3e131c28482fb0be526f623c817f1341269e285852714321efc46b859b05fa140a4d0c43d0b9a043406884490eb61f6c53e498f88fa10f464040918bf217ec40c8091131b205c121898581a21d5a048c4cd0a6613040488906925f17dc497877c926314c43d1492f8bee1f64412892f126217dc2fd847d103924be2fb87d9104a24bc498c7fb184603443b0492f8bee17ec40e895d078e25a421e8a84924700f40208460923316f4327864d09421674049490197be231a479c03d007e0c0a477c559080123560a581109173096c5d848b783be0cfc18148b183360802452c59b0a0121863fb875d01a23052409c9ed0ec5202e2f6844509c9201e2b184e090070a141c4400b801622923ffc00b1161094600582508fdf002c633430b80160c2a0eec00b03b903ee00580fa8f9b002c49147b9801626f23d1c00b16ed1e2e005892e852f002c14b477180162a42006c00b0019005600580148eab002c4c740178016005a39bc00b13b11b8600588b88b7b002c4ea441b801623ca20cc00b11dd105600588b68533002c14c40938016024a1fecc19128d0e1605880b70465090e2e789de845305c44d040ef867621e2048c8170afe1e32043c69501dd00b61a380648017002c4eb85f70bfa335440987b90e6e196468187cd067e200c0bf802d0f46019619a8382805b33c43b8400b805a01943d187cd0eaa200c0bc83850eaa1dc4048808707fa0cdc114827b0f160714430824b00ea002c12143858eaa1f34401862d15b6106420d833f068e334a114c8d519fe0e12032c415067e00b43e68065068e08a43dc4417877e31ea20ac02d0f9a1d5419d838302f2200a205c18106e70a241c442299a06204a08dc1930651019601687cd136a247419a85bd06820e04144828119c900b6016833f00ca204c3128365198a1ee430682bd0ffe264c39b86e10f461f1c07483650f720cfc15e8625198a18343ff89930e6e1b843d186591992202c48088030b7a0af420587550672215c5e980271232023e2148adc80cb00b419f87710b7a0244047863100ca1ffc08d87a306e62a0440581f9134e03e44c2411b8122023c568837280cb00b419f8a83100500b63b8802d0bca08a440980650e6e24c420b87ff0fde1e8c20a87b90c2e039415a82f103be309c29d811a882b08a44098771062a184c20a47ef8fde1dc220bc02d0bca1dc420b87a30fdf0c6c425878a882f019439b8931100616f420b84190eaa05cc0688785021a1fbc06d847d08b901961148813005a1dc419080650c2a184c3ff8415901616f42c385151006282424b8b450ba2174c27a845303be036c18142298832106c66340658f7216f468380650c3e242454081df0c7a036c40589a70829046e3f787ff0b7a200c2128b7a805b201c01687b90b7a105c20c841b057a341c08d873713260bbc3ff80db08ca269c2f4880b0caa2a04409411b805a1ee468388070dc21e8c3e380db0ee20c8468385bd082e106c631811b072e0e4c32c82291026140c540880a823716f43b8806d0fde14a402180db082e10640b1811b1006333422e8425173e26343ff4c638dc21e8c3b883211a0e0af420c841b023a048c401875506720b540d2822b08fe0e443ff86511506204a370c77106421b82403c02d0f72077c03246e199863044370850d83960b92032c2bd1a0e0bb2016c7710b7a340c18a88131a12202c2c3802d0bd618641828a9b03be1434403806512ea1cdc68287a2805b16f468188130ee20c54684880b0b0e145420b8419005a077c27a84b30ba22a6c20a8c63087a17ca032cd031026019420ac7ff092e200a032c417083203e46318c9c805b16f468188130ee20c54684880b0b0e145436b841701220ff420a830504860b34370802d100e01940e787ef0b7a32e413d85b9084a200a65cc771062a0c0c06d822b0726010c03081630e6e1fac088402d8ee212d43c5829b038e32e4016822a9a131dc420b841b03f20c142f7850899ab1dc466a85f90bf617f440587ff0f7203e44d3480f800a1a9c0d94771901e)) (q (ReplayFast.packedGroup 6 0x1f4c0d785cf14ba0b5248ac865103d192669b89d50c9217f42e78335122a21943df4915840e245451e881f035e10f44428cfe922b03e410385cf0bea34ec48a81791a7a11d421e893108bd34f62e788650fe934ee1e38c009a6f27542fd897f102d34c60b1878493ab19240ff85fd0bf617d44ea87cf1a5a1ec24eac9d50c9217f42fa81ff1a5a1ef43a58d2f0f86166c32b8d218af23482697c285191d34b621e8bdf0982300412185f30c5234b24eac1ff0bf617e44ea8b7701dd27562fd89d5050a17ec40a8ce392ee1d5a4eac33b0ead192610380650c9223de5028065123a1cba324c0650e5e081c167832500ca13042fe872d03fe17d432488f70e82166c298850105fa235a47bc065066a1cec14289770e49192603285fb0e7210f426085fd0e5a07fc2fa8649110234c42f941ff8bf617dc03285f512d21d0c391881d01f227540ff877d063207e4699896b06121b8416586eb00c208ac45ac1c70f2d07fe2fb896900ca1d0c39185fb103a03e44ea81ff08fe23da0ffc3171a4a07fc45a48f78bee1f644ea81631a5e338c418828511ed34be2fb882513aa058c2fd881d00ca1d0c4b48d2f106210f448f87850ff527562fb80650e8617ec40e847f13aa17dc032874312d20c5c2fd881d01f204824eac5f70bf62074032874308fe17dc69d89d51062338e2fb80650e8617ec40e896901f21c8c2fa8d3d0efa0c640fc853919c634da69ec5f70fb217dc4bf882a9a7717dc4ea8d2f106134d618c81f919c634d2697c5f70bf620744b485f50af234bc4b881c10f2d34be26087230af22f9447a8971006e1bac5a68c1a93ab17dc2fd881d00ca1d0c23f85f70fb201943a185fb103a25a407c89d51a7617dc41582851a5d34ee3be8d398632048269acd3516e534de3dc8d3584860c22699c31903f20c0a697c5f700ca1d0c2fd881d12d203e408f80430a45275669789d49a632f7c12149d58bee2752697c5ab0cbd0c2e0fc830a9a5b218422449f98c5227e2250c4a1012534ae0fc830b046534a61dc8d2783aa1392692c189030e024a691c54d0b2934862608531145216fe2df85c1016e10c268fc1c911c1347600a87309a37048409380f700ce024a68cc2810701345e05f89389a2b1e3c689c577131919262f585e9060e192422f4d11852e211a687c1f90632341404985ef1a1b16846664d098b7e02dc2e04d078afe1392682cc4d0b7a1062475c1f111d5340e3f2886099ff173426b405b80b6049a612c16d184933c6034809299cb0a142964ce380c20c640fc830306123314370811c99ab14d44994cd380c2048a666c5090e221402664c5390b36140a542c59f098e1422480c6590c4a2402434c8690455297619a83390e99076e2fd83350f9d02c606d8a5c80cb076c2fc8a85016217f43e08065062a0d9432c8cc793761e4a59ec57309c926162fc85fb1031076e2fe80b1150a076c32c8625073718bc3c08577150d076e2fa8065150a02c44c285fd167a040c167831503f20d94181803d01fe1ffc36b865913762b741cd818b015a08ac00681da998b17bc0fc8505005e090a59ec535098224cc59e879d150d2cf60fc8365062a318c1824b25867e19524c2c0b1150a019408185f513d207e41b28315060a0c0c2f582cd0202057c32c864e90bf18a43f2464783f210f423e8b3d078e14ec283892308b6141451f86470bde13240068ac0816317f42fd85f9150a019416785f510be1f543e787b1087a07e431289d1130a1f5c29c859b13ca324459280b0930b217c0328a850fa217e43ea85fb0f9e261465cc7c90f0a05cc3a649d18a6a13044998c630be526161e3853b147e299242fc985066a32e454283350bfa27443de885f11ad27460328a850f9a14e42cd8c91059e17d40fc8b2513ca14042f384c10163195c48c82ab0b8e1704058857d001a076c11747cd8a72166c64889e903f2189432b88d70a062f6c1b583c9052e1f324c2c985066a274465cc5f90b9e32864de82d693a3173c4e882d701a21d62633c3c70a7628fc54349d1950a173c4e882d701a211e40bf84b10ebe10943a84a3b98ce20a429287f893a301941e3853b147e28ec4e84c678a5214843fa4c6383f2090c5b94985866a2612613c7850fe126162fd898513a1307e0fa8092983711042f94243859a306a032c24300ca17dc3be85fd0ece17e43bc8659153e2b763148adc97bf0ee42244bb3801a005400b870093ab23d444e8796931b005400680170ed524563ed82d4848724543128242930314bc29387f490c30ee420082d3802a005c1cf4243922a21842e789810bfa17e423c898d04862f7c032865913aa0344548859b118e1efc19c82d2952303444b087f893ab1d7c3a5836511ad090e29589d501a2090c4b087f493ab01942e687db0eb613542b18882931b17e44c689d49343005400b800d0dfd2636032898d087a11f44df88d11432036c032898d08f219642fe89a102e62eca4c6c5fb1319218648a85fd0bf617e403285f5183e11e45488860983f196441088150f7a130421e88c70be6167c16682cb001a1daa430c86100c92f7e3fb875d00a6338a430c6590bfa17e45ef875d02e621825efcc891767292c3a58add8b3e231a548c5fb15222b725bbc4c10a662bdc4834add931e2052548c5fb0bf217d454888190eba10f423e80d102e62d62548c5cf0982) (ReplayFast.packedGroup 6 0x127c0368cd4893f205423388010632081c17387f30a360efc3ac833b17d622dc24e849f19e22eac1c1838102c605d408e804307ba0f6c201802b133613dc5f78191146d2eae19f863717560c0a678c33b17d60b6c16a80d50baa176415c8c4309ee32d633286a903d9056e24083cb06321854464815b196a1daa671c2e50376072c3804aa195422e2418c88fe95432a84671849708fe1f3a671caa10bea1f542338ce301b603e43e78483179a1f2245bc4510ba6175c31e88b709ed338e55085f50faa2e2418c846708fe120c3e787c90a360efc541833f0606077c5eb4aa19542125c208847f0f4a275615b833505ae0b540138335056e0d1c30f832d005a27541c04cd5823a32fe0b1802c82b70b340ad4c1f91e6307c1814cb5866a01841a38bb7976e0e0a319c5d10c6613d2550c61f1541327e28e8c170b1e125c1df87cb05ce040c54a845108ae26bc21c8c9e8407080c5a94b89999e2e22655cbd9042d327e34480eb8d2e03aa64ec49908ad319e19d8beb183a2c9c6334c5b813227ea09fc61f056e0cd40168ab5027e27ec1a3809f07012e661df875096cf00ec6784add850a2e624f4c5790a7a13824cfc57f13f909de13b8ccc92c7070c0eb87168d6307443b545f5999e2e2418c85f50fb21f4423f86418f9e187c64e45f58bea1e9c412875914ba0adc30f8347005a26d4099832c8beb2e244f4831903f2184c2338a5d0c82258c1e48b730d621c8c3b0881d0ff620ac2fa81790a4a20c41c4838310762e7c205828104f60cfc5da8d33153204644cf46b195ba2d9a25bc5dd065a0cc425b83430d6208e2320c0f90c8234cc0b68b0e96cf258c0fc861302062d9c32083c916e62a2c62d4c9d892e07e43098a730c720cfc2c083050bde333262dc817056e187c1a3891d136a0cb40d580271a2d258e18c81f90c2601b429d88d90466069413d82d507020acc4b1464188ce0c640fc861309d2112c07c848112d634cc184895d067e0e041c1827b02c60604662811d0a72010c03080190c821b8a5c4c46705ce040c5c4879b0f961f643b487d1193a1d3423f84830f9e1f2424b8ba7152a2c865f58c1d164232bc3374ba782ee316a590cbeb0baa174c16b8b2108a61a4c5d34c9d971229743cd4b358c3e2aa41ac87d70c762cd44b84b8997121e9c4128c7790021dd463ac335164e1d645f58c1d18cf318c1c4838305061b72631c16502ea19ba60ecca317f12fae15d8bea8d9b1b343564b6786a22d9a538c40f14e12fe665a82d497132e243d785cf0e912e265c4877d0b9e1d125c4c335171220443b08adb123a2ad44da8977068a31da5c4c47f161b28f456ec179005928f6545875693d31ebc23f898595161e924aec613183924c630f863a923f0cd43bf48a9866a1c12320c529084a0a0458645f5863207e430985390a0a17bc184815d023234422e7c34715b5128630f82b7066a0d1c196415b888203f4063815b18bd0bce3138b8881df019465f87ae80cb03bc2fc882101de26142fc85fd0f82019439f80f912ba17d41798365062e32742f882cd123d0bce07789850bf217f43e080650e7e0bcc22cc31901f211fc60083cb00da048a179c5f901de1f54167877908b20bcc48e445981de17e43ea80ef0bf2116441685fd0f82019439f898508fe30041e583b30a7a1e4c454857b09bd116607785f90ef20a141cdcc8f0eb907fe1ed864100a903be2fe839b0bea07fc4f480650e5a03bc3b3870d0c4a11643d8865917f20c8469284a106d21ffc1ce44a1927e12843274459873617f40ff89e901de1d9c2e787c318ce1ed422c87bc8b9f1c34312859b0a72195c5ed82971956170222cc5fd0f9a1d2a1cdc1ff08b223dc22c85f50b9e03e41cd831903f225ac18485f1123f0b2c46fc0f908fe30045c383a08c8f17bc66a8c62873707fc32385cf08b203bc2fa839b01f2189423f843d19fa247c1dd8a9f170e131c17a85f28f9b05e43c2464788b2173c07c80ef03fe17ec2fc80650b9a34cc46b87690ef61dd41cd87770a42191c3b68475084a31d419a840b12620e9c23f8cfc8c8f03e469980ef11be30021cdc1ff0bea0e6a2e7c45901de07fc2fd85cd0b96173c2fa87cf0ffa20543b987cd1036191c19f836b066a2b7440b8521193e28f43f84c9f80da14ec46c8c25834a247256ec1f90632130429a8b731a3e0ac40208c1901e234d2323c5fb01de1dcc0fc831903fe17d469988f30dae03c407a87011a1e28343c6445983fe03bc032872708b21cbc32c8365062a26ec394445980ca07fc22c8335067e03bc393873b0bf61ce439a86250b9a172c2e785f5087a191c4e887330e7a149451ec2d7065a0e041c182d518ea275605f8c2488b301940ff80ef0e4e235c3a081f90e7617ec39c86250bea10f432389d10fd61ccc51d842508b2076a498c3d707be0f1464f805488b310f42cf8a850caa0ef422c888507ad192607c847f02410e6e23f8d2c81df07fc07786590c4a17f4324839b11ef0d9418b88f3120119260ff80ef0cb217f4032872d15ba076e00680171a3903be077864900ca076c23f872e83b7076c077864908fe081c03288f683b703bc324847f03b508a652283d683b7130419a864900ca173c16a81a50e5215fc22384e481df17ec2e781db045207fc32485fb0f9e20540ed80650e7217e424180ef050a338a324c9d50c92)))) (q (q (ReplayFast.packedGroup 6 0x1bec211867287c71bcc1a683e3139d295623584aa939f2b6c51e46f387c6018c5a1449d91a20f1c52a43e380c60f8c3b3834d15b61d121f1c063122e30741a68103093a2b6c3ae861107c61bcc4e74c1d8b9e1d2a368c4050da112761a689f3093919062c3864097a32eb45ca863a95bb237456e82dc971b079c28e84f910e20ef45c64a2b83ce28aa5d5c25904ba2d565aa82ec939f0acc2f889cf05dd2d8e56c805694ab036c52a4add83a21bfa52ac61105d60bbc0ef85d5121a18ec247858114a928862f28c60922f018c23f89170f7a1dd43e88759102a0d344f9878f104225564c687d1069a189c2bb84c70c5e197c2cb8561057a0cdc510491788fe120c233806312aa1ec43b487cf0f920d5c48b496383ce264248bc497122d2556031847f090625545b18b4292ab119c3a587450ea61d5c3a8834d092e255456e883f121a258c1764b898a66130447149178c7a326c486863f0952301430d861d05da107c48b4b63869a2b6a5a3c16d19d50ec616b80290761258e0f18963030212aa5a1ca8b0f752c8e3db89d49643141427f819b16852ade05089fa93e7079c28e8c9b19d232f44f9415b869a079c4358c9b19d2211415f82c1029a163c07686930d2e056c33248b5813e22d2530c1d105c5258e5a3863f0c36104c530491783c61b4a24ec51d069a1272434c1d703861b9a41bc96305c512760f3886b19d22114160890d0826163c24d80ed0d261a5c5a5815b8d120a0c56c413f989e00dc2244063827e056c55b88370f5e0c643ec88250ec205e419d80630c2607e41c4827b07060cfc69986d7060a03c437582b300c221a2031c13f0fb2056c55b8761104a245c03183cd00da0c643918123024e2fcc078818d016a0fac1da8797093a1baa48bc82f0ff60f2c600881d106e1ebc19d81790a3611d41c183bf17d625dc48b80db08aa176c2eb82d705aa13dc06a81910cce2fc255bcccf027e1ebc09f877d0fb21d84412833b02f220444bb8bb904fa0e0c21a8ab695d705e419d8389070610d4141827d156f0d1433748ff956a2c8a13bc16d156d04fe0ad813f04ee20de162831905c22bac3dc42e180da018401d82e1037607346768c4e8f73048c1708c83007a06ec628839f0891190627a85d1153512760f88c2484ef04fc0ad86410f4e12743dc827711fe1f4213bc1f90c261c6c18c806100ce20dc07880f50ed6024c13b86d6906f184c4ae8309059a1daa24ec64110421e9c3e8871b027e0c640ad8759093a018c1e68b21106d127641087d10e36200409f8319040e056c0318815079a12743f98b21983a03c407a8b21153a208a496ccfb08a5127619d8beb05ce146c1df88b719e21274496804307b60f74201802b133613cc27b858d17a124b645b83bf0a3624b406d8b8b0c6e2d8c1c1492d975624b409248ff863232fc0934641827e0c640ad88ff17121ee43204b89827e056c3ea8b89079a1f3c18c849708d622dc3e4870f183a036c07880f508a62c842e98a9b0fad3076036831902452e260ad806292d707e430985351832236213bc4c904ed1ee60fc8613063203e43dc896b1192334c1d04b2180da150c14b892716412d3e03683b30a820fba59ac03b02452c8647888c2961b01b418c854111d60fc41f783b711862d340788125016a1052449c06d063203e444940638632018a575c0f1024522de28d83bf116d259e35a86e2916f337c45b46f38c3e1bca3dcc0f90f7104fe667813f0f4e31dc3e8413f999e259c09f87d50ed2056c3cd8aeb0f062a5415b87cb0e9a297421a82d5034a06bc3e984c1126e15fc27284e10f9225c41d3850b0fae2cd4212866f00a20f7a575c46b08ea1f3c5a787c8930b052c229496d8b9e1d724b3cccf11ff173c3a4875313a90f8e21e82f3149504fe1f187d10eea2004081813f119f333c3d3413f98ce04fa21acbeb18390f8e1f1876912ce13a40ad80630f9e125c235896d058a0b8464f81a50f92233c3e98a83118a0cfc1d38449086a178c57548cf83ae070c1d988cf0e2d018e30a80f90f722c84091806307950f8e4b384e902b60f8c47f8b0d1309018e03182429643185407c8123024202b420a496792ce1da4189896d92da1e6a4fac49708a525b654a87cb09d2056c173810307c61f3c24b846b0e9a297459081770955259e18984e902b6259c54587a507c703e41f1496792ce03e4586496789d2056c58683e38c2a220421e83cb08be11241f184a502ae047a45ac0a3095d2226141866e8beb17c4121896682b7056c5c483190bea1ebc162896d05c117d60ad87d9104a17d45c4847f103a20bc23384830ff6245c233882f09061fec1df89c90a361c8c18c80db01e203d408c845708aa2e2c24c85d709ee077c44488b519a9222641787fb077e146c3918811045608c413d829710621514212888918f6160c2668ba5081227d45ee4917877e146c18c82e702061d840bc833b17d60e0c19f830303be13dc2ec85d7097a0b5c228845501aa126448b4d0f887202f422a4cff832213da66ac6eb0f2e30960dc822b05220a740494aa198e61eb2460c337066a1d2224fc1f50455056e5508b8902b60c6446081c50f1d056e55087d10bea20845c483190f4e056c06d80f901ea046424188150fa21e9c233871b0fe6146c1df84551716175c2c384f71046077c14b8c250455056e410815b0632) (q (ReplayFast.packedGroup 6 0x320e1628311190535b637f850f0ded04060a98100829b0d540a687c69ad734940314d698bf60efc28d84f691ab0b1418783048df3050c46a449d887a11f424e459388261be42c94d67857a0d044c94d6583f225e42f785049a330d0c68c49118aea24426b1c5eb0ca9198616686609ac307242434cc983f233226afc1bd04592fa60c881b495f706c45f44297852e0a7c007800700221b9257ccaf915f615bc3ca4d5d8cae22aa6adc57d0f1d356603583ec9aaf1d144f987469aab0b1462683110e0d354e4f987969aa30d043de4d4f885212c26a6c5150a5614a429087790eda1ddc5c487629a7b0b8c69e82de9a97193431785591a93100400a8c5095bf050c56f4d478ffa221a6a2c60f0dad350e0d288c49a83000c0f74d3f801e001c398446d88da21ea69ec1c506452e0624b8b809a6f189c4c64d35897613ca696c0d113692a9e3018aa699a722d414649cf8c3e273c484456d898615b2335c28319c500de01b839e81d719ac07546d380961b4a627c06d00c2313a2c8c2bd1482243c31d82630aaa334c2c886af0df534ae188897898a3003400b8ac09737314418f82c91735347652e87489a2f050455685d505dd334e15e861f19a629025aac58b03c62d52682c149028e24341774cf199e21dfa677c53519dd33c628585150a4233c20a2c313058a326c16e409f87060e0404f81448cd30b4433446b186761ac25c6c60717192f3e3098bce956f11b455b46338c2618ca289c6070a2533e63078cf8933b14ec4ce4cfb8cba1e8a60ec1c1133d0d3619d834c97a330745e846f380ca1bca211c4130845273630289cc979f0c546954ab781c62f3a515c40d156d1b4620686d08c8317fc320468b8bfe1a2a4e8c61313a1237e21e88de9233183c48c46338a6a34d22e5c5cb0c65144e2898a2a92c718244b14c258022309267cc3191a090c2e309830a998b1794662499d89022672516c5ff145926ce03289b29927120c5c14b3d8c0a2642323c5e50c8d2c560c48c928f8f01943e349e780ca279a542c615167927e630589f89477182c542426f863a0b920d0c26f0341270e1628b1490670c642858833138628ea678c7a90f5633be2608d1e99db019c11542bb85760b5a675c52b042933a61448ce382ea0e225cec1711739337e5a582ee97372e6c1724a8f951e04424a5c61512951ac61c0838305120a043584cd58d5607b2048c015001a0242583c627149505160a289fa82d305a45834cd38656327e0cc81ee8b8f014c10a45a98b8e17242b785a89853150c14b8c290125326e43f8b9a987b019c0934bc18146026c1ee4bbf8e8a072c37e4869839a21a24bcc61312f12e6e5cd81c50376072c3724b9b8ec607440df86e6954f2904553863a967b110407e845e94ff014c2978216810f021c0884a43880a12c251ec1e3178d289e0e581bb0031288616486e493e70b14188884a935b06ec0e5873092472f64088491189861382457c6650cee0162444c09b00422ec23f3c61d092618f2334c0270f8e02f433447b9863e056e43f8c3d05c9018e0ad87d9104a018c3e287b90fcd216e1d989a919f211223dcc7b90fb11f9e3b0817913591ee619b87608da701445e4466987020e0c4f3809f04b219a21a6c389086a2222170ccef0f1d056e170815b069a0f8e3d3831f07c61e3a358c16517cd1a2e2c38b9a845f06e40f9822e869b0b8403187bd0fa20cd43ac82b5069a2f4c3e38bc107020e0c16b80bd032209640b2809f01aa28da243c4c316790b860ad848705c2143618f850c890f0b84243879a89fb1494488448785c2018c24387cf16721ec2243c06305c21ec423f843d02b611245328a5d09fa0ecc3e9835708962f4c0d881ab0c3e1ac424387d50c220f1c2638bbe890f0ad425a85dd0f8e18f406284870ce21a2a358c53b0a861f5454087d689fb018c1708a5d0f621d3422582b502061f2423a82d717d6035416a835713ce1f1c0c887df144d0b8642d815b19360b8403189f314861ac464f8a3c85c30c7c21e84490da629fc3f382e10bca0b1c510845f12460e7c08a81cb170622bc11583cb09fa08d2170c31f05c21ee23f3c00f0fcd29fe0ab84a48da70c7c09381210076018417080f30da51ac61a3861f14fe187c18f83470e1a18f424787e70d620b9242dc06302b627cc5218799069a216c3a44a43997e0c7c17281c5148532fe19b8748993f05e41a683829937056c4f9847f151631ee63087a497f31f0c3dd86b50f692f9e342866f17ce2fe263bc40700e122be0938bf3016606322abc58d0aad1436457887f0a1a1c5a630c31f10fe338a628c31f05bd27ce4f9834d13aa307620984110c7d2f5e0e381b90e9d2c8e0e48c708fcf0c7c22080f3024601b43f349f380c6056c3c089f30f320c7c67749f396461ec24aac2e510fe1ac60dd81cb0e9d0f8e47282e510fe1ac20adc3e300c61ef40ad88210f1e25543ac415b87c61f443ba80630f7a2004081834d0a3a27cc0ad4b71866a2f4a5a1c13f05c92736234851f077e2f5a48bc49708d23012379c9cd0f8d0f8e03183e30ed21ec437987cf06ae11ac24b87cb13e620f4539890d0c7e03a430d861d05da078c21184a88de70f8c3b480630f62245c1ab86f2939f2dc431e46f3887a018c38787b10c3e0af4484863d10d6036c24787d513ee1f9a369c2c7073d108e52f85910da6) (ReplayFast.packedGroup 6 0x1c00786fd136e1c0c6008719067e0044003800f11f21daa045c70d0116022401f8011000e00f40078717064a18c41b8830d05660b1438588a90bee0e6a192c011001e001c38b870d007e00f4192830906060b1419f88a90e7e0e0c69f81710df90c9638d8011000e003c38b870d1042004400780070e2e1bac3e086570e421c3401f803d040e0a141928b53115225dc37e47c18022003c00387170e1a1f04410c7071aaa0c6438588a91a7e0adc40cc2d70fab034437e47c18022001c00786eb0c4a1f0438e8011000e003c44e86e48f83081c008800f000e1c5c386803f007a0c945a9870b11522022192c011000e003c38b870d007e00f419289c3061a1bf419f8ada8f57322469f479394e61c6a3bcc70d000e270c1878c4c8e7f00ec01e8bb68dff16dc2dd814304ca28aa05fc335068e187c15b8065136a02fc48e42038406208222cc2b7073726d448e83470eb90e4603680f90ca622fc69242038dfe1164101839107361f521c8c819104e080c3d5806512da0e443e082b510ae0b543c98c13105e1a7630f8a58872320644138459105a1bfc3bc852b12da1a7439f83910f2523fe23589f487230c5c10187ab00ca1c7c609882f056e187c16a82d7034a02fc19f88ff030e0e443aa839491ff0c5c1c9827b0eaa03d408e899506050e462bf83910312094c3f780749033080c3d586ff0ef225b4404c1af10b11fde16a875d8c3e02fa37fc6ff104e1d743fb87d502f2116441682030f561a7439f896d10121ac42058c8f04b6363c5f38819093229523fbc9a104061eac4b6869d0e7e019438f83210f260a6c2bb8883105e0adc30f82d505ae069405f824b067e08ec51746ff88b220b44d0857318d21fdc21284c30eba25b434e873f13b61e1423a816302f21f5419086ff00860f7c1d388ff090d1bfe4d082030f5626f424381a5037a073c5e986ff13ba1f024dec447024d1a764de896d0d39331e2148cad850e16ea4dec203137a1eaa650ca45149130d62358179191e102c5cf828109322f9a5a7c1c91a0d045e6928117117d298e2418b4e91ff089c26f486580da0c8411a46538902194a22cc75d04061eac19c82b711fe1164432877888b325b422c459195f218ba22cca630f82080c3d58c35056a11643ea82a90b56328439f832104061eac10380650e3e0e541ce8189083620bc30f85909943080c65087aa986b116432e87d48b230d5c2c84a6388b21f546568365105e187c3ae82030f560ce415b871f0e6e025419f85ab00ca20241958d7b0292298c31d4a2f9a4a0e4a49fc3150552196c517860f127e349461a8cf8995b11643ea831508b21f5432e8cc691ff25b447f4c3f80c230fa575c1f11abd25b610187ab06721d72198c2b7066123fe47f882689c7120c27148ff88b21f5410187ab11fe0b540d28d7c91ff080c15b87aa8d3b080c43187aa88b31a7422c48b9977223fa34ec203066a1eaa22cc96d105e116434e87c10c1e080c3d585ab10121d74647817919ea0cfc12d8345069a189432b864f091e334a15cc2d705720b6c0bf810d02260e0c1c4814b0136008445c445988d6206434e87c108f21cfc22c877904061eac4048aeb0eb91a7610187ab056a202416b8d9117a50b7629e89068407208416e87d504061f041a08adb0eb90b7665682dd0cba20b216ec2030f820b7418d87790bfa32b418e873f104211e432c882f16aa2024581861f06ae222c31d84930b0a1a7421184b08d3b29040f0890901ba0d5c30f82bd02e605f434e4b5586ba2d526a5c5fd1117187c4454cad9a9618bc3c98577134121be2fe886e82df05bc6564bc3878629c436481e31785352e31389a09113183432642dd90fe366a101c203061e0b1416e887f11112b761ce839706c61ffa101c8210faa25b43ea882f1b32352c6ca82c50626183c1018add0f25352e47a882f0e7e36540bf860f058a1de43178d4b067e2684528856f1059366e44482e49b331f546ca87790eba05e432b882d1b2f0cdc4014d9593e61e4a101c313058a004c0788203060d2226444879287371de44168821050a0e6c3d54d93866e05e44014ced86320b2c0f88ced19f1364619a806506820d2c3344d8f8faa0a143bc84590f822e761a08cf4911307440df86fe86a305c40688b9d05ae0e241a8834f05720b6c44481129b1b19743174cbd858e06ec17149cd82fa013425880a3042d012e29785fb03ce0efc4e68d69139213e424c85d9097a12ec65e82f104ca039c02542bb81960aea52bc06d0a7608c24adc4c112b5243e29c8cc512f1118613f82870d1103ce22080f308c1012e4d788870d0a107c332804b07b9155617882ed029603b205fcd7b004e243c196863b0aaa064c05f8a5694b335ec013835712122904487863b017a064452c4d8b8a7e347a169c3b505a507660ec819b1999362664487469b07360c3c1492d8c0224b22c4c58903ca13e26c3c2870429273e1ab89ce963f187c58f4d858aea29926c1c57714c92a3615e8b031519171e28f85c69b03125c22b4d7f8e76173c3924c5b8286316a0a4c35b065a052431e4d7d8cba077269ac5831a6935ee1ac832b04be18ea452c60b114935e62d789449aef161c28c81e710e135d631c863f04b62e526b9c1f1184924963078539124935c664d8ae0966b00f459a4d0d83ee34320e1c1d703860e8a6b7c51d10d1))) (q (q (ReplayFast.packedGroup 6 0x1e7669082028f272ddc101478b998a080a3bccd1104051c8e69982028e4327e4101471f93a2080a38ec9bf04051c6e4ce82028e332f3c10146338c66080a38acccd04051c4e4fb820287fb0ff4101400b8016080a387c90304051c362748cb68a0f141c101470b9832080a384c86704051c1e51482028d9b239c101461997c6080a30bc9e50405184e4b882028c23235c101460b97ca080a2edc8d90405169e5ed82028b431e2c101459f93fe080a2cdca350405165e51f82028a8f24dc1014545928e080a29dc79d040514e6468820283f707ec10141f783ee080a0f9c1f3040507f60fe8202878f0f1c10145378b42080a29ac59f040514ce2cb82028993132410141f983f2080a298c60b0405142630882028a0b14e410145038a6a080a280c53b040513fe309820289df14cc10144eb8a6e080a102c4e90409131e28482028983140c101445d8a02080a229c50504050f3627f82028797166c101439b89d2169a175c4c704050afe2608202828313a41e6411f89d21512045c4e9079502264238202810314c4101404789d2151a020c4e90c2d00fe33487c7007b05041c1403b867e264a008c0e51211003e108809b0425001e04585fd0076047c023847f0e320044003800f0ed61c240458011000e003c17586eb0c4a19643bc403b8022003c003871700761c2c3b5808b0022001c0078b9d0df900ee0238089010200ec01e82bf007e0c7c0c6811c807f022c2fe82bf0022001c007876b0e36011c031811f08fe1c6424187130e2a1c1c0258041007e1c7c51d808b0022003c003871706822b6c52542bf800e003c0088047063a047c23f87190ed6022c2fe888d05be17ac17582bf0dd50bae24b888a857f196444188ef18a9011e023870b002234fc003800f19121bf2023c2bf05d6011c38c871b0022001c007876b087a022c1738041007a12ac24784650bca34f438442eb857e0044003800f0ed6022c38d8d3f008e1c6408f847d0e2610f4020803d0956123c23285e50c220b8c16f8203034a0bac18d8707064b014c50d42eb801e14bc29288690e390afe0088d3f000e003c386876a808f0044003800f01161c6c3b58d3f01ca011c3878110808f0044003800f0ed6022c2fe871b1a7e039408f844b090a176c22984910932210c22e86eb079e011c4c982eb0bb20afc160839b0e0e13ac27783250f26186451944ef87861b340f744eb879e022c020803f04c607ac38f83c30c1614ec36486cb0a061b0c2cd84ef0e410e6e04587151479011e0088007001e1dac04585fd0e3634fc072811f089612142ed84530922126424788430736117437583cf067e13ac38f83c30c161b2436586550d8616042cd872109de1c1c5e58047178513be1e78041007e1c5429d8b730a0a1c74259852115461e4c26985b508060eb2275c0111a7e022c2fe871b01ca047c2258485000e003c3b585db10860c942298499079e1c54275826109de079c383879310e618660be873e89d721bc045432589d2022c2fe8011000e003c28a8d6d09d61c841d982f1056a0c9438545db811617f438d8011000e003c3b583cf01ca176c21c899305e2186424c872302fa044439fc09d09611c8e130808b0e361c5434186750e1e0434088801f17920162387c011000e003c3864619811617f438d85db132603941788261086e10e42eb8011000e003c3b5811f0736117437583cf0896115c30c84eb03ce07a438387230e7e28cc3c9810f0222034c01380290e1d1e4e045871b003e0084011810d10a61c3e26b817f0e161c745b7870e8e7f2b7c37c801f115d1c8e0be89228d5f246c01584d28c33098419f83cf0e360044003800f0ed6010401f87150e3e0f0c30586cf0d961abc30c859b0e421c8c38381ef16e6064438e852115461352391c6cb0d9e09840458715179607843378671008e1be230cc60b0112128c32a445d879e022c072849717023604229835d06be176c2e982f1168a13c42c0871f14e232445e5853b0e0d0e6e04580e5007e179c2ef86190c4a1c8c5a284971b0216042298c210bb6080c27882f0823f1c6c008811f1a7e001c007876b008200f41cd871908ba123c255870d82e61bf21cdc08b0bfa1c6c008811f1a7e001c007876b0e2a03941cd817f107e043408884b1003e027438682eb19be0e1c12c86848e1b0d04045439b87361c3a200c0d316b90e6e008808b000e003c3b5839b16721c8a1cdc883080215dc384411f8112020401d803d07362cd408f831d03190e6e38687190022001c007876b07361c8c24b8d4b01150e6e3858011000e003c1cd873e8ef331fc200473f807600f408f8b3501161c2c0088007001e0224040818d06421c1c4f1871d18261b92386c089008200f4386471b88ce02240208011000e00f4007876b08d61c64386c88108ba183425243258a1615e45f284e71ade080a045c70d0116183c19287230022003c00387170c2a1c64545871a864b001c0078011064a1bf2381c5df0cba22aa192c70d007a00fc1928303067e022c30787230c3e18543c98718864b1c34008830f062e1eac385408b8e1a0044003800f01161de438582b7064a1bac1b288f3062e34fc4d886fc864b022c3bc870b0022001c007832507370ce437e43258c3e022c3bc870b056e1c340088007001e0c9418b88191a7d0c9601e803f06061c2c03280410022) (ReplayFast.packedGroup 6 0xc6c16f486f8b02131a428c54112a120560c48c3c8fa3062420d426984d222c23dec06704691e9e1628313117e2c5448c8737135604723c7c5010e3301b438c4775863221bc3bc806d07911dae1d98a6319fa050239dc4c50749184e19089c0893b020415f888a85c30afc2f9403f932a061c14c40119a6e00fc3d3878f0fa20b843ba8ad10f7a233c5668b3700220bac4c640118f1e1f44467803f0f4e1274428873b159a2b443de89470022205224ec8510e760b843c787d1119e1974566803f0f4e2b443de85fd0bde0acc2f282c705921dac30f83570c2621a44c98549093a2052428c78f0fa2233c32e8acd05c21dd401f87a715a21ef418e8c11181e223417285ef0be20b1c01b876b166e11240eb8850919f34543174851992611fc1e4881f8a92209a3c7c78f05c20dd4428881f0f7a17f403186251aba32ec411875890a30b843ba873b131a1d6468a86270c5e0cdc5498879159520961e380f290470cdc66e481f807e233a309c03f0f4e075c1dc848713190f8e2bc861285c30b8401f83e285c30b843e8803f0f4e1e3c4f9873b0eb2354442e48018a0a13023f9c47d0a710b8601f87a706360b8201fc03f0f1d1fae1d9860a87fb13fc0fc871f087e0ff23cec57318d108ee39b8418807f00fc11d898c8b170d742c589c513cd0d4626484ff059617ca11dc7d10c4e31fc56687590ae20d443ba861f04751ac6449808b180108ee2bb8339056e0a6c644811b0e760694125823704762464518833f065515c632e857d1a6e18ba1a8c20700ca20044118d13110620944c6875906a20adc30f8aa90672322408d814905ae10d439d81a50d3a19bc3f7848712221ef404a83b311f2011c2d043518eb2207c152c1af02370adc19c82d4807f00fc19a87750236208c65d8801117a0e240a18759156a256a08dcd5b0eea046c2d58335056e0a944128acb0c4a14c41e58c550f3a2452152c63106a21d6208dc80118ea1e3c2d58825159618944c687590b3225743078c5512060a942e2842d0fe6022c600873b0fd62a24068895e807f00fc08d878f0eb20a7c2be85ab06ea0d445648625131a15c42cc85c10a86022c2188085010621443588c890e75214662a84a30c1e3382358c88918022142239c4b500ca05945f3834317de0e021a8c37500ca018c696873a82370cd41ba803f0f1e15f408d882508e601940318d7f10020d443ac447380ca046c03184730fd5046e2d58ac90c4a046a239c5ab00ca2634313861908e6018c564811b8a620dba01fc759007e25b415b833b1046200440f89b50d62033406a8ce902ca26dc16a403f93421d6419d81651046019419d8ce90a2a0adc4da8a9d123a267401380cd007e23d408d860f067e0d0c3268a370b0206440cb84f4934334541ba865f13421e3a08dc165004e33a41c08383050204cc08d8a3682cb0d140b28382934326344118759067633a440089b5123a009c066803f034a268440f86b1068a26de1a18a389343183c6b087ef101623e442f499d953a20921b7c3cb0a0a09ae326864b0b8234240b0826b0b7a0dba4cac2ad072a0d8448c48a99152019c39b493f86ca24fa156c317072e0e741568736871b0c841c687ff12f303d418149718b0e019458f496d905e1e3a4b5c319108522ae18c81f9115500fe19a806510021ef46a8803e8cd303d4049403d807a19a24aec7bd1aa227aa4adc33b069a10d46314945872e09a40a980b30125026e0f382b500ca0bc44f5814b128a336c12d809b19e5251e21e85090be5001e0038adc8723001c1c84117800e045a49fc007127d24ee0038d6a8387001c0e142d3800e0b4a49bc007139d00de0038036924b001c6284923800e30a242dc00710b524860038b0c9203001c480430b800e0c2a48cc0071a49243e0038d1a8ef3001c3bc4903800e246238cc0070e3118ce00386328017001c00547ff800e1ffa47cc007169923ce0038b748b43001c2d04771800e1dc23aac0070ea90e7e003839e874b001c1d248c3800e230a1ffc00707fd0e8e00383a28e6f001c39b46e1800e1b822dec0070b79106e003841a8833001c20c48ef800e248214cc0070531239e003893a8127001c04948d987822b4a22dc47d08b522e60688b048dcf1dac37e88d70dd61894373870519ee001c3a789c30c1e2b02373c0070faa1cc43b586fd02f20e8c1d286bf073e0cec5f58c8f19ea096c48e8345034a22e422486e709061b8c4b78c5d00322f9c5b586f691af1f5439883750c6217dc03147d591b21bac00383ff131a292c1ba87d50c4a235c380860d158233dc4e148d7800e0ffc4c68a4b11ae183c67b874e91b3001c1ff8a931495235e003837507fe1f546b389c3158218943758a8b13191f5638287170faa26d2468c543085a3562321c0070c3e0d5c15e83a3074a0e84520890910d6264c0ef80db098e1c042328581091e190a2cec59d06ce1942274c4e914f5080e6868202893b127410141d983b2080a457c95b040522ae52b82029153243c10148a5924a080a445c8a50405168e27485a290fb3594101486f9992080a434caa70405219e5fa82028b5313a42d448479a56080a421c979040520fe6378202905f33bc101422f845e080a416c96b0405209e590820290432e2410148199a76080a3e0c95d04050bce179820286170c2c10147ab90fa080a323c6470405)) (q (ReplayFast.packedGroup 6 0x191e33186e888b7018c32f43fd8a822332158c4ff03f21c7c22d850307fa191c0ae843f04da0a5c4a8870b0561056e6a986530636056a329c7d90f8a0d043dc874310ba1d8220ac65301f2176c20a459384c6164a16dc0f10f4d00ae015802905b50b7618f82dc87030d2c5dc866f04fa0d241c0437385960b3437542178936124c53685670f9501161438045042d0cae57d816906e619ba12bc335056e0cac1c08383123a26d415d8257032605a401386668c6718cc078882c93cb0cd44f249ef8a362df24f2c341007911ce19a850f08e527761fb862e916f11bc24b88b693b723d432649d9825604b4427427187920f320aac15504e1275619b887893a3079c28e80e510e1273e042843084e309c404949c588de0efc59e81df172208aa322c5c90c8a170a22dc4ff08b5221644288c4938304ac0648136814b0294115407b8a1210f403d46c3875a1b1436a4511847a15dc12544398d860eb200ec01d18ed01261df8425174a115422b804908721264333866e8017002c288403d801600f2239c00b08e5026e005809a937f002c61a42b980160ae2025c00b009511860058460937b002c55149b780162a324d5c00b1ae926860058c5a8857002c215484f8016213a369c00b0da505a60058168813f002c04f499b80162f9a146c00b051926660058ca4869b002c1a6499580162e524bac00b18cd12e600584b8920f002c5a344b7801612da0c1c00b0305239e00589d491af002c631489b801627ea443c00b178d2136005884c90e7002c64348118016315a406c00b172d20160058bc88ffb002c5d847ed80162d42346c00b0d191f2e0058a7486a7002c1a947ab8016291a36ec00b0db91e860058ae48edf002c44343fb80160fea331c00b0cc519b6005866c8dbf002c36f46db80161b6a339c00b0ce51a2600586888d0b002c342407f801601fa341c00b0d051b5600586d48cdf002c33746bf8016293a315c00b1335186600589988b2f002c439445b83f21eaa209c5290ed908ee5548a95084a0f5c1ef80511489051e2ef85eb047503ae0a380ea8823160432d43f98eba26d21fbc6270bce21841fb862707f2299c0e988a2881b299400a8017001a235a1fccb0706720adc31388610bce0b540d283f78c561392156c1a5023500fe01f82ac87e70c6c32c8883072a0e5c154829511ce168c32842dd839a312a169c61905a501f627782bf120d01ee1e3845a80f3189c654400b80220fe41fb83f300fa01ec03c8411081a002c64581790959002e3e5800b05ba1e8435f8b168017002c4ca87ec845f17dc31c400b80161f2c209840d045e13ac28084ef0b2e2032117c22f00161f2c1fc83f707e601f403d80791916173e2e780108e6b21d40af84a48b2f1dbc1428c95100908be408800b0f9608bc2cb87fd137e11ac0084597878e10f42cb82d3089108be24189a10021002e117889b0c4e18bc2b1856f101a002c58946bf88ce0fe41fb83f300fa01ec03c847908d61cd46a38c0f063a304421e82e50892067c01b400b80161e841fc83f707e601f403d80790a5614843b78b1112ea073466182bf0592214435f489b86ea2af42fb889a9277180c34e46438c06190a45bc5ff116d22a630f8d7a8293187c0a4451f8286345a192c51f064921963018b54904b180c6824815864222a228bc3210a2d1dae241876a807f0c5c01f4165866e05923dbc60517a9162628c85888c0318046c04789840e2e6a3a9c30f1ae11c6e19088148e331204412465b8c062c7a1c8c3170721001e18a80068b3b196c2ce45db810a24ea031c65d0cae018a005c00b0ede26543f682dd0bb613bc40281af02361d4a2edc9950fda0b7411782eb0e32176c40247198ae6241a2edc75300160a943b7422f802e005400686be801700444ca87ed0016120c39a8467157e05cc3a9400b80220b744ca87ed0a02002c3db822f0f9626f439a806d066a0d0466e827b13ce27bc48e422f80220b744ca87ed0a021e2414d8b1708f211ac39a87fd00da2194284871b104a08bc01b400b80220b744ca87ed0a02104420685db0e32002c41a84a88bb700443e582dd132a1fb4280891d137a069439a806d0bb526864de8734933b14241e38452915f0724457499589f626fa44dc61f155513ee23a8010881f14bc4d542dd80220b744d087ec85bb13ec408840f096a20142598413081a0ecc16e880d0a2a16d42b18c6b0ede267444d87ca85bb1e242bd82dc9137304c3c444fb881e1744208841300ca18e2207c065081e20142878994881f0194207880d0a2a2652207c9b70ede104c2078065132a13ec28d81df0fda004444d873508f226fe58b8010937b11e4561489b91360a7c3c4489b80da226c3c449b780ca14744ca499d8a3a01944ce8994935711ec58c499d933a20343c4857b002212cc4d082dd0fd9268623a8b16933b1474209840d050a16e24cac40f082613ca4c6c4b10956028c5da496d8aee261a434c35710d1018e032806312da2764397496d802225b40bf8479157e26343b0833b01a20ae24c6c011160225b6008806500c61cd44ea8742928323144a083d114dd25761de845292b70ecc0234959863a2a924a8c29d0522024a454c91903ea256445f451791520222288c4b50a2e34d428884f30daa098c66a403d856a01945e982d7007a0bba48ac5431855240e1668a78919f) (ReplayFast.packedGroup 6 0x33e42f784e5048e01da092c0190f92045454e87f8822b00643e481250f3e045c08a86e3033600643e485f90f0e0a7c67684590ff5045608b80190f9204943cf85ab040e045444a85f9028e1fec0cd8751056e0d1c1fc811a828f00643e4814703370cec3a8414780321f2418c80610f0e0a7c11581f50bf203bc35881df096a13d42c0860f0c62051c08e816307060cfc03189da828f16043c384b501ea0bf4049807300720e9c2698563049a128c30786550c52254a08bc30b022d0496424831905c9045e16d86e2822b0c644368787022a1b8c0f881b9045904560308c4681df0c6428585150a36143c3fc87f501de23b43c340ef81de07243c340ef80c202e437180f1059a225c07782210bc2236a077c067063203bc0ac822d03ea024a077c0f1059a0c6414b821f02ba05642f180c681730c6416581f1037a068c5758267053e15b4120401981de0064111831903b204540924019822e051c07780b906321ac40ce8019038e086c06d80f50ffe08cc0ef878d03761e1a0a3c0ef0632066c47887ff06c625e200cc011033a0be405c86b101de0ffc380821d05520a9c10c84e90032051c1c688c7052908760ce83190466077c17c80b90d621c0437181bb01b6086a0cec0b90d62050417c88b312320c64241892717ee230c3ff88f0822f02e408b83910a86050424183010632300c2a080ef043a08941d38037033a004413c83651a8909e61c880b901de0694217818912321cdc13c8581118a20ac40b861f168910be18c883c86031c6c21983ea822f02e407782f90602045c21786eb127e047c0e486e4885f02e407781b9037a047c49f8796822f0c0417c80b90116300408b80ef085e1c040dc878c885f004405c8319116d0c0608b8011017203bc0e7811f127e071c180879688332cbc2c98b8a860302e407781c70116300418c88b70f19045e07782f906021b8c0e78116860303bc0de811685f303c410d411781de089418c82f90bc6086c09f8301022e0e4a17cc0ef043a0c6448182f90dc60c2e0dc878686132a0c00842f981de0b6e0e3878684370c6445f89190239076607783190436019c39b830281df03bc0ec8006852b259c3754227892e19020ecc295102906ee23783bf0a3617e4597412580ce089a077c1bb01de07d448c831903b20494033821f044f1cdc1c941d981de07d448c831901ea0bf43ff839281df0c641c6822b00ce1cdc07741cb892e24b20ddc117063206ec3ff838d01ea087c08e41bb822e0c641c9873700ce08ac17e811c81df20541c940b9863207e418580b90456151403385a10e6e17c43918119189d02e618583190172019c113878b0b4102e6185851703f213fc18c8419010a02e4162884705b606ec0e5894b06ca138a05cc63303f213fc18c82f912d6252c19f8365017206e426480ef03b102e60fc831905f2252c4b5836509fe0c24078841903120214185851709c600cc21780b881df160407789310f2d10be18585170f1e10ba271c3ff074a169438a42f98832062418c84e305f20472271c41903120c2c18c839288330c2c18c85a10e6e17c416682cb006e0e4c08b844884af187c1a38256857300440a7c065066a20cc27182b90e8210644f287c30ebe05e46478cf504b61ef410385410a061fe435884751036053c1df8bc10519053e1a5816d0f860e0c358814b029e2f3440d42b9866a11e415c44198ebe0cd40bc8c8f19ea096c20c87bd8ef609dc1a6441999ea0cfc647827b106624a43ca89e515ee347c3e18c710bde0c643de8418925320cc0e4879489c720cc285899d0ff224a43a0848309c628cc3ca4929925211ac19a82b993ae0ae24cec929089620cc1e7852f0a360f243bd883f133924a641983f7103610f449487f9134e146c3bd871f133924a61d987930a3a2bbc3bd8573125120ce414875f19ea323c12d827b13ca1f0c64488e702ca25fc48e874110620a343bd81a5063220cc6768095014633e42f882cd0032237c649806110361fe411589c503f128de6448740946b102420283d6912701b44498a63028218ca519cc8103820754517c43f074526764f287c283e713240f9899c9457077c06d89b2945310fc38548dd8dfa23743a3458d863a21fc3a28cc3177e26e22a8c58d0e8d13b659c8010814302840c184aa878713b41e18b450d92186c36f44ed8c6a177427685510786286e36586d4852b0a5448c49ff892e11440508c0514e127ee3d68af51b1927de06d812290a3073c42840a1814212aa486c85319ce0b523bcc49708d61de4655428f8d060a3a276c4970bae11442e884ed168922d62b781da907b01b424181268847125c23585fd107a29cc31f890d01d2174c30e861b05da114413184f1084612a2050c0a10951223e2c084c08ef3125c45a45c589f61d3462e80108b1b23744fb428385062d22056c581012a0c5432e8007016a02b42e2888f0ef2158c2a184b50b1e16343a884d3075229b24fcc61f0bee27e453987570c7a124c31d8581152a28740fc8aa90b0a2f4452284230a0e2e4c3a849f988f211d423587250ea2224c3ab49f790fe2a9437e49f5980e0bc24b6c2c91835034e0d680d310a5236607280e10cde186436588d8905b2d2c66f82ed01ba078433247b99232049a3d3c8f512da18ba374c87f154a2374375466383a615fc3f7897311ca30c2329c04d1b0d))))) (q (q (q (ReplayFast.packedGroup 6 0x2960e480a5186d02a618a83630e6e1ffc4e540a7829219ba02dc483076a2ebc02d4025804a12aa044ccf70ebd01de374879680c3019c030831919f216f42f888f906060464224405d83f213fc016844b063233e42de85ef0606080c3344039802200b4225831900ba036c07880f500ee224c1e4879f107e06ec0ef80890a7e2a843d7860f00721c1416581bd098a312467c8ced0346019c05380b30482157442f814709c900e6016844b063201840e78039045602a4049826d01d50226016844b079220fc18c808915421ebc057870500c224f2057c319059606f40578cf881130c6414b80b9187e1c1203bc02d00ee017407a80f1005a112c18c860f0112031c04985bd0dae1c14030890b01d7128c07540c78112017406381f901dd031e3d4802d00ba03c42258141018e1e7c59e81df01df029c3bf40c780ce0c64241892707e21c140f8838481131ea4016805d01ea03c422583190e22031c03684830a020494077805b01121c12092c60f063216f467c86d70be2324c38240ef890601b405980b507d60e9c1da88c50e0a069467640c7805a11ac2fd850b0c621ea402e80f501b6112c18c879f018e1eb43ba8297167a0efc0ef8b8b08ae1604247849901d6025403384190456153466c40eb8c1e16f46b18cf8818f00b4307805d01ea112c2d5811f0efe07e4053809319f217bc10140a781ea03c418c8067141a35cc38240899ae61dfa02ec749005a017418c88bb01121c1416683070c1e01da044c179005a0174391860506320c0c0ef8061023a048c23384830f3e022430783070bd6031c60f80a7007226443d440398772073c01c40c78c1e146c01683bf0c0a055c32a858109f10226016887b0f5d017665f831900ba07c404485bd0e92019c0fc81df067e00b408182e7018e1c1400d812309061e7c0dd80ef025603ac25e8d6881df35a42ec85d10659031e02e808906da0bdc0988896813f0ca42ea832e80bb00b402e836b00ed017602e80190632027c38282cd1206183c44b815906e1027e18c88c90c1e0226016807795161eba02ec31900ee0cfc01683090f5d00b6016847f00b901de2de8a0d0efd0176044809f02c601dc02e8b0e813f00b407c8d38811300b407c86b10e4501de01683190c2a03e4464801901121c5c16680770cc1022607c831900c211fc091407781f2110406381590261017600c805d00ee27cc3c1407780ba00643cd801914b901763c488c0805b00643e7802d066a31ea016c02d059607c4092878c805b01740ec802d063201dc1668cf900ce002460183ba80ef1e3402e802d063201dc01b839f011208ac50689510b7a25e2044c7570f1a00b403b8089103607e40ec881700321f3c4f987a508e60a2467184728113017401a83a703b2205c18c829f0112245407784b513e2134a02ec05d013e206c28285430f1a0c640ce87a5058a212a04fc78d005a183c18c809f03f2240c09285ef0596080c3808a0d0b7a024c07a8722824b00b418c860f120601dc67c815d141a35cc380409f813e27cc3d2409f80221d5c00c87cf03b2205c205847280bb00b431880190f9e0c6410d809f19f2020c033819b0f1a35cc14e805d046a1c040e28124833700b467c80670632086204fc319059a0b2c380809f058a1e9410d83c9005a183c00c87cf063216f40cd887c843700b410e821b19f108760368319043a08660fc821904650876036814109060fba10dc5f1059a0b2c649870083b300b418c81d900da150431988eb0282086c40d821d11a233e42f782cd10a21c0210ec02d0c1e01b4319814112420c642a088eb076e23e41f3870119f23124078808305560c1c49184dd0c89086e00c87cf005a0c6403686330282150428a821b046a09ec10e83b711f2086467c421d87da139c20e8a52843706940e6891d0f490766016860f0632076400982cb03e201dc0ae8c250f1907661e4883f005a18c400c87cf03b21c0416e8125824a1e9210cc29d0f19076664187a5079220fc0cec02d00321f3c0cdc19b0ead027e02e878c805b31843d280190f9e0cd401680190f9e20740818c610f4a0adc1a3861f0bee239c31e88a9013d00b60168ccf0f4900b600c87cf103a00b425081331369066e35882b7002218c40928073033633e416587010bd617bc2de833b05aa069403b860f063225dc13d878d045608d408a82fb012604740ab8a0b0caa018c2d18d29023d066e19d8207012a00440b2897702f233d412d8785051901de030806700ee1c02092c073059a049467c89b5123a1d8407882cd0176006418c82e7040e03543588897103a04a40ef8191060632d40ac825506e104a66b48b3d097a06d2092c5f900ce03c418c81250bb60472092c067022f03c416683190c1e0494183407380e61e1c00c87c913e61e7c07882cd0632045c3fd860f19f20c1c0338125866a0cfc5db4117859a03c444b8129003212843e441158522127a039c1250ff6045408b8072822b018403386e300ef0b2c67c4073824a1fec00c87c9022a1fe418c807703e21b8c641879f00e633e42f78011066a1d4420584730fea1e1c2bf8d2880e7066c1dc803900e61e1a0cdc11f00ba1e1a03bc1250ff6183c08a8319045608c408f80770dc60b2c36b81a319f21b8414e897b0aba217c4fe81478886049a03bc115063208c408f822b024a1fec1dc80390152) (q (ReplayFast.packedGroup 6 0x1e3212ac25502ae04a43bf801104cf1e5c001878116721e3421e8b830e5211e43a38173181220ec075858704ba1d8c6bb815916ae0374315425d843e1e0c661831b167d0956094877f043e1e0c18e848304330b7c104c5f1170608220abc21f0f06196409480830efd01a618e80690f71020e2d5821f0f06220c31288a30ab6156410c815701061c8210cc60d087a17cc10483b516d9055e10f878306d20cfc00187811106189445182bd0ab21e34251864b0bca303c4c9872881071894126888907e61944251808302ae0862126c08d06ce22242518650848716ac45085430b8104a609480030f020ad412183b305aa031445181a51655090e10f87830e8e04a40018781056a17f442b80d10e520b5424181a510260c840368bf302461ffc06d89f482531e1c27d82430f2e000c3c082b5043e1e0c2fe86590c4a1d1c12682d510ae034406a80cd0e520044451854b04aa022c12e87950b3204a43c6860d08fe220442a88888253069410f878300061e042fe804b02520efc3b181911392228419081b5109e107c4e2425d80061e0442b80cd01aa0ad416a821f084a1e14254817702ce123c12e860d0f1a012c094819103d6266c0da425d8c9e192c19f858113ce27ac2dc81eb1099095645180110c4a087c3c1865909f614c429a81490c961094500424d8f2e1494297851b0f221d8c29d88a281d71424075424782ee059c426424380061e0415a82d500061e0442b82b51275090628486f2847f154c59d421b891e086a112cb6319d5088e1be837b00790886070882509360542011c3ad0052008c089421f80061e040088cf70e8d08766a685bb1a4616e210dc5350ca9086620d82ae841705ac24a404f84c6149427e8a7707be0f5c02784f1148908261638a20840710942da825d07ba2f8410780550cea1a0c0748c9c83e7314c32641ed89a62cc425a859483b317f449b41cf8d2a155200fc01f004e084a0e5c2c119ad06ee18e8728814716dc05185b482eb1a4c14382090d0a155407482f082b317f428e8876828f2bdc4ee40ef8a5e2b5206bc3f705c102a64a2839481330e9c6a1400381321dfc56880028133026407780a90f0e1e5c001861f06c20cfc0a3801114e605643c6808b1802035a0acc61f00ca18ec2c0801114e61e3421e88a315f2189c175856106a208fa0a3c33f0c3e019450e8011067e000c30f863b0b0a13fc31e8aa90a521cdc04a837508ea29cc54a8a6d14ee124c3c68a450d060f5c21e8a350d6e0ea43e587850f220a2c0b183f705c2292417a86490e5102a63cb861f067e02a40ac8a1d028e019431d858109de0afc008870714e61e320acc79502b2051a054c7970006187c39b836306c20cfc3ff80a9143a1e542168543015d02a60fc85010151056629e83b31256228a077c0ef0f2a018c087c1590b2103ae21e847d01d5042e204840507bd03f62a482708147028c42640ef813203bc08581a501fa031440540fd8f2e0564008817502160694032818501fa1b941dc810f0bde0314272410f830a019400180fd0dca006c2f982e1096614542c384f503be0644182830d062a0c5c06d87630e52082c0f284790222043c5e5816b05a21ff207ec003059a17cc17084b30a2a161c27a81df060a0c3418b80db01fa1e3441a81ca830b0b2c504417589fe18542c3878d0c3e2d1400840ef81de051e409810b82361d1a077c0030032035e6c487288133026400183151201026603388a30c520adc00183650cb21d1c46387210672157c2ac82d5034a204c243895b09c1019e2d58625028d000e001879503761e440778af707ee015e031862e80071e0c07782cf123e000a015c17b0ff9000e07780670f062b9c2958003117a08541308803028600ac33784350e8d00ae40181750e8d000e3c180ef00ca019c45e880302862b9c29581bb013200ac4ba8b270dba1a0c03f86790d22289434f801f021606143f180d700ae000c0608ce513a615342c38635097e1772015c78301de019c0dd8ae70056200c04c88bd028614ac55a891d136a19bc33981ad1946042c06686790df61ca402b89a119ca274c21284750a9a0f5c2ca83bd077e30043c6402b9006026445e81430a5600ac0e7866f0d061b1433c8435144a1a7c085818500ae11d41e889d3146a2f720e7c02b04c2099410885b70b72069c20483d5075e1b0436389c70cf60aec02b41bb81de019c4bf8782833b199436486a90782045e27984f704c607b2033c763033a1ca401680ef056e0b3c3c1891f0022247423582d711ce1e5c3128067004e1d8c016831901de01943c8889305621e1c1df8d0f17d204a2033c78301de0b3c3948011123e09dc473879703761e1c0368483022e019c2f882cb19261b920ddc0ef0f061ca4016801111ce1e5c1678783123e1d1c4df814880cf0c6407782cf0f06247c67c809500ce049c0b183830e8e068e1a1899a833b03bc15b82cf0f06247c16b80d10e8d066e13e899882b3189c45140ef8f061dfc0778cd10ec61ca40ac87830f2e2a4c3a341598e8e05c46cb81498c4a1e540a3c6570b2104c62c781e5069e310c2e5863e824b11e400841198a0207ca07ac4c507f903be667877e81d70f1c39a8538818f146423140c58ae6228a05cc0f908fe300430a843d01162e1c22f824312ca252c20a827302c22d9a059c0c501ca10ea057c65d0b51) (ReplayFast.packedGroup 6 0xd141a6432f8022334439380670e820a1456b872480cf35fc03387428653076c526828c860f15dc00141a382ca068a146cc7f000502a6054830683a317dc3a185fb0e720a34032872b058a17e40e8428d8bf20bac0ed41d18c4a251a09dc1d1000504de417800281eb10f421f8a2f07921c2c07a409798ca076a00ec173022604ec09b84ab0962025c00e840709160a32186c483061729f43a143018af6000a16fc57d000500e601c8798853314fc59142558a32161c2128429084206040a386410c7e18e40f285d10ba6186c4ca84f30dbe0a645af41478a32161c21284290842125c24d868d097629b45ad8588806b07542728035186d03b61e28a450d92014408586de8053051c0f080bd020a1b4c07683df0d2600a4332415189360d7c3ef88250a3e05420a3c2df0a4e051c12a84ed105509560a38a190a56149c28581e703be195c562825485f7074c001414783ce0b7c225850b03be051c4d383c9098214cc17e414783ce0b7c29582fb06161eb415c87d70602051a185c82100050c266098002860313b455842fb83ce1faa16fc1df03ce149c29582df05f62604075881685f714bc295850b12920bec284861705fb218430542fb8f261fc217cc1c100050bde64085f1087e249217ac017001a00541d042559116179c12a42df8a5e142c16f87f5102e28641e383cb09810b7e24e894885bb13241d242db8c0e2f12160c3f711390ac60e48002855f361440542ab94be16d2153c5f918590a6624c8984852f125c5a281810c7e17542e983c308a1050e2b385650a5617dc212805307be134453f85af19660a1c5cf863f028626aa14acd27000507ae3b8800280930efc646860508e203940f481eb00910a461518002851b1a0436d42278d9619ba063c51903ce181c6bb8641044e031c06d848f14b61e9213ccc27103509c618d8550800f1d6c00381998ec2030e32c8625015f000c63f8a4a815b19641908003053626ec3e8839c800f001c008404f873a00be14d8002800f001c3a5835709da187c15e85fd040e00bc392858d0e9225c448489e71a962a54554865b0926161406183330332227c64f402f89da1d5c1ab861f057a17f423c8a1d02d624241768d4b0cb603740ef85810b0a141c3a8804f07560ea43f04007840e0c54003874919862b8443f8bbe800f0064392831500060a6c48080110ec2187c0568393015e001c01740af862a00640fc84ff10860c0c36b82cd02a61bf40c581c7143d02b6290833f0e6e02544fc402f9866161c4c18a9b03be2d141de848f045a00bc3ab8c5f03721bf2003c0070ebe02b42a0801104de0c54540833f00060a6c1c98d310ea102b63ad8007023e0f3c285801104de0dd4103875f0bfe2a5430f85871552260c0c08b4501460f0436589bc800f09bc2ff8011062a240432e82a9000e0e5419f836106c61cdc05a80af0a1614fc644875b0c3e18f4056863a84df0c54480815b0f5e0adc00c874313621d82136c4370bba12243db426b8ee63004393418189262e120b6c16d03021a120f9c59903e62cb212ac5a70a620f2c2e0829904d5087e2d38531079614141b787ff0b81082632b85310c4a18441b7838b0b3d073628a82e3034a07343b48ae7128507de4798002824315fc001406f824201bc09141bd82ee19ba0ddc1bd01e906163a18b390e71055e3d28aaf02932ce43cc41298f322ce43d2410f83ee08aa062c615030902c630f8868810717f44ab40038e8e02c4001872901061e1c0088219021d000e04187870ec613ec094821f0f06000c3c08011021e228c2d58785026a059c0bb80c50efe303c18e8157111a06ec2f78b41034a0f243c885491282209a062c0830f0e1d8c29784250b56087c3c180030f02265c4298791034a031424384c311060e9c270879707ae011c59c8865148902c63a3812904aa087c13387828107020c3bf82090251020e058878d00061e0404184ed0f2d020e10f87830cb2020c0a44267840e0c6c64d89b884bb201417840b188fa02c2104c3390e8d02c609487470162082412ac3390efd02c63a3843d0162112c1e78129043e1e0c001878106721dfc607801117061ca412e876304aa1e54497827904e61e4212ac08304cd02c610f8783016219643cb40b1843e1e0c058865d0f2902c6137861f0162000c3c0850910d224242f682548163004422583cf043e000c3c0850b04da081c2a085010f22161c25a88410162260c1af83c101461b2c2b28567137a2d6c30e8a9a8163161c2fe8a1d0baa1a2c17780b10c7d09be0018c390f0109b600187810ec62cdc6a58909091e036c389425581b614e2110c1f70c2505ae0b5835f0441058e0be8d4e82af087c13787828253087c3c180030f0204a43bf81570f0e13ec008810f0e8e058c10c88830e521e5c0dd826c843305cc3c241bb887a0c7423f8b411685058e2128529043e1e0c2b1862d096216ec0b1817304f606ec1ce410f843e1e0c3ca865d021d055e00881290efe09c410481570f2a0f3c10f878300061e0412a878d181e1ca43a3821906361d8c13c827310b61e42139c17308f22d5c13942798e3a03aa139c5270bfa079c2898a6f19960f04364882d0cca2d2c13281a905e2003c46c425582ae000c12a878084e3055c0018781002211f43c68255967205243cb415780061e040ab879704aa004423e826d9672))) (q (q (ReplayFast.packedGroup 6 0x21c40ac84f9108a052c25e800f06920004073844f00260dec255401395b208543338bd90cdd000628e8845001e056425e85d903ce21c40a585fd09f2144c070810300020d240a581e70a3a17f401a80130d1219cc34b86cf096215541e080bd07a6215c1bb8214806b17f4111837915b20e0416b81cb0ccd00061a481e700020dec0b6821115b21a8c0db400183ce004c344807f0ce61a5c35386cf096215541e0800107a62cca009c73f0505003e009824d02b212ec2eb85d10bb2147442281e710e2052c2fe84f901c2040c0018035034a074c0e081d50422003c2308697018e155405d80bd10a61c12063c14b089e05d201ac0c7002609340ac84bb097a175c2e884b30a3a21140f38871029617f427c851301c2040c0ab810b01ce113c0ba821115b200d4350417584b60c9c254848d14bd042e28e820702ea096c14386730d9e0f041e78425008e201c2da403582b212ec28e884503ce21c40a585fd09f2144c0708103006a039c0ba825b050e083c33986cf0de20f0421285b5021615aa0bac52d0b720f0421486cf0cf6089201ac1ad02b212ec25e85d90a3a21140f3851301c2040c332803482af000c59b81571061031e126851d108a079c438814b0b56003c0d281dd166e2aca007c211001e096c1474013849a056425d84bd0bb212cc0f3851d108a144c2fe80e10206004c42b81cb003e19943498555009617f442b81cb0d26155459c82d5034a000c01a809d018e055e60987d6818f35f44f487c8813b1f646be8830806b17f404e825b02e9004e12681590bb212cc28e884503ce21c40a580e1006a1e6c09080c700260b1c41b40c787ee18bc08181e70a3a17f406380bb059225cc17181cd034a2acc0078b3906ba073c33740c787ee18bc103871703ae2cdc3ec84e109ca195c1db8046806b093428e81590966079c07080c702420c744568c11006a32c4108403584f6000c0e98035073e1392063c513049a038417383f713f60484441862f0f5e055c23f80c6849b14744228513049a0c9428982e90f521474422833f0bfa079c27c83bd02b212ec438814b01b6038408182a3013a0e2e12d82870cde1d6c19c8434813b14b410a85b70b72027420282250ad61b6433b42a38cb2079c28e882907160e441cb839904f60a8c4f68210872f24640c384a30b390e46306848111010e2e41486590c4a1fd402588171112166453443258a260c92174c51305d20c9659b882a85d31474422833f0a260384113824d86821f4a113c6250cb20c741cb83951232061c477824c820b11fc21e860d1102320404540e18716274400884790722079c28e85fd199621c40ac84f9108a038425984bd05d2096c1ce83c100a60c940d2822715ee041457f8c58820b096c070810518460a3a113c38b0b560e44103822702b20f3c19284b3008e06944708002844f14740f386530bfa332c0ac84f910e212f417483c101c209fc11343918716004423c81e70a3a17f4665884510e2056427c80e501c212f4174825b073a0e441e0439d8d921b3c3328673003e29aa1c8c39102fa109c258439183ce21c42898845020a25843ad42e98b8e2b645b04105820e041400f82e904b618621c6c01f039624e21c5c32912fa1cba1bec1cb16c90dc6164836f92e6000a194ca4d166e1d0c32c836c830b0ca4033872d149a00440ed85730986220c0c2896d087a17cc163873106c7075c3f743298e7a0d8c194436d851a076a1b1c659037a1d0a1afc60f00cd0d461998738869b13fc03341c9896a161c3018983108206041e086cf0d961aec4de85b50b6e10a414540ed884a072421289af050e03b42dd41bd802218c4033872d030a2ce43018a4d0c3e0af41ab8003037a10f432e87410a420d44399842508ea28746a58aa90c761f9c247858506be1c9c1a6872b0f8e279c06d8465077a0f5c1d483ab0dbe1f843548d4086bf2a54554842504760ea45368a1701da26ba1a8c0110c62019c3968185087a0d5c30f847d0de603ac3958b37069f1c9c1a6c31b10fe26b44dc433b948218ec0ef886e837b31fc0ed40979afe1cba033c003012e06f4033873c837b0fdc1d9857f183a076c26184871a5223cc0a9ca2f059a17ca033c15300ce1cbc568872b099a06f204bc0670e5e025c0e8cad10e55025e399809702a606f6502811b0e49025e033872f02a6004439381d10676025c32c874315a21cac54a8aa90e4a1e1419c843503790cee3a0865d012d0cce24b861f15350a6e4dd8002839329143398b930db5054e033872f15a21cac0a9873d0666000c0e4857f05361fbc12581db047a1cc2199c0670e5e2b4439581530e7a0fdc166843f0fca076a0a9c0670e5e0c54480874303a20adc0a987410552018c1ca8725067e0ce43fb82d682a7019c397831512021d0c00881d100060a6c5548a95056e0c5410382e70e4a0ce408d899b05ae1d7401381ab012a033419f8cb5072630cc0c581f902a60c0a197c40b04ee21cc140866e80cf1c94197872b056e0cd46bf87430c4a00440e881790666019c1c4838305ae0cfc12d834501aa033448e833b0e82195c326859903b50cee0018207002205e46bf87430c4a0a244cd873d036a20bc25e819109ea16042d88655091e12b2033cd7f0e86189403387410a2a14a429081f90e661cf42a38a290e3d0cce00881790e4e0cd41c4838304fa) (ReplayFast.packedGroup 6 0x2b8c42780c914d6305421584b080ef01dc3e2801108f229f43d7815b0efa040c2d58761055e042c4158ab30cba149c10584ab1072123c40e8615073a03240ee8acf034a04ec4e686e7150a11f43fd805314fe066c088439d887a30545ac847d0ff501de53e87af02b6040c173810b0cba0c8c03b40df81be0324086439986721d82097c12f0d361a121cbc0c10d0d0e46044877a864b005c192438b8996074c2b043818dc60df61d1839f16d10dee17d812109c90dde0ee82a390fe0a8c37b435585f607043bb432982e611b2193c13b181906fe09d81bf145d0a660ee829905c50c9600a800d05e31f543984299827628ba146c627051900de0df803680070a6400140a5814a000a08ac11500050ba661b80028583144400142b99a52000a157c66300050a8e552800285432564001429f8ae2000a14ec8af00050a4e381800285071c240014263969e000a129cd8b000509466b98002833b0674001424f9a7a000a126cd610005092e488800284932984001424597ae000a120cc1d000508f668f8002844f28540014225941a000a111c2510005084e4718002842328c400141fb8eaa000a0eec8e50005075e122800283ab0a4c00141d3847a000a0e7c5750005073612780028397092c00141c784a6000a0dcc1b9000506fe0df8002838b0a7400141c3853e000a0b6c2a1000502b601a87c281131d7c044816d0f5a02b43e18019146d02b60b687ad01121d7c0e1816d0f5a1d7c644874102da1eb40328011015a20c41ab8423103610f423f89371902313c4fb8908815b02b43a04187887a11fc12040ad815a022208ec32104561ffc0c3811c83870c8451b416d84ce02263eb801102da02243e1416d85721eb4188816c8383071400141b799ee1f0a0cec4cb141d05d63d682b90fad05b60b682e4829f053c3d6416d90fe289a046c321011a061c48741598936297a0abc22b045a01b408f40f784c609944f3400f83ce003c4cb40b781ee1d9c05b846b08ea1ed43a58a870f3a1efc08d80650a1e12d43a581ab03620adc19c82d7019a067207bc46b0f7610f423a87b508ce32040ab40f3977a03ca05bc46b0f7610f423a87b508f21cb423383c70a1214e438c80f719261d3c16e80b716ce07ec263853701d502de23384790e5a11ac3dd84750f6a04643b385090e320b7405b84ef02af1efc0d7811b0e9502de23384790e5a11ac3dd84750f6a046421e853901ee14241e383f1079a114c41381a104ea024c05580b70492000a08cc5090e320f1c03685010232249c4614109805a1dcc3b6843d01f220645c380b90bea23f2073c1c7000503863d8802d0ed1031e2c3800080ff186c58d4031806201ba025c1250e5500d615e85fd12fa255c435833f06aa0044070807f002600d402581030002160432c8651091e0282025c2bd10d60cfc000858108d6189432c88890ead00d64be874d002701fc07082bd10d60cfc0098625000600d4113865918fe299a01ac07f0c4a03842fe81e700220af417880db10d60d54520895712fa00043cd8d5d0fae160c01a848310b61f4c25a8a6f077a039c3e7846b089a113c2ee8109095100d604587c908ea012c3e7847f01cd004e2fe801100fe038408181e7057a21ac1aa895712fa046c19c81a5034e06bc00182d7006a072c225846b0096050400987d30f92120c1d982af0891004e2fe851d03ce0bc406d886b067e00042c08c130cb20a8c1c58651091e004a03fc0e1020617f40f38011057a29043b080c702360ce40d78003006a20ac235804b130e1fec261848300fd031e0f38a41057a21ac06387af02970c7403b41098c46297a070c1e7148203840a5876081c3052c392814b0bfa079c15e886b067e0bc400085810212189444480e0821317f40f382bd05e2039406d886b067e25f400085810212123c0ab860d0caa17a4453846508fa022a0abc6590f9d042600884790bfa079c665851d057a21ac1788a4112ae25f400081e7040e0b9c32c8ab30646194c1a981570212084c0d28ca305ca1e6a0abc1e70ca612bc5cf85b115b223620a5c011057a21ac19f85fd03ce0bc4520895712fa00042c0851d02ae1cbc06380e508f205cc31287cf16ae22240a58ab282af055c00882bd10d60cfc00085810c4a19644448651106a123c680832882af17f428e8011057a079c1788a4112ae25f43a1847902e62d5c0a58ab30215052e0b981e70ca625bc46c410b8f4e000a070c72501ca1d5a063c34111f500d615a8035034e0b5204dc2c1000501fe1d982d5034a13945de87dd0aea0bda01ac2b505aa215c0d6837c803f28bc224400180020042007c1af003e026a000c00108ce079c28e85fd02b2144c27c88710ba20ef406d8035171a123c31c800f11d220aa007c00108ce003c28e81e710e2036c01a847501c2081c03f80c681cf23a43ec40c782b217442fe800108ce00d45c6848f0c72079c28e887108d61764070810308ea13e41e086cf0d32155405e80bb01b60ef421e888117be18343d787fb0dd6214c1d981a5133e000a01ac1e70a3a21c4000846b02b217642fe80e1020611d427c83c10d9e1a642aa80bd017600d40a584b30a26003c23388170f9e1fc41d980c70f4a214c0d289e90216206a063c31d1346070c224407f887a2f7c64087c9063a01ba01ac51d1089003e28e8341108900060f3851d0bfa)) (q (ReplayFast.packedGroup 6 0x1974583862f0ade292a034c271005500a61fb802b0136048418480110cba1d84525875f09860ae40348745010a07ec0b681d5071e04f403a85510e920adc05886fd145e02f40d281d705b215841cd8028817b00ac525809b0cba1d7c03487450a560c243b085f70022121c12583a707661d440238475122e08ea058c1d30445021604281a5005604841fb8a4b09860ae411386fd06e21d2451780690e8a0c243b085f7013619743af80110c3e2a5415b82d90052161c0638b450e961d5c30a82cd0fc900a61fb816905c201f416687510e9611d448b8785084a24240148a40810b00ac0908a4b00d21d1418487610bee026c32e875f00220dd424381c704960ecc3d980470ea22a545548095122e060c3c240698056292c26183090ec217dc04d865d0ebe00440908375040e0ac40178263053a1e740e385870a2a1d443d98a951552109404a884d0b7101865178b6880bb0214034403d896212ac20184910d8500ae3ac803d00560b1414c80b080571d34030872502fe11e401e81dd059e0174015875b096a143c2fc874b049e0af41a082c905de0e1c17686fd01ba2fbc0f4801b0c32271c489868f01b2044a058c74d00c21c940bf8479007a0174015875b0a1e0b146ab82e3034a246c46285630812292c25589cd0a96189c247862f01621d8430786570be61d7c2af8b2514a102c60988a6c80c300f43a6805d0f12333c3a2897d0e9500f6008874d0e9200f43af821d0e9600ac3ad805d096a143c2fc8d1d12fe26d448e832f0e8a009c0d586ab0cce045c05d82bb077a1c9418c802d1732120c036883d17e60634128805b0df900f610e874b0e9a00ac3ad805d066a018c4bf80bf0e8a1d8447a80110c1e292c50381f3067e1ac410d838280570174030874500561d2417d8035134a1d2a015c74d066a1d34030874500ba00f43a589b5123a02fc0d281a7035a1d84307802b0e4a24e405880bd01821d5c06583b3192e120c3ee84e5039e0bda065c5f90ea22e642378454805724740d681a7156a2ae401540b181f2041201ec51d0bf2215c5e981e7007a32641a481a7035a0e340bd86188107109423a83de80c3020c3a580610e921d3405f87610162098c2618a4a81630ac41dc88f9016228bc52581f1033902c61dc88f90c1e217c43040838e9a070c030c1dd06de04841b886fd0bde0ae202ec0830e921d3448e81a500ba01843ad854707c624d2030c0610ec201740418749099a14843ed875f0c4a0712030c74d010602c202ec0610bd6032c3a282090e9a020c3a481370eb6085c3a581f9059a347437e80bf0ec207143af8011065e2bec15d87250632089402e421d93ca1d32030c0610e96085e3a68083038727943a4406181961d140d2874d01061d240fc80610ebe14140e1822d06321c9412b8761114a179c0e2406181961d143a680830e9204dc3ad83350e8a069405f876100c21c9415d8ab91a320caa0b4c4ff042d032e3a681a501061d2410387db07c61d7c14285470ea208740298ceb136a0b4406588bd1006328c1308168843b1d340d280830e92081c3ed85470ea20afc10489b5040e1f6c0d681a705a224e405d86fd0572158c180875f050a22f440189d30dfd08263a680830e9224740d289e50e9607f4165819d149502c605f87488107020c3a28d570161020e04181bd00221d3432b876115161d5c21e850904121d2c16282f31495082610380830aa21d3417383230bfa06f41a0865700221d8459c861f0eae0de421e847f126d02c63a5821f01060b7c2a8831f0a0a093c10485ef01621d8210dc17f0e49085e10f874a81071d343af855101061d1418f83110e4a1d2c2fe8341057a359c177875701b610f43f98751002205fc4c540838ebe1d34142852b0aa20c4c10d875b042e0cfc041421b857e0dc409082b903ba1bf210bc74d0aa20c4c142852b0436020e1c38083042e16ec10e85f70c3e18f42538010843b15443a68313010608741838a4a81071d34142875916f21c9415780830e950e562fb8aa8842f15942b385630e9a0a141c3852b043a17dc30f863b0c7a2ab42d683790ea2171410b8a031136291420743798bee18f4247807b0eae29cc008421d8e9a0a142a883870626081c3b087590a622de448387250df6292c157821d0a6a166c175842503421174263875107c20f940df89a884370d1c1a083790ec21d643a58531199e189439284791496086c2554313850a33743a583130e4a2ba40084361887a1fca10fc5310a121d842768756830729145248182838b018c16f821e80c307e418c8cf900c2071411542af9a3a0b14189824910fe2372106c53f19f507ae0008d791235079618b81eb12320d840ea83948303143c2fc8587186609540c081e5192a2414143820d0aca159c40686f90edd034e0698c0b03c219c4367847700a6148c4a68287078a2adc402429f988a1d5a0cbc197097206d20dfc1bf089106f616f862f0c4e23d42ef85eb013610345348c0f037a0a7c4678a9e853f005c0068015081a190c5688a868337273c2e1407780ee1d840b98171053e1f6203bc1030b5629f43d7815b0efa004423c820b00ee0fd40cd810b1056197429384b10da2100c26d81a5159d082e2a5898683370c0453e87af06e20d8c0ee86ea80ef16ac53e87af002211e403b83fb0dde056c3be8569055e1d844158b570a4e) (ReplayFast.packedGroup 6 0x8ae2e78006844f2a4c0034099959e026422440238046136c26b854f0ad1045e23c847d110a045a111c47f087a076204fc09f0ed1073e0008a9e838b073c0e28092843f0c94532421d82de06fc00942018cba076c0c388f5034e07540e281bf0c5e15bc00682f5002a005c16e83cd098e141410041db8cba076c0de821b95da2bc431741db80ca19741468a4b056e0ce464481db007e2a1c1ab88570eba2f4a10bc2fd0af2020429985be83ff0f140ff40798cba01e2055c0ab0861084624780db0e1d04ce5bf8006813f027c3eb806310121f4c04087a2813f001c04f82a50fa5027e008843510c629942b9807d0f9211d43c2808f02ce04cc337827f0a5a099412f809e841700c43e7406b87de0fa4035843284131b0c269415f86c2057c03d42039b0618ba0afc15f03cd06e60dc81fb81ce1c5a0f9c609040507c6318865e808318c402041e78c6212920ebc6310b49004e327801283ab193400941d38a6a004a0e7c369002507161b3801283870dac00941bf86ca004a0d6c5990025069e1e580128337195c009418d8cb2004a0c3c5310025060e314801282f71834009416f8c1e004a0a1c47b028505b615a890c82a3180c0a841698bfe09520a3c5ff028d056e25a86ae82130c5c084414d86ba2eaa037c60504d90026004806e814b00bc05240838c0a27ba02fc5290105016e02f805a829711ec4af40f388fe03ca001c301000504f630a866082630224660412f84fa0d0c1bf41239a5a001a08ec007023a004c6968d7e823b001c696835f13ca1cb2054c30f058a02a446a4119866a09da08bc47d087a13ac03d83c70a72123c06d84af022210744f0411389060462085c2c5181d04161b0881681ef22a4097832c81eb17c414c40f1863a329a075c269033622c2071c1a10ac1036632e81bc80bb120c02e4037806e06fa069c5e30bda187c19d40cb897a33fa05cc3b70529027603286030f310176162805d0b4101be078806e80b301940a6851f173d00961468a68803f1db435a87728027004c3d7801f0615008615a82d908f205cc0898021117203740d58665043219dc258842900b1007e05c877d003e20ac01280130f5e278c0658006803f004c3d78399024202743fd84830766325c12082b9003d027605c877d000e009400987af056a019416a8435034a027441880110f0a059c0bb89570cdd027601280130f5e16ac4f2809c8173004401280b910560b9c00380d319ee1f62069c13702420ac4190802f038e072c3f78205014a01d205cc0070172032e00983390f5d02e600987af01720c8401280130f5e0ad401782d5034a032c186806d024628ac11540cb80261ebc01282b502162ac416a81b10356001c32e802f0ff62fac33286a901960cfc698821081970ad416a81ab034a148419084cd040e1f1c4f380db03be04740ab804303de020c26880bc804b004c3d780250173116c0854025804a1df413787c480ef20fc28181f9057e13fc38f893301e901a66448006804b0094003403188d2105a012c0130f5e009441880630215009600987af0672004c3d787c5004a0a944154025804a01a43ec40258062004c3d780650a5610d410586d5099a1bb42b581210022009423a846b08f21fec40e874300fa0c5c05c40258cfe004c3d7808f004a059c337827f0b6e04b4311825f066101a600987af086a200c55a88d68063004c3d7843507ea01a4018882a80d314ac0d78bed137a1352018c0130f5e14ac09083f7086a0044210898709860ae41b9803104f609fc14382270cde28bc0b387e5095a185424c881c8063048426182b906e610841fb80130f5e16ec2dc84090b020e2c51787e509fe185408d881d034a11ac20b848707661fea009c0310fb201a403b883100261fec061c0110183086400340bf850a028666e8085866e001a009c031000e1f6456889690f8a1f640a5874302b61df4008847902e6004c075881d16ae039406f816f136d01a60a58742806300c43a1807706ea197c0854031999e1f14015c00719ee0042014c375064222443b24007800e1d84061802a800f001c3a480290eb602143af8521005618c42a88069061e0c743a2874b0e4a28b427688650eae00440b5847901d61d445248425028632b452240078056004406187610c6200c43928029000e1f6c3a2875b010a1d7c2908479030202843ab80eb0ea215240778a49084a050c0ef83bd111e16d2050c0070e8a02143af80290eb600c4392847903021f6c03285210ef202842e9861d129e23fc2b3814301c62eb414b40a180521d6c042875f0a42001c3a287db0ef200c43928a9900ca125c6578c0b056e2a54200866f0cce2b8c1618567086e1dba018c02b017e1d2c03280850ebe0c5c47b87610022187c01880b9053d00c601580bf0e9602143af806511ee1d845548011152a187c0608029000e1f6c3ad80850ebe14841d384d70bae00ac18b80650142032c3ab881901f200c2065c46b13fd03060158317014211242f8843d0b421d5c0b6846b17750286081802b06ea119c23f80a1092e1d5a05fc0bf0056030c39280070e8a00a43ad80850ebe1f6c0f5876109da1d5c00880eb0ea2034c07740bf80560664042875f000e1d14014875b0fb607ac276861f06ae061c3ab4007810a1d7c0148007005502f607b85b704b2096c4f340b18b1621342dd40858056)))) (q (q (ReplayFast.packedGroup 6 0x5bc18c82b700161f24241806d17e6300c08a809304a2016c38b400b8f620c6400d84b508d6081c05085ab079e10940378031077e35a45d283a9023e077c021800b0462240c0c781fa810712d4235850d0f36081c0508521056a210419c811b17d606c40d58afb0d7204bc269808317f610842dd808f0515020e25a806f0106160c408400588961cbc286879b040e02840c380050f620c640fc8903017602f638a81d314c902ee0fc81870bde13241d280bb02ba0894049400586720adc235852117a62fac0d881ab15f6001437a86ad025e02f407281ef13660bb40748353014605dc0f6883b17f504be2b28567099e26f43f68c8481cb109405e85bb0b6a07bc0f985951366113411f40cd8e5e001c011850d0f36081c00d852100221f3c070817b087a11fc15a812f096a210416d81e90672046c42b81b1019a112457d8a65074e1acc2a584d30472159c4de89d901c904be39787cf08fe10f428682070f36044c3e484750672046c5f581b1035619c44e384490d9e19d41d381fe822b02ec08a80e7187504ae18c81f9120606e445540e58c460cc2043ccbd185e0b8a011c0230ed2004407281230eca11e40bf8125020606f4127800707220b9c41d898b011e2a7c2a5833710ba2ae41c489c1003a0d0c5f880cf0b2e263404340e580461da400888f501ca0e440de819b0eca1d140bc8a9f035a0cd44f283830ece0cfc0fb40e580461da400887270e8a03943b2814519ee1d9a072c01102f2006c042c33507060e2414480e4809b0134317404593be18ba011c0450206004400d808501c60494083824f000e05bc0bf8125066e04bc55c8adb0cd619cc19f8ba10d8e1bc4011410791ea053c0cd859081c723d45598202810b011400880e302fe0a14042838881c70114008801b000e041c07187cf087a05cc23c81031a021e1424787c900f611f404c40e382e611e441d8b571072037c25c852714ca1e142a5884f0d8606a426b4045808a004409581bd000e038c3a08ccf036d038e022812b000e0a14071813110461cb2098c16f00cd038e00881790036077466780f50f0a038c0988483064e2da41ff83a705920b8c0d288c5030e0bca098c28511a61ed2095c0450022006c003812b029e0a940df8a668257364c0084105823a1caa071c00d002a0e02022c0070e5e04ac00881bd0fae006c2938ccf0f6223d40ee80f5008a0e9c098856314ca04140d282e30bde0b2401a80e3073e0ef464987c908ea31e2082c01b0a4e07ac26b818703a60bac082856101c60b240d083a108ba324c2a44131874e149c26d84d3020a0b241cf8c930f92109402f820f0b7501165b484491b06299423f80448257006c083c2a50f35008e293847902fe2d5c09281070232290c011411980a62a3c07741078a4e0cdc55a81650d0a253c5098ae309aa19942e685d7025612da082c4b3096a061c2f940f78036148409840e5866a068a05dc16f03ea05c2050c5fb0bfa0382032c89105c901361838a9e808b1ec43e787c90792258c17580e2804b00bc18a83928037006c3d480450fa6048c39e8335000e00440bc802500c620a46978777056e01343df802d08d624745f5838905ae0a2414080d5023220e441d81b5032e1dbc0c98621158e12c2026c01b13ca1ea2022c75b00361ea464480250cba20a4008818d00361ea439e80450eee00643df8b39102e25c40898222808b00943ad801b0cba20a4008818d0f52019450c82b706722a541ca811b05ae10d43ae866f085205dc14385b90c6e12b200dc01101421f4c08281dd020e039413287770bfa286441480a10fa60b3c151831d0e7a006c37b80bb05920b8c0d282bd12ae2c0c02286850d7a0cf4026861f06ae1f9c07b404d81421f4c0c688f503a90116026804504c1006e00d80a10fa60c7439e8479020e09943bb85fd105200d409d82e3161217945348163057a1afc3d5818d03a60732083c0a101b21f4a072c0a10fa6036405087d301ca041656887be81cb20a41328d4d04c61cf43bb847902e62d5c2fe82cf006a2c0c4ab81050192041c088826101b603945228215102d041e083825c820b05cc23c814b021a31f43fa80db0209099605082670fa5098e05087d3063a0dda10aca4906c21fd20a6c805042a053414740dd8ede213c06e8bca84bb0134443825c84c3194c14381e11615070e2fe8a2282e3070c18240a1800e08ac0de882901421cf40b8812505c6365c1aa40a1845606f44148377063e1ddc1428ccf01421efa0eac62f060e29a20dec19b0379073619f81d4806707340e5803300e9097e2358b7a837f01e40df4257982e1e920fbc16f03a906fe2b786270f3608ac0cd862e833f11141dc88f91a05054e26182f90572054c0fb41258206067c16382c905e204ec54482c506ea17c42f58011000e08ac0068acf0a960c1c103862f03360e4409283370f0a26243da838917062174258825b08fa10844c687ba833f067c0918375037e05d4092800702e2217419b887919d205941a0834300220e243b286850f3220ec678867d059a1c1400d8071096204e400685b30b6204b42a582aa833f048c16587990682067a0dfc1bf044e066a0dfc1230435067e0cf801102fe33dc1c3827b0582292a0c1c05300bd038e0c381d30306038c26340a982de06fc05442218442246212ac62f0c4e103211dc0db06c1) (q (ReplayFast.packedGroup 6 0x3dc3968b390e72001c0af8733084a01645fe80310aca26f404186cb0cf20f1404783d707560152018c011084a001459c85b5012a02c2012c069001b003400280250f3600c42d581f11b060952018c011000a025c23c800702e6006c66887691812149c5ab82c5007600c41e780530116044407a8acf0132036c0d284850c2a119408c816103cd00c600d84b5002211e40038173007a00fc0188abb09a500fe00d8647041100f62a58a6480770b1427f80f505e62992012c00d03a20094568801108f2006c002800702e62d5c2938c0901521eb441d818100762b8c3c28011000e05cc3cf80870192037c086823b0f4900ee00d80050022001c0b98479030220ec2fb81430f3e00ec24b82970b5a12ba01dc00502be1e92012c011001a074423c800702e6001400d8c090bee1d4c3b280a901ee0e4441d8a95072a01e4012803b0b0e028c2b28a5f096100ee18a84ff03f2024c36b8303059a040407f8705044a062a006c00d0f3600ec1038323194e21fc38b813b159d00ee00d80050022003404b87b102d61e6c3b481c1007e143c01d85ab00de07c42b182548077006c28784b50f361da40e0800500221ec459c87cf0fae228401e82df1236056c26981cb046e00ec3e483a900e2186c2ab40718036143c25a801108f2001c0b9800518122ce42fb86d50cda1a9404681b3032a06442ee84f50c6a0bb201dc01b0022001c0b9803a807f001400887b116721f3c04b800702be1f2410c87d711420b7c28281c701560b7c00284110b8500f600280310a9a196a018c01108f2001c0b9800518121b44258400d807a003403d80310e8100360028011003600f423c80af001a060406c80ac801b004423c80050036001c0b98c090a4e0804006805301ea00fc3e18917028610940508082807f001c00285f70022006c4b080c908f205cc6048b570a4e00fc41d814315c601c201fc0050bee004400d816b167211e4003817300a6044406d896101922d5c293881b029a14245d389af091e2ca2006c01108f200142fb801b000e05cc6048b57001a1f0c3da883b02be1eec24b829701be12bc2c284b9109e16b436181a909b100360088479000a006c003817318122d5c2938b3902d600fc432883b01661594663800c81671dbc06e81e10ca500fe01f8004815f004423c80050036001c0b98c090a4e1e640548b3902d61eb43d288650302057c3cf814301da1094050c5850b6900f601e834f0e5500f600280a100b602cc133803d015d02ce002801100b62ce41008391018602ca02dc05b0ecd02ce00282670eda057c3b940a1800a1e6405080a9015f30e41c840a98cba086a050c00500221e6459c87a50402057c1c880c30f3d02562c28be10105024e18a884280f3004400285f7067e1cdc3f38078811b02cc1cb810c810f006c25c8bfb09a5021603382930c2a0d443a040838022109423a801b07ba017c1e283a9143500ae21e802a80ff05a412f8738809b1d943d2804d0f3d01ee008800500361cb43958b39145a0614284873880f302545e84049800a152407e83c9009101c6002801b109e199403f8a97050e1e82037c005003612d42c38841014501260248452806f0c74608803705c901b634e82d680cb0d1c3cd403385220c8416f8032809f00140ed800500361f243d880e105be018c03685430632125c12188670466160428781df054e08ba019c65d0536013c0c481550065016e18d8954809b22642408022809309d40eb403f9036057c3fc403d80f22a7a01dc43d08fa045c5c181a5010d00c6526865d116a18ba010c00516721f3c21e847f08920b4c0ec4017878e0d5c6a5890901a6084200acc89012d004e32e803e801f326c010400d8ede1a1421c8b30801706bc293800e800b002c00280110036063447a862f037a02a41468563006203dc0248479033205cc5778a87002e003400a8d010f0a1b8c247803d030e01ec6a4801317660acc01d403d82e611e45ab8785096a000413984d30b0600f2024c031040e23d4002818d051a02a40de8a8706da005c006801505ea0c741be83a5111a0b9401a881e806300140c688f504ce0132007c941001d002e00280110036063447a828d015e18bc533800d002a005c2b182df15f228bc1cf803106da0344224846701ee3404247821d1422002c5434031800a063414688f514ce02bc00d8031054a0132018c321031a013c14d8189038900ae23f813f189e023409387ff021e2462011c06d0a02049c5f987ff044100861ba8064803b313c09f8234800b008c002808903360082002c0050046004400d802b000e00c400e8cd103821cb409282e2803b00c408e804b02f220ec082833715b605941c48ce904b61a14339867d003a152c10f401d8db604b400e8139019e01c2018c789007205e4042402b8056001600280e2804323d42c8400580460014003805b000e006c008800508f200c40b9883b0a42008c103800b0f360af401087cf0092070c63e80df03d2033c4078bfb119500860e0843d004100c600880050046006c018800700b61f3c0c3820700161e6c0e082e30bde0acc0e181df017900c600880050036008c003803100b71ec4668804399121e6a018c00702e610f4103800b0f360704010c7850f9211f45c180868017034401040058046004400d872f0a1a1e6c00380cd089600140a080830f62) (ReplayFast.packedGroup 6 0x178407d400d8f3e27943da4009801e00540048053066a028c03c8037015201f40288007001a040c0ba80db19d200440bc8d2f19ea1db41a18345056e26d423a84250cde035441d86c50d9619e4038805507b10026054807d001e005402884ff010a003403c8017001200440028033019e2bbc5d989170121003e054807d001e006c00e801100f200dc051800702ea01dc0438d2f0672027a043c76713ca1da203bc79b0f3202fc3b2401b8022003c03c8037015201f4006801b00a207c404d405180c6035a00dc7991672088c3d2400f803601e401b8017013a02a40038011040201f405180db001e0ce415b885905ae069401983a700ee0e5434e805d0f6a02dc0288c5880ef1a743e1400f856e003c3b3401b80f200dc00b8011001a006c3cc405d856e0ce421a80a680a7021427f80a914ca0014067805c801b003427f806700220054091808500ee01e4054807d09fe014c0548085000e00145bf8033019e0242029c0a900fa1db43b4820101820e4200ac079006e005416581fd01320674533401580f202a4050803709fe28bc38282cd010d00360068011002a014c00b811d0e5d014e00a8079006e1caa00ec19b01ad005603c80a9014601f400e8037014a00540918cb9002f063404d4015815201f4051801d00f200dc06e80a501421e643cf876501be10940298a49074e2c7400a801700b2112c5178485089102960a78ab3013500de05480a101c202ea006c011006e02940d280a900fa0034396872b012e1ccc15a820105aa001c3a08853026a1e12006c0a900fa028c006807b0ece04cc3da407b90a60344003400d8f321d943cf8b390f4a14240b5800d01de29fc3d68259050e328201bc01100f202a401983a7006e142c03d807d01460374071872d0ece1ed40c187c281c7028c054807d074e01e405080e101be2ce400380e302a21c9c3998741084a2194047822881c7111c222800701a205cc13c850916b1038606481dd073d037e3b2872b0f3e060c3d64025804a022206ec835017a1fa206dc9a70722269c2094005833e001206bc2170009034e39d8004819f054c00240c5818a001205cc0b9000903361b1800481930dc4002407780ee0012061c20d000902f64c7800481770dec00240b3849a0012058c2b1000902be3ce8004815b325c00240ab84260012054c1210009029617d8004814704dc002409b81360012001c0030009028615c800481330be40024095814a0012049c1bb000902361748004810f035c002407d80fa0012042c3f70009002e00589fa8107002c0da40818ed6001203dc3e3000901e615f800480e3002c1d8406f84a60012036c24b00090176243800480b30904002404f97be0012026c23d0009012e3f7800480932334002403f9882001201ec53d000900ee26f8004806f1384002403389ca0012018c4e7000900ae26280048053130c00240258a7e0012011c3b3000900862a08004801b0034002808100961cac15f87eb06020f8c3cf86cd034a014c29783a701de0f6c0ef895c803b00140c382bf01020c040d383e301d6117200dcb390f4a10f423f815f03b1005e522817d096100560f1827f19d500360028301053a0a0c3b2400b899a0016005822b0009002e0058011000a006c003800d05ce0054667879b002e0a943b480e1063222dc19987d71142013a00bc01500160034667879b05ce0044002801b000e13fc152876901c2187c0fc812b0896125c3e483c9045e160440089170fad0056006800b0022001400d80070032005c00a801d03ca0a9403187730c3e31141c8401d800a17dc003801b089611fc600808b054a0f3c08440158016003400b801905ce040c00880050bee006c00382a5040200241c8877308d6125c541835906b6245c00a40178216004400280a90f5a005c00e83330f490076002801b18020ef44c14017821602a43d68011000a00243d28017122e1e7a00bc011000a17dc54a82e70206001c1e7805d0f5a1e941ca846b092e005668580050022125c538866f0c022e8c228400980320c5c23f881901f200243e088de801b003400b80150f61005e006801b000e0a940058011000a006c00b8767005e0c840198391003a30cc4c181df077a055c0d28245118a10fc1d38b6901e62fe200ec011000a0c8400e87b5122e00ac3dd401d8642120c0114017801a005600285f7056a001c007c33900da046a006c00b0022001400687b1001e2bf410181f1006a0082007c79b0f121da2006c00b000a003400780150542303c59b89c2802b001400d8799015228b43d6400f840e080400780f1063a0a8401b887f111a0b74241847f07fe0122007c00500221e6459c87a5087a11fc0ec80050bee005a006c00b0022001400d8029001e1e640548765001a2ce43d6802f18f610f423f801503920f3c08f801c802b11fc21e800502260762006c01b0a4a143c008800502920132005c00d000e001400580150022001403480850699002e0068011000a006c0128a4d0e5a0db459c80630e721d0407b803108ea1ccc0af800b039100c6008800d000a006c0128a4d06da018c3a080f70e5a001c01881af132e278c432816d15322ffc249815880630044006800500360094526836d00c61d0407b872d1672001c01884b50b0e07244208425192a091c3c2403180220034002801b004a29341b680630e82))) (q (q (ReplayFast.packedGroup 5 0x40c002401382f621d2002c0370022001c00b80a9023a0414009801b000a00644ea8764803302c400c401b802e05e44c5401980460062009c0170026041a00cc0210061005e000872f002e001a009c0370002004c0ba8009153a00040038097002f00dc0008042802700dc0008097044e002a007c08505be015a005c001010a16ac3cd806300890016000879f02461f22000c00115a2005c00480050b56000400780130032081c023800a8033016c000401380560012005c01d01550016002800101b21f0a002c033000203641c840018022005c00080050012003c0458c01003217fc0058013003e001c00d8475084a023c5d4805c8037002419987f080270024007808b18020c5c00d88b70026206a00dc00f00261fe2005c009001e31cc02940058012000400787e9000a002c00d8007004a1ad43c2817300ce185439c4025801e1ccc028876c8037003c003803d0069002e004800f000200143cf872b0eca014c2d5818318e6011c05483a70c2a005401d400580120c540058005003622dc00380490c2a0864033401b8016003c0348732800b0c54042800f0112009432e82df0552006c2e48005086202d41c282ff0725002e0048315010a003c3cf851b0c3e002c2d5842518e610f4062870d120a0cfc2b1813d0e0a039c025400b8012003c3cf808501120094579865d0552006c2e080050b02185412b400180120104005802f001e00042d580470012161c003803f055a01b2000c041001600bc004800f000e026c32e8aef008e0e443fc87c300da27ac0008475034a18dc0b6402f86420024054802f0162023402581cb00ea081404a400b8252002c21e847f009e00bc058808d0e3601d2020c0090082002c0078007007a011c01a80090b0e003c054803f005201b401d81a5074e01543da872d03061d9a02ac009018e01ec393403587222a443a0400b810a00d40054041800e0154007804100b21ed410c872c80b300244b8804080ab003c3cf872b0432014e042800a801f003c026c0ad004602a402c80b900c1003e0078010806f02a401b80c9019a034a007c00f002d01060618088807b197404d400f801e00f405e8041000e0134004883500fe014600481731a02051c258404d8e4e0ca43b9404190361d041948006807f00240e78a86806b00d4004403d804600f400d400f8046008400d803f001e0102024cc890e710106004804100420054026403f815e0084011847d05ea01aa00dc2df003600ea01ac765018e1e62019c035001100ae61c8008803b03242f7802b04920e9200dc5e1002b179c2f780291a91003e18a8093004200bc058803f045a012463683a503ea) (ReplayFast.packedGroup 3 0x11d400b800902f2145419a85f907120a241c1825b1076006c3b3826b173e0efc69a8bb4800b0134002400d801200140018013000e0054040801d08d611d4016800c803b0014004808102f2006c3c2801c8037005c004833517d605e428a85f907120a241c1825b056a2dc41a58857004e020c34481e901961a5c4d98555089e12aa00ac007002633dc00f40138006001400480010ed2020404580850036109423a85ab040629940f884a90166123c1d384470026082a001c00102ea003c00081750eca000c00a806e803f001401c8764803b001400480730f69006e000800500121da404087c88033000423a87c8802f)) (q (ReplayFast.packedGroup 2 0x1c005800300021f3469780050f3d00060048001000e002c2d58003040e1e6c05480050032011c3e48425175229943c2808f005201b40b3866f0076069421a83a717fe2e3c02f400b800205d400780010016001c0bc8107066e01941c1400b8002002c0ba40038012004c0018007002a0034002808b0eda) (ReplayFast.packedGroup 0 0x11006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469536 : (runProg 6 (evenMask 217) (s2469536,get4 s2469536 0) p2469536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  intro h3 h22 h28 h29 h33 h58 h60 h62 h64 h74 h93 h94 h106 h110 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u110 (R u106 Z2361 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2367 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2372 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2374 106) 110) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469536 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4118 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,Z964,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),(R u57 Z3011 57)⟩,⟨(R u71 Z319 71),Z1191,Z2258,Z3380⟩,⟨Z541,Z1386,Z2642,Z3868⟩,⟨Z778,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2806,(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4148 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1004,Z2025,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u7 Z343 7),Z1222,Z2427,Z3488⟩,⟨(R Z595 u74 74),Z1437,(R u60 Z2658 60),Z3932⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2850,Z4023⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1073 u69 69) u93 93),(R u121 Z2106 121),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u57 Z1251 57),(R u121 Z2516 121),Z3632⟩,⟨(R u7 Z710 7),(R u29 Z1554 29),Z2689,Z3956⟩,⟨Z897,(R (R Z1787 u3 3) u33 33),Z2907,Z4045⟩⟩,⟨⟨Z181,(R u7 Z1146 7),Z2220,Z3317⟩,⟨Z499,(R (R Z1338 u74 74) u122 122),(R Z2589 u122 122),Z3703⟩,⟨(R u71 Z751 71),Z1584,Z2748,(R Z3979 u78 78)⟩,⟨Z919,Z1847,(R u121 Z2936 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u37 Z1911 37),(R u57 Z3015 57)⟩,⟨(R u71 Z327 71),Z1202,(R u37 Z2290 37),Z3386⟩,⟨Z551,Z1391,Z2646,(R Z3902 u22 22)⟩,⟨Z801,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2813,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1015,Z2031,(R u121 Z3142 121)⟩,⟨(R u71 Z363 71),Z1226,(R (R (R Z2456 u46 46) u64 64) u176 176),Z3500⟩,⟨Z599,(R (R u29 Z1468 29) u157 157),(R u60 Z2664 60),(R Z3941 u22 22)⟩,⟨Z868,Z1724,Z2858,Z4028⟩⟩,⟨⟨Z156,(R Z1123 u94 94),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3253⟩,⟨Z441,(R u121 Z1271 121),(R u121 Z2529 121),Z3644⟩,⟨(R u7 Z720 7),Z1558,(R Z2699 u124 124),(R Z3962 u78 78)⟩,⟨Z903,Z1813,Z2911,Z4067⟩⟩,⟨⟨Z185,(R u71 Z1161 71),Z2228,Z3322⟩,⟨Z512,Z1358,Z2594,Z3810⟩,⟨Z764,Z1589,(R (R Z2777 u22 22) u62 62),Z3984⟩,⟨Z932,Z1865,(R u121 Z2940 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121)⟩,⟨(R u71 Z332 71),Z1209,Z2383,Z3415⟩,⟨(R (R Z571 u28 28) u140 140),Z1422,Z2650,Z3914⟩,⟨(R u1 Z814 1),Z1652,Z2829,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R (R Z2059 u102 102) u112 112),Z3211⟩,⟨(R u71 Z367 71),Z1232,(R (R (R Z2461 u46 46) u64 64) u176 176),Z3519⟩,⟨(R (R (R (R Z649 u69 69) u78 78) u93 93) u109 109),(R (R u29 Z1472 29) u157 157),Z2674,Z3947⟩,⟨Z884,(R (R Z1737 u33 33) u42 42),Z2869,Z4035⟩⟩,⟨⟨Z160,(R Z1127 u94 94),(R Z2191 u171 171),Z3261⟩,⟨Z452,Z1305,Z2560,Z3661⟩,⟨(R Z728 u143 143),Z1563,(R u37 Z2712 37),(R Z3968 u78 78)⟩,⟨Z907,Z1822,(R u57 Z2923 57),(R Z4072 u112 112)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u71 Z1169 71),Z2232,Z3327⟩,⟨Z522,(R (R Z1365 u28 28) u155 155),Z2613,Z3817⟩,⟨Z770,(R Z1603 u93 93),Z2783,Z3989⟩,⟨Z945,Z1869,(R u121 Z2944 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4142,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z997,(R u101 (R u71 Z1999 71) 101),Z3105⟩,⟨(R u7 Z339 7),Z1217,Z2389,Z3430⟩,⟨Z581,Z1428,Z2654,Z3924⟩,⟨(R u1 Z823 1),(R Z1656 u94 94),Z2834,Z4017⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z1046 u5 5) u22 22),(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z386,(R u57 Z1244 57),(R u57 Z2497 57),Z3547⟩,⟨(R (R Z676 u46 46) u142 142),(R u29 Z1506 29),Z2680,Z3952⟩,⟨Z891,(R u106 Z1758 106),(R (R Z2884 u64 64) u184 184),Z4040⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1135 7),Z2201,(R u126 Z3294 126)⟩,⟨(R Z465 u42 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),Z3668⟩,⟨(R u71 Z745 71),(R u29 Z1568 29),(R u101 Z2729 101),(R (R Z3973 u78 78) u112 112)⟩,⟨Z912,(R Z1841 u164 164),(R u57 Z2927 57),Z4078⟩⟩,⟨⟨(R u7 Z306 7),Z1177,(R u60 Z2242 60),Z3353⟩,⟨Z529,Z1379,(R Z2619 u179 179),Z3824⟩,⟨Z774,Z1609,(R u126 Z2790 126),Z3994⟩,⟨Z952,(R u37 Z1880 37),(R u60 (R u57 Z3001 57) 60),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4119 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z966,(R u37 Z1906 37),(R u57 Z3012 57)⟩,⟨(R u71 Z320 71),Z1199,(R u106 Z2264 106),Z3382⟩,⟨Z546,Z1388,Z2643,Z3896⟩,⟨Z779,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2807,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4149 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1008,Z2026,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u7 Z344 7),Z1223,(R (R Z2430 u109 109) u112 112),Z3489⟩,⟨(R Z596 u74 74),(R Z1445 u124 124),Z2660,Z3938⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),Z2855,Z4024⟩⟩,⟨⟨Z141,(R (R Z1075 u69 69) u93 93),(R u106 Z2145 106),(R Z3237 u191 191)⟩,⟨(R u1 Z398 1),(R u57 (R u29 Z1253 29) 57),(R u121 Z2519 121),Z3633⟩,⟨(R u7 Z713 7),(R u29 Z1555 29),Z2692,Z3959⟩,⟨Z899,(R (R Z1788 u3 3) u33 33),Z2908,Z4046⟩⟩,⟨⟨Z182,(R u7 Z1148 7),Z2221,Z3318⟩,⟨Z500,(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2591 u122 122),Z3706⟩,⟨Z758,Z1585,Z2753,(R Z3980 u22 22)⟩,⟨Z922,Z1848,(R u121 Z2937 121),(R Z4090 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,Z1958,(R u121 Z3036 121)⟩,⟨(R u71 Z328 71),(R Z1203 u22 22),(R u37 Z2291 37),Z3388⟩,⟨Z557,Z1392,Z2647,Z3904⟩,⟨(R (R Z806 u78 78) u112 112),Z1637,Z2815,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1017,Z2034,(R u126 (R u110 Z3192 110) 126)⟩,⟨(R u71 Z364 71),Z1227,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3501⟩,⟨(R u29 Z605 29),(R (R u29 Z1469 29) u157 157),(R u60 Z2665 60),Z3942⟩,⟨Z873,Z1728,Z2859,Z4029⟩⟩,⟨⟨Z157,(R Z1124 u94 94),Z2170,Z3258⟩,⟨Z443,(R u121 Z1276 121),(R u121 Z2532 121),Z3645⟩,⟨(R u7 Z722 7),Z1559,Z2700,(R Z3963 u78 78)⟩,⟨Z904,Z1814,(R u57 Z2919 57),Z4068⟩⟩,⟨⟨Z186,(R u71 Z1163 71),(R u60 Z2229 60),Z3323⟩,⟨(R Z514 u3 3),(R (R Z1362 u28 28) u155 155),Z2604,Z3811⟩,⟨Z765,Z1597,(R (R Z2778 u22 22) u62 62),Z3986⟩,⟨Z935,Z1866,(R u121 Z2941 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u121 Z3040 121)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1210,Z2385,Z3424⟩,⟨(R (R Z572 u28 28) u140 140),Z1423,Z2651,Z3916⟩,⟨(R u1 Z817 1),(R Z1653 u94 94),Z2830,(R Z4012 u22 22)⟩⟩,⟨⟨(R u65 Z67 65),Z1021,(R (R Z2061 u102 102) u112 112),Z3225⟩,⟨(R u71 Z368 71),Z1235,Z2488,Z3521⟩,⟨Z653,(R (R u29 Z1473 29) u157 157),Z2676,Z3948⟩,⟨(R Z885 u22 22),(R u106 Z1752 106),Z2875,Z4037⟩⟩,⟨⟨Z161,(R Z1128 u94 94),(R Z2193 u171 171),Z3262⟩,⟨Z454,(R (R Z1309 u28 28) u154 154),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R u71 Z736 71),(R u29 Z1564 29),(R u37 Z2714 37),(R Z3969 u78 78)⟩,⟨Z908,Z1825,(R u57 Z2924 57),Z4073⟩⟩,⟨⟨Z285,(R u71 Z1172 71),(R u60 Z2233 60),Z3328⟩,⟨Z523,(R (R Z1366 u28 28) u155 155),(R Z2615 u179 179),Z3820⟩,⟨Z771,(R Z1605 u93 93),(R u126 Z2784 126),Z3991⟩,⟨Z947,(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),(R Z4107 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),Z1219,Z2392,Z3443⟩,⟨Z590,Z1431,(R u60 Z2655 60),(R Z3926 u112 112)⟩,⟨(R u65 Z840 65),Z1657,Z2837,Z4019⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1053,(R (R Z2086 u33 33) u42 42),(R (R Z3233 u64 64) u191 191)⟩,⟨Z387,(R u57 Z1245 57),(R u57 Z2499 57),Z3551⟩,⟨(R (R Z678 u46 46) u142 142),Z1512,Z2683,(R Z3953 u112 112)⟩,⟨Z892,(R Z1761 u102 102),(R (R Z2885 u64 64) u184 184),Z4042⟩⟩,⟨⟨Z178,(R u7 Z1137 7),Z2217,Z3299⟩,⟨Z493,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨(R u71 Z746 71),(R u29 Z1569 29),(R u101 Z2732 101),(R Z3974 u78 78)⟩,⟨Z915,(R Z1842 u164 164),(R u57 Z2928 57),Z4080⟩⟩,⟨⟨(R u7 Z315 7),Z1182,(R u60 Z2243 60),Z3359⟩,⟨Z531,Z1381,(R Z2620 u179 179),Z3825⟩,⟨Z775,Z1614,Z2792,Z3995⟩,⟨Z956,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u60 (R u57 Z3002 57) 60),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4120,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z969,(R u37 Z1908 37),(R u57 Z3013 57)⟩,⟨(R u71 Z321 71),Z1200,(R (R Z2274 u112 112) u124 124),Z3384⟩,⟨Z547,Z1389,Z2644,(R Z3898 u78 78)⟩,⟨Z780,(R (R Z1630 u64 64) u160 160),Z2808,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4152 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1009,Z2028,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u71 Z361 71),Z1224,(R (R Z2432 u109 109) u112 112),Z3491⟩,⟨Z597,(R Z1446 u124 124),(R u60 Z2661 60),(R Z3939 u78 78)⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),Z2856,Z4026⟩⟩,⟨⟨Z153,Z1103,(R u110 (R u106 Z2148 106) 110),Z3246⟩,⟨(R u1 Z402 1),(R u121 Z1265 121),(R u121 Z2523 121),Z3635⟩,⟨(R u7 Z714 7),(R u29 Z1556 29),(R Z2694 u124 124),(R Z3960 u78 78)⟩,⟨Z901,(R (R Z1791 u3 3) u33 33),Z2909,Z4049⟩⟩,⟨⟨Z183,(R u7 Z1149 7),Z2222,Z3319⟩,⟨Z503,(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z2592 u122 122),Z3756⟩,⟨Z761,Z1586,Z2754,Z3981⟩,⟨Z924,Z1852,(R u121 Z2938 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,Z976,(R u37 (R u7 Z1962 7) 37),(R u121 Z3037 121)⟩,⟨(R u71 Z330 71),(R Z1205 u22 22),(R (R Z2299 u46 46) u173 173),Z3390⟩,⟨(R (R Z569 u28 28) u140 140),Z1393,Z2648,Z3906⟩,⟨(R (R Z808 u78 78) u112 112),Z1641,Z2817,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1018,Z2056,(R u126 (R u110 Z3198 110) 126)⟩,⟨(R u71 Z365 71),Z1228,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3505⟩,⟨(R u29 Z609 29),(R (R u29 Z1470 29) u157 157),Z2666,Z3943⟩,⟨Z878,(R (R Z1734 u33 33) u42 42),Z2862,Z4030⟩⟩,⟨⟨Z158,Z1125,Z2185,Z3259⟩,⟨Z446,(R u121 Z1277 121),Z2541,Z3649⟩,⟨(R u7 Z723 7),Z1560,(R u37 Z2703 37),(R Z3965 u78 78)⟩,⟨Z905,Z1817,(R u57 Z2920 57),Z4069⟩⟩,⟨⟨Z187,(R u71 Z1165 71),Z2230,Z3324⟩,⟨(R Z515 u3 3),(R (R Z1363 u28 28) u155 155),Z2606,Z3813⟩,⟨Z768,Z1598,Z2780,Z3987⟩,⟨(R Z938 u3 3),Z1867,(R u121 Z2942 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4140 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u121 Z3041 121)⟩,⟨Z334,Z1213,Z2386,Z3425⟩,⟨Z577,Z1425,(R u60 Z2652 60),Z3919⟩,⟨(R u1 Z819 1),(R Z1654 u94 94),Z2832,(R Z4013 u22 22)⟩⟩,⟨⟨(R u65 Z68 65),Z1022,Z2064,Z3226⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),(R u57 Z2490 57),Z3524⟩,⟨Z664,(R u29 Z1501 29),Z2677,Z3949⟩,⟨(R Z887 u22 22),(R u106 Z1753 106),(R (R Z2880 u64 64) u184 184),Z4038⟩⟩,⟨⟨(R Z162 u3 3),Z1129,(R Z2194 u171 171),Z3263⟩,⟨Z457,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R u71 Z739 71),(R u29 Z1565 29),(R u37 Z2716 37),(R Z3970 u78 78)⟩,⟨Z909,Z1831,(R u57 Z2925 57),Z4074⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R u71 Z1174 71),(R u60 Z2240 60),Z3351⟩,⟨Z525,Z1368,(R Z2616 u179 179),Z3821⟩,⟨Z772,Z1606,Z2786,(R Z3992 u112 112)⟩,⟨Z948,(R u37 Z1875 37),Z2999,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4146,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1000,Z2011,(R u57 Z3117 57)⟩,⟨(R u7 Z341 7),Z1220,Z2394,Z3446⟩,⟨(R Z593 u74 74),Z1432,(R u60 Z2656 60),Z3928⟩,⟨(R u65 Z843 65),(R Z1658 u94 94),Z2841,Z4021⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1056,(R u121 (R u106 Z2093 106) 121),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R u57 (R u29 Z1248 29) 57),(R u57 Z2503 57),Z3599⟩,⟨Z705,(R (R Z1526 u22 22) u62 62),Z2685,Z3954⟩,⟨Z894,Z1765,Z2903,(R Z4043 u112 112)⟩⟩,⟨⟨Z179,(R u7 Z1139 7),Z2218,(R u126 Z3305 126)⟩,⟨Z496,(R (R Z1336 u94 94) u122 122),Z2586,Z3689⟩,⟨(R u71 Z748 71),Z1571,(R u101 Z2736 101),(R Z3975 u78 78)⟩,⟨Z916,(R Z1843 u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4083⟩⟩,⟨⟨(R u7 Z316 7),Z1187,(R u106 Z2251 106),Z3373⟩,⟨Z535,Z1384,Z2630,Z3854⟩,⟨Z776,Z1620,(R u126 Z2794 126),Z3998⟩,⟨Z958,(R u101 Z1896 101),(R u60 (R u57 Z3003 57) 60),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z1909 37),(R u57 Z3014 57)⟩,⟨(R u71 Z322 71),Z1201,(R u37 Z2287 37),Z3385⟩,⟨Z548,Z1390,Z2645,Z3900⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2811,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1012,Z2029,(R u126 (R u121 Z3136 121) 126)⟩,⟨(R u71 Z362 71),Z1225,Z2444,Z3495⟩,⟨(R Z598 u74 74),(R u29 Z1450 29),(R u60 Z2662 60),Z3940⟩,⟨Z866,Z1712,Z2857,(R Z4027 u112 112)⟩⟩,⟨⟨Z155,Z1118,(R u110 (R u106 Z2154 106) 110),Z3251⟩,⟨(R Z436 u74 74),(R u121 Z1270 121),(R u121 Z2525 121),Z3641⟩,⟨(R u7 Z716 7),(R u29 Z1557 29),(R Z2698 u124 124),(R (R Z3961 u22 22) u78 78)⟩,⟨Z902,Z1799,Z2910,Z4066⟩⟩,⟨⟨Z184,(R u71 Z1158 71),Z2223,Z3321⟩,⟨Z509,Z1341,(R Z2593 u122 122),Z3773⟩,⟨Z762,Z1588,Z2765,Z3982⟩,⟨Z926,Z1855,(R u121 Z2939 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u37 (R u7 Z1971 7) 37),(R u121 Z3038 121)⟩,⟨(R u71 Z331 71),(R Z1206 u22 22),Z2382,Z3412⟩,⟨(R (R Z570 u28 28) u140 140),Z1421,(R u60 Z2649 60),Z3910⟩,⟨Z811,Z1650,Z2824,(R (R Z4010 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R (R Z2058 u102 102) u112 112),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨(R u71 Z366 71),Z1231,(R (R Z2460 u64 64) u176 176),Z3506⟩,⟨(R Z621 u5 5),(R (R u29 Z1471 29) u157 157),(R u60 Z2667 60),Z3945⟩,⟨Z879,(R Z1735 u33 33),Z2863,Z4033⟩⟩,⟨⟨Z159,(R Z1126 u94 94),Z2188,Z3260⟩,⟨Z451,Z1288,Z2548,Z3651⟩,⟨(R u7 Z725 7),Z1562,(R u37 Z2706 37),(R Z3967 u78 78)⟩,⟨Z906,Z1818,(R u57 Z2922 57),Z4071⟩⟩,⟨⟨Z190,(R u71 Z1167 71),(R u60 Z2231 60),Z3325⟩,⟨(R Z519 u3 3),(R (R Z1364 u28 28) u155 155),Z2610,Z3816⟩,⟨Z769,(R Z1600 u93 93),(R u126 Z2781 126),Z3988⟩,⟨(R Z940 u3 3),Z1868,(R u121 Z2943 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4141,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R Z3050 u124 124)⟩,⟨(R u7 Z335 7),Z1215,Z2388,Z3427⟩,⟨Z579,Z1426,Z2653,Z3920⟩,⟨(R u1 Z821 1),(R Z1655 u94 94),Z2833,(R Z4016 u22 22)⟩⟩,⟨⟨(R u65 Z71 65),Z1023,(R u57 Z2076 57),Z3231⟩,⟨(R u71 Z370 71),(R u57 (R u29 Z1242 29) 57),(R u57 Z2493 57),Z3545⟩,⟨(R (R Z675 u46 46) u142 142),(R u29 Z1503 29),Z2679,Z3950⟩,⟨(R Z889 u22 22),Z1754,(R (R Z2881 u64 64) u184 184),Z4039⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1132 7),(R Z2195 u171 171),(R u126 Z3292 126)⟩,⟨(R Z462 u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨(R u71 Z740 71),(R u29 Z1566 29),(R Z2722 u181 181),(R Z3972 u78 78)⟩,⟨Z910,(R Z1839 u164 164),(R u57 Z2926 57),Z4075⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R u71 Z1175 71),Z2241,Z3352⟩,⟨Z526,Z1378,(R Z2618 u179 179),Z3823⟩,⟨Z773,Z1608,(R u126 Z2788 126),Z3993⟩,⟨Z950,(R u37 Z1879 37),(R u60 (R u57 Z3000 57) 60),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4147 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1002,Z2022,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u7 Z342 7),Z1221,Z2401,Z3469⟩,⟨(R Z594 u74 74),Z1434,Z2657,Z3930⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1692 65) 101),Z2843,Z4022⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1070 u69 69) u93 93),(R u121 (R u106 Z2100 106) 121),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z392 1),(R u57 Z1250 57),(R Z2511 u33 33),Z3613⟩,⟨(R u7 Z707 7),Z1553,Z2686,Z3955⟩,⟨Z895,Z1773,Z2906,Z4044⟩⟩,⟨⟨Z180,(R u7 Z1145 7),Z2219,(R (R Z3315 u112 112) u124 124)⟩,⟨Z497,(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z2588 u122 122),Z3701⟩,⟨(R u71 Z749 71),Z1572,(R u101 Z2738 101),(R Z3976 u78 78)⟩,⟨Z917,(R Z1844 u164 164),(R u121 Z2935 121),Z4084⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1189,(R u106 Z2253 106),Z3375⟩,⟨Z538,Z1385,Z2641,Z3866⟩,⟨Z777,(R (R Z1627 u28 28) u160 160),(R u126 Z2797 126),(R Z3999 u22 22)⟩,⟨Z961,(R u101 Z1899 101),(R u57 Z3010 57),Z4117⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469536 ok2469536)
