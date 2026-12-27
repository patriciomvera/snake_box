import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2480170 : Store4 := (node (node (node (node (node (lf 155653) (lf 468418346611146760) (lf 132507192107185) (lf 155653)) (node (lf 3556974613) (lf 123709622509769) (lf 3252619) (lf 3556974613)) (node (lf 6644080675) (lf 9445746397715736690848) (lf 3309935) (lf 6644080675)) (node (lf 11879702699) (lf 128108608659625) (lf 11879702699) (lf 11879702699))) (node (node (lf 13221798021) (lf 7315628109) (lf 2056371) (lf 13221798021)) (node (lf 5838659603) (lf 16846119067) (lf 3326223) (lf 5838659603)) (node (lf 10773348927598900822020) (lf 59930162520133) (lf 125355600674856) (lf 10773348927598900822020)) (node (lf 1482805) (lf 16040960235) (lf 1482805) (lf 1482805))) (node (node (lf 900812294115631236) (lf 12396716465226405969936) (lf 2056427) (lf 900812294115631236)) (node (lf 7969822190145161560200) (lf 105181121531399715726917660) (lf 3178801) (lf 7969822190145161560200)) (node (lf 2751782947) (lf 61029808136231) (lf 138551887888456) (lf 2751782947)) (node (lf 1007677) (lf 15906726117) (lf 1007677) (lf 1007677))) (node (node (lf 11879587985) (lf 6174687300) (lf 140754468831452) (lf 11879587985)) (node (lf 1318945) (lf 15101321431) (lf 3342667) (lf 1318945)) (node (lf 101716168335497) (lf 7584161895) (lf 101716168335497) (lf 101716168335497)) (node (lf 112163609419908) (lf 16175194343) (lf 112163609419908) (lf 112163609419908)))) (node (node (node (lf 1335429) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 1335429)) (node (lf 83417800140907063963435012) (lf 119311374549144) (lf 3326211) (lf 83417800140907063963435012)) (node (lf 15235113123) (lf 7181475939) (lf 98966247473176) (lf 15235113123)) (node (lf 62125695639569) (lf 132506789388489) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 40134925950981) (lf 15906480325) (lf 2023655) (lf 40134925950981)) (node (lf 86871620378770) (lf 53332555816989) (lf 3277079) (lf 86871620378770)) (node (lf 15369281699) (lf 486445941139456068) (lf 125356405981236) (lf 15369281699)) (node (lf 3557064724) (lf 62129722712165) (lf 3557064724) (lf 3557064724))) (node (node (lf 13758603405) (lf 1728595) (lf 68727732019261) (lf 13758603405)) (node (lf 1286173) (lf 139103322218701) (lf 3350935) (lf 1286173)) (node (lf 127004935774371) (lf 495453140528185382) (lf 138553766936676) (lf 127004935774371)) (node (lf 8389107765) (lf 16175177957) (lf 8389107765) (lf 8389107765))) (node (node (lf 369309464572100627) (lf 6174572564) (lf 140754267521246) (lf 369309464572100627)) (node (lf 1297054836503805968) (lf 53332690051105) (lf 3277149) (lf 1297054836503805968)) (node (lf 8560118009301034107016) (lf 7584161893) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 179227241021511) (lf 1974385) (lf 179227241021511) (lf 179227241021511)))) (node (node (node (lf 1409359877) (lf 1925325) (lf 1007699) (lf 1409359877)) (node (lf 86321931657349) (lf 6376087579) (lf 3227913) (lf 86321931657349)) (node (lf 55528088969251) (lf 7181459491) (lf 125354526933016) (lf 55528088969251)) (node (lf 16174686383) (lf 1080992019110232232) (lf 16174686383) (lf 16174686383))) (node (node (lf 40134926082057) (lf 1712209) (lf 8389615723) (lf 40134926082057)) (node (lf 18143619751945) (lf 6510321741) (lf 3277083) (lf 18143619751945)) (node (lf 15369314469) (lf 1062977070778040516) (lf 1867876) (lf 15369314469)) (node (lf 99517749035156) (lf 62129722662989) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 11678236816) (lf 6107619411) (lf 68727664902204) (lf 11678236816)) (node (lf 720662262378037388) (lf 1135030266232520908) (lf 3260743) (lf 720662262378037388)) (node (lf 26940786663461) (lf 9076843046387410583718) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 16980484325) (lf 1613893) (lf 1613893))) (node (node (lf 1677893651) (lf 51682885648454) (lf 17249050849) (lf 1677893651)) (node (lf 123705863954585) (lf 53332622835744) (lf 3318163) (lf 123705863954585)) (node (lf 15771984035) (lf 7047258153) (lf 15771984035) (lf 15771984035)) (node (lf 15436677319) (lf 62129722499121) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 4630814725) (lf 6241787981) (lf 2023651) (lf 4630814725)) (node (lf 1237015) (lf 16846135515) (lf 3211535) (lf 1237015)) (node (lf 55528088969221) (lf 15772475619) (lf 138548935098396) (lf 55528088969221)) (node (lf 1080961229026295952) (lf 7315742763) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 9740205152083657170948) (lf 62128917192777) (lf 1007707) (lf 9740205152083657170948)) (node (lf 17593863929864) (lf 68725987057693) (lf 3309861) (lf 17593863929864)) (node (lf 15369412773) (lf 1062977070777794724) (lf 117661166649416) (lf 15369412773)) (node (lf 101716973658265) (lf 13429788191944845590604) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 3288604689) (lf 6241804357) (lf 1153060609606910172) (lf 3288604689)) (node (lf 990879889489035404) (lf 53332690034775) (lf 3195211) (lf 990879889489035404)) (node (lf 468396903785332744) (lf 62129454243941) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 6778560517) (lf 62129856929895) (lf 6778560517) (lf 6778560517))) (node (node (lf 15944596496389) (lf 8191327264458147414166) (lf 3162371) (lf 15944596496389)) (node (lf 123705863905425) (lf 9445746397716005191888) (lf 3162479) (lf 123705863905425)) (node (lf 96768433094796) (lf 62129453998121) (lf 96768433094796) (lf 96768433094796)) (node (lf 44535120437257) (lf 508966138500743216) (lf 44535120437257) (lf 44535120437257))))) (node (node (node (node (lf 286739) (lf 8560262142083443769540) (lf 132507192074417) (lf 286739)) (node (lf 1946329093) (lf 123709622509721) (lf 3260675) (lf 1946329093)) (node (lf 441375855776923683) (lf 9445746396616225063072) (lf 3252619) (lf 441375855776923683)) (node (lf 11745452199) (lf 132506789404873) (lf 11745452199) (lf 11745452199))) (node (node (lf 7231862348606289805445) (lf 14027432133) (lf 1859763) (lf 7231862348606289805445)) (node (lf 1252047977019793426) (lf 1810525) (lf 3277077) (lf 1252047977019793426)) (node (lf 11342749859) (lf 59930162520101) (lf 126455112319016) (lf 11342749859)) (node (lf 33538661720085) (lf 15906726059) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 1207006483456303108) (lf 132506252353741) (lf 2056411) (lf 1207006483456303108)) (node (lf 1269787) (lf 139103322218715) (lf 3309873) (lf 1269787)) (node (lf 6912548903) (lf 495453140528414790) (lf 125358687682646) (lf 6912548903)) (node (lf 8254890027) (lf 16980484331) (lf 8254890027) (lf 8254890027))) (node (node (lf 14027071633) (lf 6174687252) (lf 1153058960071049438) (lf 14027071633)) (node (lf 53328528777241) (lf 15101321375) (lf 3178833) (lf 53328528777241)) (node (lf 128105521225897) (lf 7047274569) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 16175194287) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335443) (lf 876635) (lf 9445818464106941382832) (lf 1335443)) (node (lf 86321931657363) (lf 123159866572952) (lf 3350935) (lf 86321931657363)) (node (lf 8338730055520019054755) (lf 6778806307) (lf 1245208) (lf 8338730055520019054755)) (node (lf 167129056083984) (lf 132506789388457) (lf 167129056083984) (lf 167129056083984))) (node (node (lf 22541666230281) (lf 13758931085) (lf 2023639) (lf 22541666230281)) (node (lf 117658348609682) (lf 8389369947) (lf 3326231) (lf 117658348609682)) (node (lf 125906229436579) (lf 486445941139456036) (lf 1638472) (lf 125906229436579)) (node (lf 32988905898004) (lf 68727060930667) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 2211856) (lf 712787) (lf 68727731888189) (lf 2211856)) (node (lf 18143888236565) (lf 123709890863261) (lf 3178821) (lf 18143888236565)) (node (lf 127005338443943) (lf 9076870068535266394310) (lf 138554572243056) (lf 127005338443943)) (node (lf 8389107741) (lf 139104396091597) (lf 8389107741) (lf 8389107741))) (node (node (lf 10403111059) (lf 1761367) (lf 140753999085790) (lf 10403111059)) (node (lf 1297089471455658000) (lf 53332555735073) (lf 3211615) (lf 1297089471455658000)) (node (lf 1400875) (lf 62129454227529) (lf 1400875) (lf 1400875)) (node (lf 179227241136199) (lf 62129856946257) (lf 179227241136199) (lf 179227241136199)))) (node (node (node (lf 2483101701) (lf 1925339) (lf 811091) (lf 2483101701)) (node (lf 99516339658901) (lf 4501428942933745877018) (lf 3326217) (lf 99516339658901)) (node (lf 55528894275619) (lf 15504023779) (lf 126454038577176) (lf 55528894275619)) (node (lf 11879653521) (lf 7449976939) (lf 11879653521) (lf 11879653521))) (node (node (lf 9740061028098951421956) (lf 53331750395977) (lf 8389615707) (lf 9740061028098951421956)) (node (lf 17593863946260) (lf 8389402717) (lf 3178785) (lf 17593863946260)) (node (lf 99517145063557) (lf 1062977070778040484) (lf 1884262) (lf 99517145063557)) (node (lf 101167217803412) (lf 68727060930637) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 2214731785) (lf 14698602707) (lf 68727664771132) (lf 2214731785)) (node (lf 990879889489084564) (lf 1008927827197264028) (lf 3293511) (lf 990879889489084564)) (node (lf 26940786663433) (lf 9076870068535266164902) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167980613) (lf 15906676941) (lf 5167980613) (lf 5167980613))) (node (node (lf 29139004465171) (lf 51682885648406) (lf 17248952545) (lf 29139004465171)) (node (lf 88521223381137) (lf 53332488618016) (lf 3195245) (lf 88521223381137)) (node (lf 128654538793122) (lf 57731139051561) (lf 128654538793122) (lf 128654538793122)) (node (lf 15436792007) (lf 508967238281003088) (lf 15436792007) (lf 15436792007)))) (node (node (node (lf 13221568645) (lf 7315529805) (lf 2023635) (lf 13221568645)) (node (lf 1677910035) (lf 14832853147) (lf 3244303) (lf 1677910035)) (node (lf 55528894275589) (lf 15504007331) (lf 1376296) (lf 55528894275589)) (node (lf 12148170915) (lf 7449960547) (lf 12148170915) (lf 12148170915))) (node (node (lf 110511187370117) (lf 53331750363153) (lf 2072827) (lf 110511187370117)) (node (lf 101715631349897) (lf 8389369933) (lf 3326245) (lf 101715631349897)) (node (lf 15369281669) (lf 1892455) (lf 125357748158536) (lf 15369281669)) (node (lf 12416516248) (lf 139104396091627) (lf 12416516248) (lf 12416516248))) (node (node (lf 5436088337) (lf 6241804309) (lf 140754468946156) (lf 5436088337)) (node (lf 10671579287) (lf 192420978090074) (lf 3244363) (lf 10671579287)) (node (lf 468400752277372936) (lf 7047274597) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 11953940561512800755716) (lf 201218144985194) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 1946361877) (lf 9076770979996205891734) (lf 3187075) (lf 1946361877)) (node (lf 1335331) (lf 8302034753247350751392) (lf 3211631) (lf 1335331)) (node (lf 129754184630436) (lf 7047028777) (lf 129754184630436) (lf 129754184630436)) (node (lf 468418346611163204) (lf 132507192107241) (lf 468418346611163204) (lf 468418346611163204))))) (node (node (node (node (lf 141839281831940) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 141839281831940)) (node (lf 3557007381) (lf 119311441666201) (lf 3285391) (lf 3557007381)) (node (lf 11208532131) (lf 1859683) (lf 3187075) (lf 11208532131)) (node (lf 16040452263) (lf 132506789404841) (lf 16040452263) (lf 16040452263))) (node (node (lf 1122313) (lf 14832771277) (lf 1728691) (lf 1122313)) (node (lf 118207768879251) (lf 6510321755) (lf 3211543) (lf 118207768879251)) (node (lf 99517145063587) (lf 55531981545509) (lf 1474612) (lf 99517145063587)) (node (lf 4026966052) (lf 9224444023324234498218) (lf 4026966052) (lf 4026966052))) (node (node (lf 10537279629) (lf 132506252353737) (lf 2072701) (lf 10537279629)) (node (lf 1270064574820999186) (lf 123709890977949) (lf 3178813) (lf 1270064574820999186)) (node (lf 6912532515) (lf 495453140528414758) (lf 138553498501216) (lf 6912532515)) (node (lf 67074236170266) (lf 139104396091621) (lf 67074236170266) (lf 67074236170266))) (node (node (lf 1204243) (lf 5503483924) (lf 140754267586798) (lf 1204243)) (node (lf 53328528777233) (lf 1843297) (lf 3211601) (lf 53328528777233)) (node (lf 8560118009301034123428) (lf 7047274537) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 56630687899719) (lf 16040943847) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 10872832132) (lf 181426532859980) (lf 9445818463007429755056) (lf 10872832132)) (node (lf 99516071190675) (lf 1794139) (lf 3178761) (lf 99516071190675)) (node (lf 1351717) (lf 7181492323) (lf 109961363914776) (lf 1351717)) (node (lf 167133284016144) (lf 128108474212521) (lf 167133284016144) (lf 167133284016144))) (node (node (lf 40133852274697) (lf 15906611405) (lf 16577781975) (lf 40133852274697)) (node (lf 1253401) (lf 6241869853) (lf 3195163) (lf 1253401)) (node (lf 12148088997) (lf 468429893160960036) (lf 1753174) (lf 12148088997)) (node (lf 101167217918116) (lf 68726792478821) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 1302673) (lf 745555) (lf 68726792364093) (lf 1302673)) (node (lf 51131384602653) (lf 139103322218653) (lf 3211591) (lf 51131384602653)) (node (lf 95668787273890) (lf 9076870068535266394278) (lf 95668787273890) (lf 95668787273890)) (node (lf 68723570810909) (lf 16980517101) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 12013723795) (lf 52232641470487) (lf 137455464202462) (lf 12013723795)) (node (lf 88521357631641) (lf 53332622934096) (lf 3244383) (lf 88521357631641)) (node (lf 7181000739) (lf 62129454227497) (lf 7181000739) (lf 7181000739)) (node (lf 127008023060679) (lf 62129856946225) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 4630585349) (lf 15705260236) (lf 8188084306) (lf 4630585349)) (node (lf 99516071190661) (lf 14967087323) (lf 3326221) (lf 99516071190661)) (node (lf 29139809902597) (lf 15772459235) (lf 131951596797976) (lf 29139809902597)) (node (lf 16174686377) (lf 7315742819) (lf 16174686377) (lf 16174686377))) (node (node (lf 9740205143287027277828) (lf 62127843418185) (lf 1024123) (lf 9740205143287027277828)) (node (lf 13745371906056) (lf 6510321693) (lf 3244321) (lf 13745371906056)) (node (lf 125905424130181) (lf 1044961022799544484) (lf 1966192) (lf 125905424130181)) (node (lf 319511) (lf 68726792429645) (lf 319511) (lf 319511))) (node (node (lf 3288473609) (lf 14430134419) (lf 563017030879117372) (lf 3288473609)) (node (lf 990879889489084556) (lf 1135028616763637916) (lf 3342663) (lf 990879889489084556)) (node (lf 26940786647049) (lf 9076870067985174806694) (lf 26940786647049) (lf 26940786647049)) (node (lf 6778593349) (lf 16980484301) (lf 6778593349) (lf 6778593349))) (node (node (lf 1946329107) (lf 47834259308566) (lf 141304224686305) (lf 1946329107)) (node (lf 123705863938201) (lf 141302345490653) (lf 3309933) (lf 123705863938201)) (node (lf 15906201741) (lf 7584161865) (lf 15906201741) (lf 15906201741)) (node (lf 1646665) (lf 508967238281003056) (lf 1646665) (lf 1646665)))) (node (node (node (lf 13221601413) (lf 6241755205) (lf 2023603) (lf 13221601413)) (node (lf 47830433718291) (lf 14967070875) (lf 3260687) (lf 47830433718291)) (node (lf 10773132748219717271556) (lf 15772442787) (lf 109962437656616) (lf 10773132748219717271556)) (node (lf 12148170899) (lf 7449960491) (lf 12148170899) (lf 12148170899))) (node (node (lf 110512261111941) (lf 62128917192721) (lf 16980599019) (lf 110512261111941)) (node (lf 7969714099905612644488) (lf 8389369885) (lf 3309863) (lf 7969714099905612644488)) (node (lf 125906229436549) (lf 61029808365639) (lf 126457259802696) (lf 125906229436549)) (node (lf 499755) (lf 16175177963) (lf 499755) (lf 499755))) (node (node (lf 5436219409) (lf 5570600981) (lf 140754468946140) (lf 5436219409)) (node (lf 14966579355) (lf 192420910940246) (lf 3260747) (lf 14966579355)) (node (lf 468400752277356552) (lf 57731273498697) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 112713432342661) (lf 201218077835366) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 29138736029701) (lf 9076798002144061472918) (lf 3195139) (lf 29138736029701)) (node (lf 2617548835) (lf 9445746397716005191840) (lf 3244399) (lf 2617548835)) (node (lf 129753781928076) (lf 132506789404901) (lf 129753781928076) (lf 129753781928076)) (node (lf 468414498119122952) (lf 141303419363565) (lf 468414498119122952) (lf 468414498119122952))))) (node (node (node (node (lf 1204357) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 1204357)) (node (lf 3556941829) (lf 123709622395033) (lf 3293443) (lf 3556941829)) (node (lf 11476983971) (lf 6913040483) (lf 3219847) (lf 11476983971)) (node (lf 1450033) (lf 128108608430249) (lf 1450033) (lf 1450033))) (node (node (lf 22541666164741) (lf 14832738501) (lf 1126035161941164210) (lf 22541666164741)) (node (lf 118208171548823) (lf 68725987057755) (lf 3227927) (lf 118208171548823)) (node (lf 12148056227) (lf 59930162274341) (lf 109963242962996) (lf 12148056227)) (node (lf 4026966036) (lf 1941613) (lf 4026966036) (lf 4026966036))) (node (node (lf 10537246853) (lf 1080987069898653840) (lf 68727732019293) (lf 10537246853)) (node (lf 119857371898002) (lf 139103053766813) (lf 3277117) (lf 119857371898002)) (node (lf 1324114368224616482) (lf 468430992672604198) (lf 131956697071716) (lf 1324114368224616482)) (node (lf 4094074909) (lf 132507057823949) (lf 4094074909) (lf 4094074909))) (node (node (lf 1543675923) (lf 50583038361620) (lf 140754267586782) (lf 1543675923)) (node (lf 53328528744465) (lf 53332690051153) (lf 3342673) (lf 53328528744465)) (node (lf 8560081976655523119240) (lf 57731273269289) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 179226167279687) (lf 16040911023) (lf 179226167279687) (lf 179226167279687)))) (node (node (node (lf 1089541) (lf 1794253) (lf 1007715) (lf 1089541)) (node (lf 99516339626131) (lf 6376104027) (lf 3211529) (lf 99516339626131)) (node (lf 29139809902627) (lf 6913024035) (lf 123155503644696) (lf 29139809902627)) (node (lf 11879702697) (lf 132506789159081) (lf 11879702697) (lf 11879702697))) (node (node (lf 40134926016521) (lf 15906480269) (lf 2056315) (lf 40134926016521)) (node (lf 18143619768329) (lf 68725718605853) (lf 3244315) (lf 18143619768329)) (node (lf 11342749829) (lf 486445941139210276) (lf 1835104) (lf 11342749829)) (node (lf 101167217918100) (lf 68727060930661) (lf 101167217918100) (lf 101167217918100))) (node (node (lf 1433759) (lf 679955) (lf 68727664902236) (lf 1433759)) (node (lf 121506572181645) (lf 139103053652125) (lf 3227975) (lf 121506572181645)) (node (lf 1384489) (lf 8781695141208057757862) (lf 1384489) (lf 1384489)) (node (lf 1423205656064065564) (lf 16175177933) (lf 1423205656064065564) (lf 1423205656064065564))) (node (node (lf 1220629) (lf 52232641372183) (lf 17249050865) (lf 1220629)) (node (lf 123705863954589) (lf 53332622934048) (lf 3277151) (lf 123705863954589)) (node (lf 163834346430498) (lf 7047258185) (lf 163834346430498) (lf 163834346430498)) (node (lf 14362935495) (lf 62129856716849) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 2483200005) (lf 5436448837) (lf 2056439) (lf 2483200005)) (node (lf 99516339626117) (lf 14832853203) (lf 3162383) (lf 99516339626117)) (node (lf 55528894308389) (lf 15369789603) (lf 1277980) (lf 55528894308389)) (node (lf 16174686353) (lf 8255283307) (lf 16174686353) (lf 16174686353))) (node (node (lf 9740205152083120300036) (lf 62128917192781) (lf 1007723) (lf 9740205152083120300036)) (node (lf 17593863946248) (lf 53332555702301) (lf 3178789) (lf 17593863946248)) (node (lf 12148056197) (lf 1062975421309026468) (lf 2064508) (lf 12148056197)) (node (lf 311318) (lf 13429734148749317144652) (lf 311318) (lf 311318))) (node (node (lf 5435957257) (lf 14698569875) (lf 68726725247036) (lf 5435957257)) (node (lf 990878240020267148) (lf 1826911) (lf 3162443) (lf 990878240020267148)) (node (lf 468400752277372964) (lf 1908841) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 6778626117) (lf 1957999) (lf 6778626117) (lf 6778626117))) (node (node (lf 3556941843) (lf 9076798002144061571270) (lf 141304157569248) (lf 3556941843)) (node (lf 123705863938193) (lf 141302345474257) (lf 3342701) (lf 123705863938193)) (node (lf 15906152589) (lf 7584161833) (lf 15906152589) (lf 15906152589)) (node (lf 40136939708425) (lf 508967238012370992) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 13221666949) (lf 7315497029) (lf 2056419) (lf 13221666949)) (node (lf 5838675991) (lf 14698569883) (lf 3293455) (lf 5838675991)) (node (lf 10773348921001831055364) (lf 1876069) (lf 117659019165736) (lf 10773348921001831055364)) (node (lf 98968060313746) (lf 7181459499) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 110512261243017) (lf 12396644407632368042000) (lf 16980599003) (lf 110512261243017)) (node (lf 7969822190145161576596) (lf 68725718491165) (lf 3309867) (lf 7969822190145161576596)) (node (lf 1368103) (lf 56631493189671) (lf 131954818023496) (lf 1368103)) (node (lf 499739) (lf 139104127639781) (lf 499739) (lf 499739))) (node (node (lf 2951695242168969035784) (lf 6241689621) (lf 139105000063196) (lf 2951695242168969035784)) (node (lf 14966579351) (lf 15101321435) (lf 3293515) (lf 14966579351)) (node (lf 101716705222823) (lf 57731273498665) (lf 101716705222823) (lf 101716705222823)) (node (lf 125907571875973) (lf 16175194347) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 1677893637) (lf 9076798001593970114710) (lf 3227907) (lf 1677893637)) (node (lf 2885984291) (lf 9445746397716005126304) (lf 3285391) (lf 2885984291)) (node (lf 129754184581260) (lf 128108608659657) (lf 129754184581260) (lf 129754184581260)) (node (lf 468418346611163144) (lf 132507192107217) (lf 468418346611163144) (lf 468418346611163144))))))
set_option maxRecDepth 524288 in
private def p2480170 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5de10e82c08027055c009815a800318940bb8000873b0a941774399861e0d1a0bbc07b00de10ec22f8517064a05dc06c4325837606ca000c625000213e42384001800211c2175c219042e09a207fc3d10a8d000e2ef847b0912132c1a981da80030684313804f093200042088437043a1362000c49d09de126424b84cb098a0ddc192800106ee0c94256804f0006104c12582dd03a6136407f8027016a02e407180c50c420e641ce83f305d606d4306826881ff12b4027847d02da03fc2d681db0ae503fe06280ff0282040a0e9c23705620bb2001c4ad009e167420a821d018a13641cf86208003000c00081d2843b098c10e82648583121427482c08c4b189404085248c4b10ec31285248c4f11bc29a46258352045c298861f87a2117a0e9c377009e1264243841b08fa133c01885a3047208040ff824f013a074c0f5861f0829188e126828f04c50c96027832481ff03fc310c1cf0389106e24b8499099611f4127826304ca08740ed40eb883603aa30fc30d09b1186e088830b04ba1052192c3250c2e186c2d843258222046423e824f082a0c94132461d8c2e0cbc30dc1d709b118661d884da8c2f0ea4184832a809f09341528262809b013c02681988c2b092c2ce45c587620fe22cec07b0b89141e15282b10bbd141624384cf03d1140e0a1835f060e0d1a27fc09f04e60ba413144f98056039c05c44f3804e0562034c24f013601a2278c24f04c5137e1ea83c3042913260ce808f035d12fe11b856882df0e7400284bf02dd118606c80d5011e031a21fc45d08c210f421f83d504290586018859c81b712840f540ab866a0ccc11481e080d7036c03580aa817f04fc0db8099017a058405f4419861210521a9c30b08290d3e1a7841906a5047e2f48481096e136c1da811e803f007c0f044898992122225dc4c9097512ae26484aa892b132424a44938992124a106c4f10419012e278804a800b13c400244d389e2134a241c4ff0905129e28184a6899f140c26744d98a0e136223ec50708f9127e28384f2892f141424b449b8a0a13e2106c4df0419012e24f804a892f125c02544878936012a002c4870009120e24180048913122400243bb86b60eea2c5c19b0b1516160cd85848c270c1c1a246118baa114a307c42d03da0d2a139c24b013e09ca103c1ed040d127624e804a8c1b00640ac460b849e1052304c09f036d11f623e80048c0f07240d2460582860562301c17102f5160e159844e8aa310d40e4845089c3075419744af886a11fe159845288f3001408f84790a0a12da080c5510192072421a81a70b06096c0808414832f065c0c880508203173c03b808703920694080800508fe140c25784890992138421a82ab057608341cf80c5038918060b8810a818300fc06045ff839215622fec24b049e028a2fdc25d04c117e618b83368837106c02544b3809603a420dc4970a0a12ca19cc3c902620ce213ec1d10b7109e613c841b04f917de03785aa893b13fc24e45f5847a06241fb42d581920b522f9c3df077a102212ec41304ba0cb22a8c5170a7b07342a845238546160a14bc297052a09da235c46b06f60d8c291446b8a7a1472234c0850b85105e235841708d117c622985ef882209822f6c24b04e917ae10982d084a3094416c82708bd3141423c80048b3f0acc2c144918a0612420d1c457089e068c2cf45e78566179621a844e8bc710a418d84268bc310d415cc2b908a5177e270820c8bbb0e9c22f423b847607fa2c1c1c90b05176e04080b8840f00fc10345d9861a0c3c2aa45d78566098a2eac41104c5174e04d85568ba3045c0d445cf8392069a2dbc1d50b6d173611c82008317062c2a7c54f0095172e07182f28933126402545c9860e0d0a06ec0dd018d171e04981ba8b8b0ad413145c38496098a2e0c139036116fe11583368b7b0df419945ad80f616b22ddc23905e5136e26d820c8b73092c13045b7860e0ca2174c2e9016516d60ea836b065d16ce15a85ae8b630cb420982648b5f075413445ad81c616a22d5c1d104d116a601880b88b4f0e0419941c7838e154226ec08103511216106848509b91696024817e8b4700c405a45a183be0cd22cfc40f065516761bc823903fd16461af814302ad163e0a1836702b10e6e1cd845b044e164226bc3af08a111ee23d84d704190f2e20a825906510eee183832a8737118422e83bb0796163a1c9c39307360ca22cdc24b04e507f60fe805703f5166604081a68b2f07b413f4595862e0cca26cc4d90419164e15982688b2310f42c7c43f0429163618983308b17049c0d845898272161e1e883328b0b049c0d64169825a06540b444d189fe13422c1c43508a51606183835b065915fe09281ac8afb066c0d6457b879a116a2bcc24b04c912b628384ac8aef067404681ae8aeb065429a4573856a09a22b8c42108bd15be0dc852488e311c4297456d8372146a2b5c3d90ad3012c10684990a0e13622b3c43b08b5159618983810699158e06d806b015115860a183448abf0af4229453d86ca14f2201c187080610040ab810d066515760258037092e141424644a189aa122e025848b0941156e1e481390665156608b81a48aaf0014025847d0a0e1262240c005090211fa2aac005041a11fc28184da8aa710d42284551810a069a2a7c4970a0a13022a6c1d504c10ade11b82b705e5) (ReplayFast.packedGroup 6 0xafe1d982bf08ad1a2607182ee8d0f01dc0d34001829e0002248c49100691a1604a81b2829b0c2c0814107820e0532341c0350922121a340c2b303aa17c233fc11702b119f603381b68137026c0db467b859e0b1c10a467986da04640ec857089cb01dc23e423f88fa139411f43d387820f4c10a4571875e0cba11dc571036100be017823a8bd708442f54677871a07822a3c0810a1e151c0d4467580fe1912339c07109e1187630e8663065619c6037810d036519be1b7866d83aa197a280c04b0a0119ae08a810f0901180e1b483f680d301c403445138826144a2f0c1cb0bc1131621984c48b6f0f04301435d86ba16da2dec3130b7911ce0ce84728c0704a43014635849a093c24484d50bbe079c31a4625813e1892334c1430c11151e08985468b6701ec2d94667863605241a64191832209d22bfc19b0afd18de04b800c86b30c1c1ac832a8baf06740064345860e0d641a2439b878a0e6c22d841f066d11fe15985d70cc610442d5847e8b7f110c2158636845f08bc2df457d825615f2332c3bd0c05198e2ea844e8cc310c41d684508cbf099420983288a8f0c9c2a3824d04c9197615182f285130c24144463d855e18f232dc1cd034901ce03981a68cb3044c2404657887611bc22e446186fa118232ac05500ae0fe2329c1e504e11156130841108a9194624284ef05b90b6e27582da8aaf05042ab40df81be02a2327c3ad02221552325c09f03ca17b2324c0b50c7f01c403f847c836b06d405b463d8866114a319c45308a2088415384da8c5f0b642b441ab821a06aa30ec40f089d186611c82f08be707941a4402180420cc22d1c24b04e1167e1d4861884f3026413c456b8632109a25fc23d097d008601081e086f308e41bc83f68abf02042e84515878a116c1cd841f0661144e125824f068e144623e84cd03cd143e08d81a880f3009c03c80b8830b06140a6450d8652104c1304509862e156a262c2ab08a512b609c81b288e7023c0d8441b87f20fd412bc23d046e15aa061c257033a109a000c0c30002106c27a850906ee14541bd850d06ae0d9428983710a22167c2878245039210d41e484ad08e611fc287441b81860dc41bd836506ee106a256c3e108091186189855a883714c429585330a6a0f2409c8638876f093c13240c38002030c1db81010a110ede06184f50001030e061850a872b0e5420a4311886a072c2af425386120ca20c8c413068d054e2f486328187000421a83b702a6094c0c88453039614d428b86490a620eb41da8311051a0934130826303aa01bc29580d901a60124061821505260b5c256852f05b214b421583df0882118a188c4db0ad21874015826901720c9c02c815c8323000415d82ab05660af40a98253076e14d428b852f032201bc038807f04be18f41928531021a0eb4196828989b60c2c2404253886a0ebc298825308a6072c324851684a70ebc20d4243898a145a0a9c001086a0edc228844f03960acc15582bb0a2e14bc18881530a6a064612183bd032208c4122852b006208040e881d50a6204e418a833683230bfc2f981910c5d090e23082ff05fa08c41228243051214ac10a842b0062168c0ff82530132078c13f446185be0b8c10a804908c1054e21a8451089e0aec15583110566072c31f8152836b06d40ad43b7876e142a322c1d9023216c21dbc001076e13d2310c4350756114227ac4590b32149222cc1c90a490ede00084590c4108361db820d09e9190e0c6815a8c4310d429a86210c86114a310c5350396145c322844d0c9214c41d683b50c421902314c05901711886325807100fe188401580e705e60174314815d09120c9c2ef864d849a0982310c64b00fe01c4310464b809e170c27c85af09b21394275824105ba0bb2324c139064a01bc04780970b56191e18b800c8c8b14d421a844f0c870acc320c4730a5d0c46037807100fe097c188863d82720c9222cc001086a116426b845308370af429886410a2d0c46298839f0c85054e21a844f055605b431e815282db0aec1d9844e82a702e401580270b5205b410684d908f6140426684e5099608fc0ed83f307f209942bc81530826079c1a383dc82db02e401585a908360c440b6849709c608fc1fc815502a6040a20dc0b90056009c2d4841a8c7f18fc0c480ea8c7b10d41d7844f05660aac15d839f0c7a01c403f825f0c870ca41848554873f0c2c1cf44598396145c22c864182721316192808f012e1314006463f87f2016c07545ab874e11342d5833688b3072c21a8531075e113c15582bb08b20c940868137024e0cac30b85b5065e003420981d900ca000a22cc517011e025c22c800c8c7b16a405c802b0c7a055430b85688c7b0fe411f863b892e138a31cc31306fe0cca000c0010a3518de12984268b2f10b42cb463587b20d0a000c0010a6d1306260818c8c6712dc0904631884206c2317c2e305be014402284608c5b104421b8439043a177a315c047004518a60ae80fd02b5189607180b28c43122c24384810616044430d832d086e10e40eb85de8c3b01c403f861b0901183630b861d076213622d2c4fb07b9151e1d883a9064e177c244824f09d301c413244598336049c22c44c5833611660dd81ac8003000421f43cd878a116207fc3cd01fd12b612282fe873f044419540018002142a072c0e505e50b0609385a50429)) (q (ReplayFast.packedGroup 6 0x14ca1c8c42d0a650e061c08532870f0e1c299437f86fe14ca1c1c3830a650d561aa8532869f0d3c299435186a214ca1a5c34b0a650df61f0853286330c642994313862614ca0f9c33b03e507c619d81f0864f0df429942e986760e42153c2ab0a890a6e0ab805502b1096e018860484ab07a4269814680fb01f4287422184e6027c174403b807604540d2403b886a181c228810f0075085e04086c70b31068e15983af03460acc0ed41f98cb2136a04ac0950361076e1d7866282bb10cc153844e811301ec05c8573011207e402b8015042e076c24b84ca81d310ac2324089856a172a01dc5cf08a60884361825b0729006e00d85e70a6d006e1d3853705660eac01d837b003614c4044850b0d0219d42248673095d022615980c9015a022200dc3ab0a4a0b94264813908e603a404985c10b16108c006833704aa006c023829b042617ac36b40e9829e06ea01dc3ab0a4a14dc0a7852b00760ebc298813908e603a423f832481d304e423980930c5602c62c5800c807714ac1d383ab0a4a14dc29a80b1075a03a41da803a81d30dc429b82b303b204642fd85b0816314c409c838902ba153a01dc5350a560eac2928537056602c405680930a9e14c41b8803b070614cc1a6814301d20444193851304c103a60a1859102b20f6c02a849109f900ee29b83ab0a4a14ac049854f0a620dc417283a7007602b415980c90b4e0034032864f064e166c07481570b2204fc0a08533069e15540f181ed04a214b2074c1870b36101c11882f300b2155c0748159092212d22d3c3ab0a4a024c2c5403b812600ec09b869d01da0a6a2a7c3890ba902c629a852b075614941d38537029e142c058853102720e24192815d88e6165431b40b185660dc4339864f064e169c2a7818d02ba02c431d824081630bb417980b1009e170c32845a781ce00ac179805d02b911fe037847f062e18da257c4e706c70754327402986f6050c0f2836304a20c3c18681b7014200a2053c0a701790eae29b84af08b219240868115021e10d42d3845107660eac361c6870d95169e2d38533086a173c22986c304b610522d3c5310a6a0f242de44af822e192214ec53708b212ba12ac1b1033a066c006804702fe05f40c0817284670c4c2d3409d86120c1c04e40dd853a03720ffc1890939029612a80a504f500a60178569093208cc23e802903fd028e05181b68db706240ad44c9895a025c26446c1886a1052324c4590349141604f824b04ea06dc0a081430a0a07a4015864909991ae61b386b88b370f5c1f0834d0a651326264857d001915c60c4856889470f64360438586d215c213bc385085209da1f6c3ed0b2109c6125859b04e2028425146d98a0a09c22b5c1d506de16c403b8087056215aa36bc0d701da031a358c43b08bd0d8e0f28363068d140628083da87830f0435846d582620efa369c3150429196608d86588d93058c2ca42b185620a9412f86c88da304540d446cf88de15ea04ec28909b6027426781e90bd905de21b843902ed1ad615886b48d9b0b5c32946c3898a103c183830d08a61b0c22846c583621b140d74545849a098a28cc51905961512365c4c50aa91a2e15d868a8d930a24196464f8c9a0a24196864f06511b1e1b781d50cda1134134469d808e04dc34e401d84560072010c021066505a60dc838f02d11936155864c82d300fc0b446c5825a06ea361c2bb04191b0618683428d7f09bc28146a586c60d6c29d454d876a0ca21b5c3af0a9a0aec1b5463587021afa272c24b0c69138604384e486bf0dbc2704207870e081a1a6c35f0d49081e142820683070e041a640ff863e03fa083c183020d1afe189858684cf104c13346bd86ee056a208c1d10d7905de20881768d7b0a8c2dc44e78576139a1b5c1d506d6197c35dc32900e201fc14446b98062056a329c24b0ca5165609585948cf7006413440cf819e0b1c33d84df02e205f200ec01d03c11aae35582688bab1704211855a89cf0ed4227417782ee1752175c3730ad500de13482f30172015c17581f9048200dc24984e68d6f093412780c48d6b075c13446b3856208dc17946b1862a0cca357c5ed099a07a2356c1230292059a1dfc315077d04ce0dc81328d5701bc0d945c986b61722354c36f0ad515fe043850e8aef15bc29281338afe15dc099800c876f01dc1db44f180ee13c2353c1d10076008a044c373011109e60a18365069206dc0f182788d4b050c30942d182320b42351c013006918ae01d862a8b130dfc18985888d0b0c4429b45af826e0032251c68503d102260ea856b0b5e09840888119049e120c2518088830b075c2dc8221065d04161a8834b020a0612350c0590d410b460ec832c8537011c06c80d100460a6c16846978d2e06c2315c1df027618aa350c05d05e11a7e03986928d3b065c0bf469b867a105234cc3c507120cca34bc12b027a003234ac5e10a6d02360468095001911a615a84688d2719ac0d244d389a612f22b5c1d50bf616ba21ec43d0ad50b4611382d08c57024431545878262161a22cc1a108b214da1dfc3bf066d1a460f581fa8d1f0f1422d434d862604c419a427787c20d3206fc0df04ed1a361d383328a97034406c829b018d08be00e822f03c103fe07f83c90a950866177821905e1039611e80e48d0b122426a413382661a1225cc00509720472345c3b308ad) (ReplayFast.packedGroup 6 0x13fc1a3830d061e103c182814306ca0d3401380ad0016069c0d2867d002219ac23e84a5014600a431981a5021a023429a85370d3214aa046c3590135002e27f8347081e0c1401380ff0a6e149421d83d108be0a8c046800b033604ac2fc85f70d2d02360468121033a1702090c43b08b6053c006813d06660cdc23781df05d103fe22280ab8572006a04dc37902b60fd41fb805704360f341dc849f091d009e0a183650a1619a4055834901360d1c18784f309f2079c12d803109fe0c7c01381210b9a006425d40ab8a1602ac07f84ff063e050c1b2809b068e0d24187802786ca050c279817703ce133426a847d0916009c008862882ef050c1b2825b0582048602c85a9002217a425b8081024103fe0a18365036e0d1c13b8177081e0c3c18680310d72096c27780b901d612ec00c8201046a0fc42b482af089d02ae07f83650a16050c13b83e909fe053c0bb834703ea096c18282e9021a12ec00780aa82ef0d940a18277069212840f340ff8a6e13fc21d817701fe0d4434740ff89fe142c0a7853f05d2096c1a3810d060a03fc199417789fe050c1b2853506a20f140bb8389048a101416482c3081a1b4c20144f9899a135423e848b002213e227fc34d0a6113ce35c80130a2113be00885d2878f021c3224221878e0882273c64109c30b8420b44d1874e04e419b44c983ae17bc273436d813e18fc357429782860db414b8277075e0e7c2e94393842a0b2428c437386e6075433a839304c113061a483d708c912ee0a18561036e0c3c2e944b987320fd2229c30703aa075c272428f85e60a3c178443f854a0982218c261049e09342aa42ad849a0ab4130422381de088a20dc4a5014500ce32a80328813151c040866e87d70b6413842db85b60d8420d43e18c5e1b621e9c4f108fa138433d81a8879b1a8c35e43998652094c18383dc8727104c12783678a9a193a008c011002e056202ec3f500ba0fca1acc18909310d1e1b28560843f087c10d820080bb01740c542bf839a0afc0e6863d0d3e188426d431b870e0c6a0c8c19104a20d1c05085d885b71a840c541f9875a0ed40fc421d843a188c26c82da81f30d6c30940f181f203c4028422f856608ba18dc31b02920832060c28701810d5e12284048687016c25982ee8037006c28b433f882a02841444135826a143a02dc05b05dd0b0624b84c080b7016c17642a7813e121c2e984cf0731099e04181d904ce0b42150c1d70aa90a7e2ab8158852f0464279427780561b6a13ac24501ea0a1c18141fd86d20ebc32f41e583ca0c1c0ea834306ba07f40fd839307d61402117c687098a114c2f884570862087c0fc81a4844703dc02842218662088c202410985be0422107c31307ca08bc19b41ad872207b414b4183832e10220bbc43b079905c61c78366824f13442774109872a1322067c171078605ea04ec08f012e0034093819b013a171c0d640c9853e0a84213409d811e025c006809d074e0324067853102120ebc28985368213023c04b800d0336049c2ba85350cca0b040bd81090b7d0326296809d074e024c285808f012e0034064806f019e14c412585c304ca0c8420a822102ed033e09382770b2a17e41078676813b024c285808f012e00340cd806f019e14dc21a809d0a620c5c13b85bf0a5a15e413a81d1030509de2be83d304ee16540b185b684eb092c04f841504ea0cfc0db42778afa0f4c36482c0813b14dc13b8435029e03ec0d0836907c209dc1b4853701f6068418d8149086a053c153865f0cda139c0ec852b070e0834296809d0c1612e419542778a6e14d41ac8531086a053c07d81a104ee0d5c1f0c3070776197c305801909710d661c5850886af0d5c1ad85090a61033e049850b011e025c006819b024e01bc0d080cf087e053c07d843b08e2189c30f85310cde0da42958359070e0c6c0a483e1041a092427f852c86b3197c0eb81d9060e0d642728415023a12ec3164513824e033c358450385ba13ae27684eb099e13640f384a289970acc308447785fa018c17c4367848a1032044c0e301110ce61d784ca82ef10d40bb425b86ce096a052c28501490b961c5833885170b9414542d385ca0b4a23ac2e508ed091e172824686030c0429742fb85f614ba17fc2ff0a5d0bf617e852e85f30be42974303860614ba07cc0f90a5d03be077852e81e303c429742c5858a14ba161c2c30a5d0a0e141852e85030a042974287850e14ba17bc2f70a5d0916122852e85c70b8c29742df85be14ba170c2e10a5d0bd617a852e85970b2c29742c9859214ba07ac0f50a5d03de07b852e859b0b34297435188ea14ba106c39103da0d420fcc1f9041907de2c0858f03ee140a0c9c1170cb500ee0e4803a831f064c0c7805084ef0c6c0a482768a1f0e342d044d3839a132e15e8456812b04dc04a40a583da0292264c37d08c512d61db8087051101560a185910cfe015434144af8566115a1ccc1e70731037e06f827a846708cc299427784ee14ca248c6670a6511fe31a853288d71ab42994105820a14ca230c5890a6510f621e8532889315942994183830614ca103c2070a6510ce2cb8532885b118429944298c1e14ca203c58d0a650f9e2de853287cb18e4299433b867611aa1f0c5e30a65052e0a585328293052429941ed83da14ca1edc3e70a650eae1f2853286370c6c29943958852))) (q (q (ReplayFast.packedGroup 6 0x8bc01080110c8214d2010c0110a6a00841ca837d08c900860438011003614dc29a81a1083e02ac0ae8193019a02d40fa85590a620c9c0a98331004201bc11580d88327004400d80870a6e02140a981930a61054e29a81ab07cd02ae217801b015614da043c0110a6a15641e48530803714d423785590a620c9c28a4011834e021400881530a6e070c10381a48023069c03b808706ee006c008848909aa069408681170a62056c1e8831307ca0a8c19b852b03a208e42dc8690803714dc15f801a840f045c0ad853084070e9c098833284030e8c0bf408b827a022a02ac5250afe01520ffc04902fd073604b808f0019022e0b8821480e70244045800c80970734330865b032601cc089804a83bf0bf423b81d381de01420e7c0f703320bfa0e4c2e10d9a14b20e3c3bd03050346068851681ab035428b40d781ae145a077c0ef0a2d03de07b851683870b3428b41b58596145a0ccc2c50a2d03b60768516808b011428b4047808e145a048c0910a2d025e04b851681e703cc28b408b8116145a047c08f0a2d024e0498516827b0b3c28b40eb827a03aa02ac11700a9048e20984e4804f048c0134195857613220c8c3750b990636126843e8313109434b40a5872202920c0c26b03dd05de111851680c305fc0268181033205cc03082110426152c16940d981b2145a069c0d30a2d041e08383a482e30b1c28b40498092145a0b6c07b04d1000e0ea81d703b2000a0b0c2c3059208520aec5250a4614da07ac01b0a3502d607a851680fb06a403e84090a8e044c0ae85d30aba02d20aec0e70caa176a0adc43b0c3d056627e848707ba17d20aac39102a9033e25783af045d009e067815f004d055e1b485b50ce219b20aac31b014a00320a9c687098a1a2c310869309b5050e1f58554827b036c0b084b282770744103412b886e1062094c40f08720a8419641218c3605040e1814c822b111422e845b05860f0c1c9410f85b20e7207fc19502e103a61ad83070795032e00583ed077502be1b8836280eb093c03a8262813b04e41e883368137076422940798c2e0cbc2d8832d07620ac4185843080a70c4404e85168097047c2694027863a1802009c079004e006c21d83650286012c0568053036e002c1eb809b05ae105c2368627085614b413686b30025026e03c802700360d940a1804b015a014c005834305e20a8c15282570cae14d203cc04b015a050c01381b70016178415a81c700b614dc292843b00de0f5c367853507b201e416b846d083a10ac2e0852d0d7e14c203cc2b505de0bb40e980cb097e043c21c829280b7170c02782630bfa12a4253849d09da0b7402d401387b2050c0db807904a206442b8801280f30f6419e826f082a0bc421c84be8097012c28540538966014c02c815a80970d940a18027036e002c1eb8079082e0b5c057814305e2086407f809b0096125c26184e3048200c43214079804e050c0db809f00f2002c1eb80e905ae14b4215846d0876006a074c027028601e41b281b7001603a400d40ff80561a840da40af8016050c1b280e101ce02bc025815b098606341f782ed05460002074c1430c4e0f6413b848b013602bc0ad83ef0a0e0bb204dc14304ee0bc430c83ef00260a9a03cc027028606dc00583d706ca17842858537013e038c21d852d00f203a431380e302860f6413b82b7054e15a411c828e804f009c01dc03b0a6e015e21d8056807711c429b4027828606dc005814f0622009c04d803b0a1606ec28b8525052e02742568530813710d404d8534804f002c21a8027015a0c440a181b706ca145c049809b0a6a0f640b6810f01fe1052087c24d0bfa12ac2ef40ff87ae0c1c19e8531027217042c58473083a108400684c108da011c17a80dd01ad026e1eb864109ce105c29682d704961a6c2d1402780761492008c10f0349002e013800b00220a0c170827880af159c22e82c309bd004604d83650286015c0ad852d02b20d1c0db830f0142004202bc025069a015c0f9800b004e14b407f85370a6214ac1e8843b050e116c22f82a305ee09f410240ff82860d942f9405786ca050c04d81b7068e0c3c005852d0be6028402b815902b600460c484870902004400c857880af03fc1fa83f700260ecc02b823e81ff06242438481002200542bc409b89fe14d4296800b004e03fc143809a81ff0d940a185f30a55026e296809b03e6002c1228389040607440a1836504960d1c13280110cfa098432682bb0bb10336291851704ea14aa04dc5370a6a002c046c351005310ec2bd400b801613fc1a3830d061e104c2078365028606dc1a48027015a00a408681290276055c04d81ff09520234051806500190236050826f019900a6014800b09fe0d1c186830f0826103c1828365028606dc1a4834d004e02b429a80ff014209bc0668157002602340a940cd831207fc24384c7037e120400880cd07e212fc0ae829305521b440e740cd85da0bc406684b281ff0d940a780ff0312122c26a81e703ea08e4174868d07e502361a3830d06ca050c0db8349069a009c056808d014203fc0c481550916072426a84f703ce08e41f9821f077103fe1bc83f703ce08f426a84930799023608a8347061a0c3c1b28143069a009c056847d03920232014c4ff06ca050c1f4809b021a00a4313839a8137055c14d82c0805314dc2f0801a8017) (ReplayFast.packedGroup 6 0x1e40e882eb0a56185c06580310a5a0a140f68045035a08541128205004a0a7a018c1d704960f82015c371056a099c03a82eb01ca0e7c23e848f006a0a7a010c50b001600042988021005214d41b880930b1610ec015841d033a0034023813700960e9c26f803102e2036406b80f301da0374028806b08d9012e2c5823b00c205f2018c35f065e1a9c295402b805214d41b880930b1610ec04a81b1001a043403280cb0c2e0e5401883a70762117c151808b0d5210f4124826103b200aa018c06506e20d7c1cf832f0a56075c0ec80a5028614b2010c52500420dc41e381170ba201dc158825d04c215641908415072e0484094402b8a56011418c83ab074a14b40b5814302820532010c3710a4a0f1c08b85d100ee0ac412e826103ae15ac02a852b073e0cac1e98481060a0c242528143014614b409f820d02b20e0c29a40178226026a005c0010d0a03d2000c0010075000e29581d50d55000600182bd0a62005c3208535005600040058576802f002c2928003057a000429880210a6a005c295824501fe05a402583bd079e142c10a807b05be170c17c82810a59005e15e814f03aa005c0b6850a802f0dbc15e81d50b7202b400b826104d20ab403a83ad076a020c12e811f09b203f420d402180060084298402b8a1601ec0ed402183960ce2005c53d000714c400080310c8214d4010852b075e002c015850b0bca0654155843509ae015c12c812b000606fc034405786d20ebc35d81fc8063000429880310a6a15d403380570a560e3c12280ff0816012c0384057829e04b403f850b03aa015c00b864d074e0eb41da848502f612c40b58435038a1adc27480c480af07540a7812d002e11342dc852d08560b8402b8466802f07541b7850d0c9a0aec00b407f812615b40d940678aea14d4222814f0a4a0574033850b042e14ac1c7824501fe102c038c3bd079e0f8c10a82df039e074c17f40678a6a1114066845903aa0edc32681a503f20754326801705761152018c0010a6200841d7800b0bca10d4096803100af014c31840318a5600ac2858057006209ca02bc2a30a5a03a4170828101f20f6c0ef403184961b041a9812b060e0db410e402b829e02d4049856d0181002e1d785510a49000601d83110a36012400585310a6e00ac320850b00ae00c42958245000203bc07b805107c6060c0e383cf042a110c07c85050a5900c603881190a1600c403f80e106e602dc2d482bb00ce02ba038c64100e214ac122807f01de03dc0cb805107c6060c20583a707760e0a03fc057000101c61b8850b03aa16c4038807f06be0ed405740578c820a8c0cc81b50096085422083df01f214b42dc81d50a5609140c182e3082d00ae005850b0a6214d402b85250a1600ac08680b180a60c92035c37107ae0f6c1fa8151068900ae1b883af0bca0aac15183850c1a097c00080e1017200ac24c40578abe14c2005c00b0075012621d84710229011618c81ed01e101062388056802f07541b7866f065e0ca41298017061612d423d84b70239002e28d80b50a62055c29280b10a6a19040208287048a0c0c180804b05c6002c0c140418126146c2958165074e14ac0ea86410a360dc405a819304c20a8c22380d901a601140248047008201ac14181ef02120c8c08c860b06cd0426320851b06e207dc196830501e20854221810880d70bf405e82e100d50596320800b02c9064e209824f05a20d9a0b2c35f06ba04341ca863108c902c629883af0042154c1b883af0a4a024c1cf8679016a179415182ab0576112c06c804702ca043431880b1060e0d3430583d90aa902c62958193014a02c20c9c3950a560a1c296827105ae0bec11883f307ae11b20b2c2bb05560dc41d7839f0cf2185c2aa80650161055e28d85ff0a61054e1ea81fe80170f5c005402988de00a2092c3af0bc9046e1008178820f108422f8325074e0f0c0a7853506520cbc12982150616047414684b7093611ec11b839907e503c61ca83ab0882041c1aa40bb869603e40f74091808e024406c408d833604940d840118022146a025c04b011a03c40ae404b8c82138402586410546046c14a82990212118c0f9841d0a5a054c2dc85c303a201bc3628245050e0c0410280bb035d054e046815c82370ef4116821480970f2411683a7054602340ab804b02360e8407882150a5214f40cc411b845a012c055853b0c8203e42a1811b0ca60b5c20b411b8c8208b408483bd0429012e320822d00961a941be80ab02a5012e1de808d02ca190411680ab009603e429c82a304960e9c0ab821502120c1c360404b82ca023415183a702ae08b41d080f106fa085429383bb051a066408d804a82cb07541d382a30a19055e2a0854906de075428640f985c210ac23140f1874208b40788199042903c60b283fd01f206e41ff822d011a0b5414a83e301e20c041e4815682cb0e8411683a70546023410a81990a6e142c03d866281f30f2420083fb0326059409f853107ae03e41be419387ae146c005c00b06f90596096816482af0f5c141828706fa0cec00585210a3e079428e4153872a1192055c44308820852004c009033d021e29a808d0a6d008629881d5075e0dbc0fe81950c9a0cbc1298329002e13642098289096a13ec1b585250a16055c2b6867d02a212e200dc38306ad004600885990a150046008801b0a6e)) (q (ReplayFast.packedGroup 6 0x4613982d708cd000629b8311000e000400b802f0126004403c801b0b16003405a8047012203440cc81b5018e0854026811a805f000401782bd00b2072c22b85f103a201d2017c001002e009603c8242803f198c01b8610803706740478082802f001c0008017057a018c02c812d006a07440e585f0802f017c0bb805d00c60164096803504520e540228215088606640618017001a025c04c401780ba04b402c819b0292026a008c04b0036005a000c0010022149200dc37d0c82009400d4017802e01641be864100d602aa00bc39500b20df432080ba800314dc292806300b2116421a800108a1001e01c802f00ee005c02c807d00f2025403f807300d2089c00f81e102fa162c003806080731a5407a802f00c604b402c80330a6d00be02c8525013a00bc042807d035215cc018c10d03a200c2017c07700a200e429a852b0472146c02c807d00e60a8c04585bb05da03c40c0802e80a3014402a852d00fa01cc2088056813b0a742924033806a00cc0e883a7056617bc2c1405580fa0152017c37b013a00bc10581eb024e0b7204ec02f03d6133c0ac402f805e03aa02fc39507b6017a01cc04b08de00e202ec12d00b9007600e817e8013001c004406d84f601b406f40558722016402881ed020a015202fc14b00bd026e08580c902ea0352011c0230a69004622c80108133011c06c400184060002044c6470001005600a8088812b0274000408d8daa0002043c1310001020e2e0800080ff1184000407d87a2000203cc139000101de23f800080eb1344000407382b60002038c189000101ae110800080d3083c0004067802a11e2032c1350001018e1c0800080bf1124000405d8466000202cc3130001015e203800080ab0f94000405186fe0002025c327000101161e0800080870b94000403f877e000201ec587000100e628a8000806f16ac0004035866a0002019c333000100c619b8000805b0c5c0004029862a0002013c55b000100961e4800080470e2c0004021871a000200bc42d0001005618f8000801f04dc04b81b080071614001400b8622021a001c1cd03650006001800100510016313843b0049000629883690002000c0058005001e038c15a85b300f618942ce86b30069003e1b4843b029e003c139809f0496182416b82d90bda04ac25f8015068201741fb83a70316117c073865c802b10ec1ca846d07ae0eac02e808b0bb9003e00a852506d210ec056814f002e0084007806f039a013c35a85850336140c013808b08be0e9c16d400f8a560da42928307025a0fa40d8802b001e011c01e802303a207740c68329020e0ea41d882a3097e140c176402183aa0d740c6819107520ec40168568802f14b409680170a560e1c18d81cd036200ac0d98423008e0834214815f02960eac0b98178802f0da40ea8239032207ec01680da802b053c040836900f9001600085310006002c28581330a4a0da40028015056a02141318269002e06a200ac005060e053c2bf801500421a1c0d28113091200c4125812b082a141c21c82a10b7100c61b4857f0d0e0694089848909aa196427681e70b92128c0b7850706860b741488439038900862bf803106d20c1c01081c10966105411e80590b8a048a018c307022605140de810280431acc183812303821052002c14f0a1615fc00a852b000a0ad4234808504d204ec2964005829e142c2bf80150a560e1c1ca803f000a0084037807301f60c6c248846b0a5a0f5c0c382710b860b9c301400586d215fc00a8687034a044c32c8489000a135425e81e9028e120c2548489036e028c2fe8251025615542cf850703ae1432010c50b029e15fc00a852b070e00fc01080e1006200dc0b38187031e00cc296824b02560da4259823d0c060fe41eb83dd07620d3c27d81e304a2136201bc14f06d2142c2bf80150a56043409781a90c2e09740aa80770a5a06140a18353087212cc25f860d00b21694301403181c2053c1b4850b0afe0054295813f017e06dc14281c10a5a12cc12580a1047a0164095835307f20ec40a14021829e0da4285857f002a14ac0188021021a04bc0d4861702aa01dc158852d05e6043c25f40318a16053c2bf80150a5600fc0c3818f01da00c40db81c1006614b412585ed06a60952019c285014d00c628586b30afe00542958099017a0a14296824b021e04ac2ef84950926122c25f80430072017a010c6b3070e00fc2bf83e902a6059c09f81b701320704010852d0496043c19f4021850a07b41048031017900561b481d50ad60edc0c68191022619642f4859f091a00ca001c00b000214c429b80030002002c0a78021008a038c03d82b3017200dc00a8592808b15d40808525025a0acc2f28053074e05fc023802b811a175c0d840218566049429840038a16053c29b82b3004214d4015812d0ada05a4001402b8a4a14dc22c80ce80430acc1b483af034614942b7861c8017146c0058021005300a429a40218042000429883710056038c15b807b0b5a185415a859d006b013c059852b0a5a1a24124809905ae140c219402b8a6200ac010403180c6091a015c0ad0376157c2928585039a06bc0d9819d0b5d009622d845d02e2137a010c0210016000429880290a6a0dc415a807504ce00940888481056a03942434025856a00a429a837101ca099c03a850b087600ac1d3845f06e2) (q (ReplayFast.packedGroup 4 0x21c03e80850876117c1518161002e09a2000c001000a053c2928009010a0ad42b981a909e20064033814500b606da004c007010e01f421d845f0546022c09e8029007e01140e8802104c216e40f082490a5a002400940078a6e04042924005815a000e001803b0622000c00580050092001c29b400b8006001400080490a6e04b4285801b00a6002c362802b00e214ac0f8841d008e0724325852d04fe158c05480ef01a1001628580030a4a020402485cf0a6d000e000800506c2142c00180e300f6185415b82b50b76013c27582dd0d11000e285800301ea004403c800d00e60c9404a82a30bed0046292808100fa01cc151808b09ba09a40148030801704b40d8802b08460192001c50b010e002c292800d002201f4001803d012a00840b1801c8023000428580050016149400d800d010e0fa423a85370566014c00f803300e218c420e8021002207c4145806d0a59002e040800b00e60a8c016808a801714dc22c84ca800b0014285801500150016002850b004614dc01284f48047142c29a80230086009c0e88525010209a42cc82a30cae1162016c26903a20232013c00d004d003e007851a803f06c4037808f012e022400f40138856109a007c0130001003600d8423005a003c006401783a200fa003c0790161000600380410001) (ReplayFast.packedGroup 0 0x78001034215dc0014001801e001c29280010092)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480170 : (runProg 5 (evenMask 217) (s2480170,get4 s2480170 0) p2480170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h22 h27 h28 h29 h31 h33 h44 h58 h60 h64 h93 h94 h96 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u31 (R u29 (R u27 Z1554 27) 29) 31)
  have u23 := (R u31 (R u29 (R u27 Z1564 27) 29) 31)
  have u15 := (R u31 (R u29 (R u27 Z1565 27) 29) 31)
  have u63 := (R u31 (R u29 (R u27 Z1566 27) 29) 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u86 := (R (R (R Z4002 u22 22) u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u42 := (R (R (R Z4070 u32 32) u96 96) u106 106)
  have u127 := (R (R (R Z4078 u32 32) u63 63) u96 96)
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480170 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1844 u44 44) u164 164),Z2889,(R u1 Z5 1)⟩,⟨(R u42 Z456 42),Z2254,Z3322,(R u42 Z456 42)⟩,⟨(R u1 Z821 1),Z2486,Z3824,(R u1 Z821 1)⟩,⟨(R u71 Z1158 71),Z2677,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 Z1913 37),(R u121 Z2941 121),(R u65 Z71 65)⟩,⟨(R u27 Z509 27),(R u101 Z2322 101),Z3390,(R u27 Z509 27)⟩,⟨(R Z889 u22 22),Z2547,Z3993,(R Z889 u22 22)⟩,⟨Z1288,(R u101 Z2729 101),Z1288,Z1288⟩⟩,⟨⟨(R Z190 u67 67),(R Z2034 u39 39),(R u127 (R u121 Z3142 121) 127),(R Z190 u67 67)⟩,⟨Z598,Z2353,Z3545,Z598⟩,⟨(R u27 Z919 27),Z2613,Z4112,(R u27 Z919 27)⟩,⟨(R u31 (R u29 Z1451 29) 31),(R u86 Z2786 86),(R u31 (R u29 Z1451 29) 31),(R u31 (R u29 Z1451 29) 31)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z3210 u94 94) u122 122),(R u71 Z368 71)⟩,⟨Z758,(R u127 Z2414 127),Z3670,Z758⟩,⟨Z1004,(R u60 Z2652 60),Z1004,Z1004⟩,⟨(R (R Z1760 u97 97) u106 106),(R u127 Z2837 127),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1869,Z2909,(R u65 Z22 65)⟩,⟨Z461,(R (R Z2273 u106 106) u124 124),Z3327,Z461⟩,⟨(R u65 Z856 65),(R u57 Z2493 57),Z3942,(R u65 Z856 65)⟩,⟨Z1201,Z2685,Z1201,Z1201⟩⟩,⟨⟨Z157,(R u101 Z1937 101),(R u127 (R u121 Z3036 121) 127),Z157⟩,⟨(R (R Z540 u67 67) u91 91),Z2333,Z3427,(R (R Z540 u67 67) u91 91)⟩,⟨(R u86 Z897 86),(R (R Z2562 u58 58) u178 178),Z4028,(R u86 Z897 86)⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2754,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u86 Z293 86),Z2064,Z3167,(R u86 Z293 86)⟩,⟨Z652,Z2369,Z3613,Z652⟩,⟨Z947,(R (R Z2619 u59 59) u179 179),Z4156,Z947⟩,⟨(R u29 Z1507 29),(R u86 Z2792 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R (R Z410 u25 25) u137 137),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u127 (R Z3261 u95 95) 127),(R (R Z410 u25 25) u137 137)⟩,⟨(R (R Z779 u15 15) u32 32),Z2439,Z3746,(R (R Z779 u15 15) u32 32)⟩,⟨Z1022,(R u60 Z2658 60),Z1022,Z1022⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z2859,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1892 101),(R u57 Z2924 57),(R u1 Z37 1)⟩,⟨Z477,(R u37 Z2291 37),Z3353,Z477⟩,⟨Z868,(R u57 Z2506 57),Z3954,Z868⟩,⟨(R u86 Z1212 86),(R Z2698 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨Z161,Z2011,(R u57 Z3110 57),Z161⟩,⟨Z557,(R u42 Z2340 42),Z3446,Z557⟩,⟨(R u86 Z903 86),(R Z2588 u122 122),(R (R Z4073 u32 32) u96 96),(R u86 Z903 86)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2765,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z699 u94 94),(R Z2376 u106 106),Z3647,(R Z699 u94 94)⟩,⟨Z971,Z2644,Z971,Z971⟩,⟨Z1712,(R u86 Z2797 86),Z1712,Z1712⟩⟩,⟨⟨(R u42 Z444 42),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3293 127),(R u42 Z444 42)⟩,⟨Z791,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756,Z791⟩,⟨(R u86 Z1056 86),(R u60 Z2662 60),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z2875,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1907 37),(R u121 Z2936 121),(R u1 Z45 1)⟩,⟨Z493,(R u101 Z2310 101),Z3384,Z493⟩,⟨Z880,(R u121 Z2525 121),Z3978,Z880⟩,⟨(R Z1233 u96 96),(R u37 Z2710 37),(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨(R Z165 u3 3),Z2028,(R u57 (R u29 Z3124 29) 57),(R Z165 u3 3)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2345,Z3495,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z908 86),(R Z2593 u122 122),Z4106,(R u86 Z908 86)⟩,⟨Z1434,(R Z2778 u22 22),Z1434,Z1434⟩⟩,⟨⟨(R u7 Z342 7),(R u42 Z2122 42),(R Z3205 u122 122),(R u7 Z342 7)⟩,⟨(R Z704 u94 94),Z2383,Z3663,(R Z704 u94 94)⟩,⟨(R (R Z994 u28 28) u148 148),Z2648,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R u42 Z1732 42),Z2807,(R u42 Z1732 42),(R u42 Z1732 42)⟩⟩,⟨⟨Z451,Z2218,Z3317,Z451⟩,⟨Z802,Z2482,Z3818,Z802⟩,⟨(R (R u86 Z1123 86) u94 94),Z2666,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1831,(R (R Z2885 u64 64) u184 184),Z1831,Z1831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1865,Z2892,(R u1 Z15 1)⟩,⟨(R u42 Z458 42),Z2256,Z3323,(R u42 Z458 42)⟩,⟨(R (R Z833 u25 25) u145 145),Z2487,Z3854,(R (R Z833 u25 25) u145 145)⟩,⟨(R u71 Z1167 71),Z2679,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z87,(R u101 Z1932 101),(R u121 Z2943 121),Z87⟩,⟨(R (R Z515 u3 3) u15 15),Z2329,Z3417,(R (R Z515 u3 3) u15 15)⟩,⟨(R u86 Z891 86),Z2548,Z3994,(R u86 Z891 86)⟩,⟨Z1305,(R u101 Z2736 101),Z1305,Z1305⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z2051,(R u127 (R u121 Z3143 121) 127),(R (R Z272 u5 5) u22 22)⟩,⟨Z599,Z2358,Z3550,Z599⟩,⟨(R u27 Z926 27),(R (R Z2615 u59 59) u179 179),Z4141,(R u27 Z926 27)⟩,⟨(R u29 Z1456 29),(R u86 Z2788 86),(R u29 Z1456 29),(R u29 Z1456 29)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u127 Z3258 127),(R u71 Z369 71)⟩,⟨Z771,(R u127 Z2418 127),Z3689,Z771⟩,⟨Z1014,(R u60 Z2655 60),Z1014,Z1014⟩,⟨Z1765,(R u127 Z2841 127),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1885 37),Z2910,(R u65 Z31 65)⟩,⟨Z467,(R (R Z2275 u106 106) u124 124),Z3328,Z467⟩,⟨Z859,(R u57 Z2497 57),(R (R Z3945 u32 32) u96 96),Z859⟩,⟨(R (R (R Z1203 u22 22) u23 23) u32 32),Z2686,(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R (R Z1203 u22 22) u23 23) u32 32)⟩⟩,⟨⟨Z158,(R u101 Z1938 101),(R u127 (R u121 Z3037 121) 127),Z158⟩,⟨(R (R Z545 u67 67) u91 91),(R u42 Z2335 42),Z3430,(R (R Z545 u67 67) u91 91)⟩,⟨Z899,(R (R Z2563 u58 58) u178 178),(R (R Z4067 u32 32) u96 96),Z899⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2755,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23) u39 39),(R u57 (R u42 Z2067 42) 57),Z3168,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23) u39 39)⟩,⟨Z653,Z2370,Z3632,Z653⟩,⟨Z950,Z2641,Z4163,Z950⟩,⟨(R u29 Z1510 29),Z2793,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u65 Z424 65),Z2170,(R u127 (R Z3262 u95 95) 127),(R u65 Z424 65)⟩,⟨(R (R Z782 u15 15) u32 32),Z2450,Z3752,(R (R Z782 u15 15) u32 32)⟩,⟨Z1023,Z2659,Z1023,Z1023⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z2862,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1901 101),(R u57 Z2926 57),(R u1 Z38 1)⟩,⟨Z478,(R Z2299 u173 173),Z3359,Z478⟩,⟨Z873,(R u121 Z2516 121),Z3955,Z873⟩,⟨(R u86 Z1220 86),(R u37 Z2703 37),(R u86 Z1220 86),(R u86 Z1220 86)⟩⟩,⟨⟨(R Z162 u3 3),Z2022,(R u57 Z3111 57),(R Z162 u3 3)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u42 Z2341 42),Z3469,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z904,(R Z2589 u122 122),(R (R Z4074 u32 32) u96 96),Z904⟩,⟨(R (R Z1340 u94 94) u122 122),Z2767,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u7 Z339 7)⟩,⟨(R Z701 u94 94),(R Z2377 u106 106),Z3649,(R Z701 u94 94)⟩,⟨Z976,Z2645,Z976,Z976⟩,⟨(R u42 Z1723 42),(R u86 Z2798 86),(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩,⟨⟨Z446,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3298 127),Z446⟩,⟨Z795,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3811,Z795⟩,⟨(R (R Z1075 u69 69) u93 93),Z2663,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2880 u64 64) u184 184),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1908 37),(R u121 Z2937 121),(R u65 Z65 65)⟩,⟨(R u27 Z496 27),(R u101 Z2311 101),Z3385,(R u27 Z496 27)⟩,⟨Z884,(R u121 Z2529 121),(R (R Z3984 u32 32) u96 96),Z884⟩,⟨(R u121 Z1270 121),(R u37 Z2712 37),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z182,Z2029,(R u127 (R u121 Z3132 121) 127),Z182⟩,⟨Z589,(R u42 Z2346 42),Z3496,Z589⟩,⟨(R u86 Z909 86),Z2594,Z4108,(R u86 Z909 86)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z2781,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),(R u42 Z2124 42),(R (R Z3206 u94 94) u122 122),(R u7 Z343 7)⟩,⟨(R u71 Z742 71),(R (R (R Z2406 u15 15) u39 39) u63 63),Z3665,(R u71 Z742 71)⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2649 60),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R Z1735 u33 33),(R (R (R Z2830 u23 23) u39 39) u63 63),(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨(R u42 Z453 42),Z2220,Z3318,(R u42 Z453 42)⟩,⟨Z811,Z2483,Z3820,Z811⟩,⟨(R (R u86 Z1124 86) u94 94),(R u60 Z2667 60),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R (R Z1839 u44 44) u164 164),Z2886,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1866,Z2906,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u42 Z459 42),Z2258,Z3324,(R u42 Z459 42)⟩,⟨(R u65 Z840 65),Z2488,Z3866,(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),Z2680,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z141,(R u101 Z1933 101),(R u121 Z2944 121),Z141⟩,⟨Z523,(R u42 Z2330 42),Z3424,Z523⟩,⟨Z892,Z2551,(R (R Z4019 u32 32) u96 96),Z892⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2748,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u86 Z287 86),Z2054,Z3158,(R u86 Z287 86)⟩,⟨(R (R Z621 u5 5) u15 15),Z2359,Z3598,(R (R Z621 u5 5) u15 15)⟩,⟨(R u27 Z932 27),(R (R Z2616 u59 59) u179 179),Z4151,(R u27 Z932 27)⟩,⟨(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2790,(R (R u29 (R Z1472 u25 25) 29) u157 157),(R (R u29 (R Z1472 u25 25) 29) u157 157)⟩⟩,⟨⟨Z387,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u127 (R Z3259 u95 95) 127),Z387⟩,⟨Z773,Z2435,Z3690,Z773⟩,⟨Z1018,(R u60 Z2656 60),Z1018,Z1018⟩,⟨Z1773,(R u127 Z2843 127),Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2911,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z469,Z2276,Z3351,Z469⟩,⟨Z864,(R u57 Z2499 57),Z3948,Z864⟩,⟨(R (R (R Z1206 u22 22) u23 23) u32 32),Z2689,(R (R (R Z1206 u22 22) u23 23) u32 32),(R (R (R Z1206 u22 22) u23 23) u32 32)⟩⟩,⟨⟨Z159,(R u101 Z1939 101),(R u121 Z3039 121),Z159⟩,⟨Z546,(R u42 Z2336 42),Z3443,Z546⟩,⟨(R u86 Z901 86),(R (R Z2565 u58 58) u178 178),(R (R Z4071 u32 32) u96 96),(R u86 Z901 86)⟩,⟨(R (R Z1336 u94 94) u122 122),Z2758,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 (R u42 Z2070 42) 57),Z3178,(R u71 Z320 71)⟩,⟨Z668,Z2371,Z3644,Z668⟩,⟨(R (R Z964 u67 67) u91 91),Z2642,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1519,(R u86 Z2794 86),Z1519,Z1519⟩⟩,⟨⟨(R u65 Z427 65),Z2183,(R u127 (R Z3263 u95 95) 127),(R u65 Z427 65)⟩,⟨Z785,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753,Z785⟩,⟨(R u29 Z1041 29),Z2660,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1799,Z2863,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R u1 Z39 1)⟩,⟨Z480,(R u101 Z2304 101),Z3380,Z480⟩,⟨Z878,(R u121 Z2519 121),Z3956,Z878⟩,⟨(R u86 Z1221 86),(R u37 Z2706 37),(R u86 Z1221 86),(R u86 Z1221 86)⟩⟩,⟨⟨(R Z163 u3 3),Z2023,(R u57 (R u29 Z3112 29) 57),(R Z163 u3 3)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u42 Z2342 42),Z3471,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z906,(R Z2591 u122 122),(R (R Z4075 u32 32) u96 96),Z906⟩,⟨(R u31 (R u27 Z1358 27) 31),Z2770,(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190),(R u7 Z340 7)⟩,⟨(R Z702 u94 94),(R Z2380 u106 106),Z3651,(R Z702 u94 94)⟩,⟨Z982,Z2646,Z982,Z982⟩,⟨(R u42 Z1726 42),(R u86 Z2799 86),(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩,⟨⟨(R u42 Z447 42),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304,(R u42 Z447 42)⟩,⟨Z797,Z2464,Z3816,Z797⟩,⟨(R u86 Z1112 86),(R u60 Z2664 60),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1818,(R (R Z2881 u64 64) u184 184),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1910 37),(R u121 Z2938 121),(R u65 Z68 65)⟩,⟨Z497,(R u101 Z2317 101),Z3386,Z497⟩,⟨(R Z885 u22 22),(R u121 Z2532 121),Z3987,(R Z885 u22 22)⟩,⟨(R u121 Z1271 121),(R u37 Z2716 37),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z183,Z2031,(R u121 Z3136 121),Z183⟩,⟨Z594,(R u42 Z2348 42),Z3505,Z594⟩,⟨Z910,Z2606,Z4109,Z910⟩,⟨(R u31 (R u29 Z1449 29) 31),(R u86 Z2783 86),(R u31 (R u29 Z1449 29) 31),(R u31 (R u29 Z1449 29) 31)⟩⟩,⟨⟨(R u7 Z344 7),(R u42 Z2126 42),(R (R Z3207 u94 94) u122 122),(R u7 Z344 7)⟩,⟨(R u71 Z746 71),(R (R (R Z2408 u15 15) u39 39) u63 63),Z3666,(R u71 Z746 71)⟩,⟨(R (R Z996 u28 28) u148 148),Z2650,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1751,(R (R (R Z2832 u23 23) u39 39) u63 63),Z1751,Z1751⟩⟩,⟨⟨Z454,Z2221,Z3319,Z454⟩,⟨(R u1 Z814 1),Z2484,Z3821,(R u1 Z814 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2674,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z1842 u44 44) u164 164),Z2887,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1868,Z2908,(R u65 Z21 65)⟩,⟨(R u42 Z460 42),Z2267,Z3325,(R u42 Z460 42)⟩,⟨(R u65 Z849 65),(R u57 Z2490 57),Z3868,(R u65 Z849 65)⟩,⟨Z1182,Z2683,Z1182,Z1182⟩⟩,⟨⟨Z155,(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122),Z155⟩,⟨Z526,Z2332,Z3425,Z526⟩,⟨(R u86 Z895 86),Z2560,Z4022,(R u86 Z895 86)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2753,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u86 Z290 86),(R Z2061 u103 103),Z3166,(R u86 Z290 86)⟩,⟨(R (R Z651 u69 69) u93 93),Z2365,Z3602,(R (R Z651 u69 69) u93 93)⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z2618 u59 59) u179 179),Z4154,(R (R Z940 u3 3) u23 23)⟩,⟨(R u29 Z1506 29),Z2791,(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u127 (R Z3260 u95 95) 127),(R u1 Z389 1)⟩,⟨Z776,Z2437,Z3696,Z776⟩,⟨Z1019,Z2657,Z1019,Z1019⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R u127 Z2850 127),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1891 101),(R u57 Z2923 57),Z35⟩,⟨Z472,(R u37 Z2278 37),Z3352,Z472⟩,⟨Z866,(R u57 Z2503 57),Z3953,Z866⟩,⟨(R u86 Z1209 86),Z2692,(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩,⟨⟨Z160,(R u101 Z1941 101),Z3105,Z160⟩,⟨Z551,Z2339,Z3445,Z551⟩,⟨(R u86 Z902 86),(R (R Z2567 u58 58) u178 178),(R (R Z4072 u32 32) u96 96),(R u86 Z902 86)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2764,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u71 Z330 71)⟩,⟨Z696,Z2375,Z3645,Z696⟩,⟨Z970,Z2643,Z970,Z970⟩,⟨(R (R Z1526 u22 22) u32 32),(R u86 Z2795 86),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩⟩,⟨⟨Z440,Z2188,(R u127 Z3292 127),Z440⟩,⟨Z788,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754,Z788⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R u60 Z2661 60),(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z2869,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1906 37),(R u121 Z2935 121),(R u1 Z43 1)⟩,⟨Z483,(R u101 Z2307 101),Z3382,Z483⟩,⟨Z879,(R u121 Z2523 121),(R (R Z3965 u32 32) u96 96),Z879⟩,⟨(R u86 Z1224 86),(R u37 Z2708 37),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨(R Z164 u3 3),Z2025,(R u57 (R u29 Z3123 29) 57),(R Z164 u3 3)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2344,Z3488,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z907 86),(R Z2592 u122 122),(R (R Z4077 u32 32) u96 96),(R u86 Z907 86)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R Z2776 u22 22),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2109 121),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z341 7)⟩,⟨(R Z703 u94 94),Z2382,Z3661,(R Z703 u94 94)⟩,⟨(R (R Z992 u28 28) u148 148),Z2647,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨(R u42 Z1729 42),Z2806,(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨(R u42 Z450 42),Z2217,(R (R Z3316 u96 96) u124 124),(R u42 Z450 42)⟩,⟨Z799,Z2475,Z3817,Z799⟩,⟨(R u86 Z1121 86),(R u60 Z2665 60),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1822,(R (R Z2884 u64 64) u184 184),Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1911 37),(R u121 Z2939 121),(R u65 Z70 65)⟩,⟨(R u27 Z503 27),(R u101 Z2320 101),Z3388,(R u27 Z503 27)⟩,⟨(R Z887 u22 22),Z2541,Z3991,(R Z887 u22 22)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u37 Z2719 37),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨Z187,(R Z2033 u39 39),(R u121 Z3137 121),Z187⟩,⟨Z595,Z2349,Z3524,Z595⟩,⟨Z917,Z2610,Z4110,Z917⟩,⟨(R u31 (R u29 Z1450 29) 31),Z2784,(R u31 (R u29 Z1450 29) 31),(R u31 (R u29 Z1450 29) 31)⟩⟩,⟨⟨(R Z360 u136 136),(R u42 Z2135 42),(R (R Z3209 u94 94) u122 122),(R Z360 u136 136)⟩,⟨(R u71 Z749 71),(R u127 Z2411 127),Z3668,(R u71 Z749 71)⟩,⟨Z1001,Z2651,Z1001,Z1001⟩,⟨Z1754,(R u127 Z2834 127),Z1754,Z1754⟩⟩,⟨⟨(R u42 Z455 42),Z2222,Z3321,(R u42 Z455 42)⟩,⟨(R u1 Z817 1),Z2485,Z3823,(R u1 Z817 1)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2676,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R (R Z1843 u44 44) u164 164),Z2888,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2480170 ok2480170)
