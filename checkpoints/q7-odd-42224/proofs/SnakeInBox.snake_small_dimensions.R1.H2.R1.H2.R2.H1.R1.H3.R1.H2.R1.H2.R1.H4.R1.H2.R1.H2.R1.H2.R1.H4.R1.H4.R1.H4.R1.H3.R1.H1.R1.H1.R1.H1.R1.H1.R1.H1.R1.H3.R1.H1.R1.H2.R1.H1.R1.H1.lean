import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2487842 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1523770) (lf 155653) (lf 155653)) (lf 15235063971) (lf 7047094343) (lf 1657385143260282928)) (node (lf 3288473609) (lf 129204227498147) (lf 990910679573217428) (lf 3195139)) (node (lf 47830836387863) (lf 3557187603) (lf 69825364451359) (lf 3326251)) (node (lf 10478164982626875768844) (lf 69823350956063) (lf 7047274597) (lf 3293535))) (node (node (lf 4630814725) (lf 15369281699) (lf 6241787981) (lf 137454121795762)) (node (lf 1543675923) (lf 130303739125901) (lf 999917878962077846) (lf 3211529)) (node (lf 963857191877664914) (lf 169328347856916) (lf 122060556402848) (lf 3506487)) (node (lf 6375596055) (lf 140200686117047) (lf 9224444023324234498218) (lf 3539303))) (node (node (lf 10268778629) (lf 1324087980348203042) (lf 1712209) (lf 17114816699)) (node (lf 15944596496389) (lf 7449468967) (lf 14698569883) (lf 3522835)) (node (lf 720660063086346376) (lf 105015642841255) (lf 15504007331) (lf 3227975)) (node (lf 35736342732825) (lf 175926223028272) (lf 139104127639781) (lf 3539315))) (node (node (lf 112710479093893) (lf 96768164659336) (lf 14698569875) (lf 2089087)) (node (lf 86321931657349) (lf 35737416605713) (lf 14832853149) (lf 3440925)) (node (lf 120407060603027) (lf 138001260044443) (lf 1892455) (lf 3539285)) (node (lf 10805813393) (lf 6778560517) (lf 69826438291503) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 1867876) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 12101532530699875680264) (lf 1007699)) (node (lf 82209907429036952849055752) (lf 837765199746654370) (lf 1761367) (lf 3293443)) (node (lf 10256632915856673923090) (lf 3959840803) (lf 1576329145188270110) (lf 3457325)) (node (lf 990879889489084564) (lf 69823216705583) (lf 15638257893) (lf 3342691))) (node (node (lf 13221568645) (lf 12148121765) (lf 7315628109) (lf 8389615707)) (node (lf 10134659219) (lf 8707655931444491223180) (lf 14564384921) (lf 3244301)) (node (lf 18143619768341) (lf 12148162724) (lf 1859683) (lf 3440955)) (node (lf 12819112095) (lf 105015911309471) (lf 7315742765) (lf 3539307))) (node (node (lf 24740957921293) (lf 15503515811) (lf 14027423888) (lf 2072701)) (node (lf 46730922074117) (lf 12819243183) (lf 68725718605909) (lf 3277079)) (node (lf 972865490711134344) (lf 855784546461073558) (lf 55531981545509) (lf 3162443)) (node (lf 10625612834976808796176) (lf 175926222913568) (lf 139104127590573) (lf 3219847))) (node (node (lf 253969) (lf 127555161342088) (lf 51132995510293) (lf 1720444884831944766)) (node (lf 117108257235077) (lf 11879702701) (lf 14832804045) (lf 3359011)) (node (lf 981886983952629915) (lf 1126004372998013082) (lf 13208364209916567371814) (lf 3473751)) (node (lf 12953329817) (lf 117111747289221) (lf 140203773452463) (lf 1245208)))) (node (node (node (lf 1089541) (lf 55528894341157) (lf 876621) (lf 679987)) (node (lf 10805715081) (lf 1417261) (lf 1540282755446358038) (lf 3416479)) (node (lf 100615582834835) (lf 12148170899) (lf 14967038111) (lf 3424565)) (node (lf 2214846491) (lf 96114251527134608856825886) (lf 7315742763) (lf 3457381))) (node (node (lf 11074183301) (lf 15369412773) (lf 14027432133) (lf 8523833403)) (node (lf 12013756563) (lf 1433647) (lf 6241869851) (lf 3244303)) (node (lf 1261025489527685128) (lf 12148048020) (lf 7181492323) (lf 3350935)) (node (lf 14966579355) (lf 140200551833775) (lf 7315693645) (lf 3408241))) (node (node (lf 9887797112474236461060) (lf 127005875298467) (lf 5704933395) (lf 208915598884956)) (node (lf 46732801122309) (lf 16040452267) (lf 51132995575837) (lf 3424537)) (node (lf 32437539397651) (lf 104465886920854) (lf 13134568226422339960868) (lf 3342667)) (node (lf 10805829789) (lf 106115624206496) (lf 1135037413930401964) (lf 3441021))) (node (node (lf 1433745) (lf 32438613270563) (lf 12544200348022960848916) (lf 140203773386943)) (node (lf 117110136348821) (lf 11879686289) (lf 14832738461) (lf 3211559)) (node (lf 18143888236557) (lf 35738356244535) (lf 131407277777063) (lf 3440987)) (node (lf 2885984291) (lf 116561924366468) (lf 7449976937) (lf 1409068)))) (node (node (node (lf 4630585349) (lf 10773348923200854310916) (lf 1925339) (lf 2056371)) (node (lf 14027071633) (lf 11068532859376786292748) (lf 119311441649815) (lf 3514795)) (node (lf 118209782161559) (lf 12550824099) (lf 14967054497) (lf 3359031)) (node (lf 2080595991) (lf 106115691405471) (lf 16040960235) (lf 3408231))) (node (node (lf 1677860873) (lf 8412526040113556504708) (lf 15906480325) (lf 16980599003)) (node (lf 29138736029715) (lf 3154468903) (lf 14967087323) (lf 3440913)) (node (lf 119307280507029) (lf 1396149973036711958) (lf 15504023779) (lf 3473729)) (node (lf 18144022470681) (lf 9371806279240076607646) (lf 7315497005) (lf 3359091))) (node (node (lf 95117487743109) (lf 11208532105) (lf 14698586323) (lf 16980590828)) (node (lf 117108257235091) (lf 1450033) (lf 12839492372788973043740) (lf 3244315)) (node (lf 10404368998033204142098) (lf 11585104751532957909018) (lf 8707908163813707907236) (lf 3391829)) (node (lf 88521223381137) (lf 5704884293) (lf 8523735143) (lf 3359103))) (node (node (lf 1140957193) (lf 10994736874783114616866) (lf 121510330785941) (lf 140203706269886)) (node (lf 1237015) (lf 1466419) (lf 139103053652125) (lf 3326247)) (node (lf 10477894764999764770828) (lf 35738356211759) (lf 1044962122311188646) (lf 3342685)) (node (lf 6644129827) (lf 179227241136199) (lf 7449747505) (lf 1474612))))) (node (node (node (node (node (lf 286725) (lf 1572928) (lf 286725) (lf 286725)) (lf 11476983971) (lf 5436399625) (lf 1657385142991847472)) (node (lf 5435957257) (lf 129205167038635) (lf 972894631594852500) (lf 3227907)) (node (lf 47832447000599) (lf 3959873587) (lf 69825364418591) (lf 3375405)) (node (lf 88521223397517) (lf 34638576148527) (lf 7047274597) (lf 3318163))) (node (node (lf 78582687194285503361908741) (lf 99517413499043) (lf 5436448781) (lf 2056315)) (node (lf 1812111379) (lf 130303739076749) (lf 999917328870719638) (lf 3227913)) (node (lf 963870386419859607) (lf 1387137825643986964) (lf 122060556337312) (lf 3522871)) (node (lf 6375858207) (lf 140200686117039) (lf 1941613) (lf 3359083))) (node (node (lf 10268844169) (lf 1324114368627269666) (lf 663629) (lf 16846250171)) (node (lf 29139004497941) (lf 7449600047) (lf 16846119067) (lf 3178773)) (node (lf 7969714099905612644488) (lf 105015642841239) (lf 15772442787) (lf 3375433)) (node (lf 35736342732817) (lf 175926223028256) (lf 130307900350637) (lf 3252619))) (node (node (lf 112711552966797) (lf 127555161342116) (lf 981902380739747986) (lf 69826438225983)) (node (lf 99516339658901) (lf 4362477613) (lf 139103053766869) (lf 3522845)) (node (lf 120409073885339) (lf 855786745484361882) (lf 61029808365607) (lf 3359063)) (node (lf 12953329821) (lf 55531042086981) (lf 13503584176538450182190) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 1884262) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 1477237857080344584) (lf 1007667)) (node (lf 10805715085) (lf 1053937981860438178) (lf 52232641372183) (lf 3318163)) (node (lf 10256777031044749778962) (lf 12282405043) (lf 14967070935) (lf 3522861)) (node (lf 990879889489084556) (lf 69823216705567) (lf 15638249700) (lf 3375461))) (node (node (lf 10000375941) (lf 11611185285) (lf 6241755149) (lf 8389615675)) (node (lf 10403094675) (lf 1062946280693907596) (lf 14564368537) (lf 3326221)) (node (lf 10330320810210796666888) (lf 12148162708) (lf 6913040483) (lf 3522875)) (node (lf 14966595743) (lf 140200551866551) (lf 68726792478821) (lf 3285391))) (node (node (lf 24740957888517) (lf 12282355879) (lf 1728595) (lf 68727732019293)) (node (lf 46732801155093) (lf 16040468655) (lf 51133398294557) (lf 3293463)) (node (lf 972865490711117960) (lf 104465887019174) (lf 13134568226422340206660) (lf 3195211)) (node (lf 10625612834976808763408) (lf 106115624206496) (lf 130307497500845) (lf 3375485))) (node (node (lf 385041) (lf 127555161325704) (lf 1531274456545771588) (lf 1720444884026638398)) (node (lf 117110136316053) (lf 106114751783085) (lf 16980353237) (lf 3178789)) (node (lf 981886983952621714) (lf 1126002723126591642) (lf 13208337187768711561254) (lf 3490135)) (node (lf 12953329809) (lf 125907840311429) (lf 131407344877742) (lf 116558702215196)))) (node (node (node (lf 872488965) (lf 55528357404677) (lf 181426532859980) (lf 1666398938913718322)) (node (lf 11879456905) (lf 59926672416811) (lf 1540278906820018198) (lf 3449251)) (node (lf 118207768879251) (lf 12550856883) (lf 17114587295) (lf 3473717)) (node (lf 2214846487) (lf 96114251522628260181950494) (lf 7449960491) (lf 3506533))) (node (node (lf 13221666949) (lf 15369281669) (lf 14832771277) (lf 8255266875)) (node (lf 7748434236364146507923) (lf 3288719399) (lf 6376087635) (lf 3260687)) (node (lf 1261025489527668744) (lf 1499191) (lf 6913024035) (lf 3375425)) (node (lf 12819095703) (lf 140200551833759) (lf 7315693613) (lf 3441009))) (node (node (lf 9887797121270329483268) (lf 127005875364007) (lf 6107619411) (lf 1711436586065690716)) (node (lf 83418980732527781374738436) (lf 12819226791) (lf 68725718556701) (lf 3490073)) (node (lf 50031738724379) (lf 855784546461073558) (lf 130307766132933) (lf 3440973)) (node (lf 106113677910169) (lf 106115624206496) (lf 1957999) (lf 3473789))) (node (node (lf 1433759) (lf 58827831877675) (lf 1531274456545656852) (lf 140204511707358)) (node (lf 117110136283269) (lf 106114751766673) (lf 16980353181) (lf 3227943)) (node (lf 51129505521691) (lf 35738356244527) (lf 131407143526599) (lf 3490139)) (node (lf 6644080675) (lf 125358017388676) (lf 7449976913) (lf 100067638165556)))) (node (node (node (lf 2483134469) (lf 10773348927598900822020) (lf 15705260236) (lf 1859795)) (node (lf 14027202705) (lf 11068532857727317475340) (lf 999917878962176198) (lf 3547567)) (node (lf 118209782145171) (lf 12550824083) (lf 14832836817) (lf 3408183)) (node (lf 4228112411) (lf 140200686117051) (lf 15906726059) (lf 3424615))) (node (node (lf 1188963496839159812) (lf 1368103) (lf 13758931085) (lf 16980598971)) (node (lf 46730922074131) (lf 4228243499) (lf 14832853203) (lf 3490065)) (node (lf 88520954929289) (lf 1396146124410372118) (lf 15772459235) (lf 3506497)) (node (lf 35736342749213) (lf 1581121) (lf 68726792429645) (lf 3391859))) (node (node (lf 112709673787525) (lf 15637733513) (lf 14295916691) (lf 16980590812)) (node (lf 99516339626131) (lf 35737416622125) (lf 12839492372788972978204) (lf 3277083)) (node (lf 10404369013426501148690) (lf 11585104749883086422042) (lf 1044961022799544484) (lf 3424597)) (node (lf 106113677893785) (lf 6778626117) (lf 7449927727) (lf 3383707))) (node (node (lf 2214731789) (lf 10994736881380318601250) (lf 117112149942421) (lf 1148555359906676926)) (node (lf 30238247673875) (lf 3691421747) (lf 9298154428528259072156) (lf 3195179)) (node (lf 10478164982626875818004) (lf 35738356211743) (lf 1071984270166769830) (lf 3162463)) (node (lf 87650737709102135901454371) (lf 1753287) (lf 1657385143260479568) (lf 102266795671606))))) (node (node (node (node (node (lf 286739) (lf 1736788) (lf 286739) (lf 286739)) (lf 8338730055520019054755) (lf 7047094341) (lf 1657384043480219696)) (node (lf 3288604689) (lf 102816082649251) (lf 990909030104334484) (lf 3252619)) (node (lf 47832446984211) (lf 3691405347) (lf 1576312102422495262) (lf 3391789)) (node (lf 720662262378037388) (lf 34638576148511) (lf 860263) (lf 3342687))) (node (node (lf 10000343173) (lf 125905692565667) (lf 6241755205) (lf 8523849851)) (node (lf 1812127763) (lf 792728653582860428) (lf 14564384981) (lf 3178765)) (node (lf 963870386419851410) (lf 1387137825643986964) (lf 122060287901856) (lf 3359035)) (node (lf 10805829787) (lf 140200686117023) (lf 7315742821) (lf 3391851))) (node (node (lf 83572548509828) (lf 11745419427) (lf 663569) (lf 16846119099)) (node (lf 46731190542357) (lf 11879702699) (lf 9224371956933029675162) (lf 3211543)) (node (lf 972865490711134356) (lf 100617327796375) (lf 1876069) (lf 3424585)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 139104127639725) (lf 3449251))) (node (node (lf 918820095555379332) (lf 1044931881714614408) (lf 1744981) (lf 1720444884832075870)) (node (lf 117108525703317) (lf 3288702993) (lf 121510733455517) (lf 3178785)) (node (lf 837756402579759250) (lf 1126004372998078634) (lf 56631493189671) (lf 3408215)) (node (lf 106113677861009) (lf 55531042021381) (lf 140203773485287) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 2064508) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 1477237857751449608) (lf 811091)) (node (lf 11879456909) (lf 1053944579064430763) (lf 1540282755446358086) (lf 3326211)) (node (lf 10256777044239291965458) (lf 12550840499) (lf 17114587355) (lf 3375413)) (node (lf 990878240020267148) (lf 69823216672815) (lf 1925227) (lf 3391845))) (node (node (lf 11074117765) (lf 15369347237) (lf 7315496973) (lf 8523833451)) (node (lf 10403111059) (lf 1062944631225090188) (lf 6376104027) (lf 3162383)) (node (lf 1261025489527685140) (lf 99517749035156) (lf 7181475939) (lf 3277119)) (node (lf 10671579287) (lf 140200551866543) (lf 68726792478765) (lf 3342703))) (node (node (lf 42334217805837) (lf 15503581351) (lf 5839167571) (lf 1711436586065690716)) (node (lf 29139004465157) (lf 11745452199) (lf 68725718605853) (lf 3375385)) (node (lf 1269787) (lf 104465887019158) (lf 13134568226422340206628) (lf 3244363)) (node (lf 88521357631641) (lf 12953567408) (lf 139104127393965) (lf 3391869))) (node (node (lf 148437157003280) (lf 1400875) (lf 1531274456545771540) (lf 14093884496544365527102)) (node (lf 99516339626117) (lf 12953460911) (lf 14832803997) (lf 3227941)) (node (lf 1286173) (lf 9224227823600260169882) (lf 13208364209916567142438) (lf 3539287)) (node (lf 1335331) (lf 125908377182341) (lf 139654017663150) (lf 1277980)))) (node (node (node (lf 1409359877) (lf 55528894275589) (lf 1794253) (lf 2056419)) (node (lf 14026940553) (lf 11068262641749675245580) (lf 1540282755446259734) (lf 3482023)) (node (lf 100615985504407) (lf 12282388643) (lf 1144036915530088606) (lf 3506485)) (node (lf 4228128799) (lf 106115691405495) (lf 7181459499) (lf 3539301))) (node (node (lf 7231862348606289805445) (lf 99517413499013) (lf 15906513101) (lf 17114833147)) (node (lf 1220629) (lf 4228259887) (lf 6376087579) (lf 3293455)) (node (lf 88520954929301) (lf 34638307581975) (lf 7181459491) (lf 3408193)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 8389501005) (lf 3457393))) (node (node (lf 9887797121271134789636) (lf 1035927981531652258) (lf 5839151123) (lf 208915598770268)) (node (lf 86321931657363) (lf 16040452263) (lf 68725718491165) (lf 3522841)) (node (lf 32437673615379) (lf 1531963) (lf 1062977070778040516) (lf 3490125)) (node (lf 10805829785) (lf 12953452704) (lf 7449960551) (lf 3506557))) (node (node (lf 11678236816) (lf 58827831861283) (lf 121510599237843) (lf 140204511707326)) (node (lf 7822230218758660702340) (lf 12953460881) (lf 121510330736797) (lf 3260711)) (node (lf 51129505521677) (lf 35738356244511) (lf 1071984270166999238) (lf 3195229)) (node (lf 2886000675) (lf 1630279) (lf 7449976881) (lf 116560312827956)))) (node (node (node (lf 4630618117) (lf 11611185315) (lf 1679437) (lf 1859763)) (node (lf 7674638256168252833928) (lf 11068532859376786243596) (lf 999917878962176150) (lf 3383707)) (node (lf 118209782210711) (lf 1482805) (lf 122060556402896) (lf 3424567)) (node (lf 6375596059) (lf 106115691372719) (lf 16846282987) (lf 3457383))) (node (node (lf 84122371432581) (lf 56628540137507) (lf 15906611405) (lf 17114816747)) (node (lf 29139004465171) (lf 7449468971) (lf 14832853147) (lf 3358995)) (node (lf 119307280507017) (lf 1396149973036613654) (lf 15369789603) (lf 3522881)) (node (lf 35736342749209) (lf 35738356162593) (lf 68726792429613) (lf 3424627))) (node (node (lf 95118293082253) (lf 15637815461) (lf 14698602707) (lf 139105000063196)) (node (lf 117108525670547) (lf 3288719405) (lf 14832853205) (lf 3326235)) (node (lf 102815008792731) (lf 94905178124557991190806554) (lf 1062975421309026468) (lf 3473749)) (node (lf 10805813401) (lf 6778691653) (lf 8523735087) (lf 3408255))) (node (node (lf 3288473613) (lf 102816082665643) (lf 121510330671253) (lf 3162371)) (node (lf 47830433718291) (lf 3959857203) (lf 1826911) (lf 3244331)) (node (lf 10478164982626875817996) (lf 69823350956087) (lf 1071983720075411622) (lf 3211615)) (node (lf 11208532131) (lf 1884359) (lf 1657385143260479536) (lf 117659958689846))))) (node (node (node (node (node (lf 141839281831940) (lf 1753174) (lf 141839281831940) (lf 141839281831940)) (lf 1351717) (lf 1477237857751449668) (lf 1007715)) (node (lf 5436088337) (lf 129205167022243) (lf 990910679573102740) (lf 3285391)) (node (lf 47832447049751) (lf 3691405331) (lf 1576329145188302878) (lf 3440941)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 860261) (lf 3514795))) (node (node (lf 11074084997) (lf 125906229436579) (lf 5167947789) (lf 8389615723)) (node (lf 82814444134824463330082835) (lf 1062946280693907620) (lf 119311441764505) (lf 3195149)) (node (lf 1253401) (lf 169328347742228) (lf 120960776274080) (lf 3391803)) (node (lf 10805829783) (lf 105015911309487) (lf 8389501035) (lf 3441003))) (node (node (lf 1155085) (lf 12282290339) (lf 14027432081) (lf 9372081034554964132026)) (node (lf 29138736029701) (lf 11879702695) (lf 1810525) (lf 3227927)) (node (lf 972861642219094152) (lf 105015642742935) (lf 59930162520101) (lf 3457353)) (node (lf 10625473221738958618640) (lf 1441187619047604256) (lf 139104127590605) (lf 3187075))) (node (node (lf 918828892453732493) (lf 127554490237064) (lf 51132995624981) (lf 1720444884832075838)) (node (lf 99516071190661) (lf 4362477585) (lf 139103053766813) (lf 3277089)) (node (lf 981871590655615122) (lf 1126004372998078618) (lf 13208364209916567371846) (lf 3424599)) (node (lf 10805780625) (lf 125908377247941) (lf 140203773485231) (lf 100065759117336)))) (node (node (node (node (lf 10872832132) (lf 2080894) (lf 10872832132) (lf 10872832132)) (lf 29140078338053) (lf 1477237857751433224) (lf 811059)) (node (lf 14026940557) (lf 1053944579064422562) (lf 12617996332616565440534) (lf 3350935)) (node (lf 87421443301523) (lf 12148170915) (lf 17114587351) (lf 3391797)) (node (lf 990879889489035404) (lf 69823216672799) (lf 7449976939) (lf 3424613))) (node (node (lf 13221601413) (lf 12148056197) (lf 100344827939109294114897932) (lf 8523833435)) (node (lf 12013723795) (lf 1062946280693858444) (lf 8255152219) (lf 3211535)) (node (lf 1261021641035644936) (lf 99517749035156) (lf 6778806307) (lf 3326271)) (node (lf 12819095707) (lf 140200551866527) (lf 8389501029) (lf 3375473))) (node (node (lf 9887652997286160605188) (lf 15503646887) (lf 6107603027) (lf 208915598884972)) (node (lf 46732801187861) (lf 12819226795) (lf 68725718556749) (lf 3408153)) (node (lf 32437673631771) (lf 100617260679318) (lf 13134568224772871192612) (lf 3260747)) (node (lf 106113677910173) (lf 12953567392) (lf 1067481769849749676) (lf 3416479))) (node (node (lf 1302673) (lf 32438747504683) (lf 1531270608053633044) (lf 140204578824383)) (node (lf 117108525670533) (lf 12953460909) (lf 16980353229) (lf 3309861)) (node (lf 18143888236565) (lf 1564735) (lf 13208364209366475784230) (lf 3359067)) (node (lf 2617548835) (lf 125358554316997) (lf 139654017630382) (lf 139648446742556)))) (node (node (node (lf 2483101701) (lf 10773132750418740527108) (lf 1925325) (lf 2056403)) (node (lf 11879587985) (lf 11068532859376786292772) (lf 12617996332616565440534) (lf 3490053)) (node (lf 118208171548823) (lf 12282388627) (lf 14967087265) (lf 3522869)) (node (lf 6375612447) (lf 106115691405487) (lf 109412288176133265261609002) (lf 3359079))) (node (node (lf 1677795333) (lf 125905692565637) (lf 14832738501) (lf 16980599019)) (node (lf 15944596496403) (lf 7449485359) (lf 104576584825608357357961242) (lf 3326223)) (node (lf 84122774184073) (lf 1396149973036711974) (lf 13060772241828668530722) (lf 3440961)) (node (lf 1318945) (lf 9371810785588483047582) (lf 8389500973) (lf 3482023))) (node (node (lf 86321394720901) (lf 11879637157) (lf 14430150867) (lf 139105000063196)) (node (lf 99516071190675) (lf 16040583343) (lf 12839352759550854397980) (lf 3195163)) (node (lf 50031738707987) (lf 11585104751532957909034) (lf 1062977070778040484) (lf 3375445)) (node (lf 12953329823) (lf 1613893) (lf 8523735147) (lf 3539325))) (node (node (lf 1187857) (lf 10994520702001000833058) (lf 121510330785989) (lf 140204511576254)) (node (lf 7822230220957683957892) (lf 864788446912544912) (lf 139103053717661) (lf 3309863)) (node (lf 51129237020685) (lf 69823350956091) (lf 1071984270166999206) (lf 3277149)) (node (lf 6644097059) (lf 6912925767) (lf 7449944113) (lf 117659824472116)))) (node (node (node (lf 2483200005) (lf 12148056227) (lf 5436448837) (lf 1728691)) (node (lf 1204243) (lf 97318390292645) (lf 972895731106496662) (lf 3178761)) (node (lf 819742003801809042) (lf 169328347856932) (lf 999920078052524192) (lf 3473719)) (node (lf 4228112407) (lf 106115691372703) (lf 16040943787) (lf 3506535))) (node (node (lf 9731907717) (lf 56628540203047) (lf 15906480269) (lf 17114816731)) (node (lf 46732801122323) (lf 4228243495) (lf 14967070875) (lf 3391763)) (node (lf 88520954912905) (lf 11437260579116744491030) (lf 15772475619) (lf 3547567)) (node (lf 18143888220177) (lf 1441187619047604256) (lf 68726792233005) (lf 3506547))) (node (node (lf 95118293049477) (lf 15637717129) (lf 14430134419) (lf 16980476124)) (node (lf 117110136283283) (lf 4362477615) (lf 16980353243) (lf 3391773)) (node (lf 102814874558611) (lf 105015911211163) (lf 1062977070777794724) (lf 3490133)) (node (lf 106113677893777) (lf 5704818693) (lf 69826438324327) (lf 3441023))) (node (node (lf 2214731785) (lf 102815948431523) (lf 990910679573217476) (lf 3187075)) (node (lf 30238650343447) (lf 3557187619) (lf 69825364451415) (lf 3309867)) (node (lf 10478164980977407000588) (lf 69823350956079) (lf 1908841) (lf 3277151)) (node (lf 11476967587) (lf 4765294601) (lf 13577299093589848621104) (lf 1490998))))))
set_option maxRecDepth 524288 in
private def p2487842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fe1198556937b087413f82a4937709fc10249b982be06224dbc6250cd126d602e81d9031d26ce3e3867d000d26c6081812e8d471f0c35149af85de0f3209fc091004a04fc02249ad864226ae432846c8ea31d4420949a9861a0cba4d3c23b06a5269609889a3907e0f224d0c5a30cb9266e09986d393361b4a4cfc2fb133b032c190499b8f0e1c54190499989c6131245fc34f069a0b4c45f43498692096419649978c3e0cba4cac30b0659264e196861f0905264622683dd08de23142a5498f8b0a0f7c4c6856b0ace08f42ea882c931b14c4299882c93171824236498981fe03ec41e496387ba258a4c3c44d0ebf11b43af87870faa19424c2c61108d9260e3298981922e11b24bfc64f111618124bec103067123361fb856a912f091c44b42eb85e60bac03a4791919a1e42460c8c10da51b562d7864e8da31f14368469b8d361b52357c6af00d925ee435813292f30fdc4bbc52b0acd2086078832a836306c40b5469d8d3a040c410497580c60ab238cc1c1018a1c624b9c2c50519253e127894e92e310d4219865e92df08c4194496d8e6e20424b5c43b0ab925a631a880e92cf081c196474d8e9a104a4b2c1c10785258e295854a92c30f742c3855092a702b44a9495f87ba22d24aec11b069d256e065846e92b304641a6413b827609824abc247069525561f3855c8e9f1ddc343c4130d0e1d3a101c2cd04060a3a4a9c1ad02d525463c386d2929f0d3c1a580f906de253609683bf107f20fc368492d8a721624496494b926a08cc13385570ab610e401483f090bf075442f494982320d3a4a3c2e30b6e250a476c62b070e23b432749458b12098a4a1c62b06e2193c4a0c84d078111ee23d83f0927f153449ec6070c9d22163058884908b0bec422493b81960c9a3b1c7db0ec524e60f282f507a51cb603683930d871acc3d5872c81a7001c069867d0f8e1b0a49bc3e708fd24d611983ed0ab524ce285845d093524c608a8074925f0df41e0486790ce1c92496c2210aad1f663ec87db0e1924ae07484828e93025c16580748cff19fc3a4841292531894327492785fa0c94492c8530c9d248e3e287d0924316642f682d705a20d9248fc44d0921020e2058083080d247606583210c2211ba48dc52b0ad124663188356907720ec18f49178fa21d6e3e2875a922b0e1c19c49138c161942488c90900ea05741d48366921309f4484490f889e1324238490d8a7a155a3a5c74b0825242e181837106b124261d38364920f0c2c195490585fa0c92481c3ad075e01d2480c50f0ced23fe10e826091fb1a74392835891f709fc1b5468f8d1e1d42370c6e102f10e661cb839891f306941b3836b11d306a447448f785d201d247ac3ab069923ce12583a706911b8641386e0852b0a5414e859104f523c630d848091df036c19548ed8cd2220c3e5489f84d207f41354797913e1e5a475c24b00e923a6167807491cf14e42aa48e58b92155a471c22306511b7e3e786de91c322a419348df8a72156a46ec439086e195a46dc24f04cd236631a86568e1f0c9c348c6910e1d235e06b832c911f19041b646918d22223a46ac6250b7a193a469c8490ad5234626988cf8c561942466c7b70fa5232e1238315069d232617d83228d2b1a543c848c786160ca21ccc39900e923163c887b70eb9230e125839d06a123063c387d485930b2445fc1a900e91a5619286950e251b8e34d86e28e131edc38448bd85da01d245dc7b10f1b1f3c3c648b984da0daa45bc21f06511b2e22c84808d171a2c36548b5889a11ba459c50f093922c63e486d68e0b1f3c38248ad915a1c42451c0df114522be18880d7065522b63e2870691570bbc11482609153207c39a48a78f921bea452c30d0651228e22d80b28f1f1f143c746938d261d6c23948a18ac6199a37ac7ab0de9221644283c0913f1f6c3d7489d870e19a238cc339025a1c643ed86cc913701b420986af11331f243a5489786960d3c0d98120912b13b4240489389d61202448c84d079121161be88450781223e39a83c8911b115c24f488b8f9a1ec2444c8830f5d221e18880df06552216333887190e21f623cdc7c50f351c8e34d872291071f6c3ec48818f361f143ef487f8c76188243ec45b0c4121ee29c85890aed21e60d680ad023d21de3ef871d8f8a1c7243ac7df0ecf1f143b3487388b21882438c7db0e651c5e34d871690df115c24d486d825e21ae38787cf0d9d21a62d1864e8f73184c32887b910cf1f6c3e548658d321c52431c0d908b61202430c4d30ca1217e0f3807490bb1ee4309485b81e20cba35bc06d0d1e1ada42cc211063d215e101825485270d5c3278293078120c6418846c90ab0bf4329832110a7209c3e846998d321d7a428c2fd0641213e1e1884d8e6a1f363e787cc9097118431048498f16211e3ed8796908b0cdc421c73310831f6c38c483f8f8a1cda41ec00700da1a043e486ae8d0b001c341c6850d0520ee38988398f6e1e4241bc2fd063d20d617d831e90670bec190473d8d361cf2418c7350eb31f3c3ac482f816a0cba416c00708261a0c3e1874c905713ac32b48298e6e0bec18f88278d261c42412c0070d1e1a32411c62b0c9d208638c8338903f1f3c387481d84520ca240dc315069907460f081d100e920662b488178c1e0cda40ac23f0bb615a2409c8010fe20dc4408c2e30781) (ReplayFast.packedGroup 6 0x17cc2034ab584522292559c81f0eb22472558c17b0302066c02986a70d5d047e0d3811e955f12ac30f84ed01ca1202556c7710e3d2aae23f848100660fca554c0af02492a9e305866684a7273c1a5834d04a624c2552c2870409040618a8317001d03f608080fd10792a8e18283070d012a86287886e953f186c24148919122195254ec9291117222c2fe4a9b90721f4c3274a998c9e222c2fd4a978c9e214c18f4a958a9618342354a9386b202940acc35706b216440ac86dd8dba1d42545c44f09922a2c3284a918ed61c82349c6930c992a3e188830f001d2a363ad878f0aa2152c103860d066202d42374385870a0e0c34446938d261f42545c7d10eb611aa544c45108dd2a1e1ba83c303220d62534c30301fe29a2542c60d0ad52a0e3a6852f0d09293e3a5838d149e226a540c05f031d29fe1c3866694fb07141e44a7b8bae199a3a7c74f09ad29e61d0834c833306641ac4a77899e16d43264a75838a28ba539c45d0c4129c63b1849294df07143444a6d8a7a1572535c1bd078529a61c28338949b28f452685b10e950e361c7838d0d5d299e3d3874c94cb1bf413d44db8eee136a531c74b0eef11b4212846e89b71a1c3bb84da94c3008452fc6810de1297652b850494b706f41ba83c294b3172432e4a57889e12b42364a55819621421c5c63103420e2a529c195032e19a20e4c6e5039129463188389149f17743334a4d947a15441f1874a9497174c2bb46f58c620dc418183c30e6621043928883122a0cdc48c8359148e19a433380fb01fe0b040fa84b502b2090c37a86da9493032c5164a4786ee287a522ca1906de0f2a521c4fd148317643324a3f815603d251ec5a50a5a153251dc0f902590e2e1c58668911322242fe4a398c6e170432e4a3784da0a6251ac8a9063d28ce1bb8964945b21441bb8a2c946322a41e04a2f8d222142516c8a9078528ae1bf83810d1128a607c812e944f16642f54a2586960d3c0d980a90241288e3b186cc944322ec2fe4a1f8c62286243ac66510ea123250ec5d30bf9286e3188377078221c64388a198bb2199a1aec06d06d21bfc36d827902b20d7250bc45101f61ad250ac45108d9284e07680db001d28462d9896091df0c444774a0f8b26283600386ff04f1282e32d865f0c6e18e4504c5cd083527ce3bf8504933312d4341492784de20f2447c3df08e520fe2ad855708720fc23edc83f02651f3e0d680ad02491f2602e82a48f8f185c24047c585be169c44d46b384761acc19d47c38d6e1e123e0c313043a091c1a7834b022a0e9c03a804305e209823dfc2ef07951ef613f89f308351eee17d87890642207c38d47b78c8a13123dac53b0c411ea618983ab111d1e0e18d87828f4f0bfc18086848f4b00fc04e47a38caa193c26684d50c4e1d323cec31906d51e2617d83388f0f0bec19b47838632003a375c9b30d0a1bac3a685bb04311e0631589268e6318e44cc447b806611ea397c7310e5d1be639886f88dbb1cc436e46ab8e621aaa036c78300d9001e3c180068ef71e0c3c046f38f861bca376c7c30dd91b1e3e186c68e831f0c3a0474b8f921d2a340c7c90d011dd63e487748d4f1f2435346978f8e1a5a39fc7c70ef5029e39f80a68e171cfc38547558f8a1d523a2c7c50e891d4e3e787528d7f1f3c35f46b18f9e1ac2393c7cf0e4d1aee3c386ba8d731e1c35c46ad8f0e1ab2011c78700451dae3c3876a8ee71edc3da47718f6e1e723a3c7b70e8d1ba63ed86e88d7b1f6c35e41fb8fb607ea35ac7db0d69184e3df86128edf1f0430947558f7a184a3a9c7bb0c25165e3d385968dd31e8c2cb46c18f52165a35fc7a50b2d14de3c48536896f1dc425b46bd8ede12da35dc773096d10be3a9842e8d731d5421741fb8dd207ea053c6c1014d1ad635e80a68d631afc05340898d720222356c6bb011101b635a806c8d2f1ab403646898d6201b2011c6970045001e3448006931f0f644c74911862624422acc5890ab1266622c899892130c4c48448f3862623ca48ac3031229238e18788e290af0b3442b49c185a2270248dc5d91235281e2878520940b1134081849086d30da403647ab89a61eaa44cc5390aad104e20988990ef91a06340800694071f644284a01807e09824ffc7270f9e1f724fec281054d1cae39f872a8e4b1f6c39242c9812e0b224fdc2f111ed27e629e820493ef046c1a6467d800e086433e87c70dd527d62a6860f064521763ed885c8d1b001c29b868d0e621e224f9c64306c927c6140820493df0344341c159000e1a0c36c470184f21a3e209868f0e011bee02081488daf1f2436b86fb02b2001413c49ed823a0d324f5c6190ced26164c2832093d31944429832693cf18641a549e58a1e19ea4f1c1190941248e189864305060d92388c9230e212786021814093bf140c27f889a93bb0f742a546e580da1ab43e386e4938f179433a47ab819e271a361c0cf10a11ace07c814487230e44361806c86d31eac359436386d218641b149239246233a4edc05d03092766115826a93af06dc1e844fb82da13ea4eac6250ca1237e11688de8ab308b429c855893a7113423649d1869a0d2c08a88ea938b18944e244bb897612e424d49cf873e0e7403a48bd85ea22f24e6c3b1076601d24e5c53b0aad27262268492938f0c844e2c711124619424e1c0f909fa12724e0c59f0515)) (q (ReplayFast.packedGroup 6 0x196a5eec387066d244e40f87cd12260c825edc0cd0f4d23ee0b186450f0623ea5ecc0cb08d92f5e2798bd592d2196a5e9c2cf05492f4610787a6979f0a1c3ce4b63904e2d8a5e6c163031523f60a688fc952b16f454a479d8c861e725e5c27d05492f26322816306cd2f1e10a86ea821b0da4364810c930f134c4c346e597160d2c10282cf0769071e37281c6978b0dbc1b886770c8220024ddc3190a8208744dd4a4b8476292a5e1c6430b360db25e0c1630f6d2efe4b484e30cad285e05d8a169127115c4494aa58a862a92580c2e71601125e2298496858f186c1634af980162be243ac62f10e9225e0068896956f161455b47bd86321ef24bcc58112f106ae1d981aa951718a45454a17860e285a4fec5c313f928061788a0092c7160c4b14aa586322a9247cc06f11f12d2e3218b4a93fb08944fe4bbd831e062402f815f001d2eee4be87230edd1e5e3cb856c977314ac22683f707ba15ac585cb0b08dd2ede073822f06592ed617d870d06412cee59d812497670a0c1b54bb186e21eea5d7c5c50cb12eb64298654975701bc021812502912db647788b716da003a5d4c43108912e9e4028457100d2e962c283f715c52e8e04380850c012b8e3b1884715c6124a5d0c24f15952e7e3f2872b12312e76077800e97371c9448c4b9981962cd25cbc39506260d2a500c22b140126864d085fc959716245654b958626092c1d3834a858f11fc24080330152003a12ac2110b662d6a012c00b004a2bec019826b0ab60b1c29c8254972715041248576972306bc1da4b8f88be046c2514b8d8b0614ac4664b8b869e06cc1a54b8980660fc254ac3dd15292e1e2498b858ed6184a2cbc5d504e6165a3c9c76b0f251a562d982110d2a2d6a54ac6530fa21d6c3c78a94932f116c4cb8b83843e08bc0074b77926a0fb45bb853b09ea139420d4b8187d200d221bc483090210dc1f940db8622036c1964b7f835a1ea25bec24b07620d2a5aec5af15362d725bdc263004e09a25bcc2f1007e27624abc31512ad2dde49a80ef0c361212542ca8509252dd62db8928835b02b40d645e186fe17843334b73846609aa5b8c5d90b022dc245bc30f116d2db60768b6c96e316bc54e48bb917615325b7c63b16a12db6117833096d7131c32d4b698fa21e3c2a747918b5e1e445ae4b67870e287a5b2c48101be003a5b1c7d111a92d8622680c509a616f44c14b5f8b360a2a5aec5af16b714ac2c0854c96b31d644e94b5786060e1c19f406181c201840c341ad835a04825aac0c7006e04ca449c4a511251af6286863f0ced125e44187630c4a13fc35e8497136e066c084409384c6024c133495d862e25725a9c2330442003a5a8c30d06cd277e31285af0b0e22242eb85dd0c9e25fc3e58443088a220c4ef8668969f115c25284eb15552d362e085c708352d2e322841a96930b3c169820494e718fc539496b887e25aa230c461015613125a3c98b0c9916ae31385ab0c9d2a0e237860d0a9514b62968a82968b0bd417689cf00ea04541a84b438232129c4464b0f899a2c3a5a0c2110b7a0c7c305864e967f070c5764b3d822a052259dc14b034e051a59cc50f09352cde127834a966b0f742374b33841a08543d38681017a0c82598c20d0d092cbe05e8680965b08ec1334b2b8e2e27aa594c20913d516b631385ad0c9d2c9e2d789288f231e44494486d82060bec065886d13392c9617d8625020625f43dd871b0e3a030c3e687df125219444db8667095a10a42c7874e964701c402247c585ce16d43e24b0986422c243284b2187be11ba556c10307ee2c8424986110c1a0cec556856a96431db43b487230ee20cec307856a963f0cec58ec61109252c6e333887706792c6608183f713912c5e0788894911322243334b15817603243404b138992226a588ca190bb22222587c6290ca12c362da865495eb176457a4b0b8ee21d724bdc0c3038225ec1934b09816a131c2404b07864e0c7c06387a6960b13b429049eb8d5e1a2434087a701720c820d5c1a7035627aa4d5c0cb13561f5c3e887170eb626124d5c0cb122619444ce8609135521d622984ff0bb20fdc43a4b0386fe0e0444d4aff8b4e2bfa580c2df0f8a226c57fc6270c9d2bf62ee85d711352bee012803104cd2be6115805f055e0a942cd828e95ef220c50c4647882a105c2a086470c4125fe2d7858712fd2bd650c88810ad925de2c085d912ed246e2c0891a92f317644bc4af392520df442749eb93d60d32578c65d0c2a155a577ca190c0e159a34bc6970d4a0142576c2e707912b963168ae495d711342464ae986fe0b7c1e34ae788ae11fa572c62f11352b8e306856695c314fc3104adf85761cb256ec0c30da71b4c096484390861e2256dc3b10bd52b6617a83d495af1134236848d0eb21d9256ac76b0e292b4e06587ba95a321743864a238922288c0964897861e225a567c26304ce024c022479f8ed61e7a566c4eb0cb520f61bd883c958f089411b800e93270cb44c98311061e2b1a565c5390af12b2630f8480958f0fb40074ac58eaa1f42561c86506412b060db814a957f03144c0c4d3130223423edc2e30b6e0f14426864e85ab0b4c16a8674802f031c38783c9002e1f6a55ec31b02be0d9a548c97d1522281255dc0cf06fa1eea55cc2fb06fa0ce255bc3dd0a560fdc4c888b50eae1d7442387470ace) (q (ReplayFast.packedGroup 6 0x1cac1e18321150e33b2677c6090eee2b9246bc31111ad318629d8c6099db033c0e34b6396c621624c9c231132533ae4cb848099d30fdc673c5891015323e1968231191d2cce357868916662f6a672c0f916ad2b0656083c499c70bec3d54ce199ae1fe266fc7f904520cc4071c0e30fd9337601d840e99b7161c2a54cd983de090a662c0bf1989335e45b8a9306570cc419583111705335607188ef17060cc2544c0bf15112f2e1748bca99a71e9c104831e99930d94664836a90ff150418c887e938721044418339138626da65bc5d9196d334657e8ae50ccd333e33586690c5e2bf2666c44d08a2042a50ac0bf1429332e17d884110ba2fdc11f8ae4999306bc0b3484b8636212a0d4c63b01aa0c6c0af8abd06d60a0c13e81a9030a062403184e70835331e18d815f1766106a662c45113592fbe5f783c29987033c4194cc1909e275265fc02f07e532f6186832a835306a41db4c9582c6325265dc087038d32e6186887e985f1d743038c2e996b174c11d857a993f18ac64f4437861610dc65a8cb8886f0104075832d043e08c448b8436997303ac1968bb7043e003a65bc847110615a43038a40996b035c088814698fb03940a3814518fa010408088be91b716245a988da944317645104cb3844209824dfc9bf07e21552658c0e9001d327e17e8c9e995f0a0c621c53b0b412ffe3b18bff18852aae22c8aaa89ef039427b4c9984da08123e3c15d193113de27b87c70cb932b64548c22995711540508492995308744fd8260961711341ee8b0b12f1329e1258260994b0f0c1e0808505b6071a651c6810de20902621c8830ec6211c24686090c1a19a4621856a839b010407081cc98fb010c0ec8140839b05040e68c7c91d723ac1a84ca1848e003a5f3c5310bbe1d4c5f34c9f95a220da64ec63b0cb1261640f87591309326e4da8074993307340c24c9785c20f224edc15f13b601d264ac4e7031112f625e81af0309324e0b7835881a702840694c918376070c3444bdb97b60c7a128cc2104a2003a549c0d701ce003a454c8a9106d06660cc8a92991f0cb41178436991b093c1858541043e1b92645c8b7065632141944ae18c6e2b82644c0df01e6003a205c20d0d01020e20580830075252e30e824f12960402643c441080d2bee1278afb02020d3a495c3ed12552d161278b44938f18f44e34c858062003a641c24f168a09a2640c041086d2fae0808beb001d08de1f682370ab9120e0f281d300e900a62418029086d239611688e498ff0dc44004117828a052c08b804300e930e61bc8c3898fb076403a4c7b83b2050463cc0e101aa003a5b4c3d716d2193a63bc34f06a231bc0804c758bd2319a47fca0105e223fc0074c7389d2106a4f6c075139a27b2638c9cd13a1015e1198057006900f601e814a9117222c3274afb8082093c1a8834f18be2bec1648140929716244a54c6f80821bec0a382c900620982636c10113ee003a635c63d083531a631a867298cf0fec2be4b9d81ba2e72632c5e50a7e15f2631c5c5083531862e0855c98bf093c5bd810098bb168c2db855718b708b43f84c598c7a1ed262bc5890a7224d4080862098ab10942034c5387560c4c1a94c51894a31345734a299452128a624c4ef189130a62758457094a18846148ae6989f134c4d64c4d87ce106a625c4c7119d31262e388d88abf0f9c2e5855e87d313d41f444e38cb62f7c271841a91eb0c4c47a493f927e0c7a623c6351599311627784df08351fae27987ea988708ec1b78350988306b41b34c3f8162131223bc61b08ee157261ec61b0b46155a61dcaff113521a63e8886898730b7c1e044bd830a063c25e816a87d303bc1f48486986f280400745bb8b761d3a5a5c53907ce2d2c3104c3588ba2d32619c865173130c623f8033090130be41c854a938b271418f4c2d8c6e18e420d4c2b941613bc26f841b0c6e2eba614c481184f00cc0804a35946a0f22612c8050fda13dc4064c2386ee0f0a610c313069d2b8e2c283f702062b8a60fc6f31455307618989589837030c41946ef8172031c412421782062b4a003c0070dde085a607cc0f0ca1306617185b71539305e185896e982b04dc1304c138afa15fc29489670a9930461fb848c981f0d641e08c0d89621f12605c1ef067530262da8c0789aa1952602c5b70c9d2f6e5ed83269807038c4834c018c76197248bc45b001d19361ee85af08d6245c3264bff81f212525fec111069d00ae115802b055d2fee11e868097f308a41984bdd86062f72469c52b07ee234c4b14bf785f60df419b48ad915a0a5a5fac221043a173a510c2e3144120ee17d8255042220ea510c5b304aa16045104b9597162e5403a4bf38782213446a4bf1833e04b25f7c8a910652fb63ac878d150524fe389882710721f4449f4a3194620c9a5f5c25106952f9e3ee866690d721ac09647bd8fa2183c3c7854c85470a8c4de827f05461ef418c8be702ba0d8c1b582c9169610f40c54be9938619a247dc0cb0fd11ef613f82a3043a0ab2151c00b11f6018c15187bc937709244dd4be793f626f24aac8090b5e2032112c2250b9625525a4c5c317cd1e7617d897c854709fc00588fb0632018c02e841b0732240c2a1879d0c8606bc48883b716920b5c15185a097cf172c20d4be58b5e15425f1c0c303821c3a5f0c2fb146a24ba5efc659087a) (ReplayFast.packedGroup 6 0x18bc19c848b0a09024e1ae80930196065c37887fe832f1c3c1ae809304ee202c312824f032e24a44aa887b0ba6199c68c87dc832f18943e587d711061cf44db86670786065c2ee802081271c3c1ae862501261ffc17d87ab121e24a44ea895508ce231c40544679142119c3ec40938fd21c3c4a087f106ba24744948955045a269c4008ced1016093c2c4894b1716251404988f6934f2754263862510c21fb43e08a6118f20e9c1d48c9a923b18943e587d7121e220c48d8a190cce2024457c80b0ba6329244cc58911311c3e1c0837f06ba22bc3f4870f101600844948955118f162429c8c5c80431f5c3e8873d0e2e1d6c4ce893b118e008448e48c785fe269a457c37710020df43ff831306fe0dbc60e8b37100e202c3dc87f10f8222bc5308585118d2986189862510c227543f684c703ba248c5e48b710835231e2ec87cb0fae1f4442387170eb615a2457c313016a033c3f689231792106c27889b513a115a62268321064e183c17f83010ad20904530846e8f7317642c28c188deb071417383c686bb1ee46798cc512821fe43f88229115e200446387ff06061bd40de81c516262104392835d17ba07d448c4b138e661f2c589435d860618944208725110624541ac8919136e199c52880fb06b922be67989410fe21fe43dc8cc5115d34561518bc906ca2af413e8283001e074420d805f1a2933ce1be837706de1fe440087ff061a2cdc405879112de20225fcc7f1115f1f0c5fc47b9915e1ee4679494185c625045ba4cf38fd2243c66f8cc196ea1fc23dcc62509a6218466087cb0fae070c0dd884111061cf450c866707821774171880b0ff21fa43f886890d8e1bcc64687ff19e6200448a8bdd0606333412181f70f7133ce11489bb183f2a4c19848af86fa1fe43f487ff118e22bc5c142d38c5a18bc30482d296e3018c63c818e95db063c02f800e95070f0c33381bd038a2bf23ecc37d0c4a28643ec883290ef21dc5234865906621944af494d838203144a642778c4a09dc50c87d914a9292e1ee85871506152c05d80c90a5925861be891b121d1bc641988270e6e1f445894277819618942ec8a190fca1f7439e87cd12260f0413b83c28a5f1d2c3788242881f06f4525400787ba2584207854b150600dc29780bb000d1a763ab860f0d39269e3d389eb14de2bb2238c0cf12361d843f28a190c161824316862f0642209c39b83c107860b9c16f81bb11360f8c268847092371cf438b83c107860b9c16f8cf28f2317642d7862512521e445b887cb05ce0b7c42388831236199c0f7837d183d25e637982409103286444089788adf269c2b74bc78ec21d6c38b87d1133a24ec49488d50b560bfc1808bc69a3b1a2442086f312fa0cf4182824290ef21dc48a48c1838203144608860998f065c0e34a6f837a29ba581c35714ef07d412149e983a2062a487c6250f961f5c441873d0cce26dc1e083c30bba065c17381c69177057c663818884ef29dc26482df037a09da387c5d90c4a0ddc1bf83810e1e0b9c515890f117609de3e282e70d5e229c1718b010e961f2c3eb85310dd21c5c13b82ff1339243e06584c9121e27a2387c70f1177133c4d5470f81961c3c0e2801787921cd400b88ba8e1f0e041bf870f0bb21894515890f1606169c2c28a9c921f032c26486510fae1f4438b875b133a243c68dc0210f4d2c4e3128a7706fa24bc61c83c30ca22bfc17381bd1625331e27084f1198e190c20d4d199356133c0658ab395660f7c45d48c1918204b268bc1c50072269245dc7cd15fe22ea662c1c119892136426886099db0bf41bb8cec9a2b13c40c74c1f983e0902689c30b069e02a46454c6d92ae31b254dc587153534462d783dd0c9e1f443ad878f1505343e196826100822a3a686c8d50b7a1f443c789629a17010c0a542358b0a202a111c2350446003a646c3bb0cc20c2c405824f069e04445c18907114a32345494a9b87ba16bc54d8be49a1308c44524d07899e1d2a608c44d182133e626486509773160c5dc41ff901a2a4c31d81ff06c91e7e1fb89c90f3e15b25c8c9d10086079c0a54a4b838a1aba486c84111062f74525866686bb164c25a835c844f089c486402f805e0fc258dca130fd91f0e3f887c30fd90ade15982b716351f0e1518a128ef714143bd86f689f313e467c44db8f861412169c4db131502ce185832d045e087c5c18c6d0236117c4ae80b305a62e42682c3d915f9340e00986969a030c2c65e80ab191533fe3f8881d8616207267ec231101133ee2da8afc99f3171c32e4cf78c76196a662c4d319811146228885c9177207c48983210992299a387c625019624ec3878827038a1f444ea8a7715fe2c4a2fdc8bb0bf525b652a8377104e25b235fc0cb0dbe207c4c28179133a24ec26384cb09a2006c305860f05fe0c0432e86850b461afa5e8c99d17a224ea5e6c5c505060a9a273c4e717991afe3a685d70d7d27d63c689f4994b093c43d4be7860233125d6c8590b7a2eb2561c0bf15862a22450c62505f61eac1be8be711421c3439987cb106a20cc652892913aa007c05f84c9099e1bac4c681ef0ede1c8c5fb48a185f60df4420888310ba22845fb4ca586fa0f0c652819314a621dc55c4cf587820f0c61c808519e706ec5994aef8bb2211c4418aee99e30874124826499db18c45238a1b0fca0b9c16f873d0e2e)))) (q (q (ReplayFast.packedGroup 6 0x704062837d078e1cd43c687590e0a1b7c4a680ff01260c342dc8049009a333c52b8a4a835306a4169cb6d0fd906a6059800709121ffc0b880c50382202c2ec837d03520b9c16f82d30fca1f8434d87230ee209dc09980ff01f61abc4058235006e2fec40c42d38bb20df40b88a190cd6182c317871901fe136a0d4c171018a07042ec837d129a0f1c07f87330e6a220c3ac8a190cd61824316862f14ba1ddc209400781661ffc1be8171063a024c40381030352158416987ed09e60cbc4008303122a2a4438d871f10821c7427f85030eb21e343a387330fbe1bd44098a5105221c3c66888090b62110c2c38006865f1fb4330830d0c7619742d1892109160cbc1148b83043e057c55e836b059e2d7a245c7ed016a284c124880707f615ec2bf85891012264434e895e85a705c4081844d06fa0704062894d04ee288c17382df0d9a140c68e41a981661ffc0b888070206202c0d48877100106a604980b30ffe05c4081837d101617640ba86cd04ee1fb4279878b061a18ec32e85a303520cbc103823116b620220d4c09301661ffc0b8810306fa202c2ec81750d9a09dc3f684f30c7619742d18757016a1f0c16982e3046a2c420bac84111062a9c4be40b382e2024c185848b0fda07040ba881d0fe20b8c33083bb03520f1c4038733110613e41278d13197a02ca27cc30b1016176433584fd19160ff45c7448b91de322a0d4c171012605d440e87f105c60c2c0e080c5129a0f1c3998847110606a44a7880a8353176450f866b1002122c452897719f905d61b78377100234045b741738c7613cc5e484f91472106a0b8c1750a5e06a40b887330e6a1c94441881f0fd21fb466a81730ff105c60d4852f02e205d41f148e5910621041e083c305ce1eae3d581c687c71ffc40086b918460f0461c808507c506a6297817102ea024c33081a887cb32ec30241a987761ffc3f487ed03ba13cc35c81a90fe2204439a881f05f618ec41a8321042202d44048c9507c91eae0c98a530d17182c19c41a983520a8c1c5cc7915d9042e1818631122a29442fb838b0dee1a2c1ac80a502151b1e4208725110632443798a470bef0c0c3188b0317b914be2978735103e05c43ff8cc30d7116e631d818102f2131c0a6865d06d6168c51b4411882216e4026827b053114be0ba86b910220f041e181bb05be0b9c067817102ea024c3ff87f105f62aec4198c910d5e1adc38687150e261c5c36386f30f0a21044418699107233345fb852f0bee33bc333452f9106065c40582430e1e07bc0fb8809149a18bc3b745018a02068419c833d0c160c143338a190bae14ba35dc44f0d75065e42085d9032e286235ccce10fd105c60ba87e902e21ae43d587330e6a1c94441881f11ca05ce0ff88010c620bf442888370cd20d5c1ac80d103e205ca472c7ed18061fe2387c5890e1d1eae0ba87ab0d7205c41e082e705be0f8e1e183e31001221612786150c32252463347ab82e21fa40ba83c105c6337c3f846b98fd205c40ba86b901251b0e68580748d7318ec3f68c0303ba13cc3fc87ab0fe20d741718811016a1cd439c818f0312325440f878d0ee6057c35c880b0bb209542388885101215fc18f8b4d040e2bc235cc24f0b52010c04688db04c220241038a1088e317644d043e3838e239431882fd0cd227fc5434173833a26620b8c7e908e205c439987351106207c4008a47191a1b0c3fc417188e205d41e082e3078606ec04288010fe218c440e87f905fa033c676832110161c3438a824f0e4a220c1ac866702e6054c0b885d30bea17e457e887b0d720f8c40448e587860f040428cc68b530c4c5ca42338b5208ca10bc21716490b4e31282d28dcb0c5437248df80f2340a469c58915f518ce2c188d28b2f0a8c5de42338c66165a012c2330049231e1808ac280af00fc02b48b18b12237a457c1e513c1089629e8224914310ec65f47ab8546244463c89b48e1f14e44724471812605d423887e88ad3010c13044718c76198466b87f9019e0d743f8890908ce202c2f78471101229642e484ef09be32bc20d44678f820c4c1278c21172a044461b435d90220b8c39987351106207c19383210422182c4428809143222ba0ffc0bf06020c8208ec11d00e905d61be837706de024c3f488010ffe18ec18981ff0ff22cdc40581750fda13cc1b3816306ba1fc4510880907cb2d3432e435d862634543e08c7882eb0dbc1bb880106fa1ffc1898b371016176460e8807012607fc3fc837f019e05d43998735108e207c3ac82350ad105d61bb880106fa1ffc0ff87f906de0c4c59b880b183a201c59f817482ff070c1e441759456033c226838106fe0ddc23383bd02ea182c57284d1135905d635788b1019e1134400863b02ea1d5c3b088830e2e1b8c5208bdb16660c8427f880906021e9c0ad801b041e0d740bf4175819e18ec3bb846d08de131c2658175113614c4378870d0e26217438487a70e1e0f943f88a5910111c3e2d4820f05391bc65ed8d1b0641119e51580cf0bb20ddc400837d0ffe0c4c31d838106fe0dbc1e482e30fe20d9c1b2814d04da14143b08cef08cd141638b86e317b60c840bc801b0f4d119e067877708da131c2658a59113620242988b330b4a1ba4386435d898e29643f841ff86260dbc324890703fe0ca213bc1c1018a04b2049c0931019065e3358aef0c16) (ReplayFast.packedGroup 6 0x1adc37987850cba065c2d1824303ee153209bc7e9056604343fc807d09d612ac4318497100e0fec0e1808517420404007880b048e088429e83f7040a09b42c2813702fa200417e8b9f148d05f603e87e903860acc27584ab10c602140078221092e201c1fd8ba110160fdc2c28101048e14f4102813715de1ebc31d87c10fe20b8c23841378bb2091c0f687e906660acc27584ab06de0ddc1c0837f02fa206c40080e5022a04dc09a87c1050a1fb413087f100ea0b6404d80770a3e28ac35784fd0de6229c120856d196e1e6c38187df08222b9433241c380fa070c40487e9056619841dd84ab092e0fec40384eb10c6094440086311102202c1278c77022a0b04005804101d230c4163814b0c3e15f442f82d7166d0b060078beb0a820ed416b857c84a31fa415984ab062609440be83a9074e217c3614251862620242c3807d038604343fc87e905661984255849707f613ac43180e9001e091c3e087f10b660b8c510880b0a8221fc128857d1716116409a85d30a2a222428f8607088217ea0e1c8090fd20acc08687f909d612ac431836f06ee20041898b3702fa202c0748a21001e1f043f8408587da10da03ec10d0ff20acc33083bb0fd201f40e187ed05821ffc41a881f01090b0627684ab01ca121c4788aaf03ba31f45c8814b02220d1c0208043001e16a437282211142063a0e1c07d101a189408687f909b61ffc17d8835138a1c3441384cd09aa210444187370fa21e1c55c89b70cce0f0c49482c10342163c0e144db8566136c03e880d0c4a04343fc87e90956125c1fd8ba1101614bc32884c710c613e42d28801106e139c38645a589560ea41d3885f00ea010c0a4814b068e02d40748a31001e0b6465944f98956218c27c80b501d228c400782d9048e088460a881a8a5f1f2c3eb88830e7a1c5c2f083c317b6324227ccac902f9139e3128af689b701f44068625021a1fe440484db0ffe0bec41a89c50e1a209c26684d51082220c39b87d10f0e2ae44db8667078616ac16081a10387070c44d44db80fa203408687f912aa24744944497968604641fe824f18ed10de074848680fb1fa415984ab06de0ddc1be88010ffe0c4c03e87ed01ca2e4203ec36f06ee20043f4837d0ffe30744038313166e202c1fb810d0ff2203415984ab00fa131c431817d016a03a4193800f104e1f043e88cc082fb12ac5c8407d86fe0e041be837713aa27143e587d705fe0c0439e87170dc60c9c5ed80cd0db228ac648868107921b1403e849702b605f21e3c5d90b0a159a1e2cb4b07f90ace00c8804810b1cd438d87dd125e0f0c3c3808505661eaa1dbc6630acd0d7e2ec8c190c4a0ddc17e8a4715de2bd43f287cb0e5624a457f89d506b20d5c2da84b103ea0ae4380435d88b2313424380e9001e089420d432f8c2e190c32282f9989a11fa111c829102105ce4bc874c82e318944db866713be140c27f85dd0bf20b9c668868907b61a8c5f2821519b900f6074803c82b30bec312870d0f9620d45848929040e30f2086c0190fd2201407584ab021a20342758cea821b1fa400c8805021a1ffc255837d01d6264c25580eb132e12042638625101232040a58651036e217c3eb873d078a0b6431287910fb6202c3f8824d0452343a086c0190fd220142558436816710a40ac40539176088a00cc0b300a600640b8880114aa2924318896d05fa1c340e081bd0e4a220c48c835914a2199c33484b5081e175c36b40b381661fe2029c01906ee2002015c24f06a5006602980190166024c0b881270cc211941dd87f90fda032c01587f110221cd41ae881f01eb20cc3ff402b89e618ec151802b021a003c02f80f505e20ba403a81d102ba062a086c31b02be2af41b582cf050607441db818b117606d40318461083503d6115805f179a0a94157827d0b9a0744273841a805713cc31d89110056078402e82f10316063c0af835f01ea00c43e4405386fa0dbc00c80930c7602cc0b887f90fda1ffc065831306ca05cc136880900a600ac3f882110b6622b4193402b86262f2431d8abd12220a8c68a892305e200aa029c313179218ec55e82d905c61fc41518d15124600ae0078a09005500660b880c50166024c3fc80190e661cd4441881f0eb20c84419860b0c221ffc029835d14321fc4405870f17322022029c0b30ff205c406280190e6a207c19082ff0c1e182c17c81ff12761b7c39e81c1012618ec1aa836f00a61fc41b2836704da05340bc817b0036131c26884cb104a29643a888090bae16943604053870207fc06281c117a21b64515804902f20604265815a803305c40e083c302e2070457483c902e202cc3fc81c1012618ec1be87ff06260dbc1b3814d06ca09b435f86cf05ce28ac0b880c5038214143f2876107021adc3c286af0d4e0b8c1be8cef026604b400c8a5d021a19945f388c70996341200cc0c5089a22d43bb86f10032014c37041a9898e274a059c2d303521584003848901661ffc1be8171065e2004181863112ca1ccc4208725110629a41ac8a510cd2054c3bd85f6865f05c40e081a9000e02cc3ff837d0126136c1e38733110613e4197880889f314e42c48231197230d42ab44db85c6122e61587f0865f024c31d865902e2070405987ff06fa0f1c39a878d000e024c2d1832f0fe217142e6841b08ba32e4294858713b90cbe0b880b30ffe)) (q (ReplayFast.packedGroup 6 0xd642d5892913aa28cc4db84b50b750b1e03e880d1012014c40080b30ff20064121c2b7100902ce1bb80b31846296c1e081c50b5e090c16f8929042a083459587d6856f0c2c105c887191505be58b873314661fb2029c80d1012189403e816f0ffe0df402987f9042e0bec4038019100a2e9c25289c30e1a1ccc41a883307860f0410a820d025206f40e282b713d5014e03e87ff101a0c340b9820b100a014c4aa8af284171ffc1be807d041620320b9c37d128105be404880d00fa19840b987f9058e0ca419e87ed0f22202c0498805094a0d7c0b787f086bf23541088bf30fae0b6c1af873d14d50ca640482c702e61fe4189880d00fa0dbc1db87f1076a202c01589bb01f2046c00783290fda119c0498805094a0fa2194c32900f90ed6406879110110b1e03e81730ff2203440383b50486085410682c688cf0c4c4918bc908350cf619e8240876b01f440383b5100a0c4c093836f076e1fc43c8880b005603e40d683290fda13b44918bc906c6106c13e806313d10ca60e080c3025a1b3c40f8329064d0ede1bf838111aa08443eb835f0e7a1c5c1e48b0714dd0ed61ee844d12b62a2c5e34173901a189403e83b502e6122400c8805174e129458b8ab50fda1fc40e087da841733145fc417386260ccc406862500fa049c40383fb156a1fc42de88d50f961f4442388830f1e26dc33384ff0ba605cc405824f144a304c2bd41738a56160c2f08b8d16b6177c2a5820b07b605ca1dac313101a0dbc59b880b076a201c636834d01f20edc4028ba7094a03cc64743b78c4a01f468688c117f10ed6189836f166e202c2c1852b07ee2ad43f888d50f96211c1db8bfe80a71fc40db81c10fda1f0c029885a865f0cbc1da40b387c602ca21bc5310acd1046189882087e70dfc1c08a2b0a0a1f5c49485ad161e16fc44d43e38382030c51640b385fa0ddc31287330e6a1c94441881f0f9a0d644db88511252233c0ce84b5017202ca1dac45712661ed462841c3820621043b181c28753030c3dd43a78382030c5f7436d87020dfc4f5435f91aa0b843eb86890e2e2c1a194c20d042a0844194421786fa085a19ec20d042a08440e080c307861cd4194c81f0f9a0c8449485ab161e0c0437542c78c4a16bc12889290f961f5c44187170cce19a42ee850313d50b061bf80fd14561e9c369425185ce11144bf42438b5e161c49487bd127d09060e080c311c20f0a0fbc883108218c45f4891483872c744be419798622d920bec4ed02eb225461880dd001d05be22b84ed112a2b9c61880dd001e0fcc08082a30c8d05662568453091904de58387a715a104361988329061e284a085c103108205d465a833c81b3137463940ad81b232c203ec7e9021a1fe415984ab026e02b427581710a7a0564400819706ee18c417e87ff00fa1c3c2e4880b09ee291c3f687e50e7a1c5c39583c306b205bc419407d821a0acc3fc8137015a1fa425584eb02e214f40ac81970ffe20041bb81ed00fa1fc4409820f05c61ccc50d88410e4a220c085891514a207da0acc1370fd20acc08687f90cc212ac05684eb02e214f403e820703860c643f882e302b205f43ff884504762a9410282850bda0904405858917250906497873310822ae439c8773110617642c28aef143219ac30185650c1206842218445199505f627584ab0c76125c40383fb1742202c2c283f715de1ebc2384159826e1fa415984ab015a13ac0b8836f06fa255c3ff40ad856604dc03e8207101a02b4400837702b2131c26e84e913aa106c3e5853b1106291c0be4159815a20041bb810d0ff2203415981370fd212ac0b8853d032e1ffc120880b0b12056462e888312522bcc52886c7121d090608687f9101a02b43f482b3095604dc0b8853d032e1ffc40084650fb2161405a835f09020fdc5d3419780fa081c33083bb048e1b92056c80d0c4a0acc09b807d040e02b40cb84c709ba13a44ea841b0f9614ec4418a1902fb202c2c48557169205f20cbc137015a2034312810d0ff201f410387e9056612ac0b8853d0632065c3ff89410fe226ec13f880b040a286411d87e50e461e1a0cbc7e9056612ac09b8171015a20343e0817d92821fc2056c80d0cc201f410387e9056612ac1b7837d0ffe0c4c59b880b0f721fc43e0817109ba13a45a4841b08ee14ec3218283125616841b6800f0bde02b44794171810a218c007413780fa081c3f4810d0ff20eec15984ab1012084410a820d0fe204dc275886302e213dc3f68c0110020ddc0be87ff12361f945238a51032e21043928915021607de2fb810514bd065e386873319e905f640086310cc2125c40383fb1102202c1278c77022a0b04005804114020b1c13080750596319a0b8c5cd0b8a2aac20d4137821a1fe403e880904221fc42c387e9056612ac40689550f2224a440587cb0fa2220c3a2878f026e1ffc24b8467100e20041bb8170826f25843eb407d82fa04343fc81370ffe0bec1be87e9056601f427584ab032e1fc438785c90386202c27b8801148e1fb431887e50e7a1c5c39583c319260c9a0e1c63b14b1065e08687f9026e1ffc1718be082fb202408687f9026e1ffc1be858702fa200441b8cad0e1a209c441873714a21b1c1f1417d80fa18ec08687f9026e1ffc1be82b309d620d43868713104e210444188390e6e1e1c4978c390786239417381bb1922) (q (ReplayFast.packedGroup 6 0x86c31385350dd1000e00983bd06de0de400c81c100d607140de8a6f0006103a035c64116da1fba001c5b7061a0d9c1b2814d04da01ac00181970b5a082c3a54003860a000c2db87cb0fae1f44420870b0eb60a6414b869703de133c213833b025211ca035c06b032e16b4683865480d71f2c3eb8a170e161a1414c801b052d01a61618601080a17f2009c01309a6031410b80808027004c10b83c90e6a1f340cb85ad00d616dc327862300d104ce209850680d300641e487350e0a0c341b7836504da0a6414b801b06aa04cc3a886ab0e5e01a4028413387921cd4382836f0e6e1b441bc837b026509164f2880682670c341b2826d05320a5c46f8207105e04ca035c4cf0b7e2242034c06b00d20e4a113c901100d088e2df8654842f0b8c009c36f17f2085c39a8013056a0f2210bc0c5042d004e0098bf8842f134c36f87cd02f621840a6862316a1004e26980c5002602061e487350eb21f344c588608027134c06282170fae1f4434d86e30eb604cc0c084730102004c2138ab0842f134c06288610caa262c3b0869b0dc604cc0c08081002610b4558420d8c52132435d420b899e2c320cbc62919f105f61848271123105ce122820480ab190c02a41578c862eca017c43b005d04de17e8ad110a104ae07e80d1041e0c9a07eccd30d09037e19b8339047e08f44c4407d8422088a029c2e319fd013e30d8541032d001e0ad8178800b0014159800709d6129406f87f1009e014c52c404f800a0acc0038893016a115c27584a508fe013c3fc812b10020bf4318837700fa22841f18321145a1fb438681b711fa062a06fc0050566001c25284eb009e1fe4095880106ee115c408813705c61ccc4048a1b03ee014c4058c570ffd013e0028007091201f40938019100a2e9c27584a5032e11fc0278a3900a614f46268c290a161cc443c849c809f001c244800500322e9c40284a5162e1fb4275847f169e10e432e863b10020ddc03e89650e660adc0fb87fe800f0014245812b10020ddc00383fb100e01f440882e314361ccc40580df17421ffa003c809000e1fe403e8807000a1924095880106ee18c417e8137009e1ccc39a87251106207c1ab8a510cce214441b85d70172031c1068a0c809f04dc1f1817305fa18c41bb86f514b60f0416f86af0d6e1a9c3ba817d042a08344f580fd0d02013c3868715104e02e422a86b502ae1d8c4418951025e21742498a8309b2151c2a48403085d05f62c3863106ee20dc3868713110620e43338669147a17d427f875107b6154209bc377026d05ce2268c3314a904de10888a9102104ae002863b00322b34402410b973a165a003c0050566001c4008377100e01f415b87ff060625f442087331856204a003c30d000e082c402409381e203cc0c4815f170501562cd836a80a7185c31b863905f1007618d800e800b01f440680050ffe0df40298489003a1fe41d380190fda20145d382fb094a22544e180b51769007600287ff06fa2034312807d00a604dc049880509122e9c08587331106199c4db87370e8a1b4439a87cd10821cec49489d50b1e10a4256867f0e9a1d2c2ee8501143217d467d85f10be61a943a0840f00721ab41fc812b0812007402a4137800a1ffc1be89411019042e03e83c303821fb42528b1680a700143ff837d00fa2034029880707f6085c3fc8231012620140b987f101be1ccc1e181b703821fb427680f110b62a0454740df838633a406f40f3861a216a06fc1c3021603661fb880a800b014c00280df091203cc3fc82270fe208b400c8805174e04dc3f680d910020bf4252817d112a091c18a853d016a0814190826d17361c3206cc0530032201406c80de844f20340028940826f03cc3fc807d00a6037c1f1880101b30c4c06c40f3982e014a06fc80700a60fec5d0880b07ee01f4002880d0c4a037c1e183c1037a28643ee87e30f9a1dac49489d50852056458040df8c4a21c2002c05306ee2004189800500320364402400580a60fec5d0880b00fa201c1bb880106260dbc4068093100a037c3fc80050fe208b407987ed09da0a8c2338b9d0b96018c4ba8d1506c20632079c3f706de070406180f30266266c366860f0c221d8c423848d0926198c07c856e81e7030c0e083f7006e00e416082ff0a660c843868847078d00161fb837f000a04dc113871701e607145378b07041e08241b640f38d3600145aa80f2844f1db43eb89d502b20b1a079c37f0e7a1a6c1e4813105c228ac07980fc826f00141fb837f006e00e451580f301fa0db4342870d08aa29c2079c7a70c4a0824299831f026e209c22987d1058d00160e080c3000a04cc4cd897b0da20bfc1078737192e0b02002c0c303820dfc1c083770c4a00dc01c8a2b06d20b041f986db000a0824299815b08a604da06fc05307f62e84405807d100e0ddc400831306de08c4208832d0fda02d407980df0382003c40d80f9025a1b342ec8ba4825701f40e0845700a6203449489d50b46131c2528ae7032e12041eb8227016a15fc09580f9111a12741fa84fd081217cc33542c7925227542d6816f88521d3a06cc45702de036432187b482df129422b8ae7078a0cba059c4c9089e1d7a029c809101a01f4029880106ee006440280b30ff20b1c3ff8303065225f44038ba7094a07dc0b7432986ee189438d88410e3a1c9c3e687330fbe) (ReplayFast.packedGroup 6 0x344200cc11b0785000e06d8019004203ec1138969018a07040b6800301da201c226815b098e13bc26f841b138e0eac40082c10ff2014c41883be82b7008407d832f044d03b628786730bca311428786730bca24041d583b301da082c20d40ed91b2168c624824510121fc417183bf0e6a161c1ee8bec81b7008407d80c50382000c06d8807089a03b41d588010566131c16087f900a6056a159c0fb01da0ec406d880710160064010822712d223641598a270ce50ace01080c50a1a2d3455b880881db008407d8227003225a407640db8032008407d822712d2143c4808673076217ac20c80da844f03140e08003101a134c1e1835f0e6a188c31587591002274c1d5822684ef01d44e685e90ce9082e22e84c502ca0c5c5c7857314e5056e1df8b590e6903ee01080fb02b600644b480c50ffe201c08182770d9e1d645b589d282b7008407d850f18d200644b4836101b503ee0e080030ffe203426983c306be1ccc39a860b0c4e18a431588410dbe1f3419c82b3041603fc07d86dd02b50d8626f865a86bf21341e1433d875603b2197c01917a90ca617d82fd0ff5008600c802106132f5c3f640218042203209bc62b026d008616987f900060c244d583c30782132426781bd05be0084580430981961cd448984cf15650c160d0850685f30eac1a542d58c561134081830306722a445dd871b0e4e1d641ab82d506b10b86427864e85ab12d40ce859503f2141c3be8b1514c50b1e17187f085830bf44d642b3838203140bd4003800602ea122c4ef0b9a236211ac8dd0b8e239a0cfc2111421000e0cf800284471ecc2ff419f803225a41b780ed8cea1af406dcbdf0cb2166420d400380062032059c36f1201000e00c8003101d02060de81c515bd005e19988010e5a314c03b82d500e9000e00180170c8220041b9837501b501a62cf87a9035a23d200bc003019602cc226819f13561324244806906660dbc093801701da0dcc40083130102310410dc3130055020600c8069000602cc22689ab0992133c26980cb033e005c19980ed06e6200404082b10bd6086a040c2b506de163449187f10b6e02020cfc1a3033d086e40580b300060dbc33d84fd1a321d9460840ed80321cb4076882714a902ce1b782450166201a08dc9130e6903b639b87d101d902ce2878003019634644d580170e6a1b3c3d884c709a61fb411782230236179420d845d178220043158373004202ca08dcd190f62174c034836f10160ff42c2811b05620ad41b985eb0bfa200449185b70fe1046e0658d190d9e08bc4d584cf0992005c03483330032046c396821b1135088e00180cb045e26ac26987ed0992131c2e9850f00d2192420a8417044617a412781d1046a0ad41b9880118a60474223851f09322e844aa88090b0e17f211ac21700422bfa111c417019608bc4d584c900d20ccc00c85eb10160ff4158811b044508be0ca8bf08447105c20a82170e5a086e3138531026d046e4d584cf0992032c22586110946267407c8827025a1f440de8c3a8007000c3fc4069800601a41b9837506e21fcc06dca55104e1f4406588cf032e133c57f8b0114ea226a034c8010c82036c31486090c16000c1b7811b0fe6032c4ce89010cee1c5438988270ffa13f434c87730fa222d44e9820b033e192c10d8b0100d1046e314862700060dbc1bc837b0236267c41387d10416086e3148627002e226a08dc9010fee19dc08184fd123e046c3b6820b16021cf43a5822281b7200406d87fe833f06540cf8a22802f26ac26780cb038a0b9c00b40db80060dbc1bc837b043502ce57f80cb135602cc26780da84371904480867709fa046c57f820b032e193c10d8a050eda1cf43a587c50447103c1e4421b8fee226c3e2899f038a1a4210bc41b083a226a106c0cb133e0606081886a82371f5c38b87cb0ec628144cf87f680a32d243f8400386de0604028861912ae000c400862302362cdc4058807089a083455f8b1b06590836103823103f72d74404411b86de06040288619069a046c6454181800620041b887fe81db2bfc10580db91362c0453e405180a202ee00c880e80a3000c400837106de0142035c22f13290146400862b0ffe01443f681c1018a234426987d70fa21b8c3ad818113a6011c403830b01da09141148b3716fa27b42f582f10b32167c15440518ffe200409380bb00a205b4035822901b502ee185862b0fe203b440385b705c6193c3e587d30ec61dcc1a680f9123e13f433d85d3017503b63f88489048a174c2db82e30c9e1f4c3b980bb8bfa0c2c59b823480d72e0c44b8b1b0661014618589f717060cc40768c6c8027133c1114003802607045fc8013077a07140de81c106aa006400185b700d611343968051032e16b4105808185760b0c3a886870d561dfc10685070e061c143b187b1091a180420085fc80a30aec161844d0b6e1f2c3eb87d10fa61d8c385875b0ee60a6414b86010bfa006c21180510d4a1cfc0348a8b116a10042838129091d01ae1b7806b0b6e0c341aa831d0e5a0d9c15f82bb029a02040cb85ad0416193c33f860b0c0e1824352820d0e061c1c382875b0f6201a423780b501760324416896703f5083614c829700360142040c2bb058616dc3e587d70fa21f4c3ea870b0eb61e3c3b98299052e180400d842300a21aa435286ed0e7e14241068a4b0cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3043fc80b30c46190431f863d1002106c17e837306ea13d408680b5018e02e408dc485189a20244aa82510b0e1abc205893e821b214441387d118a21b54404410b938e167c2cc85e7101601d402e82f10552081c11681fa81f718ac57f85a70a6a09d437487ca81e30bf431583c30e661cd4392881f0f9a0d5c1ac8851106e233c32781f10b22028c25880c70dd50306001824280a700540298003100a020631a8baf09c5014e3ff801500a6201c04087f9101a0bec0818003100a005407881b7038206f43f680c101da1e74400871b108218ac39387cd0e66303c32740f1901a046c1bd80c10fda030c41988270e6e1f441e48b0f0f8a301c58040c186de0dc440086410006201400a82a3157a003c02f822b179602de0e880ec810303c40e0880707f6000c402880d0ffe040c14880fb016e202c0608955021631fc040410b845226a44dd8c88818308a408685890a7215d42f288b1126a31345478872816f040c2c283f7155a070c11f823d0d9a1ccc09681310786030405b8039107903ee3f68bf901f503b627682a30215014e3ff801500a61fe4001880501da12942878bc502360e9c0db8b050fd9043630a863f0c7a2d24626855c80a720343ff8003100a04344aa80530382000c076850f178a0202029c29117f2014c40082d91285043607881c10912000c07681770a1e2f141fe85890a72317404040f1845204343f6405384520a443f68bf910b618640298a8e802b0a6400a87ed03821fc4001880501e2203415b87f9058e16dc1e48be30e6a083c40f87cd03021e8a159c8cf10a621420e1c1030ec6070c24a84fd178903c607882998006311c402429585f61b4a149c43d0ba109ee08182fb15b905de4028807174e129459c40f1802a1fc43f6880d0b6e1fc40e087ff00060b8c1e487350f9a1954076808106f20dec0e083c90e6e1b4439a87050e6621044d2812d1a2e00dc05b81770d5e2a8c3408c0b053902061e187330e6a21043e6868b0c9d005600a87f10102000c40282b70ff203c440482110006201431a816d0cc220ac19e85a3100220dc38a8713104e254438488390ee61cdc1718b5b053a0a5c405827304de09ec0de81c50d6e1eb42f185870aa217fc20f83e10d2d09ee0b683bf06de0dd433a86770d7a271c2f48513083601d420e807716aa1a5a078c003100a18d44158293169a17041fd850d0d7a2e8456d8c688103005413d88090fe2203407887f9042216f404088010c56249441b4081901a0d543f880f10ff208442de83330cc20b1c14a8713104e1c2439b8297079202041e04295842216f45a08b070fae1cf438583c907820a5c15d8a6e84f700543f8880d01e21fe40018805052a09ec30a86170c46190431f863d1002313424280b5173a2144110882710d2157214ac00309da201213dc27b002906063d3818084f71fc440680f10ff20b1c2db827b100218ac17e829484f720342db8003100a0a4c07887f902da19841aa82b307821cd439c8705103e1f343b9864f0caa2bfc305862906420c7c3a780c701720824210842b0d0a180414c86fd057a09ea159c3550b6e1fe4199816d056606f40e2872d05860afc40383fb1742202c2c283f70f2e17f2159c5b7000622441e482270e6a0b0c382881f0f9a193c57f860b0c520c8418f874f018e02e4104842b0d0a299414c42958c9e1f2c3eb87250e7a1c5c54383c91022214441b81c506e6031c594429388ae12942878c5707fa21ba113c89107921cd439c87cd0ee6193c57f86010c5210843a740f180062014208830b01e2200419689970c562e0c11888090b7a0a4c30a863f0c7a106c27a82270a56202c59b824f0cde2574633429380062014310852909da089e404820716d2121200ac227002909161088834844f000c0b68649184a085631a865a83030c8405c80fc82b707bc33e40938c56301200ac7ff101a1fc400a880106060dc400180ed067218ac38d88410e4e1f343998292802b000c3ff80ed101a1fc440284ed002a06dc04987f905f60b1c2db818106f229bc379815b101220ec10888590e1a1c4c4208709067629dc14b415b80062014320812702b6202c2c4853916ee082c1108249159d082e007878310f9056e1bc81b70006201427680930ff203b40e281bd0ac2082c2b08003100a03b4330815b0429082e330820b042b0ff440384a51541082e35b87850afe16244058aad07ee08f4105870d104e1d8c3e884950caa12b4283420b906a083c4f54181908620420adc3f7036e000c40284ed01261fe417d81c5037a049c1bc83bd081e1adc453878502b60cec390876b09261254259850682b72ddc04987f906aa08ec11e8acf040e088441a8b9d001e1c4c0af8709030e011c14a4015802a03ee4008003100a1ffc1b8830301da13b41e1811b0e661fe442080f112fa201c5d380f3894a120203cc1811065005600187ff01da1fc440688050c820d5407d82e30b6e0f244d28735002a1c1440f87cd01e61fe405c811b106a03f457f837906f6082437e868904f601e414c40f3861a03cc1038b83052e057c45c411b90860f0a07dc00301da1fc409682e3134503b640280f90206201c5d384a51165036e10a8b308177092c1d8835280a702ec02986748177017c5e98af880a7017c57c82d1054900fe01f822b0069000e00180ba804316bc2c389910c0e) (ReplayFast.packedGroup 6 0x23d20c8c62b128606ec170819102350efe0218c7081b70c8418f80bd01b50ef618b8bfc855b0a0c2e182ac861f1f343ac84d3168d087e187821f06590d2618588c3115e120c4e7834902810ede18982f8876b033c62743b38a7a003a1d8c22f0c41065e41c819687570fd42b3417f82fa05fa1cec61f08ea11e41ce814b0086273c4e8439d8c3e120c0f2839d13a10e9e14583150c410e7e49881cc8727093403a438987ee27243c9896287031d8c4238a84850b07ec0d681d305d505ce18c828502e50dfe006827f054633221bec4570c4109d6124827480d301a4405419b8336202a1bbc89910150dd62b08a268037006c4054235846a202a1b9c90d1015013e027880a86db2e4c405435f910a202a1adcb3710150d4e5d0880a867b33c4405432f91b6202a193cae110150c8e5a2880a860321ec40542f39296202a173cc5f10150b7e632880a85b722c440542d19906202a163c8d310150b0e633880a858326ec40542bd9596202a129c25310150aee2ac880a856f24b440542b5928a202a126c24d10150926124880a853f15c440542998bd2202a146c5e510150a2e2a0880a849f093c40542878ac2215a13bc5610bd509d62bd880a84a315dc40542438aea202a120c53f101508be29c880a844f15842c5421b8ac20ff20d8cc2f08d502ae05581b0842f084405b4205835a0f3c17a839883fb134c4c240a18c62028200fc631003d07ee1ea83cf05e60e620fbc04116e507c622b84a70901078618888a2837318c444e40ff81fe06e409641c589a62a5205bc0b71421070e14f82c5051507061ea83cf073e22f20dec315048e15a463841bb86b2219c32741978b5e336a009c5ad0026065c3a641b1897e06c2036c10301960bec3ab876110821d8c38b869b0f3a0cec4e48323025e04b411782bf00fe01b41fb86f719b1044e22f8113093d06b61ea83cd03ca0e620bfc63106b224640a78151124d03065c6884916b5007e060801f12320d64333859303e2028c50640a18182007c1c3891517ba246433380a103de283a09acaff161e302444d8b0102fd047e09a80a9023d066e0fe8c6683030e1c0fb41798c6229fa064c0c9111d05de4cf8ad5163104de146820482530c0c3958723066e0d5c11d8c9882370b9c16f81c6821b17f430285db1975042e0a8868481f7175421b40f1961e0f041e181bb160103b600387e881b30a1c1b240c187120d5c15e866681771c5c4fa40b7918a257a059c2471951020659d814680d3093463a405383421e22015c37905b60f0200dc24f166e18742bc40198b86272a00bc6190cf500562e68c62800f000c40280150102014c0018805002a203406087f9000e005c0db81c1037a07143f684ed01da01a440088070c560bf400c80b500560d640a6818700ba018c4e686bd18d6006a015c019018e0bf431587290e4a209c39987cb106e0f0432782df0f8a27ac22981f30ea9006e400862b0d7a19d433b85130216106c031818712a605ac18b802b017617aa00cc2fd0c562144159870d104e1c9439b87d106b20f04606864e802f00540298007101a03043fc8003100a0a4409380f10786200439a87370c820eac36f881f0f9a1b4433a867715fe143c00b80b70fda030c1208b0f0642006417f830109aa06b4416859f00361ea40a68178800f203406087f9000620141b78007036e07043f684ed01da1af44008373081e1dd403480d90c3218f420d841d00c602cc05a818712a60d32059c2b3016612b426b40d98006201400381b703821fb42768069100e03b44008373081e1dd4537880d0c560dbc35e83bd038a06f406087f90cea19dc2e984fd0a2602cc05a80c7017204a434280fb01b2271c2cf85990bce202c03a805d05e205dc154888b045a160440440d9900a1fb407688010c5613b420d8217083a018c2298187092205344a9816b01621d9c25b802b026e202a059c8070c562144159870d104e1d8c3e886d50c9e20242da84d707f6114c5d080d9091901a62528a06800f203406087f90006201414880b3100e001c30b86230c8218fc31e880108360bf41b98375021a02d406180c701721fb427a811a800f02cc403880d01821fe414881810fda030c003837306ea0432003c1271002005c06087f90fda0dbc33a86770a26001c0cd80690d7a1fe43f680c3083606b420e86cf0dbe207c3e6817906420c9c57f8b0f0036299a00bc31304fa2dfc05d40078186049c00b82b507922f8c39a86df103e1f34489832115fe2c3c17f84d506021a1c41686db0036001a0d6c7f90fda030c33a85eb1476086a00bc80106661984396801700ee06b403a827d0f5106061b780b3100e203406087f90006201414880b710020bf41b98375021a02d406380b9101a200431586770cea144c08586770a261af440284ed100205b433a841b00c6060403881e10bd6061c4a9816b016200aa0c0c80d0c56174c03a827705d20b444058177044e193c17387cb0d5e1a0429980fb10ba114c10b41778b46255411682a8826f0bf431586b70d5e1de434084d70a66114c2588c9f0ede07c4395835a821b0bf43158851056628bc386882705ce1c943e8806d15fe193c37f87c508a612c409b835b03f209e205bc91100e202da059c80d01821fe4001880502ee1fb406180b30c46190431f863d10020acc263810c82ef000c4028457101a)) (q (ReplayFast.packedGroup 6 0xfdc020812701f204e44e487650ed21dac3ac878d0e8e1dc407d803e80af079c000858502320fdc02087f1004e200c002880f024e02740a58141095603e440289c90eca1da43b587590f1a1d1c3b880fb176e1fe401fc44d0b0a0fdc0088255101200fc3f6805707ae11ac54484070106110c350874b0d0212bc17f85330c2500fe22680cf13a611bc26983d7101a00d4630808f00b600fc20d409d8b0a04641fb80770022002c0138803000a203c05a8c7902561fb402c813911ea0d341a7880106de08ec034844d08da2b5c3ab8725108e0e042b5856d034214cc0c385db02161a22034c4c709a608544064059889a079c1fb81c101f227243b28759166a274c40484c709a6203429088d90a1a2d32000c05900d200040138803000a203c18b806b83ce31c2000c059004e200c002880f00d20c5c0888c710086050406b800080b3009c4018005101e0c541df805880d3003c0348a9300d501a601388030082000202cc00d062a091c47f8c70807f143426f8522800300040f381d500ea04f4115824b01660ef4007400182320004002803f0292050425580b5100a203c63889cd007618740808c2706a223ac018823b0496144c5dc80170336202201fc111022a01d4059813d0456003a01dc24f0232122463889cd0c3a0d44034893080031fe401d8001049e0ef447f40018956201403780b3023200040f28809001e04441de8141047602d45dc400182320fdc002880f0956201403780b305e201dc14881270666151411682610b0a08ec01f80f9028223d463d80b510021fb402c8ad713a606843ab8761108e1c5c2b5856d120a14cc2ed83690d121b2437681090002086202cc4c709a620342048a58807f0bc411682610476161408c83f7089a01bc05989c90f3e0e043b687690baa1d0c3ab87710ad6183c299803f028223d463d80b510021fb423789d30eee0f7c265898d02a2029a01fc06f01660bc40888139001e016401f809d07ae321a01dc06f01660bc403b8119024e07040a580f9022202d40ff822d065e0984135823b0afe02b4402800f18f211343cf801100b21fb41fb85d5013a0e0422087430eae10344e987770076132c14a41ff8382044403780b303fe093c61b41ff8382044403780b3001e07961138b7881d312ac0748146836b157423d814a802f273400b8c7083370dd42ae414f82a6053c44d41878c1e181c1ac4119830e201c08c84a9033604044a4824b049e070403a81b50436278a0e0c04303ce05220cdc8070952061c08c86fb18de079c1a088be830f201c08c89590c3e12a4080849d0df614440f388ea827b0ba4653401f906e007c42840e781ce01aa09dc04113b103fe17e8694804f009c08c88c30382120c0cd4027827603fc0f28111022a22f4013813d16a6061c0078227113d061e0f2811102762d4c4048807022a22f410380ff04561fc411385b316f608ec0604027804e07a40c340278276009c02189cf020227420c3c14b03ca045445e8187068e09a409d803103ca044407f800f0442089a0f2c8c3090607040a4813b1186120c0f2835104ae0f4a0f2c80709562014226813b1186120c0e081410062040453c880f016a081c07f836f139e0e5403b880116162024118822d04421fe43f88c7b05fa1fb4192870d0e2a1c9434c8b2102fd070609d82590086273c1a8419b8952052209dc1c1066a04ea0c3c3d3167a22f2095c0ad100903fe127832301fe098402080430202094a07fc32301fe010c12f82e704a503fe07f81ff170503fe17981e500e2081c127812b06b625241a783a10222061c145819b0bda10642cc859d05a20c9c19780ff0956052c05a87f9100220344aa8780864f0c9c1ce865685a3118c1d34187849e04ac4a4835b07420d3c08882f303ca01c41978207064603fc0078031005a08ac3d2814b05a217b420c89530956146c0c380b78ff2202440388050fe21fb406780b685a307940a5832f049e0d7c16185290482111c2e7851b0cae0b442bf832f101220342d7854d0f1e1f44593880e82570c5418b82f303ca04ac1a18c8502810bce4e7812a858f12ac402412b864607a41e9411d86a60cbc1fa82c705e60d6c1fd804305ae047204ac487175202540a540138f9a04ac0094409800a25a21fec64101aa2af448183ad075e07644ed4391895613ac431433585da120a13ac22f19ce24d413a800e825f08bc2ab412d825a0ff409742bf8d0e27ca14ac67f0d3d03fe1278b9680ff0cd415f80c310661c544a880ff025e0a5403f83908693102420241ff81ae04441a4412b83fe04aa197c2c702220cba20ec1d70a221492208c07701bd103e29084330a49102e22285fe861b18ec0f841c3861a0f341e788bd11f206943218363114a22dc0e14409939e07ac0e0415182a2054c4164405879a0f3c0eb88bc88070abc153808b11d10d8631c83608803075c0f5807487c318ac42a4383906a1c4c41388390fa224f42a741fb83f60f340f5839883e30f8432d408183e2218c040420d85fa0c84386884114d225f4106886d07060ff603f81c887f323ec40243e387c630b21fac24f06010f8e1f1863916990fce26084c30c410fa611888d68133148404c851c87c713bc32f41bb8c5606ea1f0c4eb0fd50f6e1168376878b22f41e94373870e0dca09dc483049604ec46141978eba181c0cb42e18222) (q (ReplayFast.packedGroup 6 0x9b40b5425d85ae217a0fdc19703f5095e31280e6842f0bec5b140cb840a31e44dc82168077032c269803b08e50836065820c80c3041c03041ab8a8606ac2d04255832e0f5209dc13b0fe102ce14880b284a70ff43f841fb83f61fc211bc2370fe1093e20187f0848f0ab43f84241850a1fc211cc37f0fe108ce4fd87f0845b26bc3f8422b87b61fc2114c2db0fe1089e15d87f0844b0cf43f8422385821fc210ec291052504c609887f0802b00543f8401980321fc20abc1570fe108661ae87f0842f0e2c3f842158abe1fc2102c2a30fe108064fe87f083ff08943f841e7958e1fc20f2c7bf0fe1074e17587f0839b282c3f841cb937a1fc20dec8ab0fe1017602e87f0836b0a843f841ad85061fc20d5c2810fe1068e14885d08343170c3f8405f80be1fc20cdc27f0fe1065e17787f0830f0aa43f8418185561fc2031c0630fe105fe2e587f082d70a9c3f84151855e1fc20a5c22b0fe1051e10e87f0827b08a43f841398952148209bc2d704ed04c62a189f082570e641e54115817e27ba088c5250a4210cc224407380e6074c08b410b84fa1fc2046c08d0359014e0d1805282130a943f841018c5a29ea054c1490152052a07fcb85091903ce47187f081d30da437381ca81cf16dc54b40d98e2220da06bc531046503061818387123102de22683dd08d6065c32640679872019c39940b393820a2416682508143115c0504087807210340438130814f129443740a1894a060204ec0010ffd025e3188372811f190c18c80d8811b0cd4102406b88b6115c092406988ae03ca033c8471082205411f8379102d01861bd833880b71c5c39e891b167e30e41bd8b3280b314f418c862080af0254293404b814220da024c30708a100fe1f183b0807b1294573403b8ec21c5c4cf403780960124181817e806b221c45b8b8319120cc2011c04b07be00dc011403383d60f4a00dc3f70bb219b43f187e10ed61dc4246860d078d00061a488030002005e00487e8802309042d0400d87e61312004c005000e203a000c0010fe2009c4018005101e046400b820700120c4c17082f916a608ec12788090b660302004c017040e00043f8802710060b8c002880f02320ccc400800906160c5c08087f916a6004440485b3001a00ec12a80ff0f161e543b1870b052e09bc13880c107ee32ac651400d862e2d4c40485b3020200c40168041004e200c18587f90c3a0b8c08c848903ce05040a583fb01f20d141a184ab0b0e00d400d8805058609740cf85d30f4a1e3c22082228013000401388031002005c002880f023231c40218033001a044463d87ed001220240f381c10956050440280b500b5002600681110012151411c8a9303ce0502019c027100600144078c71008600043f88017040e04642448b8316a62024019800f005a00c401e8141029603e401a835b095612f405b403d804e200c002806b101d00ce3f88b53101216cc01388030ff200144078c710086200410382e30232255c465836f01f200cc5ad80ff0f2a02d439e8ac1006b16cc1c482c68067009c4018005101e255c100824716a631c408c84890586174c337828d0ce21fc440485b3100620041718587006a20340f38032806b18ac4454033840e00cc27985230cae111c5fa403389c602da00bc001004e200c002880f0232122400b810116fa00fc019824f077a0fec01e800e8067009c401803f100200cc002880f020231c40218119006a202402c800f00ae04443fc8c7b0fda033c02dc05b101a18d432d865909be2d3202dc44d1301016601a8809007e00cc2328101004e200c002880f048e06f44fc8973082e166c1f88a6c806b04643f88027100600cc002880f020231c402185450069015e46b800e807f04040138803000a203c1708ca105f100ce080880500660ef40078027100600144078b7d076e04642448c710086099c1fd803d04c2025c113853d13f225cc255841718b2166c0da403d85160b7c09b4033900a009c4018005101e04046388043048e003c09581110956051a00bc001004e200c002880f008200f4638803b0c3e005c4028033068a03a2019c04104ce089c255892a802f009c4018005101e00ec08c8c710c3218744e680410fe2005c01a803307d600fc13382610aa60bdc16582c50cf61684286841a807f31c4125834500ea06ac0a040359012089c2d98b2d0c6500ce0208017006a009c4018005101e31c430c861d139a25ac033839f049609841658674802f009c4018005101e31c41858119089a0c4c40087f9007616141fb861d00161fc417180b518f200cc07f87ed101215742d1806908da2b5c3ae84fd0ee6287400b403d8232122400083fb00821fc401f824f06a609844048097011a015c20a803d08ca0fbc07380350ff202d410b4057808200fc1278261011a009c4018005101e046424483fb05be002c20d8057100a04ac5c04057801201bc0138803000a203c01f824f076e05ac08c848900020fec16f841b0fe20d4c404804104c2025c23280e70ff2084405b84f100c100fe0f3803f007b2014255803c807f009c401805706161fe40f380710002010400587f1000a203c08c805b007e052c05a8c7900b21fb202dc30b02320c4c400802710061fe430c861d07ee01043f88005101e07340a087ed016a309c03480ff15ae202427e855d06ea19ca01fc1e70b0a) (ReplayFast.packedGroup 6 0xa401382fe8053202400380e3023213f410182a7117a06c403f862b100e070c5b0880505060d540b4809d0606049c091821303c20f4c5c184010a2e1464027852b0b062ab41fb823b01fe0984225813f0051013e0278299049a0b0a109c7f913ae09ea0e1c007054e22f4051407f900e027408183bb1002070c3fc82fb10b21c34420897d067601fc05141b1800e08b408cc0b7000d03ce45e826e81c7001c15380b7078a07a43f440b7862a0bba051c1e307a101a607c810305ce201a010c4a5004213a426e841b05160a34156402184060b9c0348520802f03cc3f440078042092c00380171005001e4048001000d00864018805000600043ff80210d72202412287131072067a010c0211006201440480030fd225a407980010ff20c2406787ff19861c3442380a3040612a415682ab04ba174c1b78c450f760a3407c852b0b020b32051c0030fd2000418480f30ff21ffc0678865100d00864018805054a20141478021091204644048007800e3382010c001101a200c40480070ff2201c3ff802109a602da010c44d101216f413e80e3060e0f740d880211516131c26782b310020c0c315837103762a6c10280a3042614b2159c3310312057c5c1428f9012200c1478805054b000c3f4428f80020a3a149c2f9054a01d2147c0f30ff2001e40680070ffd02ee3b680bb0ec906c622685bd07ba06c454a425d92d2080c156852104ba0aaa125c9691599066614685a083230b2432d41758512066a090c2f9054a0c340c740278526009c0eb84010496230c1a589e7062e0bac1018120824b0a9c092414383c60a541e7411b82ea050a06cc371001218ac17e80d90322046c2da80d110a22ec4159870d09921c940cc419b8632066a0dac16305c2062c1cc81b506c5052e005828f02950136268804d07b21ddc221875b085d04e626f81e902710c8e164865e85a313f4168431583d62b62189c7cf03090be614482a306250a9614482a505f10c4e0ae8366861b017403a416b85de0f4a016c18102d600b403242ed83d2010c17783d3117a0bb415382a904ee0a2c155430b84060aaa183c587101104be117812f03460a341458243055a0fea17fc29307a50be6085836485ef092455242f388fa2e220a7c387029d01b6226806d17b10bc615382a8855b080c15641338406029a083c10702650bbe150829d00e90bae14982aa85d30a44145841a85cf115c252820309390b8602e818a85bf12ac072826709010a7e0d5829f0261072611f81c88337066c11c816306d50b6e4208763163d0b462e982a882af057c0ab42cd8756128204bc0970e1904de1568137055505b6153807481ef05b407b406582da01920b3c16d02cd05a60b6816882cb05b40b24185830a1fb20c5c18b0fd906360c687ec859313cc3f642c789e21fb2162c4e10fd9073e0e787ec80bb01743f6405f80be1fb2070c0e10fd903be07787ec83bf077c3f641d983b21fb20edc1db0fd9035606a87ec81bb03743f6406380c61fb20b1c1630fd905760ae87ec8307060c3f6416182c21fb20afc15f0fd90b0633083b8857719842f642af8cf6203a156c673101d0aae33b880e855319e440742a78a26203a146c28d101d0a961d6880e85470ebc40742a1874a203a14ec3a3101d0a6614c880e852b0e6c40742938742203a148c63f101d0a2e31e880e85131904407420d8006083208ac0cf0229086622d821880fb0f8c03e428588ca0c32129c64510950046321801083bb04f40ee4239863208e2127c2c9049d056e31b815a83270ae453b415b8b82310a069c2fb0012082440887330e6a210440f80130672034c419411b85f600241b8862b02b61ccc08d83c3150e064c394871d0671056e315837105f62104392815b06720294485407b906a209c39b8c390e261c2417d800905c6204414e8a3506f601ec0e340d9906a209c3e8870d0e4a210417d83710c5603644858823067212c42da819882b7094c4a3815a83e706b466141ef83de07cc46641d183a21fb20b7c16f119d0a0e286880e84f3120c25380ad022d007e441872505fa007a129c371066d06b641380f0802306b40084205958a193a101c50f101d05be0b7882282371ccc1e1811b078107f63e88b7481eb03d43fc41dd832e04220dec4590956137424040f3827a03cc60f418f831e1fb20c4c1890fd903b606781fc81b713943f640cb837a065c101810880fb2d34415404b85f6012c428405b89d224da003c2fb0c92151413f8803101e255400380cb1002016c108883500fa0b8c5d680e707061c4c1bd8379146a18a431384250e12226c03d829c81970bec1b888230322246c3eb405b900609fc40780ed0c9215144aa82fb00b61f5c32a84c701961fb407887a3104e036a065c1dd0195016e17d871700b60c843f680b5040a077412980cb001e1384278805f08361f1c0d6814a82a70d5c1ac827902a61a3a138c4dd0d9504e62858138834f031406187f4823f09c4139882c80d3069c08f806902450a0642f84a9022d09be0f483d4829f0d5c1ac826f029d004e40f801284670bb41e5414b8466052c084427f800a200a13ec1dd0fd909a602180a9175505d63e7836b06c606cc55440e581ca1fb209ac7ed122e05d2078c7370fa230e4604813506f603c2133c4ed0fd902ae055852283c7078c3f6415982b21d3c2108c5484bf)))) (q (q (ReplayFast.packedGroup 6 0x741be403f823a0032005c00d023a002a006c001001a11940e580a3101a07dc05981d701d6036c057803f02420a0c3c180b0816707dc0f840af83ee075c0e1848b0396071464e80b3015d036e0e581d701d6116448b8121038902c61558731035e02c2057c1f703962efc0cc841a8147002c010c1f715990036324800d0072002c10387ff0fd220d417d80690e1a0084420833b04760fec0df400d801600340e581d701d62b3c06282490146245c00780db07f60b9c17480af0c41036e0eb81cb0112090a006c00b0396075c0758acf003209241488459001a13741418c3f001d02c6058816480ab12ac0e580e505be099c0de861f0c2e245c0cf801900a20a7a005c27f101a002c02a87fe8113075c0e581cd018a166405181a280ab07a4255803905f6072c02a85b704ae24a410387cb0fae075c0e688410e2e031441980a3016a068c359859903a5015625582fb00aa081c0a389c5098e05c202ac1cb03ae065c00c8263037a09240564019818a00640bf40458e4604fa005c80d001600e402282070ffe189417d80e6808b002c01c87ff0fd2011460d882703f9011601c800b0ffe0bec3f481cb0b6e24a43e581d701d6073406280a3034616641b6800f011220040af831b00a9002e406821700721ffc3f4800b1836209c3e889290b46084a005c00b00890166322805881130e1c044400b8016075c0cb801901b501160e581d701d6011400740db83ae0db41128b230575011606e81ff03ae00640bf8197039603ac06d81610312073c0ef804500ea093413240d980ea0a9c157400587660012016c02d01b104be097800480b7016c002407d80fa00120adc15b0009047608e8004843300b4346421798b600120f3c1e7000908561138004842708ac0024211846e0012100c21500090146028800483ff08a400241fb96a6001202cc059000900fe01f800483ef0f8c00241eb84ea00120f0c02d0cf90776123800483b307dc00241d799ce00120e9c301000907361bb8004839708bc00241c5856e00120e1c235000906fe15e800483730ad40024019803200120d8c9bf000905c60b88004810b021400241a19a1200120cfc2190009066e41f8004831f31840024183925600120c0c477000905fe626800482af0804002414f83fe0012090cb4d000900960128004823f00b429b410b92de0012075c9350009032e0d08004818b156c00240bb84420012055c17f0009028e1f3800481430fb400240958aaa0012048c557000901fe2ae800480c714f4002404f8462001201cc7f900720014075822f19ce24d41f4821f001d00e6002822f0071012e133804e801b0a4414184dd08b2003201ccce7126a08c4547832d018a2b3a016c545000900a602e8150803f073c0ef81d3073201d408580cb0301001e0cd80e1000d0016002801f100900560f481e5032e000401c839707320384140805d062622ba003c18f0312018c02f815f02c6106c025800e800b00a40038005100600540f18254802b00540038005100600a40fd40159002202400a84d3005a1fe406785af07c100b60038631101200a400b807f0b5e202200ac007000a200c01482550052001c002880303ae10040f581d3101a024426f84ef012a00540164095800e00144018029059e08b2048c029039a2032044c841014225f4403404b8c8608e200fc01f04fe001a00fc01f005207a412a401f800e0014014801f101a13ac0e6401f900600d400f403d807200f40c4818f02be048201ec0dd012100e60cd81cb0c8a190c031841a803f00040148197000e202459387cb0fae1c5c0fd87f91082220c392800700520ca440083210096007c3f3836f0186028a01bc07502160d8a014c029006a047c014880d060e001c0028803101216cc04e80350ff2084417d84eb006e00e43f480c3063e02ec38a871312a220e42a8854d07ae183401e8807020626c41ff8492807313ac002880305f607a4255808d0a4e148440084fd00720c9405a809480731c3444181b8806f11940f1832303e20a146168971015500a64048805006e001c3128307038a00dc4048805000e189401482d30ff100de4068809100a0f741838007000a200c2d9809d02ae0c7416986b9062a10141cc836f151a20043948631060600dc1ab82730306053c0df82e500721114044418389a2110c2174157800e0014401809d100a20243fc8211033e0bec3c587950e4a1c5c0ab81e9011a20043188387064a0d6405a80cf029a0b240c4411f823e027209ecaa50575047e0038809042e1fe2055c43f015503be08f80c08197060c1b1409181de003a045c13d032e08b41ea829505de093c045809103ba166c065418d897204da0c5c36f08220bba07dc19702d1035e06b879b01f5037e181838501bd05a61e683d503be0bba0abc7f9013a0fe4464413f81f208ec19f402782ea038401341238636055a070c0e101aa003a013c163004e063402f87828243017c007404f81ca2b240134011851a0042013c12103b20a4a003c007004e0c541778969079e013c15485170cb502ae164818f0156062a08cc2e1147e063a036c8070ff21ffc0368804804f009c40640ff83d612ac1344027800e009c08c804f0551038e14884dd08b209c42308165098903161248c8880ff031426983dd0d25013e1e783cd03ae1d22014c2111535009e00382a7117a) (q (ReplayFast.packedGroup 6 0x5e43f287dd0e461cac3e680c115fe24a46258c0904da168c0428171030e07b40a7815300ca08fc67281c08063000c10b819703d207941b783991432010c0e087e5008a098200ac00303d2022c40686250bb2161400a8b750b6e1f2c54e888305b2291200ac0030116203431287ff03d2065c10b81e5002a0dbc4008a190fca1f7439587cd018200c4494401f8002007c01bc0251019007e3fc87ff0fd201843ff87e90ff200f401b83f900a60174400801f007e014201ec0030bb2306c0238ae30e1900de00185850bb21fa401b880702062e9443a87cb16ea065c01e403784ce129401c8197006d01860db81e3018601e4023403d88ca099c01e880115fe05ba02ecb750fae1c5c07a405394060032023c0030c4a306c38688271082220c3e88a4100a6011a02bc4ab01ca099c02b4059840612a424d86170615006600180ab03ee086c09982030952045c04c813702260064179818e80ab000c1dd836f05de062c19b807703922d52027c13304060c2c0d386171451012609c807c808f2c3c57f8c09057d00e600185d90c4a16dc013892908821f2c28f8883148500de001821b094a115c133805b186204d40ab841b0a16029a018c5a304bd005e0fb8c9d19ee005c09040298006065c10b81db03ca0bbc021805d04c20a1c084401f803e07940cb821700520e62015c063028e0242013c5b71531006601880f6802f000c20c818c8023000407a400d96ce000e000800280170c144e44003804a1ffc0058805101a00e440180030fd2003466b8036801b002c40280391006000c3f48cd70016201401c880300061fa413e8017101a00343ff87f9005a2004144801108360b1c00385b705c6004c03d87350f62083c069802b07920dbc1bd81c7003201dc02a8ba28023003401c8803101a1ffc00588050ff200b44008289002e000c14680110b6e0b8c009807b0e6a083c069802b07920dbc1bd81c7055e006403b816c802300340288010802f203401c88030016201400187ff082a10640138017006f07cc3fc40278832105400588050072200c0018027002f005c0d18036804f0b1400682830832105400588050072200c00187e9101a1ffc0e587f905f600b440081630f6e117440380270b6e0b8c0d1801303621cd438d87b10afe00ac1e4806107c900e6006804f001a203401c81e9079e0a8407940398ffe1fe417d800b100a1fa401c84d3183600ec1da882707ae18243e886530b4616dc10a40398ff21fa401c800b07f2003440287ff03c6050c400820d100e080c02385b707c2131c0eb852300b20ba421a804880b30034156830b051a0bbc223841a8093002c0e581b108620252023c00d014500e63ff82fb001a002c402829105060aac1b7829505de200403b862b05aa295456988070e1a1c5422e88410e4a1a643c3835706b20ae40fa814d1312131426380c8801b0094006402f870e11340678cc30f761c3438a81050e4a1a6459080ee804b07dc1b081210cb1003600681d70071007607c812c801b1fe4406862504fe1ffc005880503ae00740068801012e00bc4688853004900be1c382fb0c4a02242db809311da06ec3e587d7096a0674420872511061c5c060817d02020454192820f0d0602940248b57023e1be40c9400d83ae1ffc3fc82fb0c4a002c402827f015a07a400685b70c9e1f5c3e887170e161d6c012805900ea131c163841b0b1a01cc1408807089a274c1028a1501a208640f6820903f20a6c14b804705b206140ec802e80e7035407081fb05ed00960eb87ff05f6002c40281cb019e261c1928807040e12a40578073004a066a057c1d7117a09ac0dc80430725016613f81e903ae01d402c80d501c207ec124813d06d901660f4807505020162006c051001902b63ff87f9001620143f480ad0b6e193c429899e815b0144109401d901a075c312800b04fe072c20a8419015e00744008097015a022413f40978ffe1fe4005880503961fa404b899e815f1fe43ff800b100a338c162401d883210540eb800b101a072c00e80ad834606c200ec7f90ffe002c402800d19c60072055c1f717bd022e0fb8190809f00dc0eb81cb009e031421c812f0115028e0a1801903a2002c0f2800d05420bbc05580cb00ba052c20d82c5023102260eb800b0396065c10b813b033501d61cb823280b306240ae87cf117a22bc09540558ba6036201fc2c5003900e6085832b116e0c44012800e80330a6400c4037809e0732017c15f001d00360058217032e003410a401d82c606d40ef81cf073200da006c02f02a1002e005800d039612ac01c800d001613ac2558085072209fc03e813907f6007201cc07d01460a0c02a81d501c609f200ec1d70832003c0f5824901760aec1658262801700fc0054019849a074a005c019101a1ffc00e880101261f2c420800b128e200a005c039001a0bec005805901120a6405d81fb090609e405683fb037e08ec12c814101f2043c19f807506de24e202cc1d7001a072c121825106da0fec1268278803b006400582890396075c075801d011202ec105401d8396090c075836d003a0fea00cc00b0031015622c825300b2060c007404b8956012a00cc00d0956072c0eb80eb042e02bc100801900aa1164148828309ba038c262806f034a112428f40af8396075c075821704460064129800e81470a0c26e8520803b) (ReplayFast.packedGroup 5 0x7e001844d07ee16dc269830f009a260c56b87650c4e18a408389c88033000c00887f9002a006c01181e90436080c2548059003e044414e80188047000c0f4821b026612ac17680ff029202a40928110803b000c00d81e90436122c406801d100a033c269801f100e274c3ad87d104822344400401f840612a4290840f097613ea00ec003043604cc0f480ff032e05aa00dc0030ffe0bec0f4808b101a161401485b70036201400e880707ee11341768143100218ac06b801f1306132426786870efe002c3b687650ed21c5c39187590ea61dc43b9890508de081c4c781050d620554011823b047e158c130889b05b2102a011c003067e1e7c1b785d305e20f12005c00b15d5007e001844d07ee049c05a80d1017e050407c89c9170e1d943b485330f9a1d1c4d986530d3e11a4041401d83d2080c25485250222026c0b4401b83d2015a008c00100061fa400a87f90ffe0bec00880c30036201400e880d03ee122c661870d0e2a05dc42088070616062c1078022803b000c3f4801b100a00443fc87ff05f6005410d803b09a603b41da83df00da2f9c38d87990d9e113c0c5898f07fe013a00dc7f90fd200443ff80150006086c099880707ee01a460d83a90e1a0dbc3b18ba505a21252008c0030ff21ffc17d87e9002a086c1dd81431002004440283f9133e05dc3868715100e21044a8820314d2015418582a90c2e0a2c13b84a305620072008c003011620343fc8015028620043ff82fb0b0a1fa410d83bb08ca04cc034880707ee2ab411f80fb0b6e035c00d80110f761b4c38a8195003d006e0018aad047a0fdc31580c70172006c34286cd0e861f2c32981590eda1c8c04380de803f2544096401b800621043b182db14d2124c24a823d08a6141c3778784802b000400183bb003e07a43ff87f9002a00c4013880d0156176404688010c620e1c01c8805019e006c0178449022213f433687dd0066149c3ac81a9100d00ce04680ab03d204e420d841d078a0b0416b82cf02b500be17a803d0065006e00183870c6212a4403801b09fe00ba01ec07100de0b02017c44d019e0bec4d684d1005d00e605581e90956012427580ff0892149a013c0030ff216142ec81270c4a2dd42db80270f961f4454e84450886220c3ad82dd143219941c780e906d21dfc01c8805019e261c52e4039800618945ba87cb110628641c6838f0bb219943eb86e30fa20bec2558039098e13a426e841b0b1a293c25984b50eaa05ec29980cd165d00c600a87ff0916203431282fb007a201426980cf130e275440387cb0952220c018800d100100f60018217032e122c40686250bb212ac0188801070e))) (q (ReplayFast.packedGroup 4 0x40058003002e200c40687f909561ffc00282e30b6e16140338015013e116c43182df098e03c400c8891104e033407e8c90802b000c005801704fe200c40687ff000a086c099894710020a242db82e3037a12ac0fd8015003a05c448b84c70302087402088910b3606dc08d401d8006002c00b861f0c3609fc10d8133095605cc42f801d003e05143e7806b03662f0a00fc017037a12ac0bf821d090d007600b861b037a12ac048818100fe05fc552825b0101005600b800b04fe12ac16f805b0306106c0078bcf011e0a8c0b340058016005c00187f905f6200c406827f000a116c16f80f10436209c3cd801d0266161418f81ef100d00160058017000606f402884ab002a200c406827f001e00140f68147029e00ac10d82e9083615fc09981ab100e174c1fb801d05be012c30f8801026218ac1b8812904761e842b6401d80161fe417d8803101a03c400c8827019a02f40f0831e803702d4072809d003306b4419401780121fa200ac0a1153e0842004c0090023002c401400d84fe002e000800b016e1012005c0370022002c0d088010ffe00343ee87cd11a200d4402401185a6002e0008011002a1fe43ff801b003a008c40280cf0032201c00f880d002e200400183f70b0a035c22680cf05f6330c4d6870d099613443b184130015) (q (ReplayFast.packedGroup 2 0x200400382e30b6e002439a87b110220f241bd80150005001e0068289003605d400382c5058e106c09181e70016003a003c007002d00160168004803709f400b401383e60012004c0130009000e004810d0005006666b8016802b1614001400b80be077420d4005900a008401a800b002e200c3fc880d0036) (ReplayFast.packedGroup 0 0x32000401280110ffe1fe44068013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487842 : (runProg 6 (evenMask 217) (s2487842,get4 s2487842 0) p2487842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have good : Claims4 f s2487842 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4062 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z847 65),(R u36 Z1824 36),(R (R u56 Z2883 56) u64 64)⟩,⟨(R u7 Z340 7),Z1056,(R Z2166 u122 122),Z3319⟩,⟨Z500,(R u57 Z1245 57),Z2398,Z3525⟩,⟨(R Z678 u30 30),Z1563,(R u56 Z2648 56),Z3755⟩⟩,⟨⟨(R u1 Z45 1),(R u84 Z894 84),(R u37 Z1907 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u1 Z389 1),Z1112,(R Z2221 u123 123),Z3352⟩,⟨(R Z541 u67 67),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u112 Z2484 112) u128 128),Z3578⟩,⟨(R u7 Z723 7),Z1586,Z2748,Z3792⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z938 u3 3) u20 20),Z2011,(R u121 Z3144 121)⟩,⟨Z451,(R u7 Z1148 7),(R u101 Z2320 101),Z3410⟩,⟨(R Z593 u92 92),Z1378,(R u121 Z2529 121),Z3645⟩,⟨Z770,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2784,Z3841⟩⟩,⟨⟨Z291,(R (R u84 Z1017 84) u92 92),(R u121 Z2109 121),Z3211⟩,⟨Z477,Z1196,(R u112 Z2359 112),Z3454⟩,⟨Z632,Z1493,Z2594,Z3715⟩,⟨(R u112 Z799 112),(R u36 Z1728 36),Z2824,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4155 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,(R u36 Z1841 36),(R u57 Z2924 57)⟩,⟨Z360,(R Z1070 u69 69),Z2170,Z3325⟩,⟨(R Z514 u3 3),(R u57 Z1253 57),(R (R Z2407 u39 39) u48 48),Z3531⟩,⟨(R Z701 u94 94),Z1568,(R u84 Z2677 84),Z3774⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z901 84),(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨(R u65 Z415 65),Z1125,(R u112 Z2256 112),Z3375⟩,⟨Z547,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2488,Z3593⟩,⟨(R u71 Z739 71),Z1591,(R u56 Z2757 56),Z3809⟩⟩,⟨⟨Z261,(R u84 Z947 84),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3158⟩,⟨Z455,(R u71 Z1163 71),Z2335,Z3427⟩,⟨(R Z597 u92 92),(R Z1388 u92 92),Z2551,Z3661⟩,⟨(R Z782 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2797,Z3868⟩⟩,⟨⟨(R u7 Z304 7),(R (R u84 Z1021 84) u92 92),Z2135,(R (R Z3234 u59 59) u64 64)⟩,⟨Z481,(R u84 Z1209 84),(R u112 Z2366 112),Z3477⟩,⟨(R Z649 u69 69),(R Z1497 u94 94),(R Z2616 u59 59),Z3721⟩,⟨(R u112 Z803 112),Z1756,Z2850,(R (R Z3957 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z882,(R u37 Z1876 37),(R u57 Z2928 57)⟩,⟨(R u71 Z365 71),Z1076,(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨Z522,(R u121 Z1271 121),(R u112 Z2415 112),Z3566⟩,⟨(R u7 Z707 7),Z1577,(R u37 Z2710 37),Z3780⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z905 84),(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨(R u65 Z430 65),Z1129,(R u37 Z2285 37),Z3385⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2499 57),Z3613⟩,⟨(R u71 Z746 71),Z1597,(R u56 Z2765 56),Z3827⟩⟩,⟨⟨(R Z269 u5 5),Z958,(R u57 Z2074 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z460,(R u71 Z1171 71),Z2347,Z3434⟩,⟨Z605,(R (R Z1392 u92 92) u123 123),(R Z2567 u58 58),Z3670⟩,⟨(R u112 Z788 112),(R (R Z1656 u94 94) u128 128),(R Z2803 u120 120),Z3876⟩⟩,⟨⟨(R u71 Z321 71),Z1028,(R Z2142 u58 58),Z3257⟩,⟨Z485,(R u84 Z1220 84),(R u112 Z2370 112),Z3500⟩,⟨Z654,Z1554,Z2627,Z3737⟩,⟨(R u1 Z817 1),(R (R Z1760 u97 97) u100 100),(R u56 Z2860 56),(R (R Z4014 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z887 u20 20),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨(R u71 Z369 71),(R Z1100 u30 30),Z2205,Z3337⟩,⟨Z529,(R u121 Z1279 121),(R u112 Z2468 112),Z3572⟩,⟨(R u7 Z716 7),Z1582,(R u101 Z2729 101),Z3786⟩⟩,⟨⟨(R u36 Z159 36),Z915,(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨Z443,(R u7 Z1141 7),(R u101 Z2304 101),Z3394⟩,⟨Z576,(R (R Z1364 u28 28) u59 59),(R u121 Z2516 121),Z3617⟩,⟨Z759,Z1605,(R u56 Z2769 56),Z3833⟩⟩,⟨⟨Z285,(R u84 Z999 84),(R u121 Z2096 121),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z470,Z1182,(R Z2352 u48 48),Z3445⟩,⟨(R Z621 u5 5),(R Z1470 u30 30),Z2590,Z3708⟩,⟨Z795,(R u36 Z1723 36),(R u56 Z2811 56),Z3880⟩⟩,⟨⟨(R u7 Z335 7),(R Z1046 u5 5),Z2150,(R (R Z3262 u123 123) u128 128)⟩,⟨Z493,Z1235,Z2375,Z3506⟩,⟨(R Z673 u30 30),Z1558,(R Z2644 u123 123),Z3749⟩,⟨(R u1 Z830 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2869 56),(R (R Z4031 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4076 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R u36 Z1825 36),(R (R u56 Z2884 56) u64 64)⟩,⟨(R u7 Z341 7),Z1058,(R Z2167 u122 122),Z3321⟩,⟨Z503,(R u57 Z1248 57),Z2401,Z3527⟩,⟨Z680,Z1564,(R u36 Z2650 36),Z3756⟩⟩,⟨⟨Z61,Z895,(R u37 Z1909 37),Z3105⟩,⟨(R u1 Z392 1),Z1121,(R Z2222 u123 123),Z3353⟩,⟨(R Z544 u67 67),(R (R Z1312 u28 28) u58 58),(R (R u112 Z2485 112) u128 128),Z3579⟩,⟨(R u7 Z725 7),Z1588,Z2753,Z3801⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z940 u3 3) u20 20),(R u56 (R u36 Z2023 36) 56),(R u121 Z3149 121)⟩,⟨Z452,(R u7 Z1149 7),(R u101 Z2322 101),Z3412⟩,⟨Z594,Z1379,(R u121 Z2532 121),Z3652⟩,⟨Z772,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2786,Z3854⟩⟩,⟨⟨Z293,(R (R u84 Z1018 84) u92 92),(R Z2112 u97 97),Z3231⟩,⟨Z478,(R u56 Z1197 56),Z2361,Z3458⟩,⟨Z635,(R Z1494 u94 94),Z2607,Z3716⟩,⟨(R u112 Z800 112),Z1729,(R Z2832 u39 39),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4159 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,(R (R u36 Z1842 36) u44 44),(R u57 Z2925 57)⟩,⟨(R u71 Z362 71),(R Z1072 u69 69),Z2188,Z3326⟩,⟨(R Z515 u3 3),(R u121 Z1265 121),(R u112 Z2409 112),Z3534⟩,⟨(R Z702 u94 94),Z1569,(R (R (R Z2694 u100 100) u120 120) u124 124),Z3775⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z902 84),(R u37 Z1914 37),(R u57 Z3112 57)⟩,⟨(R u65 Z418 65),(R Z1126 u94 94),(R u112 Z2262 112),Z3380⟩,⟨(R Z567 u28 28),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2490 57),Z3596⟩,⟨(R u71 Z740 71),Z1592,Z2758,Z3823⟩⟩,⟨⟨Z264,(R u84 Z948 84),Z2064,Z3166⟩,⟨Z456,(R u71 Z1165 71),Z2336,Z3428⟩,⟨(R Z598 u92 92),(R (R Z1389 u92 92) u123 123),(R Z2562 u58 58),Z3663⟩,⟨(R Z783 u48 48),(R (R Z1653 u92 92) u94 94),Z2798,Z3873⟩⟩,⟨⟨(R u7 Z305 7),(R (R u84 Z1022 84) u92 92),(R (R Z2138 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨Z482,Z1210,(R u112 Z2367 112),Z3488⟩,⟨(R Z651 u69 69),(R Z1498 u94 94),(R Z2618 u59 59),Z3722⟩,⟨(R u112 Z804 112),Z1757,(R (R Z2855 u103 103) u120 120),Z3971⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u71 Z366 71),Z1080,(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨Z523,(R u121 Z1274 121),(R u112 Z2418 112),Z3568⟩,⟨(R u7 Z710 7),Z1579,(R u37 Z2716 37),Z3782⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z906 84),(R u101 Z1933 101),(R u57 Z3123 57)⟩,⟨Z436,(R u7 Z1135 7),(R u37 Z2287 37),Z3386⟩,⟨(R (R Z572 u28 28) u44 44),Z1341,(R u57 Z2503 57),Z3614⟩,⟨(R u71 Z748 71),Z1598,(R u56 Z2766 56),Z3828⟩⟩,⟨⟨(R Z270 u5 5),Z961,(R u57 Z2076 57),(R (R Z3183 u30 30) u58 58)⟩,⟨Z462,(R u71 Z1172 71),Z2348,Z3437⟩,⟨Z609,(R Z1393 u123 123),Z2579,Z3674⟩,⟨Z790,(R (R Z1657 u92 92) u128 128),Z2806,Z3877⟩⟩,⟨⟨(R u71 Z330 71),Z1032,(R (R Z2143 u44 44) u58 58),(R (R Z3258 u123 123) u128 128)⟩,⟨Z486,Z1222,(R u112 Z2371 112),Z3501⟩,⟨Z656,Z1555,Z2632,Z3739⟩,⟨(R u1 Z821 1),(R (R Z1761 u97 97) u100 100),(R u56 Z2862 56),Z4017⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z888 u20 20),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2942 121)⟩,⟨(R u71 Z370 71),(R Z1101 u30 30),(R Z2217 u123 123),Z3339⟩,⟨Z535,(R u121 Z1280 121),(R u112 Z2472 112),Z3574⟩,⟨(R u7 Z719 7),Z1583,(R u101 Z2736 101),Z3787⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z917,(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨Z444,(R u7 Z1143 7),(R u101 Z2307 101),Z3397⟩,⟨Z577,(R (R Z1365 u28 28) u59 59),(R u121 Z2519 121),Z3618⟩,⟨Z761,Z1606,Z2770,Z3835⟩⟩,⟨⟨Z286,(R u84 Z1006 84),(R u121 Z2100 121),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z472,Z1184,(R Z2353 u48 48),Z3446⟩,⟨(R Z625 u5 5),(R Z1472 u30 30),(R Z2591 u122 122),Z3710⟩,⟨Z796,(R u36 Z1724 36),(R u56 Z2813 56),Z3881⟩⟩,⟨⟨(R u7 Z336 7),(R Z1049 u5 5),Z2152,(R Z3263 u123 123)⟩,⟨Z496,(R u57 Z1239 57),Z2380,Z3519⟩,⟨(R Z675 u30 30),Z1559,(R Z2645 u123 123),Z3750⟩,⟨Z833,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R u56 Z2880 56) u64 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4137 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,Z859,(R u36 Z1830 36),(R (R u56 Z2885 56) u64 64)⟩,⟨(R u7 Z342 7),Z1060,(R Z2168 u122 122),Z3322⟩,⟨Z509,(R u57 Z1250 57),(R (R Z2404 u39 39) u48 48),Z3528⟩,⟨(R Z699 u94 94),Z1565,(R u56 (R u36 Z2653 36) 56),Z3757⟩⟩,⟨⟨(R u65 Z63 65),Z897,(R u37 Z1910 37),(R u57 Z3106 57)⟩,⟨(R u1 Z398 1),(R Z1123 u94 94),(R u112 Z2250 112),Z3372⟩,⟨(R Z545 u67 67),(R (R Z1313 u30 30) u58 58),(R (R u112 Z2486 112) u128 128),Z3589⟩,⟨(R u71 Z733 71),Z1589,(R u56 Z2754 56),Z3803⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u84 Z944 84),(R u56 (R u36 Z2030 36) 56),(R u121 Z3150 121)⟩,⟨Z453,(R u71 Z1158 71),Z2325,Z3424⟩,⟨(R Z595 u92 92),Z1381,Z2541,Z3654⟩,⟨Z775,(R (R Z1630 u30 30) u64 64),Z2788,Z3861⟩⟩,⟨⟨(R Z295 u69 69),(R u84 Z1019 84),Z2117,(R (R Z3232 u59 59) u64 64)⟩,⟨Z479,(R u56 Z1198 56),Z2362,Z3469⟩,⟨(R Z646 u69 69),(R Z1495 u94 94),Z2610,Z3718⟩,⟨Z801,Z1732,Z2843,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4165 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,(R (R u36 Z1843 36) u44 44),(R u57 Z2926 57)⟩,⟨(R u71 Z363 71),(R Z1073 u69 69),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨(R Z519 u3 3),(R u121 Z1268 121),(R u112 Z2411 112),Z3563⟩,⟨(R Z703 u94 94),Z1571,Z2700,Z3776⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z903 84),(R u37 Z1915 37),(R u57 Z3116 57)⟩,⟨(R u65 Z424 65),(R Z1127 u94 94),(R u37 Z2278 37),Z3382⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1338 u92 92) u122 122),(R u57 Z2493 57),Z3610⟩,⟨(R u71 Z742 71),Z1594,Z2762,Z3825⟩⟩,⟨⟨Z267,(R u84 Z950 84),(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64)⟩,⟨Z457,(R u71 Z1167 71),Z2339,Z3432⟩,⟨Z599,(R (R Z1390 u92 92) u123 123),(R Z2563 u58 58),Z3665⟩,⟨Z785,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2799,Z3874⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1023,(R (R Z2140 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨Z483,(R u84 Z1213 84),(R u112 Z2368 112),Z3491⟩,⟨Z652,Z1499,(R Z2619 u59 59),Z3724⟩,⟨Z811,Z1758,(R (R Z2856 u103 103) u120 120),(R (R Z3977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z884,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨(R u71 Z367 71),(R Z1097 u30 30),(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨Z525,(R u121 Z1276 121),(R Z2434 u103 103),Z3569⟩,⟨(R u7 Z713 7),Z1580,(R u37 Z2719 37),Z3783⟩⟩,⟨⟨Z87,Z907,(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨Z440,(R u7 Z1137 7),(R u37 Z2291 37),Z3388⟩,⟨Z573,Z1358,(R u57 Z2506 57),Z3615⟩,⟨(R u71 Z751 71),Z1603,(R u56 Z2767 56),Z3829⟩⟩,⟨⟨(R Z272 u5 5),(R Z969 u67 67),(R u57 Z2080 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z467,(R u71 Z1174 71),Z2349,Z3439⟩,⟨Z611,Z1447,(R Z2588 u122 122),Z3677⟩,⟨(R u112 Z791 112),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u56 Z2807 56),Z3878⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1041,Z2144,(R (R Z3259 u123 123) u128 128)⟩,⟨Z490,(R u84 Z1225 84),Z2373,Z3503⟩,⟨Z667,Z1556,(R Z2641 u123 123),Z3743⟩,⟨(R u1 Z823 1),Z1765,(R u56 Z2863 56),Z4025⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u84 Z891 84),Z1905,(R u121 Z2943 121)⟩,⟨Z386,(R Z1102 u30 30),(R Z2219 u123 123),Z3341⟩,⟨Z538,Z1288,(R (R u112 Z2482 112) u128 128),Z3575⟩,⟨(R u7 Z720 7),Z1584,(R u101 Z2740 101),Z3789⟩⟩,⟨⟨Z178,Z932,(R u101 Z1939 101),(R u121 Z3142 121)⟩,⟨Z446,(R u7 Z1145 7),(R u101 Z2311 101),Z3401⟩,⟨Z581,(R (R Z1366 u28 28) u59 59),(R u121 Z2523 121),Z3619⟩,⟨Z764,Z1614,Z2771,Z3837⟩⟩,⟨⟨Z287,(R u84 Z1009 84),(R u121 Z2102 121),(R (R Z3209 u94 94) u122 122)⟩,⟨Z473,(R u56 Z1186 56),(R u112 Z2356 112),Z3449⟩,⟨Z628,Z1473,(R Z2592 u122 122),Z3712⟩,⟨(R u112 Z797 112),(R u36 Z1726 36),(R u56 Z2815 56),Z3882⟩⟩,⟨⟨(R u7 Z337 7),Z1051,Z2161,Z3317⟩,⟨Z497,(R u57 Z1242 57),Z2382,Z3521⟩,⟨(R Z676 u30 30),Z1560,(R Z2646 u123 123),Z3752⟩,⟨(R u65 Z840 65),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R u56 Z2881 56) u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4144 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z864,(R (R u36 Z1839 36) u44 44),(R u57 Z2923 57)⟩,⟨(R u7 Z343 7),Z1067,(R Z2169 u122 122),Z3324⟩,⟨Z512,(R u57 Z1251 57),(R (R Z2406 u39 39) u48 48),Z3530⟩,⟨Z700,Z1566,(R u56 (R u36 Z2659 36) 56),Z3763⟩⟩,⟨⟨(R u65 Z64 65),Z899,(R u37 Z1912 37),(R u57 Z3110 57)⟩,⟨Z410,(R Z1124 u94 94),Z2253,Z3373⟩,⟨Z546,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u112 Z2487 112) u128 128),Z3591⟩,⟨(R u71 Z736 71),Z1590,(R u56 Z2755 56),Z3805⟩⟩,⟨⟨Z247,(R u84 Z945 84),(R u112 Z2052 112),Z3155⟩,⟨Z454,(R u71 Z1161 71),Z2329,Z3425⟩,⟨(R Z596 u92 92),Z1384,Z2548,Z3656⟩,⟨(R Z780 u48 48),(R (R Z1631 u28 28) u64 64),Z2796,Z3866⟩⟩,⟨⟨(R Z297 u69 69),(R (R u84 Z1020 84) u92 92),Z2124,(R (R Z3233 u59 59) u64 64)⟩,⟨Z480,(R u56 Z1202 56),Z2365,Z3472⟩,⟨(R Z647 u69 69),(R Z1496 u94 94),(R Z2615 u59 59),Z3719⟩,⟨(R u112 Z802 112),Z1755,Z2847,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4166 u60 60) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z881,(R (R u36 Z1844 36) u44 44),(R u57 Z2927 57)⟩,⟨(R u71 Z364 71),(R Z1075 u69 69),(R Z2192 u44 44),Z3328⟩,⟨Z520,(R u121 Z1270 121),(R u112 Z2414 112),Z3564⟩,⟨(R Z704 u94 94),Z1572,(R u37 Z2703 37),Z3778⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z904 84),Z1931,(R u57 Z3117 57)⟩,⟨(R u65 Z427 65),(R Z1128 u94 94),(R u37 Z2284 37),Z3384⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1339 u94 94) u122 122),(R u57 Z2497 57),Z3612⟩,⟨(R u71 Z745 71),Z1595,(R u56 Z2764 56),Z3826⟩⟩,⟨⟨(R Z268 u5 5),(R u84 Z952 84),(R u57 Z2070 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z459,(R u71 Z1169 71),Z2346,Z3433⟩,⟨Z602,(R (R Z1391 u92 92) u123 123),(R Z2566 u58 58),Z3666⟩,⟨Z787,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2802 u120 120),Z3875⟩⟩,⟨⟨(R u71 Z320 71),Z1025,(R (R Z2141 u44 44) u58 58),Z3252⟩,⟨Z484,(R u84 Z1219 84),(R u112 Z2369 112),Z3495⟩,⟨Z653,Z1553,(R Z2620 u59 59),Z3733⟩,⟨(R u1 Z814 1),(R (R Z1759 u97 97) u100 100),(R (R Z2857 u103 103) u120 120),Z3979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z885 u20 20),(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨(R u71 Z368 71),(R Z1098 u30 30),(R Z2196 u59 59),Z3336⟩,⟨Z526,(R u121 Z1277 121),(R u112 Z2465 112),Z3570⟩,⟨(R u7 Z714 7),Z1581,Z2722,Z3784⟩⟩,⟨⟨(R u36 Z156 36),Z909,(R u101 Z1936 101),(R u121 Z3136 121)⟩,⟨Z441,(R u7 Z1139 7),Z2299,Z3390⟩,⟨Z574,(R (R Z1363 u28 28) u59 59),(R Z2511 u33 33),Z3616⟩,⟨Z758,Z1604,(R u56 Z2768 56),Z3830⟩⟩,⟨⟨Z284,(R u84 Z997 84),(R u121 Z2093 121),(R (R Z3205 u122 122) u128 128)⟩,⟨Z469,(R u71 Z1175 71),(R Z2351 u48 48),Z3443⟩,⟨Z618,(R Z1469 u30 30),(R Z2589 u122 122),Z3707⟩,⟨(R u112 Z794 112),Z1712,(R u56 Z2808 56),Z3879⟩⟩,⟨⟨Z334,(R Z1044 u5 5),Z2148,(R (R Z3260 u123 123) u128 128)⟩,⟨Z491,(R Z1232 u120 120),Z2374,Z3505⟩,⟨Z670,Z1557,(R Z2642 u123 123),Z3746⟩,⟨(R u1 Z827 1),(R u36 Z1773 36),(R u56 Z2866 56),Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z892 84),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨Z387,Z1103,(R Z2220 u123 123),Z3351⟩,⟨(R Z540 u67 67),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u112 Z2483 112),Z3577⟩,⟨(R u7 Z722 7),Z1585,(R u101 Z2742 101),Z3791⟩⟩,⟨⟨(R u84 Z179 84),Z935,(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨Z450,(R u7 Z1146 7),(R u101 Z2317 101),Z3403⟩,⟨Z583,(R Z1367 u59 59),(R u121 Z2525 121),Z3620⟩,⟨Z769,(R (R Z1627 u28 28) u30 30),Z2773,Z3840⟩⟩,⟨⟨Z290,(R u84 Z1012 84),(R u121 Z2106 121),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z476,(R u56 Z1191 56),(R u112 Z2358 112),Z3452⟩,⟨Z631,Z1487,(R Z2593 u122 122),Z3713⟩,⟨Z798,(R u36 Z1727 36),Z2817,Z3883⟩⟩,⟨⟨(R u7 Z339 7),Z1054,(R Z2164 u122 122),Z3318⟩,⟨Z499,(R u57 Z1244 57),Z2394,Z3524⟩,⟨(R Z677 u30 30),Z1562,Z2647,Z3754⟩,⟨(R u65 Z843 65),(R u36 Z1822 36),(R u56 Z2882 56),(R (R Z4047 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487842 ok2487842)
