import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 155653) (lf 1433773) (lf 1794259) (lf 3309861)) (node (lf 647185) (lf 319511) (lf 8302034753247350751392) (lf 1597575)) (node (lf 101715094462601) (lf 8486430125394151096454) (lf 1958123) (lf 15033794656)) (node (lf 1335331) (lf 1695943) (lf 68727731888189) (lf 16912449620))) (node (node (lf 4630814725) (lf 1433647) (lf 123709890863261) (lf 3350935)) (node (lf 5435957257) (lf 532511) (lf 15504007331) (lf 13087473688)) (node (lf 119857371906194) (lf 128107668971721) (lf 139104127393965) (lf 139650057355316)) (node (lf 10773132748219717271556) (lf 5839167571) (lf 69827176546398) (lf 10773132748219717271556))) (node (node (lf 40133852209157) (lf 3288670225) (lf 52232909938719) (lf 3211601)) (node (lf 1728659) (lf 140750441808032) (lf 1062975421309026468) (lf 13423050824)) (node (lf 14966595743) (lf 1794253) (lf 7449976913) (lf 14362894422)) (node (lf 125906229436549) (lf 6174711876) (lf 3187075) (lf 125906229436549))) (node (node (lf 110511187435657) (lf 417811) (lf 53332690051153) (lf 3195245)) (node (lf 2080563219) (lf 11953940561512800755716) (lf 128108608659657) (lf 13892911144)) (node (lf 88521357631641) (lf 14832771277) (lf 2023651) (lf 14362001487)) (node (lf 22542605918217) (lf 123709622509721) (lf 3211535) (lf 22542605918217)))) (node (node (node (lf 1106053) (lf 1433763) (lf 68725718605909) (lf 3211569)) (node (lf 1187975) (lf 101716973658265) (lf 9445746396616225063072) (lf 1106004)) (node (lf 7969714099905612644488) (lf 40136939708425) (lf 68726792478821) (lf 17047060606)) (node (lf 11208532131) (lf 53331750395977) (lf 68727664771132) (lf 138552827412566))) (node (node (lf 10000375941) (lf 7449468967) (lf 1008927827197264028) (lf 3342661)) (node (lf 2951695242168969035784) (lf 1432213955031711774) (lf 55531981545509) (lf 10201235480)) (node (lf 14832345229) (lf 8560262138234951729288) (lf 7449960551) (lf 13893107776)) (node (lf 99517413499043) (lf 5839151123) (lf 140754603131102) (lf 99517413499043))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 105785658223678075989245982) (lf 3178845)) (node (lf 86321931657349) (lf 1630403) (lf 56631493189671) (lf 14362574934)) (node (lf 1318945) (lf 1794243) (lf 7382859856) (lf 16913031292)) (node (lf 3154452519) (lf 51682885648454) (lf 3252619) (lf 3154452519))) (node (node (lf 147339658502148) (lf 4026966066) (lf 53332622934096) (lf 3285391)) (node (lf 118207768879251) (lf 125907571875973) (lf 128108541542600) (lf 125355600674856)) (node (lf 123708011454623) (lf 15906480325) (lf 17114783975) (lf 15301640271)) (node (lf 26391030841380) (lf 119311374549144) (lf 3326223) (lf 26391030841380)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 68725718556749) (lf 3277117)) (node (lf 1302663) (lf 101716906541208) (lf 6778806307) (lf 15436144742)) (node (lf 7969822190145161560200) (lf 43985364631560) (lf 68726792429645) (lf 12080242740)) (node (lf 1351717) (lf 5436416017) (lf 17181941996) (lf 139653010145376))) (node (node (lf 13221798021) (lf 1433767) (lf 1826911) (lf 3342663)) (node (lf 7674638256168252833928) (lf 4362477601) (lf 55531914428452) (lf 126454038577176)) (node (lf 2214846487) (lf 745549) (lf 7449927727) (lf 125357211287616)) (node (lf 95119098552453) (lf 14430134419) (lf 141304359002305) (lf 95119098552453))) (node (node (lf 9740205152083120300036) (lf 106114751766673) (lf 123710025162911) (lf 3211615)) (node (lf 810733705035423890) (lf 46734412161093) (lf 56631426072614) (lf 16912711804)) (node (lf 35736342700049) (lf 1679437) (lf 7248412720) (lf 13422461000)) (node (lf 6912598055) (lf 122609976533143) (lf 3326211) (lf 6912598055))) (node (node (lf 112710479126669) (lf 101716973625493) (lf 141302345490653) (lf 3219847)) (node (lf 18143619768329) (lf 1026932878448541828) (lf 7449976939) (lf 12081004596)) (node (lf 106113677893777) (lf 15906480269) (lf 8523849851) (lf 16912449615)) (node (lf 101716705222823) (lf 8255152219) (lf 3326231) (lf 101716705222823)))) (node (node (node (lf 873787397950718084) (lf 15906218125) (lf 139103322218715) (lf 3244351)) (node (lf 927837191354318982) (lf 173731159212093) (lf 15504023779) (lf 92369177608216)) (node (lf 1794205) (lf 128106595147913) (lf 139104127639725) (lf 123157382692916)) (node (lf 29139809902597) (lf 123709085524113) (lf 2089087) (lf 138553901154406))) (node (node (lf 1368199) (lf 3288719401) (lf 69825498701911) (lf 3260747)) (node (lf 10134659219) (lf 141300197630113) (lf 1062977070778040516) (lf 1409180)) (node (lf 6375596055) (lf 876635) (lf 140203773485287) (lf 13423370312)) (node (lf 125905424130181) (lf 50583239802948) (lf 141304291885248) (lf 125905424130181))) (node (node (lf 92919001325701) (lf 434227) (lf 8265145767599913156766) (lf 3342687)) (node (lf 1237015) (lf 55530236715013) (lf 8781695141208057757862) (lf 105564391079976)) (node (lf 10625612834976808763408) (lf 6241755205) (lf 811091) (lf 138551887888456)) (node (lf 783718705347707014) (lf 9076770979996205891734) (lf 3227913) (lf 783718705347707014))) (node (node (lf 112711552966797) (lf 12148048020) (lf 141302345474257) (lf 11275395112)) (node (lf 2147688456) (lf 1468229558850879559) (lf 549499634927362146) (lf 1409103)) (node (lf 123708011454617) (lf 647239) (lf 8523833435) (lf 14362001492)) (node (lf 8560118009301034123428) (lf 14967087323) (lf 3277089) (lf 8560118009301034123428))))) (node (node (node (node (lf 286725) (lf 15772016813) (lf 1810525) (lf 3227943)) (node (lf 647199) (lf 3355754518) (lf 9445746397716005191840) (lf 13422878792)) (node (lf 101715094446217) (lf 8486466157489704943750) (lf 1941613) (lf 15302230116)) (node (lf 2617548835) (lf 1827023) (lf 68726792364093) (lf 17046683732))) (node (node (lf 10000343173) (lf 401455) (lf 139103322218653) (lf 3178821)) (node (lf 3288604689) (lf 1040449) (lf 8634112179769926238370) (lf 109961363914776)) (node (lf 10805813397) (lf 8560262142083443769540) (lf 1135037413930598604) (lf 13087801408)) (node (lf 10773348921001831055364) (lf 6107603027) (lf 141304358887647) (lf 10773348921001831055364))) (node (node (lf 40134925950981) (lf 4362477585) (lf 69825364418591) (lf 3260753)) (node (lf 86321931657363) (lf 1153027619828400288) (lf 1062977070777794724) (lf 1278031)) (node (lf 1302679) (lf 1925325) (lf 7449976881) (lf 15033983072)) (node (lf 8412490009117514285188) (lf 1761367) (lf 3195139) (lf 8412490009117514285188))) (node (node (lf 110512261177481) (lf 1482805) (lf 53332690051105) (lf 3342701)) (node (lf 5838659603) (lf 11953940565911115702276) (lf 128108608659625) (lf 11274977320)) (node (lf 106113677910173) (lf 15906513101) (lf 2023635) (lf 14362992726)) (node (lf 26940786663433) (lf 119311441666201) (lf 3244303) (lf 26940786663433)))) (node (node (node (lf 1204357) (lf 1925295) (lf 53332555767885) (lf 3178813)) (node (lf 1302673) (lf 106115288604825) (lf 1859683) (lf 14362402902)) (node (lf 7969822190145161576596) (lf 44535120453641) (lf 8389501029) (lf 105565196386356)) (node (lf 1351843) (lf 6510223437) (lf 68726725247036) (lf 125359358771296))) (node (node (lf 13221601413) (lf 909359) (lf 1135030266232520860) (lf 3211591)) (node (lf 11879456905) (lf 1581121) (lf 59930162274341) (lf 117657945423896)) (node (lf 121506572181645) (lf 8560262142083443769480) (lf 8523735147) (lf 12885590080)) (node (lf 125905692565667) (lf 6107586579) (lf 140754603065566) (lf 125905692565667))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 123710025195735) (lf 3195229)) (node (lf 99516339658901) (lf 1728707) (lf 61029808136231) (lf 15033663584)) (node (lf 35736342749209) (lf 1925315) (lf 7382859824) (lf 17047249022)) (node (lf 56628003282983) (lf 51682885648406) (lf 3260675) (lf 56628003282983))) (node (node (lf 86321394720901) (lf 3557179428) (lf 53332622934048) (lf 3309935)) (node (lf 118208171548823) (lf 125907840311429) (lf 128108541313192) (lf 126455112319016)) (node (lf 88521223381137) (lf 13758931085) (lf 17114783959) (lf 15302516836)) (node (lf 22542538801160) (lf 123159866572952) (lf 3211543) (lf 22542538801160)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 12839366271999406669900) (lf 3309885)) (node (lf 1433735) (lf 105565532782744) (lf 7181492323) (lf 16912539772)) (node (lf 1302685) (lf 43985364615176) (lf 13429788191944845590604) (lf 13893009460)) (node (lf 29139809902627) (lf 6510223377) (lf 17181941980) (lf 126459138850916))) (node (node (lf 7231862348606289805445) (lf 1958063) (lf 53332690034775) (lf 3162443)) (node (lf 1204243) (lf 35738154827808) (lf 59380406452260) (lf 138548666662936)) (node (lf 270367) (lf 876621) (lf 8523735087) (lf 126456722931776)) (node (lf 125905692598437) (lf 14698569875) (lf 141304358772929) (lf 125905692598437))) (node (node (lf 84122371432581) (lf 106114751733905) (lf 140202833862815) (lf 3244383)) (node (lf 810731505810817156) (lf 55530505183301) (lf 60480052314150) (lf 17046929534)) (node (lf 53328528744465) (lf 5436448837) (lf 1007715) (lf 117661166649416)) (node (lf 10847144907794660253730) (lf 9076798002144061571270) (lf 3350935) (lf 10847144907794660253730))) (node (node (lf 112711552868493) (lf 12349513892) (lf 123710025212065) (lf 3244411)) (node (lf 2147688470) (lf 1630279) (lf 7315742819) (lf 12886310976)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 8389615723) (lf 16913129596)) (node (lf 128105521225897) (lf 6376087635) (lf 3178785) (lf 128105521225897)))) (node (node (node (lf 1089541) (lf 97318390243469) (lf 123709890977949) (lf 3277119)) (node (lf 1187857) (lf 173731159187508) (lf 15772459235) (lf 11543969816)) (node (lf 1302675) (lf 119311039013061) (lf 139104127590605) (lf 125356405981236)) (node (lf 55528894308389) (lf 941365585509941392) (lf 8523833455) (lf 139653412798566))) (node (node (lf 1630343) (lf 4362477615) (lf 53332690001951) (lf 3293515)) (node (lf 1220755) (lf 106115221553312) (lf 1062977070778040484) (lf 12080873524)) (node (lf 778271) (lf 1486246157188972620) (lf 140203773452463) (lf 1597519)) (node (lf 99517413499013) (lf 6174711890) (lf 141304291655872) (lf 99517413499013))) (node (node (lf 110511187370117) (lf 3557187619) (lf 9371954918371161129118) (lf 3228003)) (node (lf 1677910035) (lf 55531042086981) (lf 9076843046387410583718) (lf 13087604776)) (node (lf 10625756950164884619280) (lf 7315497029) (lf 811059) (lf 139651399532616)) (node (lf 1035923583015338118) (lf 9076798002144061472918) (lf 3326217) (lf 1035923583015338118))) (node (node (lf 918820095555379332) (lf 101167217803412) (lf 141302345474209) (lf 1409159)) (node (lf 88520954929301) (lf 1468229559387799623) (lf 16040960235) (lf 1695916)) (node (lf 123708011454609) (lf 778319) (lf 13946306041455445885018) (lf 15033172052)) (node (lf 8560081976655523119240) (lf 14832853203) (lf 3326241) (lf 8560081976655523119240))))) (node (node (node (node (lf 286739) (lf 1417379) (lf 53332555817045) (lf 3326247)) (node (lf 647215) (lf 106115288703145) (lf 9445746397716005126304) (lf 1105999)) (node (lf 119309428007061) (lf 1646665) (lf 7315742821) (lf 15436447846)) (node (lf 6644097059) (lf 1958095) (lf 68727664902236) (lf 123159664394326))) (node (node (lf 11074084997) (lf 7449485359) (lf 139103053652125) (lf 3195205)) (node (lf 5436088337) (lf 1040431) (lf 1876069) (lf 10201194520)) (node (lf 14832378013) (lf 7969930299079227113608) (lf 1067481769849749676) (lf 109964048269376)) (node (lf 10773348927598900822020) (lf 5704933395) (lf 1153061708850118878) (lf 10773348927598900822020))) (node (node (lf 22541666230281) (lf 11215908654132681310224) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 99516071190675) (lf 1153027619828400288) (lf 1892455) (lf 1695900)) (node (lf 1826975) (lf 1794255) (lf 7449747505) (lf 15302418532)) (node (lf 1368103) (lf 47834326425623) (lf 3219847) (lf 1368103))) (node (node (lf 110512261243017) (lf 33538661834789) (lf 53332689952801) (lf 3211631)) (node (lf 5838725143) (lf 125907840344261) (lf 128108608430249) (lf 117659019165736)) (node (lf 123705863954589) (lf 14027432077) (lf 1859795) (lf 15033172047)) (node (lf 26940786647049) (lf 123709622395033) (lf 3260687) (lf 26940786647049)))) (node (node (node (lf 1597573) (lf 1925283) (lf 68725987057749) (lf 3195197)) (node (lf 1433745) (lf 105565532881064) (lf 6913040483) (lf 15033491552)) (node (lf 7969822186296669536392) (lf 43985364631620) (lf 7315693645) (lf 13087703092)) (node (lf 1368227) (lf 6510223433) (lf 141304224653533) (lf 126458870415456))) (node (node (lf 11074183301) (lf 1450159) (lf 1135028616763637916) (lf 3227975)) (node (lf 11879587985) (lf 4362575921) (lf 59380406698052) (lf 123155503644696)) (node (lf 990879889489035404) (lf 8560262142083443753096) (lf 7449960495) (lf 117660629778496)) (node (lf 125906229436579) (lf 12470404365078758055954) (lf 140204243271902) (lf 125906229436579))) (node (node (lf 9740061028098951421956) (lf 106114751766697) (lf 140202833862875) (lf 3277149)) (node (lf 99516071190661) (lf 1859779) (lf 60480052543558) (lf 15302099044)) (node (lf 53328528793625) (lf 1925339) (lf 60480387940400) (lf 13422420040)) (node (lf 6912548903) (lf 47834259308566) (lf 3285391) (lf 6912548903))) (node (node (lf 95117487743109) (lf 32988906012708) (lf 53332622835744) (lf 3252619)) (node (lf 711652314142883974) (lf 1026932878649893058) (lf 128108407095464) (lf 138549740404776)) (node (lf 106113677893785) (lf 15906611405) (lf 16577781975) (lf 15435874383)) (node (lf 26391030841352) (lf 6376104027) (lf 3227927) (lf 26391030841352)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 12839492374438441861196) (lf 3326269)) (node (lf 1695903) (lf 68723839311925) (lf 6913024035) (lf 17046757502)) (node (lf 14698143901) (lf 114912455614661) (lf 139104127639781) (lf 12080283700)) (node (lf 55528088969251) (lf 101553310987325458780586000) (lf 16980476124) (lf 138553766936676))) (node (node (lf 1122439) (lf 16040452263) (lf 69825498701915) (lf 3195211)) (node (lf 5570224147) (lf 141300197695665) (lf 130307497681093) (lf 139648178307096)) (node (lf 6375612447) (lf 745551) (lf 69826438324327) (lf 138551351017536)) (node (lf 99517145063557) (lf 981902380672499858) (lf 141304224555201) (lf 99517145063557))) (node (node (lf 92918464454789) (lf 797232803100295312) (lf 140202699612375) (lf 3277151)) (node (lf 810733704834072708) (lf 55531042054213) (lf 9076870068535266394310) (lf 11544100904)) (node (lf 53330676293657) (lf 6241787981) (lf 1007699) (lf 123158724870216)) (node (lf 127004935774371) (lf 8191327264458147414166) (lf 3178761) (lf 127004935774371))) (node (node (lf 95118293049477) (lf 12349513876) (lf 141302345490641) (lf 10201653272)) (node (lf 1677901832) (lf 56630687899719) (lf 7449960547) (lf 1597612)) (node (lf 123708011454621) (lf 1695823) (lf 8389615707) (lf 17046683727)) (node (lf 128105521160329) (lf 8255168603) (lf 3211553) (lf 128105521160329)))) (node (node (node (lf 2483101701) (lf 130304007577741) (lf 139103053766813) (lf 3309887)) (node (lf 2214731785) (lf 1423205656265465908) (lf 15369789603) (lf 98966247473176)) (node (lf 1794207) (lf 128107132035269) (lf 139104127590573) (lf 126455917625396)) (node (lf 55528088969221) (lf 1008921229322190992) (lf 8523833439) (lf 139654889193596))) (node (node (lf 1122313) (lf 35737416572945) (lf 69825498701855) (lf 3342667)) (node (lf 14161191059) (lf 140750441873584) (lf 8707908163813707907236) (lf 12886179904)) (node (lf 1319071) (lf 1695949) (lf 1076488969238724782) (lf 1695939)) (node (lf 125906229502117) (lf 5704925252) (lf 141304157438144) (lf 125906229502117))) (node (node (lf 110512261111941) (lf 3557187603) (lf 9371950412022486253726) (lf 3309923)) (node (lf 2080579607) (lf 55531042021381) (lf 9076870068535266164902) (lf 109962437656616)) (node (lf 10625756967207516225560) (lf 7315628109) (lf 679987) (lf 688207)) (node (lf 1384489) (lf 9076798001593970114710) (lf 3244301) (lf 1384489))) (node (node (lf 918828891648401540) (lf 417831) (lf 141302345441441) (lf 12080701492)) (node (lf 101715094462613) (lf 127008023060679) (lf 15906726115) (lf 1409108)) (node (lf 8264866511433774596240) (lf 909391) (lf 2072701) (lf 15301640276)) (node (lf 8560118005452542083208) (lf 1810651) (lf 3178789) (lf 8560118005452542083208))))) (node (node (node (node (lf 141839281831940) (lf 1925293) (lf 68725987057755) (lf 3178801)) (node (lf 1216014783430770704) (lf 106115288703129) (lf 9445746397715736690848) (lf 1695879)) (node (lf 6789122479188201341064) (lf 44535120453701) (lf 8389501035) (lf 16912842876)) (node (lf 441380253823434787) (lf 1712209) (lf 68727664902204) (lf 125358687682646))) (node (node (lf 13221568645) (lf 385063) (lf 1135030266232520908) (lf 3227973)) (node (lf 5436219409) (lf 1040415) (lf 59930162520101) (lf 13892780056)) (node (lf 14832345237) (lf 8560226109437932765320) (lf 1957999) (lf 12885549120)) (node (lf 99517145063587) (lf 6107619411) (lf 140754603131118) (lf 99517145063587))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 105785658228184424664121374) (lf 3227987)) (node (lf 99516339626131) (lf 1614019) (lf 61029808365639) (lf 1278036)) (node (lf 14966579351) (lf 1925327) (lf 7315529777) (lf 15436636262)) (node (lf 2751782947) (lf 52232641372183) (lf 3227907) (lf 2751782947))) (node (node (lf 7379454313395251101828) (lf 32988906012708) (lf 53332555735073) (lf 3244399)) (node (lf 10256777031044749778962) (lf 112713432342661) (lf 128108474212521) (lf 123156577386536)) (node (lf 106113677910169) (lf 14832738501) (lf 16510632146) (lf 15034081376)) (node (lf 216195324652584968) (lf 123159866687640) (lf 3293455) (lf 216195324652584968)))) (node (node (node (lf 1204359) (lf 128654538801314) (lf 68725987057741) (lf 3244349)) (node (lf 1695889) (lf 105565532881048) (lf 7181475939) (lf 15301927012)) (node (lf 7969822190145161576584) (lf 40136872591368) (lf 8389501005) (lf 109963242962996)) (node (lf 1859747) (lf 53331750363153) (lf 140754468831452) (lf 138553498501216))) (node (node (lf 13221666949) (lf 11879702695) (lf 1135030266232406172) (lf 3260743)) (node (lf 14027202705) (lf 4362575905) (lf 59380406698020) (lf 125354526933016)) (node (lf 1302559) (lf 647245) (lf 8523735143) (lf 123158187999296)) (node (lf 99517413531813) (lf 14698602707) (lf 141304359002337) (lf 99517413531813))) (node (node (lf 9740205143287027277828) (lf 97318390276241) (lf 140202833862871) (lf 3162463)) (node (lf 99516339626117) (lf 1613893) (lf 60480052543526) (lf 15436316774)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 7382630448) (lf 13893173320)) (node (lf 6912532515) (lf 51682885550102) (lf 3293443) (lf 6912532515))) (node (node (lf 95118293082253) (lf 4026966052) (lf 53332488618016) (lf 3187075)) (node (lf 1253401) (lf 918844288368394372) (lf 1925227) (lf 139649252048936)) (node (lf 123705863938201) (lf 14832738445) (lf 139654554501334) (lf 15436734566)) (node (lf 26391030824968) (lf 6241869907) (lf 3277079) (lf 26391030824968)))) (node (node (node (lf 1597603) (lf 15906218149) (lf 12839492372788973043788) (lf 3211583)) (node (lf 1695919) (lf 173727132655668) (lf 13060772241828668530722) (lf 10470227992)) (node (lf 1286291) (lf 110514274869385) (lf 130307900350637) (lf 117659824472116)) (node (lf 55528894275619) (lf 123709085556881) (lf 140754468831452) (lf 139653278580836))) (node (node (lf 1237127) (lf 1450033) (lf 53332690034719) (lf 3244363)) (node (lf 45083332362259) (lf 141300197695649) (lf 130307766132933) (lf 11275567144)) (node (lf 253975) (lf 876623) (lf 110621361574202983892762670) (lf 139650862661696)) (node (lf 125906229469349) (lf 51132995625029) (lf 141304291885280) (lf 125906229469349))) (node (node (lf 110510650499205) (lf 864788446912512144) (lf 140202699579551) (lf 3318163)) (node (lf 810733705035423876) (lf 46734143692805) (lf 9076870068535266394278) (lf 98967321215016)) (node (lf 53330676293649) (lf 7315529805) (lf 1007667) (lf 125357748158536)) (node (lf 127005338443943) (lf 9076798002144061571222) (lf 3211529) (lf 127005338443943))) (node (node (lf 112710479093893) (lf 101167217803412) (lf 141302345474265) (lf 1278087)) (node (lf 17593863946248) (lf 1468220762757857351) (lf 8255299691) (lf 13423181896)) (node (lf 106113677861009) (lf 663631) (lf 8523833451) (lf 17047347326)) (node (lf 6789194545579406164104) (lf 549490837760467026) (lf 3244321) (lf 6789194545579406164104)))) (node (node (node (lf 4630585349) (lf 1062946280693858444) (lf 139103322218701) (lf 3326271)) (node (lf 3288473609) (lf 532527) (lf 15772475619) (lf 105563317338136)) (node (lf 1794195) (lf 128107668906181) (lf 130307497500845) (lf 138550545711156)) (node (lf 55528894275589) (lf 1728595) (lf 8523735135) (lf 55528894275589))) (node (node (lf 22541666164741) (lf 4362477609) (lf 69825364451415) (lf 3178833)) (node (lf 1237139) (lf 140750441873568) (lf 1044961022799544484) (lf 1597596)) (node (lf 10805829783) (lf 1679555) (lf 1144045712696787118) (lf 1597524)) (node (lf 125905692565637) (lf 50583239802948) (lf 3162371) (lf 125905692565637))) (node (node (lf 92919001391241) (lf 417827) (lf 1843297) (lf 3178861)) (node (lf 5838675991) (lf 11953868503918762827780) (lf 9076870067985174806694) (lf 11274936360)) (node (lf 10625756967207516225552) (lf 14027432133) (lf 67076786634802) (lf 1695828)) (node (lf 26940786663461) (lf 123709622509769) (lf 3162383) (lf 26940786663461))) (node (node (lf 385041) (lf 417815) (lf 9445746397716005191888) (lf 12886007872)) (node (lf 101715631349911) (lf 7896134315035445444742) (lf 1941739) (lf 14362706006)) (node (lf 8265006124671624773776) (lf 1712335) (lf 68727732019261) (lf 15435874388)) (node (lf 8560118009301034107016) (lf 1827035) (lf 3227941) (lf 8560118009301034107016))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2474491c03500721fbc482868e84ab15f4215826302e209440378923124d08b62be89170856240c494867b127224f449f822d04a9250601e8108927f092c412493d880609642be842b11f2018412986d5113e241437f870307c624c414180d91277049c0844939880609642be842b0df223e416082bb0b6e0a2c2cc86d5120a1c0c093893907c624c414180d9026e042401e893303d924e62018937913e1bfa498c1c5039a21bc382492d89c212e2494c903125224b4124857d122e10ac4988035104924c62be89171262100c49b803b113e1a2c1f18883064924de2be8935922e2094215492d920615f421588f9080624d401b8035025624b40844935920615f44948918926708e4120861b8552186c04345e58cd21792498c361073924be1c982410a9d24b61f1892b913e1a2a494c57d085623e4128806100de249e0588361124b0ff4213492382e2018c490c2910575247e0c888ae923b15f448c412b880604ac45783bb0322155410f85030b09246e0cd8702920f241c1e04919922e20d42154917867a0d14213436f81620dbc037842c85e30b1c1784915806e00d433b88390ce9244e0cd885292230524160490b8132092416049039206242c36c490f893212ea486c0d90505242e1828403120a1ebc0c9819907820eec2aa83a50b0a2426003835b0ba20b8431086289207100c48184e7120a1cc2481c90308061ebc0c8890507821cc4483c2cf098524163d783c1077612ac2aa85849207140c20188589203140c26148ff836623f624c84be91f706cc24c84bc91f305b40bc842a87f70fec1fc83d291ef1b6c3e786b691eb0b1c164832291e70e141c185aa9003094c400405f80be02c23d3c3430f4d23c62c488ef8aaa0ee2476c3a1079923ae19f8349084d10be1c6855083cf00f40f3442b885e0d0421548e98ae21622473c501041d23960c887ae906f20dc13448e3874e10cc1e448e180de05ac09645bf8cde16fc00346278cda189a46fc0df01e923761c6854e91b7103442c432d864a213c19648d981b603d22ecc66d0bb1235e2b484a10acd219e16585930b220fec43348d587b20f6c1d7845a915b22b413448d3850a09ea468c2950e6d233e31e833a919b100c465c5030b29232612c8282918f0e3c18848c58aca137a461c0650651230616b88bf09a213340e785290f5522fe24984950f5522f620683ba9177215c45948b981ba036c3da48b783361eba447c2d5111d22d61c6831291670f042c288b1859e140c26048af84d622b62ae83ba9157066c3cb48a985ea1342453c25104920262303c2450c0e021a452c5e1010d228e24684cc8c7f021c31f866f0bbd22862908878913f0e841dd489d836e226e1428272913306f413c489786d6130244ac38d08dd224e31b833a91230e841dc488f891a12b2446c46301e5222e0aa80f2911312c42ac83bc910f0b543fc488585aa0f02441c2cf0781220602580f890ff0644135487d846e0aea43dc5210e1118e632685cd8676173431c487980f2087a43bc04b01e921d617484be90e7154c2574871871a0c42437c4990ada0bf427084da90db12bc2a9858690d707340f44869839a07aa433c36d09fe0d3a432c0bb07fa0482431c28704e521862b48207028a14f42d5461b8bca19a430d485f8a16161a0a0c14110bb02b404c485b837e06ac00c444b88960ebc1e943d182120f4419248598b0a215e2aa83ba8c670b84319866f0c4517062e08633067521562af83b70959214e24684ae90a3090c1c98550909f0c0c27282fe909b0ffc2d6484b8ae2161a424c4fb046614fa423c2fd101e159426d4845858e0b342604843828a0ffc22d484187420f2a41fc30f01420c3241ec2690aba0ef241dc16d02de1cba404c179101120e61f28820906f155c2c4483584022092419c52f0a9120c62d88590905f0bf41ee482d8c6a0cea415c4530b5120a62d78827889e15ac2d4482582260262411c40d078120860b781088ba70cec2e9863c903f1034237481d852a1aca40dc2950e0d206624c84b8902f06a413c4815837a204e28e84ba902306a4139458f8a06100c2c7462f8cd218ba407c2fd0ada0f62406c5550b11202e0d78272901316d416248078032201616382c90651200e1bf83810655200612580988fff069c13947fd86560ca41af82f08ff705e408447f987420ef23fbc0c504e907de12681af050a07da3fac39f07791fce28e85908fe309343f7c1b309ce07ea3f6c28b049a07da3f5c1af0e051fa6144828b0e151cfe39f80188fcf1a243af80988fcb16bc39747e387ca05e408747e1850e0a2436c47df89ce0a240db81fc8fbb051409047db8a6214a43ecc087067617843ebc6710c691f5624c84e309ad050e0a180bf01d91f4e28185908fa3073426747cf8842106c1a747cd810e01442ef866f0ba91f2e267855b05051f2620185848f8f0a2413d47c58c6217a604385d30bd11f0e0c681da8f8305a40bd80988f7f0b3c1de47bd819609d23ddc06f043d1ee614282bc8f6f0ecc2b341c38016004c0e147b5800e021c2e186710bc1172600385c90b8d1ece1d783dc8f63096413447af84b209aa3d6c2db0f57001c19d85c70f5319b431b47a7869a10b2303c5df0cde181a3d2c17302ca02623d1c17505810d2e1a580188b8b17842e285c3038e001a3d0c0df07991e7e0e88531099d) (q (ReplayFast.packedGroup 6 0x19b433886cf0b8e185c3cf88c1000e0c240e780f901ea133c098852f05510dbe1b784030b8a0e0c1c086a7115e0eec1e08191073e15541d083a507460b3c16a85850ec61dac28184c3105603641ee8561117520ae16a876b05a20dd443b80f50dc20c2427188c10edd1716201891d0f5e0eec1e081910aaa0b542c287450a0621120fac22d020207d4360836f8e9e1ce448e41f586de08b40fa86810d0e247433b41f58afa23e40fa825510561b4c2d982c1049209442e2482b88061b0c2b885850a0e143c475824d105523d64a081ee91d7100c2be86c30ae21614283850f11f20aec145882b8d6e209645783bb0332064c1d283a30f551f8e221843f0fb10cb61d183ba83eb15f447c81f50492094419685b311e617162d9882b12150cb60fa824d04b2100c196838507060e043bb86e10ae21614285876b113e1d8c1f083d501b20a0c0e281cd10b61dba215c5c5010d07d62be88f908e2100c215873d0eee15c42c285030a161dac09481f4885710ac0948403123e087a215c4030a0616142aa857107721d2c16a87cf0a2e1e5a1b7c22d0e461ca448e86bc845b0404201857d11d6245c11686f30e021bdc482870306de0fac34d87af117a0f040c8839f0aaa0e8416785850dfe140c261842b0ad61f8c36a804b10ee03641ec82f310e11f8e37b867b09c60c041c683d3086211a2215c7010d360f0416787af03221bdc4828703117a15542c2850309860e8c1d285590afa098c384842b0daa0a4402580f90b6e052415f442b85a21be42718705118214bc2678309050203d21b7c57d08561bcc38084030dee19ec37c89170fc6166447a836f0496094c41248f588061bcc2cc857d11f21be415d828b06df1b541c6889508d204d444f836e8fc71c0420186f70e121f8c11b838d08d2167c2a747e38afa1bcc47c85b7058117ce2f9808686df22bc1dd819903260e941d18007089217443108658860f11a418383c8845b040411687e306dd21e6345843107a91f8e11b84030fc600e401d868d0d0624141c6868f08d2153c21885271256216c348852f0d2a21862b585ac90b712642b684de8fc715f4128824912690dbe080822d0afa245c1b783eb0fc600dc01d80910d1a22f41cf83a10d160f541ec83f90ad6116a3f1c57d085623ac131891902e20aec1fe8291084e045c102836d10f206c400c436f845a0dbc34687e30aaa22f2401c1c7030d1f8e201857d0856161428183fd084e247c43c436f8afa10ac47c88eb12320ff42138361022e0dbc02987a3840a0062116c1010e4a1cbc201857d0b7a0e342348431045a08dc2a785270b56167c39b4633810e05642f9c5df0cde17ca116c57d0c66239411646338afa174e1b68924845b10ac094821e83eb087c08b885a8203100c1828903045a04040fa86f90dea1bec18c87cf09de22bc1dd83c10aaa0e8c01085850a1618ca0fac40303ea0c6618c86c30d6e22bc1dd8199032615541d283a3000e16142e885070a1e174a18cc8af07760f040c88555059e1614281850b06461b320fac40303ea093418c87a30d0224723d1c403049a0cb418cc31907be24fa196c251049220920fac17504c607d4490431984b21b8444f87af0ec6066c430876a83eb100c18c81f48647139c261431986fe0e041dd83c10aaa0e8416785850ec6142c1ef876b09ce0c8a0fac17506321e8c15d8479123a0b1c16488f503ea0c9218cc17508ee0b02080c1010d72096437d86f507ca15f447c84030f9e0c6411b832d0daa1f8c0e68705100615c438485b3124f15a429c85a6900716142858703126224da3f1c28303da036401e893a865b1bec33d86f507ca100c12582530516019404c87e3057e03ac23c86ff07b60cb218cc57d11f20c642b8870908e316cc1604319880615f447c825902561b542c285030a161c0c49b86fb0dea1f3c24d83e512620a0c06c82c1024e11c418c810882570a2c15d41019006100c2be88f907ca0404126812b04a2092433b86b7013220ac369889f0d9203ac228892707a9200e201857d11f20f94080824d100604ae370812b04b216cc3bb85710b0a142c3b58861127f227c3b1486187020e0c1ea80d9050607140e6886f0edd200e080824904a203bc4018824905716cc430882a927b21143a2412b87060dfc2434101825615f447c82bb05820a2c2d9847908e215f412a87a707ca100c47b86d304b215c42c2850b0d9a227c364892707aa036408082830656073427086ce924f0bcc17e86cf1247073429784d29007049c48a431987aa0c6418b84b887b70b3c448412b8afa23e43d1847905760a2c23885b302550f561ea856307b504ae09583e50806096449183810dc21ddc2b885850a161dac4018101124e0b3c19184e10ede24e60e6852f099e24a62ac83ba924f0e0444883b90ec60e7c1ea480387ca20e440180d909c20a0c0e6876e92470f94201891d058e0b2c164832502020f5444f8740923b081c3e749098ada0bf41ed4255867a0d14216422d92060c14201822d04aa1be43d783bb078215541d180210b0a12ac28386338a1e18cc19d42558afa245c2158305080609544938163123a093412489090131247612a8305080624744918908924f0954201857d0856245c1828927049a092441289098d1a19e445783bb078200840c983a5120a242446d492784aa100c13182bb0522) (ReplayFast.packedGroup 6 0x198232ec67b0cb9196e341865a8e1b00bc177468187021ea21a7c687069d18863428620859300ec1644637807218da181c38106050bfe1c082fe86030e0418046578d0e195a17dc37905f50be61bc82f885ef0de417b434f8d020d3a00bc017069d0036006834e802b00541a740198e86006237ac74900311a8635080188db71c8c00c46bf8e1a0062339c741003119c63a380188cdf1afc00c466d8e8a0062334c74b0031198636d80188cbb1bd400c465b8e72006232bc73d0031188639d801886930d2400c42c985920062165c2cb00310cfe19f8018858f0b1c00c42cd859a00622e8c6210ba1187e310861e8c2b188430a46058c4218122fdc6210bf517c631085f08bb718842ed433b8cae0cea043c657010d001e32b80068b9719a42e546438cd2190a2f1c66d0bc50eb633683ac8c0719b430145ff8cda17fa2f6c66d0bd918b6336862c8c9f19c4416464b8ce220aa323c6710cc118ee338864a8c4b19c4312460d8ce218322efc66f0bbd179e337864e8af719cc2bd44978cba125a2f1c65b092d0eb632383ac867718ec19d40878bce021a2efc5df010d173e2f18086800f173c00345cb8b96001a2e8c5d1000d201611f89328ffb0e1442447df900a1ff23e7c56d108d1f0e27188fa8f530b24427463d80ca1f7a29bc37d0a6d11261bd8448888b0dec222444786f6111a1cac377072905061c1814085df0b1c1774067806a019a1cdc37f07350e761bf839c81db00dc076463784621f0a29ec3850a79076601c81d883b700e40ed445b8706116a1dac2cb07690bb616382ec8a7f0e1429f44a3859a128a22ec38308b911661c1845886070b2418142ff85920bfa180c2c9060118d611988e6824f049c43245e18706210a0a1c037028512f61c1837f10690c6629781f5891a133a057c8570b1102b605786c5015e07d405682630632248405786d3054e15c405681f50d2e1ebc0c886c30afa17842e283bb078212f4281850f0a0e0e841d182cf0d9a0cec26182c10c6a138c2db86710d9e117c328852f088a16822f0c259054e1ebc1348583054a07742b882590d86215431b86cd0a4e14ac297859f0f9e1b3c31a84e3093219c42f0808711761b041b786c90b8f15b417e84d486df0e8406f83ca86331ebc0c886bf04c60b042d982bb0d960a4420688bd06320f041cf855507420fac36082cf097a2464364838d0d9a140c2b58469098610c41b741f5815e02b408081f511f9170e17e88c283eb04ac35b8259054e1b0c11682690f5e1b2c0fa8193033209643618571081210442c182a502060e1c2e180070c7a14ac29785c68c7b16842a5843103be120414183e101c61b222e1c5d10b861884338863d0bc21f3c043852b0482152a2e3c5c70f521f3a2f2c5e5010d23f605780ad0d861b4c16085b305761b2c145822d0d6d23e629385ac845b103411648f784ba096c0cc85c88f9f10243e745c78cb6171c13581990326066c003849704330e942af40af815e02b41318921043202bc05681010f5e23e43b3838306fe12142d98777054e064439e857d04c60a9447b88fc924b037c14148fd83ba0dd41a3833d025a087c08b85030a46034c01786370a5e1dbc27188fc91f3064439e88bd0aaa246428188f8923f1584260485590aa156425483bc91770e440238551014603e2422c4450faf0cec3eb86509057170c00346378a9615240538606843302bc08082630432005400680d3105604b210cc26311ca0862057c1010c6e02ba41ac4810ecd1f3e208833a8f470b5418746378e7a1e8c47b812c815f02b408082c105760a2c48f85b3015e22ec36d87cf0f5d02be0578834820715242a8852b04821f62057c50311c2040c08280fd070e11d4057874b0b8a10442048259108a1ebc13482c90e761d2c36d8193033616041ea87410a920e84297852b0abe0cec24b86370cda196a482c40d1209040e03788e1020602c248fc0ad05760a2c080891f11761d0c36d87cf11d5247e05787430a06236a48ec4310b59246620685848f9f06443e7491785aa0c32485c105090523ae20688ae916710342c4421991f208644854323895e084e2ad826a815f086447540ad8d7a22cc0808917042602bc05681490e5219fc3d78191042a08043d282570e5e103445e846f078215541c682cf097a1c941918730815f19fc394872304c604b40898119022e034c01782150402081c04c834f015e0dca48bc67f0e521c8c08082630f5e064447c85030432242c10087a511b61cba485c835025a046408b84ff01a60d3c011890386c602c247cc21f11ef081403a8117003123ae3d1812c918303640e282829177211441a48b38cfe1ca441a867f0e460404422c8e10f47030c06487a2905701bc41a48258ae6141c2c243f987f216a20fac1f50b891f3e0cd893c8f4f019408845c58ae2161225ec50b0b0908b645e85550b0a07d628785071049040608086b902021bec37a86f3045a100c0ba87cf03ea16cc38485710b0a142c381849b115e0644459436f89c60c041e941f589de07d438485710b0a140c285850f0e06126c16082bf0df222bc1e0882503220b3c36a81f3097907d641389368203100c0fa8101045a0dbc34b86c1077615542c28403115e06441e082cf05aa1b3428184c305a20eec1d183a50ab20084361857d04aa1e9c2838825067623dc31b863509c6))) (q (ReplayFast.packedGroup 6 0x28404e846c93ff27fc1e44a99839a134a54bc2f507912a5612c8266901b103440688bc952719442234a9181be04cc07b4a8f82a603da215c1c9085507860f080f4951b051c0764a8581be0bd454245a385fa168a545c39f07712a26206846a950f289c4524a85850615741e64a8381be0bd44764a81880e15d42c44a7f8b12161c1ae8a7d880e224a53dc2b305420a7c0ab87d894f310ec21987d894ef154c2564a7585ea0f32489c50b122529ce53184ac84270b541094a718a0e29c23a5c23b0e961f64538c5730b0d29be299852b0fb123de13788f704d129b61d088bc94d70e344194a69873e22f251fc191147d299e298854e94cb0bd418848a38a5e228a531c5530b0929860c8827894bf0e342364a5d87b20f4c0a380b901d9296e17a84d2948f291c25c4a578aee295a52cc3a1079125be282896e94af15e43ec4a5585a60c32529c74304d526b64d688a494a303641ea4a4f8ab21332526c49f0acd292e2bc85a090e30e4c4384a49846e153a523c03105dd035e2aa8a2281a3034400580d6948b263c14c4a43839a2492520c367098528fe11f893a947b126426d4a3b836e234a51cc3a1074a134451bc64b0c560bda516c231145928d601083bc9467067c1354a31822e081436d4a2d831a083a109c19b042628b2517c2f70c5a224a516c19b09611f1626784cd03961f1417b4a2b827e03b2514c3a707521eaa220c8930882173a513c25f04c2192a512c1cd03d9288e21c85a092bf0f244af85a0944308d40ec4a1f85aa287625685590771286e20485889433070432e4a178d7222ec32e4a0b8d9e033c5054a15818e09e2509c39302a6207a508c4f50abd1f6e2a8854b07260e2c3ed4a0f890a0c842414a0d80fa031c0964a0b8d9e031c33847bb84a21eea098c131027211aa504c03f01e9281e06780c70ced28160de84c09407123c2564a0190ee04c444049ff8ab213424e7c5bf139d271e11c89c693fb0df41bc848b093213343b649fb818e033c31049f9912612442e448e9881a23a24fbc64f137127d6247852b09f127ce16e819d111127c61d183b893df054415949ed829a037407b46398c72104a4f5c6cb018e033c00c49e980960c424f3c41113cb143c2c249e3814a15424f0c37706f611a24efc88101f20f0401f82e093bb0ddc1be8548936712444d949db8a06160c44184c093b3126427084ba93af1be43ec49d58ed21f624e9c3af0acd20be2b6882e93a314a426649cf8bfa06924e6c49d0981272e03a8032939307bc0c181ec938f14b42a549c5832207ba4bac96712ea143432749c38a1a141425588cf0ba227061d283bc8c7f152c2a882290c7e0e524dfc773002e003400a86da8e771d7c39d49bd846e0b024ddc6f10a42146447d49b9854e0a9445249b783360c8a4dac743112526ce0ca84ae936305344d7c13701e526b6306829a933f01144cf494f8aa2253c1c988a4882b260c20a49ab83d200740f649a9818e033c35049a78c961724452852d11252696202846a9347125426849a1886e11aa4cfc15101f126762d885b50f211f963f2873693370ddc1be854e933319ac29b499782aa26324cac03f01f1264e16582cd0acd2646255854a931f001c309498d86ee0dec236498b86b60f024c4c7750b621c9a4c3c9830c9d26161c5840b08d1260e1dd8359077910562e6864d082919264be85df0bca192432a844507421fe41dd8359082926064be844492ab15b4270895492ff14742ca497d87460fb41dd497b8746101421a83f68c47177c45286230c960e941dd83bd06b20b824bcc5f302bd25de1be837b0b41253e2a8854b0716253a4bac96709660b6c327496d8dc225b24b9c1bb04f525c60de84c292df1434449496d801a005c00a866092d714bc2d049698176034a4b3c505091e12ba4b2c3a3080a0eea4b1c52b0a0a152a496c2e51259258628a85948e77003439d48e78e52239a423c00d108d257e179852709a923ee38988fa92bb13ec29e495b82aa1b2a4acc1bd04e5255e26a84db046a14fa4aac2fd093221bc26a82350a7e076427d81890975254e16a84b092a3101420588ce929f14ac327494d893215442a785030a4e12e426a82cf12970bcc18649498b9e251e31682f8928b073424684d092870b544444941886a10f43ec493f808a24f60a980f89277012c0f74937918a0f7249ac0f901e6011445c4933807e07aa495c3a501b602da427c00d109d248612081ee91fb0e941dd48fb802e0054006868891cf005c00a800d0d7d168e1ea83d90b46159426a48c3819e04b245dc0c704e921c61c587d890cb10c417983d4909f005400b865c909306441394847802e00543374843809621c239dc0170e7520b60e4882c906b10c4235482d838e22e2415c3790f8a0bea3dac4bf09760da417747a98ad214e426a474b8476141c3ec47498bd219623a3c6210f6904ae126812a8e8b081c00a43d787aa0f5c2b683008e87096c12e85c88e830154058473f8a161ba226cc4d90ac2137239ec75f040a081c006873b802a19da39cc201040a195c04c4723805601ea0d1c5bf0b9217f4449851103451bd63948207001a1ca41028207002a1afa00cc68d00311b6e34986f48d4319d435046bf8cfe1b6a344c67d0d7d19de344873e8ce71a2c33946718d2219c2337c6770cdd19b6347866c8cd31a5433446618cf2) (q (ReplayFast.packedGroup 6 0x37c43b41e3824e142c3b58499098a141c28787770ae20e041a3838509be255c0e284e10e9e012c0f682410472150c2a385a1062204ec3f1882a83b30cf41a28347150e1c4c09386a714861ddc4238117164e1ca42e286fb03ba0dd404b81430522096415382a5040a076432b801b16961dbc49b876301be0a0c0e381e30a961544295859f06aa28a41e541e3846e078c15d814901ed2d2e093857106ea0734297896b099e152c2a483ed092609041aa87d894870e0c1c282590b5a15ac2b4876314861dba59fc33d068a0d1c4234a87868a0d1c19e88470d0e02540478117025209e406787390df504a604b834703162d2c1074127967e1c4c1a281290e52025409386a7050e2aec3de8120824f049c3b980ef0286025c0ee818d02521ca41c2838316821ddc15282a716d21d9c1ba81cd05021dbc54789370b9e1d8c3168439079e21dc17c4127967e1c4c3b980ef0286025c0ee818d02521ca41c2838316821ddc04a8a8701be1d8c49b876f16da1dac37d812712fd24de1c08383070a24da59fc77316d61bec4bf840302521ca459f85b50ece0e141c18b410eee2dbc3b781cd0a5e0a9c15284cf0aa61564249896b086a21c4419854f16420d6c1dc875e96df1dcc5b586fb12fe100c28e81290e522cfc2da8767070a0e0c5a0877703ba0e0404b8afd0e9e0e3423484390ec6216c10281d895fb025c4ec84e10356076457e4b6d839a0c6259fc773167e2dae45b876a967f2cfc2c84b6982521ca45b3c773068a0d1c1bf8383067a2d0c4234b6582da0aea5b1c345068e0cf45b0c117108d04a6094872296bf04141394a3f947e09ca094c1290e2608fc1a2809516be2d642b4856b0ede1d8c0e6828301be1a9c0f4819104f2032c062812096bf08fc5af819104fa07a25afc1290e260d1c1a2833d0556077413c82730526032c423412982521c8e151877682531dcc45b876b011e077404b82ab04ae08fc5ac85610ad21dbc0e681e903221bec28e8595043e1304094872296bb15544b54b5b8be6224a093c127113112462488186831b06340ec4b5987060e142d64b57837e06ac32b4b55880616525a9c18b04f12c560d88b14805306c4014821e96a306bc4694a8786ea0a0c15282a7150e03d25a7c3c509a12d36056875e969706a40dd86569693098406d8282968f033c32b49378ada24da5a2c345068e0cf40b68846968716d40ba842309092d062d885aa967f147437d4b3d840a1bea59dc2850ffd2ce61c6854895e707345794b37819609ea59ac79303361c72599c19d05ba2c92598c1010e552cbe2df85d4965b16ec2c84b2b8c9619041ca4b29832212ba593c29510952c9628584b2964716441b68592918f01244634aaf94662abc1354b21848208e44a045338a8214cc237846902a6250258fc579086a16842a08468963b14bc43e854a9637108c2c94b19873e0eea58bc2d515612c5603a821e962708ac2d04b118c2a0a5a587c2a30f2d2c3614a826e9617155c1334b098a222c1e207858a84ab095425e45f38332064c2e4415b8be6056a582c1a903761b6a581c259039a0a0a580c56509712a3e0228a8e95ff011c4634afd87020e1426c474b84861d2a4fbc97713ed040e4ee8102842f0ddc10b463f933618fa324c37b0c911f6e4cd87da9473156451c49a786fa269a553c98d154d29be1be8a6e90e30ddc4384a7986f629e2220c37b08811f8e1bd87e292830dec4a04ad183722b42517c37b145d168e2b485a295f71dd43ec4aa18d861f62533c23914cd286e2708aa0935315d450d492b84c224aa4bdc57912f524b624c892c933b032c4d447e5933a1f923d4c49f0f51213e37d884e8e470dac391468180761a02181c03b06050c0601d830095f304b403a8af7822e19a200ac777001a005257ac3a3074a17444e8c631119e0bdc4e84af3847e07a2543c045007e2a1a4a9c48d12a52bc62b087b495df03340da827689f3073454240158eee005c00a8668842f151c27c400b80da002c01880250422085c0588373024a0482527c2f5149e0f32569c56109752b4627382e915a62b442614aed8a3a087a517c439086a28ba575c4e509ad2ba627384b8947b138c51e4ae78a2a1642572c48b0ab21efc25f4aaf832e2aba17fc03b05fd094e129805503fd2b8e15e82bf04962a8a570c38f02ae11ba56fc38f08d92b7624688a894ff2ad453f4adb8d661a7414a869e95b315c42d04ad78d9a033c565434d86860d3256ac0c704ed2b4e02e82e9064d2b461b1839c959f033c35f434d869a10a2566c50b10952b2e33680c70d992b262018592958f142c48c454581ae0f2a27cc8710a8a13e2033c067021d2b160858023021d2b0e0fc80ab03f9211e362884690bb04f442e44dd8ada139417e84dc9583103445e88590aaa276c4594abf8a3a20c24e9c56b13a5225e1b88896957b06b41394abb850e1fda3d9c3490ce60b2401b856b0f652ae61a78015002e0b2c1648673089e15ac1ee83d307c203b255bc1e105052ad62b985090b0d2ace2ae83a5148a09a2558c3bd0ab212b2557c4ab13860e8c1de4aad871a11a24fcc48f13f12aae2b48aaa90130a2c1268808955714ec2d34aa9822204fc0864aa7844611bc23580a70276173a552c1970b912a8e0b8816301312a8624c886f1442171a54fc09f0142154254ec48b098129de53b85869537) (ReplayFast.packedGroup 6 0x3244e545a38366204a12ac4e307c60bf4032886f0b460ca40ea80e904a9290e5b086a0947705ac04c4a29801a2d8400b866c8d8b0034362474f8d6e1d3c36a49f791f21532030c06113ed2836030809893ef05ac08849d1847e237249bc0c30d7d246e2c98b230b221b4c1c1c3830e11207640e869e8243148421281208d0311542d444d789be1a0426b48f38a72127c26f48d58e560a543c0486581b22192468c5150981229e20e859290cf0ec42b3485d8b66209a400c00d16c2005c33947c196c2003400b80188f4b145420e884e8eef1fcc382477396c2005c00686708edf00f4192476b852a09a23b3c0170cb51d8e01b803b07b11d7e3c884230da51d3e20e851912d91d1648d86d48e732a341e9472988de0fb422447238a0612ea389c23f056500a601488008df700a442e46e180522b8a362c02915711a9e0148aa2801b00a4006468780521d1232bc029114d005e01480168c6f00a446a456f8052219a2a2c0290f8102660148098897b00a43d243858f320a543994383883a146400a438190361bca1bfc51f037e0bac26143758da20a5435e435591a21e721a3c2330a7d0b16015889705dd095617482c6824316ec2cb408f8f0e147437f407b88d60d54236402980f6023c39480290ec604843914127848627ba090c383070a2182014c75f07420f0c014808f0e521dcc1dd83bd0806048437d820512fe1dac0938b630cad049e1d083bd05aa1d3c3b382cf024e0e041bf805d064a0f9435387b1041f0abc0f8c0df01e505f6050854e8243117c36286fb0052045c167875f0ee6049c1c0837f040a25fc32b876b00ea06c416a874f00ba0c9401980c907cd025e0ab8243056502563e9854a811f00a43b98121041e1ddc04b808f0b6a12f409380950e260a1440586fa812b025c090820f0eee15b43b783c300521dcc04785b50ece0aac1ba8259012a1654281883307160e343af826912ca1bec4bf876b091a2744092c6150531025609080290806083c3bb856d0ede14bc155875f078222bc1dd80210ab2133c0e78ab2811f083c3bb80290ee616442c9850303e215b43b7852f0a9608dc1608095011e1a1c092817c83e31a1c3b3820f0eee1d8c21c80290ee6049c1c083850b26100c2358149057e0b040f981f109b215ba107c0290ee60e0c1c28b408243048404bc097068e083c1628126841f2cf4107412182862d643bb80290ee609541bf838302421dbc49b8637097b1d8c353876708720dbc3af412184aa2d643bb84bd0a5e1f2c0e781210ec61a1c3b384390a891a1e0148b668c6f2d0c36241218d4e049c1c0808f07060f0c1ea83dd02420ec418283df0ebe2cf4495865700362b442e8876b0c620bdc45144bd8d4e049c1c0808f0706037c06d876307aa0f7449b812107621dbc18283df0a5e2cf432b801b15a21dac45181f505ee073c1a2c5d10c610cf60b6812a84ab09540938347145a0b165a2812a84ab071409383470d4e09543b180df050609643898a2d050a202a12ac12707020e0c1c28637028604841ee84e50aca171a090c0290ee60e041a2809506fe0e0c0a183d507ba0ec40908b4307d500a63af82550eee2d6412a877700521ca42b58763074223cc2d988bd0ecd09563af85990afa0b142db825508fa0cf40148729024e1a1c37d824d015a227438942558b3215f416285b700521ca439c875f067a16642be82c50b6e117c0148729024e12f412a81010e260a144fb433d8b3215f416285b700521ca40938687067a1c4c37d86c5049a05d45a643f3849a02b219ec76b00521ca409382850a1616642be82c50b6e15c42c284030d8a05d419e827b018e033c3ff8656867b049c047833d034e06bc0da8a0d0cad0b160148729024e1b8438982850ebe1b14162876707e61dac4fbc1b7157a28a451d43f38ae22b1a162c6e10e2600a439486c5024e0a140ba83f305891ce60ba86c48dc31d7c37080290e52049c37d824d05791b862b880290e52049c343828b0d4e1b1437d89e7049a02b40ba87671232284c4b286018a0e27da1f9c24d0df5001e0038601034100a61f980290ed6142c1ba85870aa615cc2ba84ad0b160d6414f82a10e961f644f182b287e70a5403dca870e2500a63438095011e1b8437d8739024e0fcc14486a7036e01ec2b08279153a00a428185871096290c2aa8777059e15a42b584bf0ede1d8c27380df14ea1d3a54ec1f3042a2b4a521c84b0eee15ac3b187f90ebd1ce6093880b07e51b8614a87130df61b1444c80c7019e1ce203dc2a3148500a60938687012a023c19e821f00521ce450a807a824f049c3704a4396b21dda514cad5168d211604e831287e71ec438941d98a1e2c1a094c50f0b15049e59f81290e26049c0ec872903c70a543d841d98df604a4389811703b2078c102865683c705b4155812700ea032409681010ebd04a60ec80cb022e04a413c41d983b22a1c38981270d4e0fcc0f18a430eed0fce37d850b0ed60d141a3833d16c22d5a0f1c5990df62a1c0f1820503ba1c4c28181270a161dac3b7884507e609a4275858309860b3c1e0875e908b096438943f3860a049c2b8896b0276142c3b585070a1e140c1a28347067a09ac0c98199108e045c32b82e9153a14bc093857106ea13342af8a2f07e628a442241e3824e1bec285876b0a061a9c0ee81e30ada2bf43b1874f1697)))) (q (q (ReplayFast.packedGroup 6 0x9d2607c4990b453036465855092c3258459f870298171b34604c97f0d71301e2a5854f06ae0e52602c2cf180928d61238098921f138c48744158aee15e42aa8414936b09a441b855d082226d451a826e980b100c4484c038932276a32fc65f0a252f4e34d869717a622625e8c41117a106a613980cd03521ae2600c51f0a2e23ea292c4ff0a492ffe28d884e8ecf2d84006876697fb107c290859697f71adc5fd8117172d282e3678a0b0e092f565ea86d097f72f2c13c4bf9840a04b403a8bf7822e1a225fac04b03d92fce08c89be94170814505827903762fc608b8670936b29c44da4bef801a2fb6210812c969b030c5a64beb870e0c920d3c1a70db52fa61d08a9697cf159c1398275017a00b41654be5831619825f1c09b0bc92e5e5cb8be1835e069c0da865c972f2e5c36a4bdf852609d25eec20513d52f6e15780f297b300841e0402b80560bba565c703040a2b2a5ebc49d0cb92f5606380cf0db52f4e102899c8a1314242c24bd18a22161259fc425167d105620a885697971adc36a8205018e033c33047ff81f2007c1e047ad8ffe2672299c2a302421a7c397872b0f5a2f4439a840d0ae21c9c48c85070a1e142c2998b1f0782284c5e5889300421f64313822311ba0b825e8c72f11d61cd25e5c43d02662a223d6c2a317961cac2dd8ac90f592f3629088e697970a8c39588af080609bc135855d17960ef259fc51b0b291eb63978965078223f43d686bc8c8b176c32247ad967e1eb45e64bcf8c1e0a623d6c021059e064439384ef11a21cc40cb87ac979b109420e88e6979715f4379829912fe183c3988bc985ba1d0a4d3c38b134d2f1e54d80f6978b00f40fd49b5906e09a420489b49787081c3e04bc185b60f025dfc40b071611ba5dec9650f552ed624d84ba975b10945d4c5210b292e6e1028b47022e1a825a1c01d0336011402581930c45097612e8268902f17cc3d7456f91fa17cc45741218ade1e44090878316861c2439086d30196205a5a1c79d081a0d544564af781961c2440bc81704f206ec57b4afd818a03343344aef809210aa090c56f02421b4a554c06505cf0b9c01941218e12081c08c8121002915be2b78b9a908b0a244224a9d818a09da468c49b11a121163ff87f715de00623f4c28917691bee422846c8adf15bc5d640618196018455480988adf2a742b782a30d7a1bec3f4870b019609ec0d786f28df71cd42b886bd1232045c37d850b0e612b460268312953b0a8c2b786f3040a1af408b8afd0d7e2d0c0d880590d7a032403a8033040e2ea40648725153a2b425ddc18304d52ebe14487f70ffe2ebc33781b504e52b4602c81b115a12ee6053846e976f1fa43858bb58ffe1fdc57786be97670a244054bb18de20a243ff8273036a09d4062865c975f0a243de4bad85461caa5d5c1190e752ea608c82e711cd15be2b78b9a93ff0bd44ff4ba788722ab24b0c84f12c21c0a5d2c2e909852dfe2978b7e974706fc35f4b8d87420e940734b7d80b600ca5abcb5716df062c1394973819a25ca0d4c1a90cdd2d1e4bf841d084a2b8e103800c94a3073426987cb05e629422b7c2a30e561b643938b8d01de0a9c1528ae30e622d1c5b784310872167c2ce872d110a1c945ac87330ada0bf41e9856f158e1cd22b7c5bb0add2d660e681f495c70a8c35e872b022e2b8c5ac86fb8e6a15c448c850311d204041c086fb040a2df25acc70b01962d625c4c19d17112e864d5804e973f09e450cc1ad14312b760e68adc96af2d5c13a481589c2126440a4b8d971a2e7615186bc96bf22640de8b5e971b2e345cdc2a30e5d2e6645b878a972f08140dd8660971b2e3415186d8972b100c4424b8d971a0a8c5ca87bd0e152e5615282a70e561c9c0778b9507c61cb421c8b4716df11ac5b78468972b1cac39282130e622e5439a8571020223a448c83810a06081437d8937819224da37dc2050cfe045c35f81bf00ea087c09682010df52e56395872504261cc4571cb3f084a10745714b93881a22121a2c34505f12e462b889e714dd28862018a1e89670b6c448835d0965062626d84d5031228825c7c567096309e4245819109612e3614682a317192dd60518b74971b041408b8b8d0d7e08143794b8d8de62e2e0dd827895a301d45684b8985ba12c20bbc075025a00cc1fe8176970f23f43254b85910a1bda5c1c70305aa1bda5c0c55f0b36133a5accb5904f1204e0df881296ff133c2a9896a96fb032435f410d806a04323d2c59316461e942c84b7b953607b25bcc40107692dde1d0830711212dd6053846c96e7069c0da801896bb0324061801894772d741e5416182c228ea5b8c67710221bf25b7c0a50c652dae51184c70abd2b8e57188e695471074551415b813a056a5b4c42500292d9e3678b6385ea1b02506c0351419273628e89cc96b306b40e086be96af03140668992969b03243444b478806103459f8734968b10e452c494986f225225a1c403167f16ec2c94b3d80ea19da40dc81b0de12cb636b82950dd92c1e212807702592bf62dd87f295c714545964ad58186032436d4ad38186032433b4ad1825a00cc21282ec9573065c325487d90fa07b2559c02f097d290e006801714852a8e212800c953b052444a4a8d9646213a543c5af0fe529d622a85ac93970bbc03c8367025905de1b3842682cf05dc0b380989027) (q (ReplayFast.packedGroup 6 0x1540da818b055a0abc4cd829f0542267c365418b80aa049c32481b5055e062c2b587610f0a0a7c150899f911626b24c9c0f912ca1f342248a5e91170e4c4288233919a11ba0c5c0550c9206d43248127055e0ab402a829f05420b9c495818b055603bc0ee8995052609cc0c8899f1115062e08b89930232044c49589af0a0208cc29e88f9175a18d4008818111ae02641cf809b031622924d7c5ad086226b454d80f893271b9c5b989ae836b20a40da47498e921122324c0550c921b42445c42b03d1192602a86490e3d062e0c5864a8c9301544c98706831703e400f83bc824f049c0c544479646164427d88f8824f049c2238055053e037c1b7888b0c91277e5d688f8936b1404119853c91f30d3c47c4993829628c24adc5af163523e65b0899291871b44210878e8317062c02a871f0e2e20a438c81550e261b5c1598237042f1bc410286bb022e1a2458a82070a42046447d418b9186062c3c2829f054205543b082a30e26085a0c5c8c3055603bc47c815512b6045c4d7818b16e627ac5ef49af84f22f7438048f9855603bc47c829304ea09cc05d802d0e262f9247cc8f91186265c0ee82a3053e0a8417382178566090c2f2865512ca03e4224846d14be1f3400f83bd0aaa156410b49978d9604643808bad178523e646180550f1e05543c786930ad60aac2de87130b52169c15986ed0862115422b8501046608dc4df80990a7a1c1c03981af14be11b410f8759070e0da4272806305fa0c9a461c055118606d63c485af164616442c984ff0369230e02a88270b5e113c07781430ad616b428082330a7a30643ac82ab11860a4c51f86ec918701543838205035e2f5413c41b58832200202ac2a3036a015439082a30afa0aac1aa877513691dbe1bd86c48c5304cc4d74447826e04ec42042c993521eaa0dac0550afa0aac16482af052a111c38c840d151211bc2188387036a03bc2b585690e2e0f9c181871d01be224454180f7059e1dbc387444780aa0b2414a82af088e15ac461444785920a5402a845f05420a7c38882af055a18a42aa85730aea15fc2c083b911f21c5c06f8841088e10c41a989f691f3113c47c854a8c530a544f38629118707c438b4629852a1aec2be881b040a045c34480750e2219f422785ad0a4e152c28185830a161c6c0df821f0ffe026c12785e9165a18a44ef47ff84021f7608980988593015414f82a10f621c441644185830a157a3c8c7610fb11b161bc847d94b21d82164c129135229c43a589ef0fb1015602a82c905cf265c3b242c985461dd41bc837b14b21d842b58337066a0cbc04280830102113c2d689d70d861a1408c8117022608cc2808099097a081403789fb17de18820a8c3ff0fb9052e0678b8a80ab0154206814b055e0a8c0a886950e121b4c10282070402046408b81130cd2005404c80cf00ea06ec44a82c90eb505460a88055081a117c0a582af01de0b9c2b585690d920f9c18183a101be224416783cd01ee11bc5b3803d17d50b9e0a5805508be0abc2be82ab151210c40da42c980ae0b9a0a8c14b02a2081408b8055081a117c15782ab01de2a2421882c90ad611f4346c275184e09e223ec0cf113e19ca164c57d036b16f42d441518296044c08b8055055e0aac077829f054206d40a8840d0022060404c809b114a24ac3ff864a836b045c15580ef0412054632e80cf04ea09e40da829280ab0a8c02a86950f221c243698205040e080408c81170cd2005425e88c280ab052c02a82ad0d721b2c103820102a2083c36441518ad6113c2d685270a7a152c28586cd037a300a02ac05501de048c08b815082ef12f4004803b0ce6113c413847d07a901560a582af053e0a8415681f100a90546155827504f22f8414940558226045c08c80ef028615f4155892b17da0814103820102a21a344f58019013206ec0bb827b00aa0a4a0a8c6c5084201e40a8812d0ad6113c06785ad0592149c1ee839f0776160c2a54bed8e021bfc2b5844f0b5a08cc2808635109e00440c084210132026c1cb85cf090217241ef80f900821bda0a8c6731002033c5f6414b98660a7c4d48151029630d261cc0cf186f070413c48c3884201e4461418f8232045c2d383b50c6a063c2b34a2d8a0228b23ebc22b0a95111e15182a106de1f5c2234185830a0a0a607c5750812303a61aca7102521f62619c2a1056626a43a58129882204a2618c6bb17f32fe43784c2f956a1c0a616c9770ae21dc21b5c57112ed00ae1b5802a948f291c25d42eb85d6211a5e9c2050ce12b6e1558bd315b52cf637e820515a604b408b8b3c9857033413a49f1881227c2614c00f00121a82613c1af05252fc6382820517e1309628c852489f31b2427c86ce9653122c5944c2389261332610c205140e2262582cb050e0d307e1d383ca983b0814503403180620b1a597c04d032e2cba577c04315dd306e24e866e834f06d40d34c1987be242260bc403113d30560d7827896f323b407b804b008a2522060c0c116f1264e00680171325304e13c8ab30f6930462858b16981f0e8c1fb4af589c6303a1a0c3a115e9002e1a0800a8b8713942e149cd835627325a6c36106c6165a005c08b001510562b8841495f3081457c474f86da1d3a2e1c3e30b8523fe27188fe966f032c5a64a758ad629d2479c56911e508c61438b36831b08c40c647ad8f5a) (ReplayFast.packedGroup 6 0x14ce233853314161c743cc82ab02021dfa3cdc39304821542299ca8b0e65119e3bf8a0b0e3a1ffc3c9890508ce1e6c367879914161c7422f85990a6606443ff8705166a1bac12688a117de16523cdc96511120b6c52944678f36119c358479b8f361ffc3c98beb130a1e625f5c40d17d524de2e78c330fb11ffe3bf87ff0dd630f449b8798987b282c38e876d04591ffe3678a0b0e3a1a4423386b100aa1ccc49b87990e0a308c1f9446788ce1b3c348870511c21ffa41ec83d004209ba55cc3f30e092926032828b03fd119e38284670f361b3c3bf8a0b0e3a1a445e986b100aa1ccc09180d1022616c432b80ad0f31261602a8bdf0e65119e3bf8a0b0e3a2594382876d187a26145df8a4908ce1b3c55c879304b230fc5e986b0987f03e455785510a92027c5374a5394161c743b689671112224c16e8a52957325fc3cc44678e0a1dfc4c28a4908ce0e4c23083c111fa2ae2619c99712cd2ae63cc877f14161c743b6897f0f260b743d78ab913712f3e4cb8bce94931dfc5df8965081a2164300881e930b119c61e8a0b0e3a1dfc15189650e0a1a440a48465130a054c61980ad17222922619c77f14161c7423384630776157413488af11fa0a8c382879912fe0a643c98a35932e183a4c2ca350e09119e61e877f12ca1c143b68985187e119c0a98a3598661ac2233ca6f0b4228d442b84670a9d30fe3bf8c3d12ca1db4235846d081a0e4c3cc88cb187530f638286cf17a626c43584c3b930a30d65378a350a95034606881230226195c1604c338d9e2f4e06180c917a5309e14582bc984708043534c19859e23425f8c07517e12ff6066827897df146408c877297d7142c42c4bbd8aea101c2c24b67804a02c2300c571072618022facbbd05062d9c03f823902be26ac51385f4977b089c5b3cb6712f12e8e3c685b517fa164c2c884190a321dca586c56b0b4d2b3e1268704958b0b742e44a8b80aa1dfa526c2cf1516159a515c5b50b2d28561c7846893ff07a40f78133044e056a49bc97f0e0920ee4cb8b0c872f0e5c39a88db0e550e5e37983970e161cac39a850b0e6206f450a82791582127456746f5839a0bd44ff88a911c6134c21d855b092a124c141822b01c62b1225ec56914990e5e39a83970e5e1c9c116872a872f2fbc398873503ba2cc441d84bd0e4a22040a486f3040a24dc08b86bf00ea06fc08c8bc10dea087c1b98201072e095a49bcbeb040a00bc5de44bd97de1cc43798205097a0ba45de44bd90761cac5f787310de60c145d184e1097a28ac49b44bd97de1cc427087330e6a20ec3958b310cfe1c9c39b85b90ae225ac09d8431141e052425e80f904422d0c3d74ba3840a04645e081171746130a49bc72d04b22dca41dc83b0d3d0b2612e82c89077117c41d8735166224dc3794c03870224de102893717d52fbe0cd87350e562fb613788af0b060c8a5f5c205025a01d45dec1170d7d0fbe1f7855e8f0b22bc0cf81970f0a0b6c47e8bbc88970ebc1e9844b08aa048207ec10501fa0f625d2c4e717492f9606180c9116e19825f1c239048217925f0c1cd09a103a61d880e907b12b1646387d9114a0e2432580430621019e562806697bf16c42c94bdd850604dc0734a2b8ad6113c4da85ac81f703ec05c8a2a97b719fc33e82950d252e2e5c586f2979b01245e1c24103d92f0628f851711cd2ed606e82a8971714645e64b7381be0e841e6836f050607340e4813b12922d9e02280f49617090411c87d88a1315cc2844a07940e1b1a575c439079d2b0e2948c22954b15a45754a9b8a36290a435c50b1505150e2a1886a95072c2c2c34345874221041e480e30689298e1e583c901ca252252bc52f039a219651f8b7f10ca134a51fc52f039a1f2a51ac5a10446295a50bc569142d043601b810c942f13b426d49fb8ad206224fbc1c1035a0b2a4f7c517176926be285877c933f06cc468499b958628d40fc4997833e2a924c9c0cf142d251e00e8050923b06643d7444188820dba45dc42108360d3a43dc43106de1bfa3fac00f0012004432e4785955e2ac23b0ca63095d19ce3698709035e08140a58a150cd116ee4a3889287071fd42b342e788162f020f8c431108105de45d8b9704e5049e59183830b21015609382a300aa1e740bb86d3023213fc43d801482ef05dc155812703e2083e22f85ba83e3049c15180550f3a1d7c2ca41778546049c02a891b0f39049e0bb81f1024d062e1bc837b14b1049e0938177855e083a093c177024e062c36486ff01e6045c1028673168e1e1c00d80090ec224720c5c785024e083c15682a302ee20a42b5829f05420b9c3d780f912ca2d0c00e818b0f9a0a6e1c9829a923b096414f81130402026404d88b9032e09aa3c2c1770e9320a44cb4659975a04645e1420f8f62049a0c5ca5f008e1d220bbc127055609640bb837504d105de02a81270316037c12c82a1053e1dc434982a3055605dc3c7815504d20e0451882010f5e03e4089801b01322d0c04d85e90cb2264a0c5cbdb0f6105de02a812704b20a8414f87710d260aac0778269055e0e0408b820514621ebc07c82070402044c0a1817700ea2d0c5f980990dda0e5c1278740824f049c107818a8c930e4c237429b8a9e11b40dac5271239062e0c586bb024e062c150829f0e2219f402a81130de20a6c100861117c602620c5c1270c92))) (q (q (ReplayFast.packedGroup 6 0x7aa178c039006a1fb20f9c28704e903c60088009001e00640498091011230a4078855d05e21f9c02a83bb117a19fc20181f30d250bc6078826104be15742ab801118520024007801905e22c4c153827f02fe1d1c0498091011203d400f83bd0fcd0bc6048808901261f9c0088009001e006407882590cfa097c2ae8c2900aa19fc3428563077619e42318995054a24d2078c2f10d16004461480d50012003c00c80f10cee0fac1f3867d04d203cc3d780db09ba180431b840d0bc118de218803707760e7c2ac882f004a167c14084ce8bc309a43d780f301b601542f0460180aa2a2423585e1880619ec299c69312fe0a6451a868e89bb015433f80110012003c33484dd08622a24235869308062f7a26ec68b0022002400786690ad600ec01b84dd07ba29a434943e78022002400780190cee03c4178868b007600dc1f38693081a2a2423784310a6619a42b58b1907b914ce20685c5086a0d5c30044dd8d160044004800f0cd215ac2d887b3088e16920f9c0110012003c0f943e7802200240078019185219dc02a867f01aa0fac07882f10d161a1429983e70806102c202859517be1a543fe84dd08da0e4c1538c3a89bb00e423085490aa220cc2958b210d22137433c43e7802200240078019185219dc02a867f01aa0fac07882f10d1611ac23784310bc21a541c98bbf07cd17862b585b10b510f9e21880550cfe10d421e8a6f060a1a2c342803707cd14ce02a867f060a1a2c34280370a06165441884030d2a11ac237843d08620e4c2a083e78ac60eec33c839f0ab220bc3e2802482ab012c43440f181aa0fac299867d002230a41f380f101b60024007801902aa19fc0a6815305e21a2c01c8685060a19dc4b285630cf2178431b869110de1a3c4f98195085622e4338c22303d918de34281cd03da088c2f488a50c620bdc26885590926261a2f0c0390d0a07ac0e6882d0d2227cc437868e8ac700d401c86708a67004461483e701e20024007801902aa19fc0a681530292035433b83eb002230a406d828100221ebc13182f10d160024007801900721a1431b85630d2a178415286910b9e21bc29946378cf20a4443e45638ac600e401a80110012003c2d8869317d61a3c3f8865c8ac7158c16045e1860a06443428695054a17a42e786310be6265c17b86790d1e13442738ae48ac7093433d43e781aa0a0c1f580110012003c00c8c2902a6053411381550cfe0c1433b83e70cfa24ac07a86850ac600fc2154563807200d435843e78d0a177c2ea80f50f5e2d0c4a342f181aa0f0c1f3417f82a62f1a086c853004212b206ac0d5007600dc086868b07aa05fc01d8011001200dc00783d9163219da086c093012202243f3889f01ab0044004800f00320354614810d0d16100c33b8055081a0dbc33f8693087207ce2c985b10cd1043601d803707aa100c0088009001e006433b8055081a19fc349810d0ec605fe2b585e0821b024401d80370ac62f7c31b40fd86de037c44640d5802200240078019006a00dc33b817f0cfa0434084810f01aa259407e8403081a1a4c0f980110012003c5f2868f12fe197207ec009001e00d401b810d0212043c008867701de006401d86850d9e227c1dd88570d160e7c1ea80fd086215ac2348695014a0a8c0998b130c650436008800f001219dc00c803b006a00dc0a4810d08d611bc218838707aa1a2c44882cf064a2254341410d8dd604340bf8011001e002433b801908061034202866f0d2605b414681f38022003c004867702fe19f4044803b006a1ebc0c8865d12fe1a3c38286830fbe07cc45082f1073a0c92382c68505aa2c5c4e0899712dd1bae007800902fe048c06a417f8022003c0048035006e05fc143810f02da19ba367c03b006e227c43c846a82ff098c008800f001200d401b817f02122cdc337417f8022002400780190cee0244044814902fe19ec0088263166e1b3c44c868e8d9f00441318b37021a0a2433c800f00121afc34286cf0d26222c389829f054226b2367c03b006a00dc2068b9308d611bc3418431070e0c941ea82cf11221a2a358c6790ce307dc33d463589be1a42299c9970d1d0e162da8b1a82a30a2c15f40d193fe0aca012c7050d9e00943c680d102de2f4c10281170ce201d4096842108362b8a009c5a70b5218d4009815081a31dfc29987990d6201543998a0b0e3a0e14012878d0d221b3c0ba870501a20ad405640d18d62015439980250f1a282c38e85330f321b3c0ba81010d222fc406845338d6201542998732870b1ac43bf80550e66282c38e80250f1a1a441c287990d9e05d438280ad0226195a1c2c6b10efe01543998a0b0e3a0e1437580250f1a16d43bb8b35159222ba3b9c8af0b1e0c8a299c705004a2e8a1c2ca0b0e3a1ac4012878d0d221dfc02a8733070a16d43cc86cf02ea2ae21c2c3850efd119e1db855e870b1ac402a8733159e1ac402a82bd0e650346068812c804b009450587b10e39009629986b108ce282c38e8785070a1b3c382816d040a044c1fe81170ce200941b68772804b1a4432b8bf108ce117c10f8427040200941b080b101310d3622f834c8f0b119c38286cf083a10943b9c2070ee51db62ba88928a671dfc29984670806282c456871c8a67119c2018a0b0e3a1db4299877f115e0f040c88265059e1b3c20e84250ee613bc46887850f25) (ReplayFast.packedGroup 6 0x9224fca1b004912664af8024890b24b4012447593b20092231c7a9004911764a6802487d32554012439b8f8600921c2c8d700490dc63e7802486cb21bc012434f901e00920ebc1d7004907560ea802485fb0bf4012433d8a76009218dc53900490c0e2508024860315a401242f18ada009210ec4e30049086e272802483b713840124121898a14f2078c4c503b5035626f802481a7136401240c189b60092049c4d50049024626284a28113127c012403b8932009201cc4c5060500d626284e880231314180400f898a13aa004c0d5018219f412c8035001209a41558bdb12b60cf2004c0110012003c337403580220024007866f0112024c04880350fcd00de16082bf049a0a4201ac0c10cfa035401a810108461a4a01ac0c10cfa035422f80350d0a00ec34a8415007200dc3d7800f0012034c33f817506ca0b0415f8237020a0a2c2448679070e064c0cc85930d2601f44f387ab0aa2160c47e403b807200dc060867d006a1ebc007800901a6035433f817506ca1a14008885d0d160afc1d0889f0ff2041414589830806008424186790862064c420865d01c614cc03e87aa807300dc060867d006a1ebc007800901a6035433f817506ca004427788bb007219a442e868b05820afc11b81050906122421883871082197407185330a0e154201cc0d509de22ec01b80c1001e002401a80d30cfe05d422f8685082a14ac2d0843112160afa01bc0c10cfa00d43d78191001e0024069867f04b2035400885b50b661a4c34a85710cba279c1788679116e064c0cc868f00fa00dc1d289c10abe0b3c01d84ef0072247c28f856280771a14449833b0c9e125c31381cd05c22f344dc40398916024c01d803909de124c29f8634806f06640c986850be6192c449852b0a0e15242a580a7137100d606a867f02ea030433e80110012003c01a85b5006e1a4a03ec409065900d6060867d006a1ebc06a867f02ea0d940088009001e01f401bc101025a00dc32e407d8cfe05d404480090d26108c2cb812d06e201f44958532806b19ec06a867f02ea19d4090803508ee04b401bc11900f2137201ac0d5122a1a0c33f867501e21a2c0ba8035006e041c1458679070a1a3c00489cb018219f40488089007600e416087f30d260404096811900f20c6c10e821b069e1214261845d11e613aa1c2c67f018219f406a8b1703360b54592850311221a4c2018a2a86cb03043d8867c824300d401b88208183022404980910fce035401d803701821a2c09080550cea0f841ea844f067b0a8c34a41218cfe0024007801101aa0304345812110ba19a2090c67f01aa117c34284150b32002400780110cde03043458093007600e401b83850d260cf41ea83df0d0604841b286910ada0f742b284df0a0214fa1b2c97d01aa117c342852f13ce04ec15289810ca2195432785e50a0e0e442a4433d81aa117c34284150012003c008866f02ea030434584310b42149c090868307be0cf415f82850cf20d9452b802486cb00ec01c8037101e15b4462433d87be00ec01a803708ea0c9429782cf0d220ef41cf880e8243035422f8685082a168429380c10d1600ec01c852f0d22216c608868e81e300d401b83e10ff50306008800f001203c435f83c3054603040088009001e19a407886bf00aa19d4337899d006a00dc06a816f020e0a2433c81210d0600ec01c833d0d1e0b5456e86910962285a19ec011001e002435f80550cea19bc4ce8035006e03540b78107051219e40908683067a131457982f509d606445f0848b0f690cf6008800f001219a434885690932159a18dc3650735048602a80110012003c3378675006a004401b899d107103c61d083c304c603540088009001e19bc0ba84631852037c1b783cd0862305c1c2869301e219a42d98483090a0fa419083050242227a078c0d50012003c008866f04c6118c61480df070a1a4c0788c110d1e227443b867881e30354004800f002219bc13184631852037c60b83850d2615c44f3836f087e0e841e6889f067a03c2090c36f07da10c434183a100220024007841101e219a42d98483090a0e1c18d81210a92149c2d541218022002400785030a1619744b8868e81e3037c049803b00721a142cc857101e2048434882f909b218ac29f84ef0c9d0cf61b783ed0862002400780110cde05d434183a101be0f34155845f0d0a283c2da85b30d261a542088571088603c415281210d22139433c85f516f104863e5827d0992157a078c6850a5614bc2dd40d5801e004400485e10d26006433b840d078203540788009001e004433780190cee197419e86790c0218dc4b281208c6f00240078011003219dc2f08693081a0d6c42c4601801e004400485e10d26006433b82b1881a2092090c011001e002433b80f10cde035423180190bc21a4c20688fd0d0a205c44940d58022002400780190cee1784349840d01e21a1435f8121053e0a8430080d5116626a42c5857306b629ec3ec82b117710356008800f001219dc2f086930d7e03c400c82a1053e103406a8bdb0fea0abc5af846f08d61a3c28488850d060f8c345843310e118060088009001e006433b840d007600dc44883b911e21a2c1cf82af0ad620d41ee45e180220024007866f0cf62eb4103856382320d3a26ec207069d118e0b68035002200dc33e8b37050e041a1f3c1e9013e)) (q (ReplayFast.packedGroup 6 0xf7c1ea80ff08e21c440128565073e0ec407d8483080603fc3ae8337066a0cbc042808301020df439789d514a20ee44ee86df059e140c57440fb827e03ec07640ff84aa1cbc3b440fb81fe03ec13b437787be0f4a12ac03b04aa1d342c7871106f20ddc18689dd059e1be42818a0488c7070431042558a8a1b3c19b8081010a020c19783350d961e4417e82f10eba076c2a2877106fa0ddc23187010a920f7c227850307a62c041d782e50d89062e2a28704804b151436180250b661b3a012c33701020214197833501061b0c39789d50b7a1d343ae85450e4e16e402a86a507ca062c3c8844f04aa1c44238802484ab1c9c2a285bd0e9a1b0c2dc833701020214041832f066a1d740c58791089e015435283e50e5e27541be8379004a294426986df038a18f2012c56b05fa09540ed803b08c60f4c012849f097612fc1d78369002d16f62c787110eba0cdc19a832f010a020c04085bd13aa1ce439946c38a8a1b0c3b8472f8a8a1dc41be83770e5d1ac624686b086d71dc4227836b0ee91ce60de86f88e670df41bc837713fa0c3445885488c4306b4310472f8a16152238ec56b0d9f30b43ba46cb83161d722dec37906ee245a2a2c5bd0e4e1b2c38885450d9e1b7a365c75d0b7a1c9c02a86a506fa0ddc36586df17661be22dec2ab066a0cbc041808106f616f44c485b513c2100c465818e8b7b0cdc19a832f010a020c040837d06ee15242818597080627842118aa0831f277461a4013831e004a2dbc2230fad0fce15583f281d30f8c074445f88be16da1f5c45f07d510a622f8428884f117c213448788be16f21cec45f0739116e22f845a88b3117c22c4019890e0062240c4810031120e241801888ff11fc00c4489891200620bdc17b003105960b2801882d305a400c441b8836006220cc419003111ee23d801882f305e400c43e187c200621efc3df00310f961f2801888f311e400c439987320062239c47300311146228801888a7114c00c444d889a0062227c44f003110862108018883f107c00c416f82de00620b9c1730031108e211801888ef11dc00c45af8b5e00622d9c5b3003105d60ba80188b6b16d400c46eb86da2902242c51b09091b1600b8b61001a18822a2c54500320dec1be837708d223342a445458d8a151415187268a8b1bac2a285b504c600dc37c45458a8a080437c471985e20bf406046c58eba1dd42d7837b104e1b12375c8090df11b9e0d9853a8b1f0de41bb858f059e0c322c7c75d06f20ddc2c789170ed1163e2c786df08e2087401d837d06ee12e428185488b1f1d743b786e700321bac2c787058ee21c0620689e08b1f0dec1be837713a2152423489890b1d1bae1bb837906221d743b786e700320df44bb855711ba079413546e786fa0ddc37386eb05461c9c2a485b50fa51bae41487748dcf30b43ba885d0d9e1c9a370c0df079d1b0e1bd837708d210343ae44718eba11c400c86b1091a1da44f08403081a1dc44bf86f888e31b843ba86b1091a1da42ad84710e4e1be41348295150e1dc2238c37906fa134c3708775039a1be436f824d08e21b0a370c6b10aa625da367c37d06ee1b2e11f854e8d630de41be84cc8d5b2634553840f14f91a5602a87808cfb168415287e28cf3142c3b046598a16066c54145d3852a097454a89a9025229c45ad40198ef6174c39780550d5a1c0400c84030cf21b2a00cc6cb0d2a1e2c32c850b0ef6174c39780550d5a1c041028b5d0cfa1b9c3b285850aa612bc2568191059e0b5416d87550d6202cc00c807516f91a563bd85d30e5e015435687010d9608145ae865911321a522e9c5d30d951ac628589b3166614242c285c90ed91a9e14389728ba71c0435882010ba61eec00445d38e02081408b80190402081c33a86590afa08542e986a68d631c041028117003219f437381bb037e2e6438c46a78e0201d409680230226046404c89030f811a4e2e382bc848f093c12380988d1709343dc467d8d961c0433e872f040a1a4c353868b0e311a9e38089eb16a11a4e33a87008d171964380872f049a1a2a33ec67d0d261c6234ac719052a20da349c1e30cb119f633e88450d591a4627388748d1f1274166468b815a1dea342c03b0acd1a0e08985c68cff06ec5fe40e985fa03a2066c0cd186d19f602a877a8cf70e444154679840a2d7447081130402026232cc7010f1e1964365400980121f7233ac0091845195e00489f682c300240b04031801200c21f9c00907e518de004899a8c6b00245f3460180122d5a030c00900c10956004825482cf00240b34029801200a22fac0090dc1178600486a68b8f002432b42c780120b1a166c00905990d2600483488b870024403434b80120d2a165c00905950cfe004833e87af00241eb40ad801202b20a0c0090281151600485448133002404c45bb898a0c02238c17508e115b617b89a28ad300241b0836d00ea044c32b821f0402002c04c4563887a04cc235453d8d42015433b43d98e720f62262c4c5136900964fd80248a77243c01244bd897a009229ccaa5004914ce262895c89f3131427c44eb95ea00920c4c189004913a640a802484ab095401244e58faa0092271c92700491386479802489bf23fc01244dd8b86009226bc4d70049136e484802489b320bc01244d5947a0092264caab004912c62e380248947255c01244a19032) (ReplayFast.packedGroup 6 0x5b42018b3c83cf10e456c817f05460e24201840d0e561b1c0b68b3c82ff0a9c21c81e715b20e3c35480df02fe0f3c1e58389074e103c537438f83ce035c21c87ab16ee1dea118c2a5054e0a8c21c878d0eed079e06b84390d660dbc3c041a788720e3c1b787910546035c52c8841078a036414087350da21acc08b823102da1ea40658287034e0644083823703ce1bb21c7c79101ae1e041c784cb0d52037c1e28aea89971ef4363438f88720a8c06b8791071e1e0456c83cf0f1e0e5c14386a8872f0e5c35e43c588722b6413f85710f220e3c151878d0c72103c20384cb078a1e162af878509ea0be4316833489970a0c26582f90c5618343c9842c879f10e406f817f079e1e3621c827f054a0a9c4a4878d09961e2a3d5c36f081a1aca3d4c28716c90e3e2cc80d708be2e9c15187a90d7a0e3c15e86b68f5310e452f814901ae0a8c3d4873505821a0c38347a9881a052a3c8c0d70e3e1e44387857114460e243ccc40d0e291e4e27882970b0d0e2615282a7054610e42e2846b0c7211a427886230712037c60f847c8497092c0b3479181ae1c7c18287150ef715c415282a708720e84206827f168a2dac3b8ca590c722522183c63907420ee41838a6281af0a8c21c82a7054a1dfc3bd80d70c72100c1c9877118191e3e3f0869f050a1a623bbc8e300f51a460dc86908c7318e4235464d88d611a40528622882f118c326841681af10e43bb894914c6238c06b807b94de188c03d477788721dda20bc41708d11dee3bf82a5054e10e406f83cb079e05fc2aa83a71292288c3c7804b0ef51e3e21c80df079e1dfc1e5855514460a94153817f12920e9c1518ba714de0d7430385cc84ff157413f83ca8f171e2c141478d887215643c283c88f172d3c5c047858aa6131c511477f887228ec1408b7e8eeb2ebc3d686968c730294234438f88720a9c3ba83cb0aba15541d483a70506288c0e386390efe0e3c3b88a15062607bc1ac80210a56193a3bfc6390ef70e345568a6f06b20c4a3bac2a3054a0a9c21c80df05021dd43bbc62314bd1dd621c8b7b0ee310e45ba423d847a28922e9c0f30ba603d23b7c0df0c521db607980f5013a0a942e040238e12008c369456d81be0374197822f0c5a15b23b4c11b01311d9628485690a220cd4319c5c90c66065412f88028ad314244d985850aa612b45c482db0c9d008e10386830ad2048c01181190029008e1028079022e044c334802d0046087c1008363016202622b4c5690cea2be22b4c119002a081408b85690cd11d8e0ce89328b9f1fdc4b988110cd110de4f9843703d206545a4833712ca173c2a889a70a9510de21b81e512ce259417389b10d1510de19b89f30eca07b40ca82390ec50cde0228bc283c327cc19b843703c2259a21bc1c9038e1da421585d1029a17a42358bbf086e193a3b4c3a5130625944d8847c8ecb07bc0f582390482071c3b1c22f01e912260b783e509111d7620e8b688eab1ad402a8782869b0d342ca474d8a162ac23a5c2f5091a0b54266888f0a820c323a3c50b14e51ce657c870886bf0324061866886530cac1af83288e671b1c61086fc863f235432c431d898212ec007831f063a1222397c1730131006624183610031052e0a586fc857b0a1409ec2bd057e04f40144169850a0af415f816900511c9e0de8474858b00ec23a82c509811a4e0b486928e3b2aec33b47118832164a382c1cd01be1f2a2ddc5a90b7616aa0a5c14b0d8d05ee0b4817b01311c0633b81170d8d033614387f7019a2af433b46f982ea0b0237ac56b089e16a236fc06303f51b3e1ff845a8c5f2564384443b8c5e195216fc2df079b189c19a414b840a045c0a5867680830bd41c68a65079a0f3c02083a90876172419746cb8a4e024a2e9c09d0b81009601285d2845b009411646c5804a24da068c02501a11b0e01286f48593009416446b1804a2f8a352c02512dd1a2e0128b0a8c9f00943d54639804a2bba20ac0250829056e012815a8c6700944fc4623804a18ca1a0c025068118860128aae8c0f0094303461b804a29fa2f4c02512a11796012874a8857009421545df804a186a2e7c02513851736012894e8b8300944bc45bd804a188a2c7c02513711516012863888ff00944ba447d804a1f6219dc025067511c601285c088c700942e6442d804a193a200c025119d0df601285e886f700942f24379804a2292043c025010d0dae01285de866f00944164335804a224a197c0250b9d0c560128934834700940d14277804a201212ac025117d08be01288b883ff00943e641b7871a0c3418980491055062e2da859682830a8c473413f8802159a07fc0fb0196021406380cf040a1afa07dc0cb010a015406780c7040a1a82042c69b00aa1bca041c1b70fd5020601286530ca218b432782f71585018614285b110620af415f824b028214cc2d540258eba062c3ae837b06f211f42a2836b004a16f43a6402581fe0cdc19a832f010a020c040837d06f21cbc4ea8a99027e1c9c151877501fe11c4388875d00aa1a9436f828900ca03ec1ef80250a8a06dc273863d03fe08bc0788061093a274c25f82e5062a10b423f413f84aa04fc36f425581fe0df41bc8a98827f009407f84710e221a2c37c40fb87be03ec07f84710e22151461687750ad60f4c1d884630d621da207dc3df0a8a03ec38e83d281f7))))) (q (q (q (ReplayFast.packedGroup 6 0x100c35c8b3f083a213c24d8a4704f61bc45d7800f163212f213dc895029e2b841c688fd055e015454a883d053e06441b5832f11a217542f982cf15a1088637e8b950b29085635c8213884610e2104c6fd00261c1c2da85b104261c2438181e70dfe25842ca83af0a0629ac01d82f10acd07f618d85ac83bf22dc38183e9126214bc43241a1828a1b3a0b4c549044a181a082c503096e12d4365854881070c04049407788622a5a038c0130df900a62b985750669004e00988db00e201dc0418029020a1c242b882630556004c2e28297082210243078611113a118c381848f0e9a157423341058b6605a2014c07700e21ae40ba81050e1216cc160811300510416082869b002601f403b82ab00e2077431482a502162e4405cca9f017203e2085c54b0b361522082c6f10f5e020c00988590b0201f403b86b902ea0964038828b0bea16cc384885504b206441458703020a1bdc15382bb046e15442a58391172104162738065021e23040fe4083810603863d886f08107004c038808300ee0a1413189a903ba1ae413d80c7019e19740c08abd0e0630bc09485870e9a0cd443982dd0bfe0682041c19110da020a03bc071002615f404286b902de03843d885870de2155407f8289077a085403b8b8281c302143798baf103501de378861d0d7101c636a801300e21a6c042805500ee29c44e380e1052e184431486b106f6154454f80a501f1038612c891d04d6064c55b8315045e02e605189e280ef004c42c840d082201f419d861300ee22dc3d88581017101de02a829710961c242d985bb0dea21ea038c0130daa216435c840d0822100c03e816f020a1c0c58b8b330e9a26dc4d986f7076e1bc41f28071066a193c2ae833b0cd60cd431686b90de2032c37b8113016e036407080e30216042434582f7050e28342a589450de60884151853680e3032c277812d022e044c08c884f00ee01c432e8209013104160098859081a1ae4208840300fa15f433e86f10f6216041c08117020902e63d781930332096419a80b90c9e189c0e689c1050616dc09b82e1179a275a082c6d50f5e064c0cc819104b205bc2b784ef0ba6032432e83850a96152411b81df070e0a0c09b827705761684082843109010e16295852909ea1c242af839f070903962f5824103be0de45ee80e50505174e0968119109e225c03b8bd68adf096425283350172193c313821913820b845728305001d004e009869b0a16141c28787030ba61b5403e83350ade1bc433ec6b90196187608b8b9e8ba7143c283850b00261a6c0ee876f00fa0cd42f68baf0de209643d787b10b06227c1e088fd00422f740e781a28433098410c455d8aba097c1308ac50779004e283807d0c3a1b5400985710cfa118c32a842d0a161dbc4b582a5054e163c2e98a130889187600985710cfa118c32a83350c5a10b428582a50e06174c30e8745127e163a30ec6ff03ba1664297854105f60fa44f486f68ba70154077817f01be0c7631485d2802718740ee87090cfa0cec30983350a06142c381856f01de021437880550d720a5c61c8117101a02bc32e8a190b6605d4201849d0dea0c7418080128c3b03bc04286d50a1618743788285010609ca30ec6d50a161dbc33e833b0c3a015412c82690f5e160c47e83bb07821564010879f0346073c5da88c88edf1c0c281821d0ede1bc412c82690f5e160c0c889068edf020c29d47458b420a9c222467d8822262a2b7c8f70b0615ba05cc26b032617cc2f18218805b00b405c865c8b9f16d42c9435b86b60d5c189459b814e181a279c21b071d132e47e84ef115e25941e08191059e234438182e7132e0cd2263c8af0782064460c874489330b3c4804147828e116a1d6c51517fd06d61c688dd036a11a205ac0b501be0eb221cc5af0b250f3e2e78708879710b454943c985461b4a1e2c5610789043e03283e5021d0f165598af0874f0324583438f8606075438c43898e32136c0e280d9119104960928400860f025434b830700aa1b1a183c0950d2e079c3b741a98a161b3444c86b8812b2e7404a86bb050e1fdc0d4827485d719bc40886b8842b0f943d342119622100204ac1e7012a1adc108821506ea1ec210ac17902561ae2108c0950d6e079c15186bd02f216d40a84095842a1b4410881e705461af40bc85b5058208dc2da8094842b1b1c1d0821104b2079c2b8855f0b420a8c35c84310d7a04040bc80ad046e279c2a7854b070e13cc240867d07ca0e44360421184b208440e6859f0f16156426383c88423084445b86cc84232e740f386c70a4e0c1c36886b9071208542b883a100760aac0bc80ad046e171c152812f04220bac0ed859f0931085636885990a062c9c2dc8179042a02b21c4c1e7060e1b4436386b90ae20e8415186bd020205e405682370b8e04bc1c4821504210e26152803b05d60f940ed848308621262175c3c305fe1b0406a81c511922f340f480e30be60cba108c2510b8e09241028769023a0844103866f05d6247a183c2a30d7a08c62da8c09083e1064573884683cf05fc0d3825901ae0a9415382a30872079c39a878110821b44140816d0efe0c1c1d08389087229642cc840b080a08c423e8bcd08be054437643898aee2844511423184620be4511862b0aee10b2118c59b0f09079e0bf80ef054610e456c81e70ef608c439586c70c72) (q (ReplayFast.packedGroup 6 0x77e03880850de61a6c0a885b50b621c240f386ff00261bdc35c86fd071a12d437885510a9e140c29782f103be2cfc22e8595043a100c20e84c7109d077e04286f300e205442d8870900261bdc37e85b5071a153c2958551096a1bc412c87031706250c519850d1382065c4b2864e82a3004c03886b90dfa1bdc3d2870317062ac42818b950b2d01ae35c8275157a264a009c6fd002601aa070c0850de608840f387090b6212da016c28504e9004e00986ff010a1bcc37e822103ce1c2460b8bde80270214379802d07be0f8c37e869b00261c1c0a886f10d7208ec0708703113a00b41ef86fd07c61a6c0a886b900261c1c378823b060a0f0c0428057053a183c31682f701c21c0c37985b10e121b5449183e881c3021437980130e0e16c438482a700ae0a74308896505ce118c4b1852b0a0a1ac407041518d7200b437e80130e0e0f7c04286f302a216c4384817780261c1c042805702ee1c0c59f82990c2a07cc2f484cb03bd07ce27781df8232213a0bbc965054e096445b862105ce0a9414c810b0c2214ac23141518dfa004c38387a50e0609640098057010a09ac0a888fd179d05460098ac90e0d00b637e806b005a1ae20a3cc2704960542016c02d114e00b42c884ff1519022e27f8590805b0214379802d0e1216c4038402d8b32022c0bb81470daa077c378802d0d361bf452b82a707d21c0c21b81c503c20dc406c8a8e805b0214379829b157600b20efc1470daa16640ef402d8daa0214379828714321c0c5b682f105fa06242b28303069e00b413a414782ee166404581f3041a0bf417883b1023e0d3c0a383d2841b022c10682fd05e20f642b28719145a12c2106c38f05fa0bc404286f309ba03a4032828b0cba00c4194832b04a60e720f9c52f0b32022c22f81dd02ee15f41e1830500ae021415382a503e61c0c10684cd05ee18ac3068298841b14bc2ac848b010a042c2818595080612e416783b90df907ce29781f3114505de04583c3060a02140bb81dd09ce086c381820b8a5e12343cf88a3054e07ce17b810b0c5a141428686a5145e15e44b541778daa16640458177034207cc1ea82f3124507ce06c8a3e82ef022c17e81a102ee063e280834682ef0bc41e9856501db063406a40e1854a042a045c0850de616d4038405781c21bf402b806b80261c1a02bc6fd010a1bcc0f98221097a16c4384806b0816101402b8089054e29bc0c784610a91015e02b88ca8113054c54f80f880d7015c1d686fd03e6088425e80850de616c438480ef0b2a140c0a181a112f601ac0a9864880d7079c37f8b1705ce0f041dd89b10dee0b741cf855914de136426781cf0681015e1d686fd03e6088425e86b9083a100c25280850de616c438481e70dfe03bc212884f04160024045845b00ae01ac5ac86d5050a05da035c2f101122c642b34057810a1bcc1058009011617842d887090a4e14bc17880890ace219c1cf820d01da0ee431a865d17060ad402b806b0962136c19080b0875b12f404286f30b621c2438186b9167e0eb42ca8403083a213c24d80850de608840f386ff0dfa227436a893905e2219c5268a1911a10eb635c870302320eb225ec1f3096f1ae411dc2210dfa1e94381859308061074212884f11fa2e1404286f30f4a1c0c2c884fd09f6140c182823b096e12f436a89f313662a3c325858f09c61c2225ec2850be908ee04286f30f4a1c0c11d88530daa064459d82851326234a25bc0df0dfe037417882fd0962035410d81c5086e1b52110c0850de616d411085928487021437985b50486164211dc9f316b20f9c293836f0862167c2d5870883e71a6c11d869b010a07cc37944b5810a1bcc55d829b14321c0c0c88b83111109fe13f828287cf07345ac894516920bdc315864b144e08ac0ca828307ce15b2248c3ff08b3051422c448f8a5e1f42233c50b14ed0216042807180e21c1a14dc2790477032c35c40ff853e21c2042c0ff010a0eb408c86b8842b13dc508408588ce0d4410a80ff0a061c0c42886fd0556021414d8339091e280c16e823b0a960a8427b852d065e086431986c517621b5211dc7030dfa03fc281829b14060b744b382ab010a08fc36a8baf0de2065c11d864b055a097211dc23b01fe0854281885105420de214dc46706a2085407f850310a21bf4150829f0535119e29280fe887329e4531429b92ca11f210ac2a3042a1c22121c711075903fe151870901fe16bc2cb822188461ae207fc0ff0b29061e1218157053503fe37e80ff0d72088418282a30e12100c20e84250386213c0c38089063610e40e28539098d10e61508055053e0dec2f7830111fa09645ee8771086207f20c3c0ff04b21bf420182a10d72070c47e8221053e0de408b83b50302000c0e78495030e197413d819103261c0c5d286d4876b23f43258bd90f5d09ee12c88c9026e0de4197864b132e124207fc221060a1bf41518709055602143788baf0b2a164436a84030b5e09ec38181c301fe123457981cd171206541c2ca390775070e0ab864881ff1c0c37e82ab010a2ebc36a823f08060c1402a80ff03d226ac1c08195170e175a07fc2ab0dfa02145d782a30e12071435c842501fe09e40e1841d109e138425e82fd076909ee37e86f104f61ae21c0cba103d909ee15580ff0c39088637e82a30e120aac04286f704421c0c2c885950b5e) (ReplayFast.packedGroup 6 0x154c2ad81cd0f96134c5ac801b01de192c2f5807b17ba0dc41e38255080e0fda03dc07b04460392066c0cd0e2900fe5ac803f0f2a1f442ac88bd0ef900fe01f859916b215f40e687d109261f2c09b801b01de09dc03dc8dd03da152c2a780a106ae0e0428986470bad00fe5ac87d10926154c0e687cb026e006c0778797161e035c2d082a50f0e10c452883e30efa1d5c46e8bcd1642188c5df401b80f61c1403d81cd066e00fc0ee81030fa20c145fa81550916003c11c81910f6a006c0e84103839a0cdc5a487d109a61f2c24a810305ee037411c8320807f01ec0af81cd031a2d243e587d109a60cdc06f80dd092a040c11c832f03a218b401f82f703d60e340108312831b063411f81cd053e0cdc4d581d0831b2d643ca87310fa2073426984950ab607345a4828301be040c11b81df0d99057e03d81cd031a2d243e887cb09a60cdc24a80df01ba040c15682390d620cbc11785f90c5a00fc17b81eb1102008445a815e831b07345a487d116b21f2c2698553092a124c06f80dd0b12161c081835d0d1626a43be410397ea26ac51b407b831a01ec081818f0f621a720c7c69d03ba0a4440e80130d2e05d434182ba831b040c03d869d0fa2154c35486b311661a5c40e8295028712f4009410396b21554357407b83ba01ec1498b590d5e03864ac801280f7073403d86b316b21f4426986a90ab607341418137092612542ac826302060384351410387760bd40e68409082210b423885eb0bfa2f7400083bd0612069443440e18ab60a0c182892908121044216862b05ee038c327868b1355035644c801280f7013403d852f0d6a2f7c2b584030d56227c354407b96b21abc03d845d0d6901ee0e684d316b21abc3e88553092601ec3e5813709ea08ec15280d50a060eb206ac59507fa081c521407b89ea0d4428d88310d6a16841528a2f179a2502026c4f50206013403d81430a360d9c41886b501c20634245803b113a03520c6c4c110ce06b40e086a08287040c521810300f6126c27a8515106203844338567073e195c46887bf0d5101360818595009a1abc28a8a9a820713d41fe8bdf009a1ad435780e1075e159c44e8685091603562478698809b2f7c026407b8d5e01ec2d8804c80f7111c2d3804d8d6a01ec02640d3909a11642d6407b860a0a8c34f807b0b3213d406980e10d32086c2cc82fd05e2050c0d084d90aca12c428084a281a707742cc84f501c20bc417e81430342063426c8565031e035203dcb6d09ea035c155820a809b13d415586a3071a01345b6852f091a29ac11d854f0f3e140c282850d085a182412280a316aa11ba026c4f50d460e3406b84a5055601340ee82a509da01ec21e813308d901ee1c6807b01a60ccc282810281a70e34290809f871a231c12084b70aa101ee19883390476149429388c7179a0bcc0e280d2809b13d41c680d7055615f415382a5009a0cc419c84350a4a11a45ba8403181901361c6804d0a56167c04f86fb00f5027e16982d5082d01362a4854f0d4a18b42ec82fb061a0c4416c809f009915562aa80128abb11bc311809d124115565cd86968a730904311452d8806132a292c37b128217e40ac8a5e8a4320ac1be8a55080113d627a85af0b6a1ad428cc2a30d3d02de07180b689eb164c04584f489ef146400944f58832107c52144eb8a06126426044e99016004a271c1c103b621d20ddc1bb0025138616d88ef17a113362908012899725fc00944c789d6004a112c551044a15220d9c4e70366292225ec6830cea02b225bc2fb105618ac024835b085912d620c8a28893306f4009446189d2004a22ecabf0025116e20d83b887db1c9c00943d98356004a1ebc0550d5d0c0e18182cc87ab06cc00943cd867e0d2421343b98772107c46143b9937e108c42343ad90e21522161c1790b660b0a1cec407163e2ef21b8c40f13c9007e1c6842d08fa18ac17d883f0622027c00f809d06e2207c125438f8a5e24a42664207840e004a0e8c1cd0fa21f2c24a822e80830bd457f8a8501be073c0e8804086e3142c217434780aa1a72195c04b0f4619ec18943218c5a0cba171c5850aea15a214ec40d11fa2ef42b4429b912a1d4a129c48d05aa0b6c1a0424d849a004a125c3cd05c5090e10a842c84430884237423b886a292a110c3ed08d9055e0a7815706f1083620283b884130ee41d283a30c9d07ce211897e834f1034475819110b21264411417f82ca1cba0a8c51d002503f654f804c81c31ad4042c17f0d5501c60f3877880d7069c38b405787221542009c6fd00e21ae402b8423010a1bcc2da85970a06090c3818013162e1bda02bc0130dee054407780710afa1ae402b80850de603f4378829d0c1e18b41f5823b01c216c437f8709071a07cc381806b050a1b544f48a5705f507ce00986f702a201c435c80fd0de208ec37e80850de60e342d887090afa015c14e860d05aa0c4c023858e81fb03f437e41df8b6a1be207ec25900261bdc03886b903be03f44b081778c422c5a07ec15103e603f437f8071010a1bcc0bb87090b6215ac340417782ee1ae20f9c0130dee05441c680ef07d6227c1dd84690dfe0e7c218814307ad077e03886b90806107421284cb109d054603886b900261bdc04286f30d3605b40a886fd0b6216d425a87090de2077c11b82bb05161b5415282090482100c44a81330c45))) (q (ReplayFast.packedGroup 6 0x1b4c04080350da2103401f86bb050a0a1c35b86970002149c1038a130a5214c4072856b14ea16b4423843106a211ac607814d08f90396000869709f203941614081807e1aec2d98081050a0a1c35b86970002149c586815f09f20b0a040c5b3097a0afa01fc03f006a1b440f58149010215c40ef817b081a11ac44a8919177e0e3c2838a2e810300fc01a86d103d6059c34b814901e61b4c04085b30dea0392040c07d081a29b42358895177e0204292416783be059a0e7c59908bd00fe01f806183a21ada01fc6b7006a1b4415586d30f6200040e68b030a4e08ac09b85df0552186431385ed007e03bc5c6827712262f340f689ab153e160c28782e1077d00fe34b893f02bd00d601a8039007e1adc2d881d10da500fe01a889d0d7600d4252803f0b6216d436980610d82239460584e70dd6035e1fe842880c314bc0ee82ab071a29ac2a785030b2a100c153889501460eec30385590f3d00fe01c803580c216d42d886d30a5e00fc36680610b621b4c2da8319038a0aac35b80d704160c1416a8953071a00d40c88313049a2f12030c6cd070a01843e9885280c31adc0a381f103ea073c246879f0556064403086d311361aec12c8621054e042a030c24d028e1a5c2be82ab058201840a486bb0f62067c079829901b6263a0f8c5270a5e1b4c5868b410d9203940f843858d9a12340e681d10da62e242a181950b222f7c2818403111e0e122a1c0010a86214a2b4c5070a1e193a2adc4cd108d155619b822e8a4b04e422443e787ce07343b145218f060154050451f84ba20ec30d8b090051147634a86b28a371a8c02a87508407080c04c45178dca29b437644e9802e13a228ac49902a21302289c51306920d2c19f851504f209d40c8833f06960d2416582cd050e1afc0a086690ace2bcc180451592da2e5c3e34513819619ba1ebc3d70ef9140616e888889d32d84006853c87af0f5c398432b837619b205ec565017a2acc16541b385aa0caa009c1b30025137e600801289b32bb400941f383e6004a25ec693002512de60e801289472ea400944938d06004a247c67f0025122e3538012848f091c00944798dce004a238c4df002500de01b801288db2f0400944598d1a004a223c99f002510f631b8012882f27bc00943f793be004a1f9cb1500250f6e5d68012879f2d1c00943ad939a004a1cfc81300250e6e2d1801286ff0dfc009400b8016004a1aeca3100250d5e39e801286ab1a1c009412b8256004a198c5c7002502b60568012864b238400943218fde004a0fbc1f7002501b603680128407080c00942498492004a185c517002501d603a801280f301e4009407380e6004a17bc51f0025087e10f8012837f06fc009424f849e004a128c25100250b6606287b7165209e2161c1cd16920a0c12f82c31412192a161c22b0c2e18ac02a855b09a20bdc1b7859f02760aa212ac28509d10816102801284870e6c00941af835e004a037c06f0025080660a801283d70fcc00941df8402004a0d8c1b1002507462978000838311c432f41bd8afa008c1aa41ad8a5221c20d5cabb0db5069614383ce8343227c4b283bb171a17bc2f6837b0ca6112431c40b581be040c23782210ca61944207840d016a090a0bec623013a028c0f6415f802616cc2d5844f08a6171c37c80e58d2e037c36440cd87462e342f884008037004c2e382c08003006c07781cd00020a840af84d28003006c03d800107c2295c528844f0143008c39b40398fe6004a000c07b00022d640e6803903da08fc047823903d6006c07787d10f96156c24a80e301ca192c01087f9019a1caa01cc07b003603bc0e6803909a605f42a7830b070219146034039807a2d64000803900f6006c11f8013011e028406687350e621c9428e83e50b22165420184790e560f6c19240cd803601ec0bc800116b208fc0478237039a0b0415d85b50b660a1c3ce871f12462c0c1e38b7e811f1e24396808f0b6a1642050c1cd14b500060e687d109a61564050800103420bd406641a1839a1f2c09b817d09a6006c077807b034208e41be863103ca08dc0bc82f7078e1ebc5bf82c1057616cc1438720834305f42a5854f0a1e0c2c1ca8645070105f6120817c819b0c241de87788003006c03d80a102f2073407784d30f9604dc0af87d1092a156c5ac81eb03da08dc12086b10472004c19785ef0bfe03345ee8001034a02b43bc40cd839a134c0f682390f9604dc120832f046e07ac05087d1092a154c5ac807b0036038c1e385f30b92168401087f9019a1c6c3cb8287058502860e6801b01de134c3e5813702be1f4424a855300f61cb452d80e3078e1684050818f84ee07b2050c2770a96153c4d5850f01422caa0afc29f047e153c0f680a10616057c1c0418d82961c520afc5d9065d040e394846c80f700fc3e8855b039a1f2c09b801b01de004c03d8191037a06ac0df81e90d6217bc0818bdd01661ebc3444103826e079c13b407b807e1f4424a848b039a1f2c09b84d316b2006c077810303ce038c13b81e9135601ec4e7410383ba040c111824106fa18c417b8305071a003c391854880f71f442498553039a1f2c09b84d316b2006c077807b01c6040c111824103ca0df40af86310cc60bdc1c6854906b6144a0afc37104ee08ec345410391ba153c17b83930c62176c1c0407b83321f4424984950ab2) (q (ReplayFast.packedGroup 6 0x24601a86d1081a019c35d8007050a1adc0488271101a2fac42c86cd0076276a048c0670d7600d436880d503520a7436640838b6605ec2d480910581019610d806509e603a42e1406780ce027401a86d101061b4c15186bd03d6027e0ef817a80cf020c36986b700ce1a5c12c82a5123a1ebc0c98ab7045e0a0419b4067806a1b4404e80830da60a8c08086bd000e05e4056830706620944364845101d60f8424184db056a019a04ec0350da2027411686b6813b00d436880830da615c456386cd000e08740d34083806a1b440038083081a08b44118beb10b21adc16786cd0a06090a041c0830d2e00d436880550d7a001c18085b30b521324229817b066202b2041c0830d7a027435b80350da2059c0f5409d81061af40038301006a1b4411681790b6602b42d4809188a60cc2046c9a9025229c447b8334810700d40f186d081032a74337405184de26dc2c188ae806b020435d8035116e0142040c57d0106164c59180d70101020e01a8051000e0234041830501221af41078055047e0c0434b8187013e1b241d0809d018a09e40c8896703d212cc0e48438813f03a404ec48f040a144a048c08d006a014400385b10da60c1c36482f101221a5c1538437127e0782048c2870c01020e046803500a212940ee80070d8213b416a838d06260c3402582f30d2e123c04186bd050e2aec17540838556274410785270602020c2b28303018a2e3a046c5b50b5e0f2435e40518d9a014401a81dd000e1b4c18386c907d21b0415186bd046214b415282a312ca0a9c44a80870482027c29588dc810f20ac421862280a31b34003803b006a166418081510072302c22e85af08061af40e182a100a21b040ed8a4d0941014611f89d1085e08ac2788087133100d600386b7006a131c3664035806a015435b869701ca1aec00382a30da6081c18082591466014436480910b5e061c04681c50139023635b803500aa1a5c07286bb04b228cc00382a30da6081c02880910b5e0c04069803500aa1adc34b80e50d76001c10382591466023436080650436014436483a1040a149c071866f0236091c05740e380ca06c40fd823704d626441de409d91920a7c071827a812300d402a86970d6e039435d8259146602343608065000e086c15186d3040e014436483010122061c04e884707f2164a057c87f03f502761508351169a13342cb840306ce23f419382f311c60a7c3624091800e0c041f285a90862113452c884705e60ca2046c20700a2221c3644051800e0a8c369830100aa1adc34b80e50d760aac02886c105aa27043a482d500aa061c1c68943165e0c4a028c21b00ca0f8c17e844b0652211a01ac6bd006a1adc01fc167025500d635e80350d76096434b826b04d21adc2be803f0d9a28cc0bb82990c1e17644cb80db11b203cc04e8050807f001c263403584aa1ada003c11d000e1af401a86d1007e0a8c369808d0d92024460b85948123001c35e80550d2e00d4368803f01ca1aec15186d3023a043c04686c90136140c2c68c0b0e9602ba046c205049e02342b5812108aa0514337835507620d0c03984cd0ace087c1ea8090828b093c0d8806d040e156c10f411d83be051400386bd006a1b4415186d3013204842b586c9023a081c4238c17094504862d685a90a6604841a685ae815f02bc4294145828a04e60ef8098815f123400386bd04b228cc057819702720b6c25582530abe0eec1f8815f055a0a843ed863e82bf1e7c2678529054211f209cc48d15620ef42868340807f1adc00080070d7a02bc01a86d105460ab414f82a1055e1b4c08785af02be00d436880070d7a0a8c36980af021e16bc1578405027211ac3648431007d057e0d682330fb504e621989a4821f164c2c88b2307fa13fc42340af815e043c35b40af800e1af405782a1053e025c19785d906fa0a8c36980550002073411f8529070217a436181b50ad61b22087c0070d7a015434b80e50f621aea072c2890ee902be00386bd006a1b4415186d30b5e164401a86d1099a13dc3888846812b16bc01c40818da2164c2c88b2308320ee45738c24806b020400386bd052a00d42c3855704d1020601a88db0d7600d400386bd00aa1a5c04086c9012a0394057858b0b0e26a42088573054210b41e5884101b204e435b8289021e05242f282b28273073414f8379047e1c4c04e81ec81cb001c35e80550d2e1aec07282890d6e04e4366815b81aa123c06282050cdd04e60008035091a12b408689b305b604e42c08856827300d42c28219081214a432740e5806a1aec07086cd1092214a057c0070d7a0a8c01a86c116c62fa4476858b0b0e26a409c84110ae60f2a040c6bb000e1af402a869700c200fc5d786b680c3113c1e4403f8002149c15188610da500d600386bd00aa1a5c01a82950d762ebc35b8061007e1b32030c49901aa123c0628c1b13b500fe2c1857f091a2e2410c807d0ec900d605780070d7a015434b80350d6e1ec45d786ba806b103402a81cd053e1c4c11f82a102b607b2003c03f0d760204003828500c1001e00380e5006a1b440408571123205e458e400781ca00d436880810ae200fc35d8697060e17140af848d10a6223c2568219021a0f9c1db800704be157a072c03f0d7600d40f886d0810303943698081006a1b44206803f0d7607d642c81f18a16057e07086cc81cb) (ReplayFast.packedGroup 6 0xa5428e40958156095a001c17700b2025400180cd08d6053c47e84690c72015412c82af107a035c14f8157065e18942f6899717ba2ddc448835305c1035e0c183b5053e055a066c09500c205dc02c80070556100c202840b019a096406b87b109560edc42885b7055a0a842a5821508f905de3d7809481cf2594135888917920cd2030c06100b201543598003000e0aac1518487002a081408b85bb03be2b5436d816100ea044c096811909220264201842700a611a41b08367071a1d641f183d080070aac21880030546121c05bc5bb0029000e04a817700c2000c05b400983be0c9400440b780b204ec0bb8599000e0aac05b80cd0806070c1da829f06f1033610281df035102de12c813b01ae28cc14f80b710a212ac3d740b784b20cbc1bc837b0b920ed432a83a5080a02dc224400384b62eec0d1859904b6001402c8431000e0154155813b11920abc156829f177e000c1808495034e134429483c7019a039c2af85ed07ea15ea001c1810b5a149c0d381fd067a000c0d4841d07ed06a626581a880070014001854f072609ea0d4c3d7022e002433680c90649069e24a84ce8347096c1344095812a001a0bbc2a30029025604a820517ed0256030871f00b2015434e80c903be05845fc82071545018602c805500c20a54003869d040a03ec3448113056202544f88bbd059e142c38d839f03be014c04c409580c20164206809481ff227c38b4095855e11bc235813b01fd0186406805980c21ccc02c406180b21c540038061040a0f3c08b867680c3025414f82ab0f0223540ec8a7115020a84030409582ee01641518015012a01640d487b082ef069c02c416f8ace0ecc0d64095812a1e0202cc77d055605dc02c86e3000e05bc3c0831f031905be3548117040a19dc569811903be0584583835680b303ec0bb86a903460814003867715a601d402c81b1022600cc0b7836905d906b610286768347001c1028ad3022e19dc03a81b11552068a0bbc177035906d600a8213000d06b63c08207000e0f6c5d541778efa05dc0c641a9852a069e3998714834b2cf400341a382320d5a0c3c201096e001a07cc1e501f105de0bb82950a3d05de0bb82950aae217a0bbc295156a097402a8267146605dc2ba81870b1615141ac8466830f065c0cd81a282ef2ad42c485870a22129c1f7854482eb113c00a416f848e0fca0b6c6af007e05b41c6846f08d204d437482ab0c460e34152823914ce005418081b482db1abc20680070f2a08140b68207022e046433683a71451046e00381750235050e155814282bf04b4003415b83ce1e220a1c143000d051620e8006825301e4003412788b6001a090c119000d047e28e8734823b037c3bc411b8556124c056407b854e01ec2cf864d1626154c3cf410f8e162cc439a41058dda1ba43718b930db904061cb86d881f7045c00340f58db2015437140cb8196001a072c1e70dc9038e2c9841917161642070c13b0266297a041c08b010612d42c940af8f3e04ec08540a1936209641358a3302ee18840cb85b7011208bc04ec1ff01e9008e0c987ae802b02bc07080150046083a04bc667065e14dc4974015802a1c8404b86ef01421e7412c875f01390386050879d00721e5c04b86ef002a22dc39040a1802a1c8404b86ef037a028204bc0970f3a005439081bd0f61034e17484dc812f025c10280070ebe05bc1af873880cb0f8c1788064812f025c3ce8007007e083c06940d784b228cc4e08889032e174455885050a1a17a410440978afa117c04b81470e6d025e00a8721037a2a0404b829f054229c40ec8afa81a7049c2c940af8a421ad2052c16f000d02860468782813b0054390826b099622aa00ac00715ee008c3398015052618ba048c1f3000d005633986ef0f2e00543ad809d01221cdc3c182d5034a1ad4025891b116a16d2048c7550ce61bbc04e80150eb61e5c3c1823f0142029458b85030b2a11dc04840a58fa628842c940a1855610bc10787d2813b1e0c3cb879d00461cdc00a875b00aa0b5435a8823013a100c00380cb02de1ce204ec7970f3a00543ad82d50e8d005605086730dde1e5c155878300aa1ad411f800701f600543ce85b90a161544102809d080619e453982e303220b3c059866900ea2df204ec3870a16015435a848905620a845de80fe802b0f6c04e85950b26140c27b820f0aa200541f2816f070e0ffc240409d88461d74107808a8123020c24786730dde1064102801515fa19a40458279017e11ec0c888f48107107c251408185560a2c3f086d680e714ac00f4067859e252c0824061812e11f201ac1df023e046c04c8355048e01cc10f4007800e1b1a009c24d0025001e033803500c20a8c35e85990d761b4400380810d9a1264070889d10c6024435b83070d2e0a9436483e90d82012c44088d90266170412080a5127627241898021139d02062b889e70a162b345638585052e1024308864308c6280c295896305aa1524053839480c300d436886d301061af402a869701021b3428588db00c10206033815b0d75018636980830d7a015434b80670d76020414480610d6d020603380830d7a015434b86bb01c230ac36680610d6e06bc102808080c300d4368850b162e001c180823f13662ccc2a585270b5a001c2188061068a1b22041c067000e0c0435d80350da2077c041840d03ea)))) (q (q (ReplayFast.packedGroup 6 0x6d60d182ea836709340a0417b8f120f7c3ac81b30f01050604f82c081c7069c0f081f280a3018c02840ab813e078c0d382c1066207940fa406383c6077c0bd82c1015602da01bc1e3006d01460da808300a2038c02c806302820b0c5d7871e82832ebc0a0406380aa04e42858b170a3601e40b9824f00c505062858141162e1c3c104c0a50226077c123809900de0e6402f41418a16002414640e381c60144041819d028108061028232833b081411982008283142c02c870b17da21640c18ab1032e067c25483b702122ad4164410984ca16042af40f589ee25b205fc19b0ee5014602880bf01ea1a62028c0bf010601440848058827313d4359410980aa13d408f81410d3a01e40378173021208140af81118176033c29e410980aa13d408f850b08060424182823c8213287c3514051836a1cd4041805100b21c2c28580d108060424003817302710426102826f00f10346108858a80a3020c0cd805100b102fe08880bf036a1bb205fc05901a2044407181b50e3e06741f2829f019608fc05281ef007a042405f8b0504f106760658083014a1d644a1819d032a0bb43ac808305aa100c09382a109de143410440d18106044407180ef0012066c11f80d082230164124808302221cfc0528301053e0cfe0658079095e01bc2a987c902bd0c062be8b2d0dae0a364358197033e162c2c384110ae60b22088c0830492029418083e50222032c146829f83220cfa11ec23f0a1615442a58a730a12161416d8575053e10b43208665072a14dc54f823c867f032c13c428d8a1608fc33c840302be154403783870902079409c4111814a092418083e5010609240a080a5051a044418dc20501f61a22180c0830602032c530831b0cf10c06041814118221c3a124c6d90492029438580590196020c28583010b160c6e20182ed82be077c08982ec8603142c38580cb014a0844201815f00ea298420884090a1626cc59989670c9e02cc5a986be842329cc2c2850905b615d410842498db20294041819b0afa21ac33c840302fd048e04f81e3057d020e124808280db01bc0af812101f6109c03681228193032406183cc824708141e640838e620c0404187950efa048c38d822d0dd207ac181c17102c604e2180c2490efa1cc404f80830f2a048c38d825381d202b2124c12305861c6a074c25104920c6a055c1e50661020e07487310246000c0748731054602ac041416d89fa13ec25840e981d2048c3d8871a81d31df4091871b01d21ebc0c882ab0afa0a64307892b0be61ba41268207067e133412940e98afa1abc0b382ab040a0a64307862d01d204ac37440e9860616d40d481e70d5e1df40b3878703a20bec0b6875701d219b4064807502be0834180416d918e05b219fc12114510cf606f889f111a0dba195c3df02ea0e22194c25916962dca193c5bd045e21da183c2b3071a2254168846902a629e404342b788fa193c06d8a8e82470c1c39882b7022603ec19882c102462d4c1958278864b077c0898331013205c4160431f83e207cc0d18490856f0c1c398831f056a0adc0ef8205040e0c6c07d812115ae01bc3368a2900da057a18fc275019e2b2a18dc11301310c660b88098860f0aac1eb848f040a03ec33643038b22164c59184f7028a28a2180c121040e28a2176c06f01310bae0ba81f485c7015402c42d380161cb2159c04b116903b60d381e101d901b6036836d06c22d9c10f427d80ea03240af41858dda1d643ca82b3030a18f4171418580761bb43ac84e70e321e2435987810742037c169836f11da0bcc17c80c10c62069c30282a50b3a074c13e818485671bb4159875885c71c7c00982e185861cd2169c2d3023d0ace159879485a7232444e871e81a70ec434882ca80cb034c03242c380121ec2159c1d5007603ec34886da855f01d410280fb0db50ab61a982de85431d643ca8a1f0f0107f60ba81a303f90a5600086ec84ff13a4473427b85a611f2138c1bb04f1038e39a87e501c509be119806f02bd099e07d86be84bb01d40194231841a08c212dc13502f9095e07d833e8223016c0648110816308bc18e406380c60e6403780b084a704a410f4233819e031c35f4231828a239a0b2c0c901861afa003c165000d05ce0b98006842b108c00342138842001a107c41b000d058e0b1800680df01bc003407580ea001a064c0c9000d033e06780068247048c003417182e2001a0b5c16b000d030e0618006818f031c003420d884a001a08ac115000d044e08980068417166410741ff8b3214fa00ac5ad002907f62d2801483eb16a400a41f38b4e00520f8c5ab00290796229801483c716cc00a41e1863600520ecc455002906f622b801483730cf400a41a98b6200520d3c3010029068e2b58014810f021c2e0410d891a04320c1c41109c105fe601837482ef0e8c10641618076138a0a0c0090cb104b620c85ce81d30bc4074411983722e9202cc0590e55045e06f827e81af0f0c17f40cd82fe001a005c05500b10026131800b0012014e02c8055000613d2004c00b000e098c1028053022e0d2c06480d70011014e003800b02320aac066805281af000c21140cd84c6001c0058003042502ae2d7801480f3001c089813880a700541ed81408017001c14a80ab040e081456a8bf3022601e40ef835d02c20264096805306c2002c1b380328157) (q (ReplayFast.packedGroup 6 0x3d4006804f0a3207741518028819f06ec0678278809f013c00681658ae2020c07a8bd10546142c42f85c5081226dc0d5404f81ea013c06ec8b70105013e02781830117011c38f404f813e03d40ee804f0e3e0a442da82be809f04e40c1804f024e020c06e8b170115013e00680f501060a940e889f3009e022c06e8127840e049a06ec00d01ea0a940e882a3063a027c04180d901ba037c0bd8789069e0ec40a682af019e057a027c5050a1a0b5402587a311b20c4c2a383911392013c2e48440825b08140b2812e81eb0034041812d054603d438582591466188455881c305b606a207ac00d01ea027c09682a30316094c36b418b810603d4285800d0b8a1044204857110be027c15181eb035503d60d086ed042a062c09080f4834304b40e58083049a027c0d08a1d05b60b740d885b5058106c638f81a9865a06a20d0c1a1042a06c438f41cb8106100c0e581a10385072e38f818b024226ea0e1c00d01060c8c12c841510a906860d081b184b21882096c00d025a0a8c36c800d033b0a8c0ce412d801a0a8c131812d0ae2020c42f850b0b8a102420881ab852e020c006861113ea118a096c12d030708542e7412d813e1bb412682850575022e3ac81830b6a04b420f808b0ecd06a647e80a7115d0686281818b0e3d060e2e78758814f020c0cb800d132e192c32786a50a56258c2a480a70b1d05de00680830c9e192c4b182410b1d05c60068083091a14bc3cf810a82db10b42c7414f87220c4a02bc24100ad053610286da825f057c03a8266815f020c006850b0ae2123429780af12d50496052817e81e700342bb812481c708340bb40d186f20cbc325860303a62d22036c4b102da1c6411a81fe80a303cc0a68314809f2804415402181961aa2006c0510106013c006802101a215f403640d1818e033c5f581ac80db01b403c40b5805a031c0678b708043014402780b50106142c010829d0e2900860418051001a013c07180b50a160aac3cc8021071a08940a740218a16034401040b581c6020c027800d00a2060c0b8850b02d6067c0cb80b50576052405fc5b7017d02d615582370662152c097822b04b202d20c1c00d0606020c02780e3001a05ac0c880ef0afa0a44126820500f201bc10f82070a460d8c3a08256816b042c2ef815307262a7c05a80f683030734141813704ee1f6a071c083009e014400682ab01c61e6428580d10e29038e041804f01c605c60cd816b8a160c8a071c00d01c61aa40b3810d82561b8a071c083009e00341558051081a241428580d0809f0034028804f01c604320abc20517a90436102807917aa01b6128817100d903ce49f82e712ca11f41178ab712cd039e359804789160a1c5b781aa803b1bb41428781030206bc12689b1003a07540fb81f9007a086c46f81570eb100764d8896505ce12343cf8047013a04342808505003a24f423e40e3801a036e0d48324813b02fc0a9822f013902fe07980db045e1724044839304421a92027c051010602fc38f878101c61acc02780a081c7003404180bf0e3e00fc45b86ec817f039c041816b017e22dc38a40bf801a06a405f8183028a083407188fa830700340d48592817f020c00681a9017d05ae00681a901ce01440008527063d039e00680510106039c0d4816b01162c8c2c98177828a1cea0b5c1a901162c8c2c981451486028447d40e7801a06a40b580e682c7058c18c416b82ce0a2c0d482be813b26c404e40fd81f60d2a006c0fd001a014400181af175e04c20b4c1a7075e076417e83dc82630814088827881fb01640418051001a03f4098819d0e15011e16a888f02ee22d4282850d008e11f20abc2d5071a05dc45a830d008e0bec415862d0d4a0892098c1dd014103f60288083001a1a7c3f4870b0d3e03f4102816481fb1a7c0ee8259146603f4392820501f61afc03a81b11552081c09088e681fb0b544a189c102ee22d40cb89970b7e1a942ea80fc8067081436d80c3026201b403c40218a162ef453987610a12008416f80330716054c0a681690aa1053e1c6850b177a11bc539850902a6053413d400d801a1b640288bfb000503d626680f481cf16443a78592801b003417180830052003204ac5930b2205145c5404f833622bc4b3840b01cd00a60778293116e1c2c5b7823304e9003602c8157012a00341498b6f02221162006c15700520254041805101960034246816b0b2a100c4428a61038612345c4823f03d207bc0e5804f0bae175423f836b029e26820b5c0cb0a062984257400d810600a40ab80cb16a6069c0b58595028a0834103800c82d7032c5a98503099a13dc00682d904e20d22006c00d16c2144a0abc0950006014204ac69f010602540658b53091e099a04ac8b70e1500a601482e3012900ce5de846f0a120ab45394029806600a40988698805300cc0148131023d00a604a808300b200a4028413182d601e2082c1310341025608080508067020c028823d00b2025408286ed0e7e1a64206833f0196064450e81df00f208141678113141a01bc01980fb0cc1025608080590052047c06581df00f20814037806d02be025407d8121084e0f341b38b05006500a611f840d1726142c0c1850912322ef40e1854b005210b42ec8381045211f40ab813b08d508f6028821180c204020fac96902bd006e0f181e508e6006a09ec1e30279) (ReplayFast.packedGroup 6 0x13bc438855c804f08fc032806b11ca16442ca803b014e00ac1b382ef0e1a085401382b505720204198406b8e1e1b5c15282f103ce00ec15381b7059e029c0bd81bf01c61a22010c01f047e0184010806b01ca021448e82a500460a9c49f82648043007c11f806105e206241f5802104b221fc03840e3876207fa038c21d080600ec44180a680431a7438782710dae099c4b282a705e60a9416b82d10b2a0fec010820d09de23ea030c15103ce01c4155806100ca1d441c680e1047e1b8c15285950806225423484350afa038c04384ef00921e6c1ad81c080c3079c03882ab0d520a9c2ca8403047e1b8c0c482a50ea222540a98086803f007c03080e785461cd2030c06100b215c448c850303860a8c080406180b2018439a81010ae224642818234810303ac083401f803e020403880fd02b5020600f81430102039c3c0850305e20aac153806d12ca1d641c682250a92154429582850dda06bc033428585661a2c1ac83068287007c040814301cd070e0d781c280cb01940c441438076076c12182350eb2029c37682cf0565020600f808101fb00ec121816a8103052c00fc28505420a3414f83c3050a0a7400f87590f02059c0e7896501c20a940408351137a23742e684f10381020621389bf04fa081407e401f8ae20a1c0a18751073a0dc4070838d054a020400f428784160aac143429f850a0a7c150c5030172035413785c5081a1cea14fc29d030a082e125824d041608f214ec23503110a16142828d80d601c40a1815a850f1c5438f870f0dae23a414b860f0c1a18b417d88c70b1d0a161d782f103fd01b601d81a900d909ee01d81cb049601b40c342718d3a1c3c42186d6841700ac10f41858522073c0c2418985e200ec0d482fd031206c201cc20b007107260eb81c884df02e406a89be84db0e34033c1cb0076019a133c6d70d3a0acc38740678386019c068418586060afa006c68f0019034e069800c80cb0194006402980520612048c09100190996014832680cf019c00642578a2a003205ec0bd001906fe0df800c84a3111c006424b87aa0032009c0130019023e014808e84931184006415182a20032121c499001908fe263800c847b090c006423588f200320e0c029038108a61ec800c844313ac006421d8996003210dc471001905860b0800c842f137c006421589b200320ffc685001907e6014824a83ef0b1400641ef878a003201cc0390019076e1f6800c83ab1a4400641d3890a00320e5c21d00190726272800c838714ec006403b807600320ddc4a1001906c623a800c8357135400641a983b600320d0c49f0019067e1b2800c833711b40064119823200320cbc41700190656523800c831b2b6c006418b982600320c3c7b5001905ee1d6800c82ef0e6c006417186fe00320b6cae5001905ae560800c822f00a42de410d8052178a081c029092d03d648f800c81bb0c8400640d586160032068c4bf001902fe174800c81730bdc00640b589720032057c4bb0019029e260800c8143130c006409d893a003204ac49b0019022e172800c8107139c00640818a56141c2a440738862045a028c0d50019013e17d882b0c5a054c3298102808707243384029894a0032010c47d056e071c19b401d80860c3a006c01d00b2020c00688b700e500360068083004200a400e86e301161c5402785b705560a9c0b8825914660144040819702a60342027c503009e007404a820701c502562ca804e8117007414280b4810300840288083033e065c05f802880a30c8c041404f803a1e04155804f015e013c010801d0f0200a400681e70106142c0c6825900a216dc519816b032e0272027c04f00e700740c6404f803a013c3c04021803a1aa40b380210e2a03740864021803a1aa4010848b16a61c72028c00d0ae200a4041850b071a0e742db837101c201cc2a4404f8106066c00685710052020c285896706e20e743cd816c809b17b40bd85c8803b0034014804f05460204028801d005b00b412a8bca805b00b45fd401d814e007402886d7049a085a00ec02901060144026804f0dda028438f802d003a2f52040c0950e6901460068083005201344f98965054e0a9421b81c7010209840284081838e00a4041842b0b921a943cd404d801a0a8c053804d01021b645db85188103013405380810d321a7414287748103029c0268081017200fc36b404d811600341518029009a02561058094809b029c045800d010600a402689f305ce259407a81e702ee05ec0ca847f0bd505ee0e3825f17b903d60b380b3074a0eec201827d040a1a24079c2870173032c13a404d80520034041869d03ce2db402682f10d55029e05c8083033e00a4006896505ce013c15187b1014e03cc4e084a9043102e60418029001a2594173804f0546259c444833508020b743a18615053209b2045c04f001a0a8c39a86b30116013c014800d039e0a8c39a814701ba1bb2027c00d0ae200a456380828053020c05c802900b2027c006804f0f0226bc2e28403116e03d20b2c0570b1d03d638a8205140e05ea05cc0290dc6016404f812b00521b8c35481650e2a03d400682a30172020a0bdc15f00ea1c0205cc25914661ebc0cb80b18b6e02e405841658052061a07ac02901ea26bc3c040f58052013e0c18058805300340b28029014a013c00682a30e6a085409640298106))) (q (q (ReplayFast.packedGroup 6 0xc60e3819303d1008600e8017013e0aac01380070f021b8c3a8802100620ce419985070b8a015c209863b0b1d00c648e80ef054a0964153803d004615c408685c90abe02cc1d5803103f211f4024814e807b17742fb832f02ba01241c8824100ae02a428780688063143c2e28205080609f433b401d804e001c00b871f0e1e1b5c01880ef0e2a0aac002c571000a0e8402a82970c1e1844306804d003a00f42af810d0a0e059202ac57113ce29c44d4842d0676100400e804d0ba2040c10c404d838e2f342c7401d85ae1fe2002c57100ce0a5c307860b0c5a179c17d801d009a001410c810d06720152033c57113ce161c53889a9066a10b4316865105f61d142a083110092163a01ec25f04c2172a00ec2d7003900c6003871f004e1c3c00b86d70d3a1c5402582ab11be00a601482970c1e183431682fb13d20e442c740298ae2279c2c38a7113520cd4231862d0caa0bec3a2854113d1009e00380170052016402382a30f62043c013872d007a049428c4029800e005c014803100ce1e0404f82ab004e023c60b806b855e09f40af80c30299019e04f82ab04a6019447281b080cb02e406a805f82421cea018c71f0ae21b5c38a82ab060a009c38b89e700620a5c30786110c2a18b417c8a59087e110c20086b10a0e14ac2a54031835200ec4258503036202d411480fb006100a600b800700430a4404f800981d20aea003c0170052001c010800900ca03340e5824b00be049c035405f80be019406682c300cd01ae01d827d030d019e035805880bf019406681a70e1e092c0898079048e01bc02f838700cd00260108007002e0164040811f00ca03343d8800900d502061a3870a800f005c0108007014a0164151873500d61c2a003c02100b2072c00b82a3023e0a3c385824b00d6001c06681d7087901ae0568113048d008600b80290041015629587448043027c155824d041602e406a8121042e00841374029802e01ac0148209040a020402a8259023e072c043876b0d3d021e125825900b209a4169816d0f5e227c1d081088103069c01d817505fa034c1bb405580b21c2c02a82090d3901b60f181b280d7005c01482a3021e01ac052812c80d7016401d82a30a3200f439681d504f608d2023c2a30e1500a600b8305005100f606f836f08861db2014c09f0556077411a824d017203540148121042e0086056873a803f01b40ed4017802e007c01d8257049208741b3870d00a1005e01080170202007c01e80438196014201ec05900aa047c0c6880c8043007c00b81cb035e2ebc010402b851209ca010c0590076013c08f401f802e007c010802a8067064416780a68043000c11f80210e4a0e3436c803b043a100c118889508d203b409d80d70079008602c81a900421cb40a8821d180a06ea015c0170006016401d87350202072c125804e802f007c06d802b002e007c019814b01fa011c37687590d662d2c021404f81a202bc1678503009d00ce01981a9034e00ec12180d1059e0e0a027c40d11de2462019c1610352069c01d824303b6065c05c816f0e7500ae12a8017803e036c00b402182a2062200bc021003e00ac02786ed002e1d641c68781055600cc44a84690276227c01ec04300d600f419c82fb08761122019c7810806020419480328103100c02180338d66059c019401780561bb43c080170f12227c3c0878906521acc0b38403006709f40748032802f06a401d81a10962067c11481e1038a232406c816904de005c038c08b0141013e00f80210056013c038822d00ff0aac20686dd112a05241294071845a08140d08516809f007c01082ab034e1b8c0388751071a01fc5a586a902ce013c44a8469026610c400a852711ba08e429c407f871a0aac02186a902ce013c44a8469026a2094035404f88060692021c38d0096210c4f68043009d01c6010801f005606a437181a7004e01c4354807f040a0ff407d842702e219da03fc16704fa01fc06181ac80ff059c0af8491025201bc03f81e103721cec08a809880ff069c00a40718ef2096401d891d023a249454781c501820bcc37087a102760ea4215402b8e3e1c5420680ff0e2a1b5c20682ab0786009c3878895071a0ac42348135005603bc035c03d05f618c431685fb012e01fc0ac403d918e021c11c822b11b900ae38786d70e2a099c138869d0612010c1834027840a0682010c01f0042009c032803d00561e2401f833d0d6501960d381b9039100f638f8717081a2244167821a804f009c01e820b0a06077415588db007e00a43598061871a02242db85511362181a01ec1cb03ba00ec18284b1037200a4015c16303d5009e12581a70e3e009c136870e804f067c0e282350a06085c48c81690aae2432010c71504b2007c01081cb034e00ec013875105fe082c04985030a4e2ce2013c24d0ef2077415581a70076004c354811d0506071411380dd0356135c01e82f3062e149c54880f70dc208f40a984650a06181c2a6402184b2069c11a85030172035439d81d900421d441c685490a4e0052010c19f118205a200fc0210072007a010c01f0042054412485950b2200ec121825703ee0d9c3868215056a09d2010c01f02a2007c01080ef047e0184155803b03ce009c07282a512ca165420182a700561d4c14d81b7010e0b3c0248241138a029a015c40303a606c40c881451002) (ReplayFast.packedGroup 6 0x540bc800d03c6001c008801f003a003c011817503460f841e980190aca0ebc47c819509f607f2011c1e3000e036c0028759052a1bb43c48527039a005a00ec013001a007400a401f802600540068023007e00140f18141066207940f885270002007a011c00503c6001c387801d0dae07340008527036a005c38b401d851604f200bc0051152156403b81f0802b004c04f8037001b00140e88013002a00340bc80050a5e001c09586dd05ea293c14084d2801b001400380150a5e003436e80170d3100360028007002a004c0c1852f001a04e400b8758801b0054009800d000a14bc003870f0d3a005e06f8a4e802b004c0c180150556027c00b80310dd9005e00281830a5e0aac0068781082a16844be813b088a194430682990f610036126809f055602b4032800c802b004c0c1871f0ae2001436b852f055625ac09d82a50216140c00640138026036c00982ab002a005c01f801d004a001414a86ed0a62008a012c01f000a0e3453382ab0047008c002401f82ce0aac018401d800a001c15586dd00022c0c298802a802f005400982ab002e00741c6801f000a1a645338023839a2c0c5e6803a803f001400b801f052a1bb429881cd160624740118554803f001c155801f00fe1b8a00ec00705561d64351801f0db9005e00b801d0d66003428188db0d5100760ee82ab001a140c030400d840a0934125821f006a01d400682c7014d005e0038759000e0aac18182530ea1005600280070e1e0e3400a803f0dae299c0e680ef0556059c013840308de096c2344015800a001c38780130d3a010438b80150dae012c0e689ed031d005600280130346001c0088015042e0ebc0ec83eb07a50056002824d0496068c10f806f0252131400a81d9037a080c47d4013803a004c00b80050a5e08ec003870f14d6140c003870f0afa1654201820d028a23ec1e084ef05a2070200ec0050a5e073c012801d028e0a5200ec013003a0094155816704a50076002852f0476001c155871f0e1e15c420689e705620e342b1842d0a9e207c30482230d16028c1224013802600fc00e4013803a0774002852f0026001c15587510d520e3453580e10a9e140c1528595080622540a986068027001401280ef0026001c15587810ea21b8c0e6800100f6167c15382a50a6a101c207817d15be11f2012c1850027093418181cf0581001e00380db0026095400e80070037087401084031106095a009c00701b6004c00d801d000e005e0a8821d0806051410688af0782064416780a701ea005a00ec00503a21b8a009c0130037020c0038177043a00942b08145002d004e00281d10dad00260028699010a00042938491002a158411080450b09001e00480f3003a00140038009002600a414a852703c6027c00d806a80530014004801303a21bb200ec00700120074014401b803607c2014c09f0556004c01886d68013001c004802d003b018c0e88004801300240038029000a00743764009800e002400281dd003b0a440e881228013001c00e80088063094c371401d813e0aac129801c8013001c00286d7055601b4125852f054a0a9c08585030232081401a8688800f00240798005001201241558013000e1c7c3768295160608ac09b81d10a520aa413b86170c3e00c42f483b4800f059c02482ab04a6081401380c9063602fc02d80068093001400986e30e2a0aac581800103a208ac015c1370bbe026c03c400980560024021804782ae0142022cbbd0aae0602010c021013a033c16640438042090c067800d02d500ee09b85de80130014015830500121acc38f825900521bb414a826b0332064c29889b1127e045a014c00501060934125820503be03c40fd86df00ba1da436d4009805600a41488303001100a61258025010600a4027402b82961c543c086a90556007c00ec6e3004a0074014c5610242005a012c24b010602e4038401f800a247401181cd00022c0c5a4822b026e08bc32585c9008a054c30b81ed0d5a14d4154401d8496020c0cb80d10116017a00bc09511f1001e0df825c800b005c0488007000a00740d3803b048609e42b3848f018a0814165401d803a001c00b800500c60a4c1218b6f04f2044400f4021818e014200ec007035e00ac00b8007000a00740e181cb007606bc0688369034e065c13f803b027d00760f182bc800b001c00280e704860abc074812104de087a002c007003a005c00282430546010c00fc29304f22dbc11940058296007c0d48bfb01e6090c155826304f2033c0638021000a1a8a010c2a5063a037c01482050cb5007e0a5803b0486065c05780d106d20b3c010801f0315008609087f91001007600382550339001e00b8007003a011c010804905c2013402c802500b21ec4087872500aa049434f4055923a012c01180b100fa23642b4404d85861b62024c2e1009206a402c803b0656013405280250f62043c0bf404d80b20234012881d06521cb2024c6d9165a1ec2010c01d0041011e00e80170e2a0084040803d814a009c1078213040e23ea013c205186209f406186888043005c055401d800e005c013801d00b2011c15187350f62043c39286d9004205fc0568519046e012c0f6828110ed00860a480a51102146200ec007002e009c00e802102361bb43ac809f055600f4359812700d500f612c804b04d2247401188d91489)) (q (ReplayFast.packedGroup 4 0x22000c00105860024000800300790006002800101210016003800f0002003436c870b021e1cd4009808c8003001c006870b0022001c10e8403002a1b64002800f0016000458185310209005600380388027001c09280088023001c108400f800e0162005c0ef0013002400582430261002e003800900a6002c02c8081031a1ec2004c009000e090c100827880130014003801100120244087820500f205cc0378013025e07d4090800f037e00bc0cd80a08027001c048810f02e601bc1cc81f5024202fc0cd8373040e239a008c00d000e080422c400d800e0024385805900f2001c048873502e6093c0564009800e016400481010036001c3858151043a100c11888af078202540194009800e0164003800d043a100c0048230801b001c1258735081a2164281807900de093c10f400987820b3c12840078032001c00e80db008e0032003c005003a005400081cd0a4e00240f18007002e007a003c1e3000e1a8c05b81fd004500260028015000e0774007800d0022004c121802100a2081405d80bd0d420fac35481ef005e297420680088043090c15982cf0042034200fc01f000a078c0e6815517ea08dc48880f8804701cc3a9401f8d56068c0f9401d800a074400a401981e6003200ac02d0019004e003800d00861d42006c0050026) (ReplayFast.packedGroup 0 0x80510196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h3 h10 h14 h22 h27 h28 h31 h33 h44 h52 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u95 := (R u31 Z1553 31)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u93 (R u85 Z1051 85) 93),(R u101 (R u77 Z2320 77) 101),Z3495⟩,⟨(R u7 Z306 7),(R u31 (R u27 Z1358 27) 31),Z2483,Z3914⟩,⟨Z580,Z1814,(R u101 (R u85 Z2742 85) 101),(R Z4010 u22 22)⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z3168,(R Z4138 u106 106)⟩⟩,⟨⟨(R u1 Z45 1),Z1129,Z2370,Z3613⟩,⟨(R u7 Z341 7),(R u31 (R u27 Z1559 27) 31),(R u121 Z2529 121),Z3947⟩,⟨(R u77 (R Z647 u69 69) 77),Z1861,Z2799,Z4033⟩,⟨(R Z885 u22 22),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z885 u22 22)⟩⟩,⟨⟨Z156,(R u56 Z1201 56),Z2395,Z3690⟩,⟨(R u77 (R u65 Z431 65) 77),(R (R Z1656 u94 94) u95 95),(R Z2592 u122 122),(R Z3968 u14 14)⟩,⟨(R u71 Z740 71),(R u101 Z1891 101),(R u56 Z2862 56),Z4088⟩,⟨Z910,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3318,Z910⟩⟩,⟨⟨Z185,(R u57 (R u27 Z1251 27) 57),Z2437,Z3811⟩,⟨(R u27 Z505 27),(R Z1735 u33 33),Z2676,Z3989⟩,⟨Z785,(R u101 Z1933 101),(R u121 Z2936 121),Z4116⟩,⟨Z973,Z2256,Z3384,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u93 (R u85 Z1060 85) 93),Z2335,Z3546⟩,⟨(R u71 Z319 71),Z1434,Z2487,(R Z3922 u106 106)⟩,⟨Z594,Z1822,Z2758,(R Z4016 u22 22)⟩,⟨(R u65 Z840 65),Z2022,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1148 7),(R Z2377 u106 106),Z3641⟩,⟨(R Z360 u136 136),(R u31 (R Z1577 u29 29) 31),Z2551,(R Z3951 u106 106)⟩,⟨(R u77 Z687 77),Z1868,(R u56 Z2807 56),Z4069⟩,⟨Z895,(R u57 Z2080 57),(R (R Z3260 u95 95) u125 125),Z895⟩⟩,⟨⟨Z160,Z1210,Z2408,Z3742⟩,⟨Z477,(R u101 (R u65 Z1698 65) 101),Z2610,(R Z3972 u14 14)⟩,⟨Z758,(R u101 Z1898 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4100⟩,⟨(R u27 Z922 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322,(R u27 Z922 27)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z523,Z1754,(R (R Z2694 u120 120) u124 124),Z3993⟩,⟨Z794,(R u101 Z1937 101),(R u121 Z3036 121),Z4120⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z2273 u106 106) u124 124),Z3390,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),Z2346,Z3602⟩,⟨(R u71 Z327 71),(R (R Z1444 u91 91) u124 124),(R u57 Z2497 57),Z3930⟩,⟨Z598,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2770,Z4023⟩,⟨Z864,(R u56 Z2030 56),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4152⟩⟩,⟨⟨(R u65 Z71 65),(R u85 (R u71 Z1167 71) 85),Z2382,Z3651⟩,⟨Z386,(R u31 Z1614 31),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3955⟩,⟨(R u7 Z710 7),(R u37 Z1875 37),(R u56 Z2813 56),Z4073⟩,⟨Z902,(R u121 Z2106 121),Z3294,Z902⟩⟩,⟨⟨(R Z164 u3 3),Z1222,Z2415,Z3752⟩,⟨(R Z489 u106 106),Z1723,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3978 u14 14)⟩,⟨Z775,Z1905,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4105 u106 106)⟩,⟨(R u27 Z935 27),Z2214,Z3327,(R u27 Z935 27)⟩⟩,⟨⟨Z288,Z1328,Z2464,Z3868⟩,⟨Z551,(R Z1763 u106 106),(R u37 Z2703 37),(R Z3999 u22 22)⟩,⟨Z798,(R u101 Z1941 101),(R u57 Z3106 57),Z4128⟩,⟨Z1001,(R u37 Z2284 37),Z3430,Z1001⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),Z2358,Z3609⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1524 u14 14) u22 22) u29 29),(R u121 Z2516 121),Z3940⟩,⟨(R u93 (R u77 Z635 77) 93),Z1854,Z2788,Z4027⟩,⟨Z878,Z2055,Z3211,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1189 56),Z2388,Z3666⟩,⟨(R u65 Z415 65),Z1652,(R Z2588 u122 122),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),Z2843,Z4080⟩,⟨Z906,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3312 u120 120) u124 124),Z906⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1239 27) 57),Z2430,Z3757⟩,⟨Z493,Z1728,Z2643,Z3984⟩,⟨(R Z779 u14 14),(R u37 Z1910 37),(R u57 Z2926 57),Z4112⟩,⟨(R Z964 u91 91),Z2220,Z3353,(R Z964 u91 91)⟩⟩,⟨⟨Z293,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2475,Z3900⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z1788 u3 3) u33 33),(R (R Z2722 u21 21) u181 181),(R Z4006 u22 22)⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57),(R Z4132 u106 106)⟩,⟨Z1018,(R u101 Z2304 101),Z3472,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1053 85),Z2329,Z3501⟩,⟨(R u7 Z315 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2484,Z3916⟩,⟨Z586,Z1817,Z2753,(R Z4011 u22 22)⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z3178,(R Z4139 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u31 (R u7 Z1137 7) 31),Z2371,Z3632⟩,⟨(R u7 Z342 7),(R u31 (R u27 Z1560 27) 31),Z2537,Z3948⟩,⟨(R u77 Z679 77),Z1865,(R Z2800 u120 120),Z4066⟩,⟨(R Z887 u22 22),(R u57 Z2070 57),Z3245,(R Z887 u22 22)⟩⟩,⟨⟨Z157,(R u56 Z1202 56),Z2401,Z3692⟩,⟨Z467,(R Z1657 u95 95),(R Z2593 u122 122),(R Z3969 u14 14)⟩,⟨(R u77 (R u71 Z742 71) 77),(R u101 Z1892 101),(R u56 Z2863 56),Z4090⟩,⟨Z913,Z2170,Z3319,Z913⟩⟩,⟨⟨Z186,Z1288,Z2439,Z3817⟩,⟨(R u27 Z509 27),(R Z1737 u33 33),Z2677,(R Z3990 u106 106)⟩,⟨Z787,(R u101 Z1934 101),(R u121 Z2937 121),Z4117⟩,⟨Z976,Z2258,Z3385,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u93 (R u85 Z1064 85) 93),Z2340,Z3598⟩,⟨(R u71 Z320 71),Z1437,Z2488,Z3924⟩,⟨Z595,Z1825,(R u56 Z2764 56),Z4019⟩,⟨(R u85 (R u65 Z843 65) 85),(R u56 Z2025 56),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u65 Z68 65),(R u31 (R u7 Z1149 7) 31),(R Z2378 u106 106),Z3644⟩,⟨(R u71 Z366 71),Z1606,Z2560,Z3952⟩,⟨Z696,Z1869,(R u56 Z2808 56),(R Z4070 u106 106)⟩,⟨Z897,(R u57 Z2083 57),(R (R Z3261 u95 95) u125 125),Z897⟩⟩,⟨⟨Z161,Z1213,Z2409,Z3743⟩,⟨Z478,(R u101 (R u65 Z1703 65) 101),Z2613,(R Z3973 u14 14)⟩,⟨Z764,(R u101 Z1899 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4102⟩,⟨Z924,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323,Z924⟩⟩,⟨⟨Z284,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨Z526,Z1757,(R (R Z2698 u120 120) u124 124),Z3994⟩,⟨Z795,(R u101 Z1938 101),(R u121 Z3037 121),Z4121⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R (R Z2275 u106 106) u124 124),Z3424,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1105 85),(R Z2351 u14 14),Z3603⟩,⟨(R u71 Z328 71),(R (R Z1445 u91 91) u124 124),(R u57 Z2499 57),Z3936⟩,⟨(R u93 (R u77 Z628 77) 93),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2778 u22 22),Z4024⟩,⟨Z866,(R u56 Z2031 56),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4153⟩⟩,⟨⟨Z87,(R u85 (R u71 Z1171 71) 85),Z2383,Z3661⟩,⟨Z387,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3958⟩,⟨(R u31 (R u7 Z713 7) 31),(R u37 Z1876 37),(R u56 Z2815 56),Z4074⟩,⟨Z903,(R u121 Z2109 121),Z3300,Z903⟩⟩,⟨⟨Z178,Z1225,Z2418,Z3753⟩,⟨(R Z490 u106 106),Z1724,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3979 u14 14)⟩,⟨Z776,(R u37 Z1906 37),(R u57 Z2923 57),Z4106⟩,⟨(R Z940 u3 3),Z2217,Z3328,(R Z940 u3 3)⟩⟩,⟨⟨Z289,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2465,Z3869⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1765,(R u37 Z2706 37),(R Z4002 u22 22)⟩,⟨Z799,Z1957,(R u57 Z3110 57),Z4129⟩,⟨Z1014,(R u37 Z2287 37),Z3469,Z1014⟩⟩⟩,⟨⟨⟨Z35,Z1114,Z2359,Z3610⟩,⟨Z334,(R (R (R Z1525 u14 14) u22 22) u29 29),(R u121 Z2519 121),(R Z3941 u22 22)⟩,⟨(R u93 (R u77 Z637 77) 93),Z1855,Z2796,Z4028⟩,⟨Z879,(R Z2060 u120 120),(R u31 Z3226 31),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z1191 56),Z2389,Z3668⟩,⟨(R u77 (R u65 Z418 65) 77),(R (R Z1653 u94 94) u95 95),(R Z2589 u122 122),(R Z3962 u14 14)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850,Z4083⟩,⟨Z907,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3315 u120 120) u124 124),Z907⟩⟩,⟨⟨Z182,(R u57 Z1244 57),Z2432,Z3769⟩,⟨(R u27 Z496 27),Z1729,Z2644,Z3986⟩,⟨(R Z780 u14 14),(R u37 Z1911 37),(R u57 Z2927 57),Z4113⟩,⟨(R Z969 u91 91),Z2221,Z3359,(R Z969 u91 91)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1340 u94 94) u122 122),Z2477,(R Z3902 u22 22)⟩,⟨Z573,(R (R Z1791 u3 3) u33 33),(R u101 Z2729 101),(R Z4007 u22 22)⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R Z3129 u29 29),(R Z4133 u106 106)⟩,⟨Z1019,(R u101 Z2307 101),Z3475,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u93 (R u85 Z1054 85) 93),Z2330,Z3506⟩,⟨(R u7 Z316 7),Z1431,Z2485,Z3919⟩,⟨Z588,Z1818,(R u56 Z2754 56),(R Z4012 u22 22)⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4140⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1139 7),Z2375,Z3633⟩,⟨(R u7 Z343 7),(R u31 (R u27 Z1571 27) 31),Z2541,Z3949⟩,⟨(R u77 Z682 77),Z1866,(R Z2802 u120 120),Z4067⟩,⟨(R Z889 u22 22),(R u57 Z2074 57),(R Z3258 u125 125),(R Z889 u22 22)⟩⟩,⟨⟨Z158,(R Z1203 u22 22),Z2404,Z3696⟩,⟨Z469,(R Z1658 u94 94),Z2594,(R Z3970 u14 14)⟩,⟨(R u77 (R u71 Z746 71) 77),(R u101 Z1895 101),(R u56 Z2869 56),Z4092⟩,⟨Z917,Z2185,Z3320,Z917⟩⟩,⟨⟨Z187,Z1293,Z2444,Z3820⟩,⟨(R u27 Z512 27),Z1750,Z2683,Z3991⟩,⟨Z788,(R u101 Z1935 101),(R u121 Z2942 121),Z4118⟩,⟨Z982,Z2267,Z3386,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u93 (R u85 Z1067 85) 93),Z2341,Z3599⟩,⟨(R u71 Z321 71),(R (R Z1442 u91 91) u124 124),(R u57 Z2490 57),Z3926⟩,⟨Z596,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2765 56),Z4021⟩,⟨(R u85 (R u65 Z849 65) 85),(R u56 Z2028 56),Z3198,Z4148⟩⟩,⟨⟨(R u65 Z69 65),(R u85 (R u71 Z1158 71) 85),(R Z2380 u106 106),Z3645⟩,⟨(R u71 Z368 71),(R u31 Z1608 31),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3953⟩,⟨(R Z704 u94 94),Z1870,(R u56 Z2810 56),Z4071⟩,⟨Z899,(R Z2086 u33 33),(R (R Z3263 u95 95) u125 125),Z899⟩⟩,⟨⟨(R Z162 u3 3),Z1219,Z2411,Z3746⟩,⟨Z480,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3974 u14 14)⟩,⟨Z765,(R u101 Z1901 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4103⟩,⟨(R u27 Z926 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3324,(R u27 Z926 27)⟩⟩,⟨⟨Z285,(R (R (R Z1313 u10 10) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R Z540 u91 91),(R Z1759 u106 106),(R (R Z2699 u120 120) u124 124),Z3997⟩,⟨Z796,(R u101 Z1939 101),(R u121 Z3039 121),Z4122⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z2278 37),Z3425,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),(R Z2353 u14 14),Z3604⟩,⟨(R u71 Z331 71),Z1513,(R u57 Z2503 57),Z3938⟩,⟨(R u77 Z629 77),Z1845,Z2784,(R Z4025 u106 106)⟩,⟨Z868,Z2033,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4156⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),Z2385,Z3663⟩,⟨(R u1 Z402 1),Z1650,Z2573,Z3959⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),Z2817,Z4077⟩,⟨Z904,(R Z2112 u106 106),Z3306,Z904⟩⟩,⟨⟨Z179,(R Z1231 u120 120),Z2420,Z3754⟩,⟨(R Z491 u106 106),Z1726,Z2641,(R Z3980 u22 22)⟩,⟨Z777,(R u37 Z1907 37),(R u57 Z2924 57),Z4107⟩,⟨Z947,Z2218,Z3351,Z947⟩⟩,⟨⟨Z290,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2469,Z3896⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1773,(R u37 Z2712 37),(R Z4004 u22 22)⟩,⟨Z800,Z1958,(R u57 Z3111 57),Z4130⟩,⟨Z1016,(R u37 Z2290 37),Z3470,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1118,Z2365,Z3611⟩,⟨(R u7 Z339 7),(R (R Z1526 u14 14) u22 22),(R u121 Z2523 121),Z3942⟩,⟨(R u93 (R u77 Z641 77) 93),Z1856,Z2797,Z4029⟩,⟨Z880,(R Z2061 u120 120),(R u31 Z3227 31),Z4167⟩⟩,⟨⟨Z141,Z1199,Z2392,Z3670⟩,⟨(R u65 Z422 65),(R (R Z1654 u94 94) u95 95),Z2590,(R Z3965 u14 14)⟩,⟨(R u77 (R u71 Z733 71) 77),(R u101 Z1889 101),(R Z2855 u120 120),Z4084⟩,⟨Z908,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3316 u120 120) u124 124),Z908⟩⟩,⟨⟨Z183,(R u57 Z1245 57),Z2434,Z3773⟩,⟨(R u27 Z499 27),Z1732,Z2645,Z3987⟩,⟨(R Z781 u14 14),(R u37 Z1913 37),(R u57 Z2928 57),(R Z4114 u106 106)⟩,⟨Z970,Z2222,Z3375,Z970⟩⟩,⟨⟨(R Z296 u69 69),(R u31 (R u27 Z1352 27) 31),Z2480,Z3904⟩,⟨Z575,Z1799,(R u101 Z2732 101),(R (R Z4008 u22 22) u106 106)⟩,⟨Z806,(R u37 (R u7 Z1974 7) 37),Z3158,(R Z4134 u106 106)⟩,⟨Z1020,(R u101 (R u77 Z2311 77) 101),Z3488,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u93 (R u85 Z1058 85) 93),Z2332,Z3545⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1432,Z2486,Z3920⟩,⟨Z593,Z1819,(R u56 Z2755 56),(R Z4015 u22 22)⟩,⟨(R (R Z833 u21 21) u145 145),Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4141⟩⟩,⟨⟨(R u65 Z65 65),(R u31 (R u7 Z1146 7) 31),(R Z2376 u106 106),Z3635⟩,⟨(R u7 Z344 7),(R u31 (R u27 Z1572 27) 31),Z2548,Z3950⟩,⟨(R u77 Z685 77),Z1867,Z2806,Z4068⟩,⟨Z892,(R u57 Z2076 57),(R (R Z3259 u95 95) u125 125),Z892⟩⟩,⟨⟨Z159,Z1209,Z2406,Z3701⟩,⟨Z472,(R u101 (R u65 Z1692 65) 101),Z2606,(R (R Z3971 u14 14) u106 106)⟩,⟨(R u71 Z749 71),(R u101 Z1896 101),(R u56 Z2875 56),Z4094⟩,⟨(R u27 Z919 27),Z2188,Z3321,(R u27 Z919 27)⟩⟩,⟨⟨Z190,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2450,Z3821⟩,⟨(R Z515 u3 3),Z1751,Z2689,Z3992⟩,⟨Z790,(R u101 Z1936 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4119⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z2272 u106 106) u124 124),Z3388,(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1072 u69 69) 85),Z2343,Z3601⟩,⟨(R u71 Z322 71),(R (R Z1443 u91 91) u124 124),(R u57 Z2493 57),Z3928⟩,⟨Z597,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2767 56),Z4022⟩,⟨(R u85 (R u65 Z856 65) 85),Z2029,(R (R Z3205 u122 122) u125 125),Z4151⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1161 71),(R Z2381 u106 106),Z3647⟩,⟨(R u71 Z370 71),(R u31 Z1609 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3954⟩,⟨Z705,(R u37 Z1873 37),(R u56 Z2811 56),Z4072⟩,⟨Z901,(R u121 Z2102 121),Z3293,Z901⟩⟩,⟨⟨(R Z163 u3 3),Z1220,Z2414,Z3750⟩,⟨Z483,Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3975 u14 14)⟩,⟨Z768,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4104⟩,⟨(R u27 Z932 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3325,(R u27 Z932 27)⟩⟩,⟨⟨Z287,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨Z546,(R Z1760 u106 106),Z2700,Z3998⟩,⟨Z797,(R u101 Z1940 101),(R (R Z3050 u91 91) u124 124),Z4123⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z2281 37),Z3427,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u85 Z1109 85),(R Z2354 u14 14),Z3608⟩,⟨(R u71 Z332 71),(R (R (R Z1521 u14 14) u22 22) u29 29),(R Z2511 u33 33),(R Z3939 u14 14)⟩,⟨(R u93 (R u77 Z631 77) 93),Z1848,Z2786,Z4026⟩,⟨Z873,Z2052,(R (R Z3210 u94 94) u122 122),Z4157⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1182,Z2386,Z3665⟩,⟨(R (R (R Z410 u10 10) u13 13) u137 137),Z1651,Z2579,(R Z3960 u14 14)⟩,⟨(R u31 (R u7 Z722 7) 31),(R u37 Z1880 37),Z2832,Z4078⟩,⟨Z905,Z2122,(R (R Z3311 u120 120) u124 124),Z905⟩⟩,⟨⟨Z180,(R Z1233 u120 120),Z2427,Z3756⟩,⟨(R Z492 u106 106),Z1727,Z2642,Z3981⟩,⟨Z778,(R u37 Z1908 37),(R u57 Z2925 57),Z4108⟩,⟨Z950,Z2219,Z3352,Z950⟩⟩,⟨⟨Z291,(R (R Z1338 u89 89) u122 122),Z2473,(R Z3898 u14 14)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1787 u3 3) u33 33),(R u37 Z2714 37),(R Z4005 u22 22)⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57),Z4131⟩,⟨Z1017,(R (R Z2299 u13 13) u173 173),Z3471,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1128 u94 94),Z2369,Z3612⟩,⟨(R u7 Z340 7),(R u31 (R u27 Z1558 27) 31),(R u121 Z2525 121),Z3945⟩,⟨(R u93 (R u77 Z644 77) 93),Z1858,Z2798,Z4032⟩,⟨Z884,Z2064,(R u31 Z3231 31),Z884⟩⟩,⟨⟨Z155,(R u56 Z1200 56),Z2394,Z3689⟩,⟨(R u77 (R u65 Z424 65) 77),(R (R Z1655 u94 94) u95 95),(R Z2591 u122 122),(R Z3967 u14 14)⟩,⟨(R u71 Z736 71),(R u101 Z1890 101),(R Z2856 u120 120),(R Z4086 u106 106)⟩,⟨Z909,(R (R (R Z2142 u10 10) u58 58) u170 170),Z3317,Z909⟩⟩,⟨⟨Z184,(R u57 (R u27 Z1250 27) 57),Z2435,Z3810⟩,⟨(R u27 Z503 27),(R Z1734 u33 33),Z2646,Z3988⟩,⟨(R Z782 u14 14),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4115 u106 106)⟩,⟨Z971,Z2254,Z3382,Z971⟩⟩,⟨⟨(R u7 Z305 7),(R u31 (R u27 Z1353 27) 31),Z2482,Z3910⟩,⟨Z578,Z1813,(R u101 (R u85 Z2736 85) 101),(R Z4009 u22 22)⟩,⟨Z808,(R u101 (R u71 Z1988 71) 101),Z3167,(R Z4135 u106 106)⟩,⟨Z1022,(R u101 (R u77 Z2317 77) 101),Z3491,Z1022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
