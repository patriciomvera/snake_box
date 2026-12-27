import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123157516910646) (lf 286725) (lf 286725)) (lf 819750800901554310) (lf 114912791199888) (lf 3293455)) (node (node (lf 1302673) (lf 16912449615) (lf 1302673) (lf 1302673)) (lf 105564995960976) (lf 1117015867454570648) (lf 3227973)) (node (lf 30238650343447) (lf 11585104749883086422042) (lf 7315693637) (lf 10470088732)) (node (lf 10671579287) (lf 1597507) (lf 1859763) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 136351925076026) (lf 2483134469) (lf 2483134469)) (lf 102816082665643) (lf 12544200349672429731908) (lf 3195163)) (node (node (lf 10805715081) (lf 17047404630) (lf 10805715081) (lf 10805715081)) (lf 12550824099) (lf 51133398294557) (lf 3359063)) (node (lf 10330573015638421454868) (lf 139101174472877) (lf 6912811049) (lf 1105992)) (node (lf 123708011454623) (lf 1026937276964839618) (lf 8389615723) (lf 647208))) (node (node (node (lf 1122439) (lf 1597519) (lf 1122439) (lf 1122439)) (lf 8707709976289488437388) (lf 103367511432038939215151126) (lf 3375405)) (node (lf 29138736029715) (lf 846776247694688404) (lf 139103053766813) (lf 3440993)) (node (lf 102814874558611) (lf 11732417495893935505438) (lf 8389501029) (lf 2080775)) (node (lf 12013854883) (lf 119860593524930) (lf 139104060407996) (lf 11543314476))) (node (node (node (lf 24740957921293) (lf 647240) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 66526426882073) (lf 3359035)) (node (lf 99516339626131) (lf 855785096552431766) (lf 12913153249393488019486) (lf 3449251)) (node (lf 8117414157133615939724) (lf 7084410014100092207262) (lf 893009) (lf 125354526933016)) (node (lf 88255274414891845003001860) (lf 8707854109071898083468) (lf 3416479) (lf 12080242740)))) (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 6107619411) (lf 3358995)) (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 6376087579) (lf 3195211)) (node (lf 47832447049751) (lf 855787295844155546) (lf 129757741859012) (lf 11543830572)) (node (lf 1318945) (lf 811075) (lf 8121147479) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 12885491776) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 12544200349672429617172) (lf 3391773)) (node (node (lf 14027202705) (lf 138553498501216) (lf 14027202705) (lf 14027202705)) (lf 1387137825643986964) (lf 68725987057741) (lf 3490139)) (node (lf 119307280507029) (lf 139100905971869) (lf 8120999977) (lf 14228185172)) (node (lf 8265006124671624741008) (lf 963883583311200390) (lf 8255135803) (lf 15033172008))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 118761685926038) (lf 3522861)) (node (lf 15944596496389) (lf 11437260579116744491030) (lf 139103322218701) (lf 3359083)) (node (lf 981886983952621714) (lf 140200686117051) (lf 68726792429613) (lf 94568200896536)) (node (lf 24741763391523) (lf 6241755205) (lf 17114710206) (lf 123156845821996))) (node (node (node (lf 9887797121270329483268) (lf 15301640264) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 66526426865689) (lf 3277119)) (node (lf 99516071190661) (lf 136902151184567) (lf 12986944728738332016672) (lf 3219847)) (node (lf 2214846487) (lf 1441187619047604256) (lf 1657385143260282928) (lf 17046896664)) (node (lf 99517413499013) (lf 1712335) (lf 3383707) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 14698586323) (lf 3227927)) (node (node (lf 1140957193) (lf 136353669906516) (lf 1140957193) (lf 1140957193)) (lf 3691405331) (lf 14832853147) (lf 3178833)) (node (lf 118209782145171) (lf 103916399665309) (lf 129757741613220) (lf 12214919222)) (node (lf 53328528777241) (lf 1859779) (lf 7986667575) (lf 11543085096))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 11068532859376786243596) (lf 990910679573217428) (lf 3359011)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 169328347742228) (lf 68725718556701) (lf 3211615)) (node (lf 1269787) (lf 1564735) (lf 598057) (lf 15033491552)) (node (lf 2886000675) (lf 5436416069) (lf 208915598884956) (lf 16912449576))) (node (node (node (lf 40134925950981) (lf 15302418532) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 1777753) (lf 3473717)) (node (lf 46730922074117) (lf 11437512784544503480342) (lf 121510330736797) (lf 3457393)) (node (lf 51129505521677) (lf 140200686117023) (lf 130307497500845) (lf 105563317338136)) (node (lf 29140078370853) (lf 7315496973) (lf 3227907) (lf 138550008840236))) (node (node (node (lf 95118293049477) (lf 2080840) (lf 95118293049477) (lf 95118293049477)) (lf 4362477613) (lf 123709622509781) (lf 3375425)) (node (lf 117110136348821) (lf 136902151184537) (lf 123709823778976) (lf 3441021)) (node (lf 4228112411) (lf 1441187619047604256) (lf 974899) (lf 100066027552796)) (node (lf 810742502000967812) (lf 6510223437) (lf 3178765) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 116560715481146) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 14698569875) (lf 3408153)) (node (node (lf 5436219409) (lf 125358687682646) (lf 5436219409) (lf 5436219409)) (lf 12148170899) (lf 53332555817045) (lf 3391829)) (node (lf 1253401) (lf 139100906021021) (lf 127008761233574) (lf 1597447)) (node (lf 53330676293657) (lf 97926681079912863791333380) (lf 2039992) (lf 12885426216))) (node (node (node (lf 73735) (lf 138551351017536) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 1761367) (lf 3424553)) (node (node (lf 10403111059) (lf 17047535718) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 139103322218715) (lf 3318163)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 1941613) (lf 16643981319)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 16980476124) (lf 102266124582956))) (node (node (node (lf 40134926082057) (lf 16912449603) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 48934106603545) (lf 3408183)) (node (lf 46732801187861) (lf 105015777091735) (lf 53332690034775) (lf 3252619)) (node (lf 86322065875085) (lf 140200551866543) (lf 140203773452463) (lf 10201194520)) (node (lf 29140078338053) (lf 15906480325) (lf 3318163) (lf 105565196386356))) (node (node (node (lf 385041) (lf 15033172047) (lf 385041) (lf 385041)) (lf 4362477585) (lf 136903762043033) (lf 3506497)) (node (lf 7822230218758660702340) (lf 34638576050203) (lf 15369789603) (lf 3383707)) (node (lf 6375858207) (lf 106115691389089) (lf 811091) (lf 13087506460)) (node (lf 56628540153895) (lf 6510223377) (lf 3162383) (lf 12214403126))))) (node (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (lf 1035923583015338118) (lf 5839167571) (lf 3326223)) (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 1794139) (lf 3342661)) (node (lf 47830836387863) (lf 105016045559963) (lf 59930162274341) (lf 327687)) (node (lf 12819095707) (lf 565315) (lf 1728691) (lf 117658213859356))) (node (node (node (lf 4630618117) (lf 138550948364346) (lf 4630618117) (lf 4630618117)) (lf 102815948431523) (lf 12544200349672429731860) (lf 3244315)) (node (node (lf 14026940553) (lf 125359358771296) (lf 14026940553) (lf 14026940553)) (lf 12550824083) (lf 68725718605853) (lf 3408215)) (node (lf 10330573011789929414664) (lf 139101174472861) (lf 991333) (lf 1105999)) (node (lf 123705863938193) (lf 954875284410613892) (lf 8389615707) (lf 1695784))) (node (node (node (lf 1237127) (lf 14227767363) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 103367511405016791359471638) (lf 3391789)) (node (lf 46730922074131) (lf 846777897163456660) (lf 123709890928845) (lf 3490145)) (node (lf 120407060603027) (lf 11732412989545260630046) (lf 8389501005) (lf 2080903)) (node (lf 15235113123) (lf 5436448837) (lf 2089198) (lf 11543371820))) (node (node (node (lf 24740957888517) (lf 14227767368) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622121) (lf 53332287332425) (lf 3391803)) (node (lf 117108525670547) (lf 855784546461073558) (lf 12913148743045081579550) (lf 3506553)) (node (lf 8117414155484147122316) (lf 9371810785588751483038) (lf 892977) (lf 126454038577176)) (node (lf 99517413499043) (lf 663631) (lf 3449251) (lf 116560312827956)))) (node (node (node (node (lf 1335429) (lf 17047142454) (lf 1335429) (lf 1335429)) (lf 2751766537) (lf 6107586579) (lf 3424531)) (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 8255135771) (lf 3244363)) (node (lf 84023517438318590189256710) (lf 846779546229620890) (lf 129757741858980) (lf 12080021511)) (node (lf 35736342749209) (lf 1614019) (lf 8121147447) (lf 136349911810076))) (node (node (node (lf 10000375941) (lf 13893107776) (lf 10000375941) (lf 10000375941)) (lf 59926672416811) (lf 119311307530437) (lf 3440925)) (node (node (lf 7674638256168252833928) (lf 17047486560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169328347856932) (lf 68725987057693) (lf 3178845)) (node (lf 119309428007061) (lf 139100905906333) (lf 6778593321) (lf 14362001415)) (node (lf 1335331) (lf 1035941177349128326) (lf 2072701) (lf 15301640232))) (node (node (node (lf 13745036271621) (lf 15033172035) (lf 13745036271621) (lf 13745036271621)) (lf 4228243499) (lf 972895731106496662) (lf 3375413)) (node (lf 29139004497941) (lf 11437512784544503578662) (lf 123709890863261) (lf 3285391)) (node (lf 1286173) (lf 106115691372703) (lf 68726792233005) (lf 98966247473176)) (node (lf 29139809902627) (lf 7315497029) (lf 3162371) (lf 125355869110316))) (node (node (node (lf 9887797121271134789636) (lf 15435874376) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941055115281) (lf 53332287234073) (lf 3309887)) (node (lf 117110136316053) (lf 136901614297241) (lf 12986944727638820388896) (lf 3375485)) (node (lf 4228128799) (lf 175926223028272) (lf 1007735) (lf 10469310492)) (node (lf 125906229502117) (lf 1695943) (lf 3178761) (lf 136351522422836)))) (node (node (node (node (lf 1335443) (lf 12482838586) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 14295916691) (lf 3277079)) (node (node (lf 3288473613) (lf 138552693194836) (lf 3288473613) (lf 3288473613)) (lf 12282405043) (lf 14698569883) (lf 3211601)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 1892455) (lf 12482723847)) (node (lf 35736342732817) (lf 1613893) (lf 2039929) (lf 12080021544))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 97318390292621) (lf 972894631594852500) (lf 3391779)) (node (node (lf 82814444134824463330082835) (lf 17047519332) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716973740181) (lf 68725718491165) (lf 3244383)) (node (lf 32437673631771) (lf 35738356244535) (lf 7315742763) (lf 15301640199)) (node (lf 6644097059) (lf 44535120437257) (lf 1711436586065690716) (lf 2080808))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 53332287348821) (lf 3506485)) (node (lf 46732801155093) (lf 105015777091763) (lf 139103053717661) (lf 3482023)) (node (lf 10477894764999764770828) (lf 105015911309487) (lf 139104127393965) (lf 10201096216)) (node (lf 24741763391493) (lf 14027432133) (lf 3252619) (lf 17047060524))) (node (node (node (lf 112711552966797) (lf 14227767375) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 136903762043093) (lf 3408193)) (node (lf 117110136283269) (lf 864792845495992472) (lf 6913040483) (lf 3473789)) (node (lf 6375596059) (lf 175926222913568) (lf 1007715) (lf 102265050841116)) (node (lf 1368103) (lf 6510223433) (lf 3195149) (lf 105565330604086)))) (node (node (node (node (lf 872488965) (lf 117660227125306) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 3424537)) (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550856883) (lf 68725987057755) (lf 3424597)) (node (lf 18143619768341) (lf 106115557138605) (lf 843877) (lf 1105987)) (node (lf 53330676293649) (lf 125908377247941) (lf 16711876792) (lf 548904))) (node (node (node (lf 188423) (lf 17047224384) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 65427317907479) (lf 3195179)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 846777897163571364) (lf 123709890977949) (lf 3342687)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 8389501035) (lf 16644104312)) (node (lf 11476967587) (lf 1679555) (lf 16980476092) (lf 105564659515436))) (node (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 66526963769431) (lf 3424567)) (node (lf 46732801122309) (lf 855785096552530086) (lf 53332690001951) (lf 3375481)) (node (lf 88521223348365) (lf 140200551866527) (lf 131407076245678) (lf 116558433779736)) (node (lf 55528894341157) (lf 13758931085) (lf 3326211) (lf 12080144436))) (node (node (node (lf 253959) (lf 15301640271) (lf 253959) (lf 253959)) (lf 106114751783085) (lf 136904298930389) (lf 3522881)) (node (lf 1237015) (lf 11584834533905444192282) (lf 15504007331) (lf 10200743943)) (node (lf 10805829787) (lf 869299194305118384) (lf 679987) (lf 10469572636)) (node (lf 127005338427555) (lf 101553310987325458780586000) (lf 3211535) (lf 12214460470))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035927981531652230) (lf 6107603027) (lf 3457297)) (node (node (lf 1302663) (lf 2080847) (lf 1302663) (lf 1302663)) (lf 3691421747) (lf 6376104027) (lf 3211591)) (node (lf 47832447000599) (lf 855787295844221098) (lf 130307497681093) (lf 1105960)) (node (lf 12819095703) (lf 581699) (lf 15168323762) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 17047175226) (lf 4630814725) (lf 4630814725)) (lf 95669055742114) (lf 12544182333624451366932) (lf 3277083)) (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 6863008549520194945170) (lf 68725987057749) (lf 3490135)) (node (lf 10330573015638421454856) (lf 103915996946589) (lf 827465) (lf 1695879)) (node (lf 123708011454621) (lf 1026932878448541828) (lf 8389615675) (lf 14227767336))) (node (node (node (lf 1368199) (lf 14228676692) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 119311441748167) (lf 3440941)) (node (lf 29139004465171) (lf 1499191) (lf 139103322218709) (lf 3514795)) (node (lf 120409073885339) (lf 106115691405487) (lf 8389500973) (lf 85772107743256)) (node (lf 8338730055520019054755) (lf 7315529805) (lf 17114710206) (lf 116559775957036))) (node (node (node (lf 42334217805837) (lf 14362001480) (lf 42334217805837) (lf 42334217805837)) (lf 3288719401) (lf 53332287332377) (lf 3211583)) (node (lf 117110136283283) (lf 101717107974297) (lf 1843297) (lf 3539321)) (node (lf 8117414157133615890572) (lf 1581121) (lf 7315529777) (lf 136349643374616)) (node (lf 125905692565667) (lf 647239) (lf 3514795) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 105565599039546) (lf 1597573) (lf 1597573)) (lf 3288670217) (lf 102157552558725185994768402) (lf 3490067)) (node (node (lf 927837191354318982) (lf 125358553464916) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3260747)) (node (lf 84023517546408279781031942) (lf 139101174472891) (lf 125909249589412) (lf 12080701492)) (node (lf 53330676293663) (lf 1630403) (lf 7986798679) (lf 138548935098396))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 11068532859376786292772) (lf 121510599237829) (lf 3522845)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 169328347856916) (lf 68725718556749) (lf 3277149)) (node (lf 7969822190145161576596) (lf 7084401006900703232156) (lf 991305) (lf 14362402902)) (node (lf 2885984291) (lf 5436416071) (lf 1711436586065690716) (lf 15435874344))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 118761685827734) (lf 3391797)) (node (lf 46731190542357) (lf 11437512784544503578646) (lf 139103322218653) (lf 3408241)) (node (lf 18143888236557) (lf 140200686117047) (lf 139104127590605) (lf 100065759117336)) (node (lf 29140078338083) (lf 5167947789) (lf 3187075) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 16643981384) (lf 95118293082253) (lf 95118293082253)) (lf 3288703017) (lf 66526963769369) (lf 3326271)) (node (lf 99516339626117) (lf 136902151184565) (lf 123709823844560) (lf 3391869)) (node (lf 6375612447) (lf 175926223028256) (lf 974947) (lf 94568469331996)) (node (lf 125905692565637) (lf 1958095) (lf 3227913) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 12482895930) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 14698602707) (lf 3293463)) (node (node (lf 5435957261) (lf 17047388244) (lf 5435957261) (lf 5435957261)) (lf 12550840499) (lf 120960977617050) (lf 3227987)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 130857387704518) (lf 12483354682)) (node (lf 53330676293661) (lf 55531042054213) (lf 206716307161176) (lf 12214255656))) (node (node (node (lf 7231862348606289805445) (lf 126456722931776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125925) (lf 990909030104334484) (lf 3178789)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 103915996995733) (lf 105181121531399715726917660) (lf 3277151)) (node (lf 32437539397651) (lf 35738356244527) (lf 7181459499) (lf 15301927012)) (node (lf 6644129827) (lf 745549) (lf 208915598770268) (lf 98967589650476))) (node (node (node (lf 40133852274697) (lf 16643981379) (lf 40133852274697) (lf 40133852274697)) (lf 12819226795) (lf 48934106603593) (lf 3522869)) (node (lf 29139004465157) (lf 101717107957927) (lf 139103053652125) (lf 3359091)) (node (lf 10478164982626875818004) (lf 105015911309471) (lf 138554371768524) (lf 13087473688)) (node (lf 29139809902597) (lf 15906513101) (lf 3260675) (lf 100067638165556))) (node (node (node (lf 139271) (lf 14228774996) (lf 139271) (lf 139271)) (lf 4362477609) (lf 136904298930391) (lf 3440961)) (node (lf 6641530511650192507012) (lf 1116998273120780440) (lf 7181459491) (lf 3506557)) (node (lf 4228112407) (lf 106115691421881) (lf 1007699) (lf 105563585773596)) (node (lf 30239321546787) (lf 53331750363153) (lf 3244301) (lf 12214362166)))) (node (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 1744981) (lf 3490073)) (node (node (lf 10805715085) (lf 136353804124246) (lf 10805715085) (lf 10805715085)) (lf 12282388643) (lf 53332555816989) (lf 3490133)) (node (lf 48929945346069) (lf 106115557138589) (lf 843849) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 125907840311429) (lf 16711876792) (lf 1597480))) (node (node (node (lf 319495) (lf 589891) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 103367511432038939215151174) (lf 3260715)) (node (node (lf 7748434236364146507923) (lf 17047683192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571348) (lf 139103053766869) (lf 3375457)) (node (lf 102815008792731) (lf 34638576148527) (lf 68726792478821) (lf 16912449543)) (node (lf 12013838499) (lf 1794253) (lf 16980345020) (lf 11543273516))) (node (node (node (lf 79174032212100) (lf 2080835) (lf 79174032212100) (lf 79174032212100)) (lf 16040583343) (lf 53332287348761) (lf 3506487)) (node (lf 99516071190675) (lf 855785096552530070) (lf 105784551419033653416149022) (lf 3408249)) (node (lf 121506572181645) (lf 140200551833775) (lf 139654017433774) (lf 117657945423896)) (node (lf 55528894275589) (lf 15906611405) (lf 3350935) (lf 13087703092))) (node (node (node (lf 385031) (lf 16643981391) (lf 385031) (lf 385031)) (lf 106114751766673) (lf 136903762026649) (lf 3547567)) (node (lf 17044108140563) (lf 11585104751532957909034) (lf 1035953273856082082) (lf 10201653272)) (node (lf 10805829783) (lf 869299194305118368) (lf 13651140118577370775602) (lf 10469629980)) (node (lf 127005875298467) (lf 123709085556881) (lf 3244303) (lf 116560447045686))))) (node (node (node (node (node (lf 1106053) (lf 136351656640566) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 5704933395) (lf 3490065)) (node (node (lf 1433735) (lf 2080975) (lf 1433735) (lf 1433735)) (lf 3959857203) (lf 6241869851) (lf 3162443)) (node (lf 47832446984211) (lf 855787295844221082) (lf 125909316706469) (lf 11543085063)) (node (lf 855771900802187414) (lf 680003) (lf 8121147495) (lf 125354795368476))) (node (node (node (lf 78582687194285503361908741) (lf 13087801408) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102266259726498) (lf 12544200348022960848916) (lf 3326235)) (node (node (lf 14027071633) (lf 136354475212896) (lf 14027071633) (lf 14027071633)) (lf 1482805) (lf 53332555767837) (lf 3539287)) (node (lf 10330573015638421438472) (lf 139100905971885) (lf 827433) (lf 14227767303)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 8255266875) (lf 14362001448))) (node (node (node (lf 1630343) (lf 14362001475) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 118761685926086) (lf 3457325)) (node (lf 46732801122323) (lf 34638307581975) (lf 123709890928797) (lf 3539297)) (node (lf 981871590655615122) (lf 106115691405471) (lf 68726792429645) (lf 10200875032)) (node (lf 1351717) (lf 5436448781) (lf 2089150) (lf 117659287601196))) (node (node (node (lf 9887797112474236461060) (lf 15033172040) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362477615) (lf 48933972287513) (lf 3244351)) (node (lf 99516339658901) (lf 136901614297269) (lf 12986944728738600517664) (lf 3187075)) (node (lf 1302559) (lf 35738356162593) (lf 663601) (lf 138548666662936)) (node (lf 125906229436579) (lf 778319) (lf 3547567) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 14430150867) (lf 3162391)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 14832853203) (lf 3342667)) (node (lf 100615582834835) (lf 103916399665325) (lf 1062975421309026468) (lf 12214255623)) (node (lf 35736342732825) (lf 1728707) (lf 7986798647) (lf 17046929436))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 11068532859376786292748) (lf 990910679573217476) (lf 3178785)) (node (node (lf 1812111379) (lf 136354743648356) (lf 1812111379) (lf 1812111379)) (lf 1387137825643986964) (lf 51132995575837) (lf 3162463)) (node (lf 7969822186296669536392) (lf 9298023808194401632412) (lf 991273) (lf 15033171975)) (node (lf 6644080675) (lf 4899528713) (lf 208915598884972) (lf 16643981352))) (node (node (node (lf 40133852209157) (lf 15301640259) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 118211594469526) (lf 3424565)) (node (lf 29138736029701) (lf 11437512780695877238806) (lf 139103053717709) (lf 3441009)) (node (lf 51129237069837) (lf 140200686117039) (lf 139104127590573) (lf 102264782405656)) (node (lf 55528894275619) (lf 7315628109) (lf 3195139) (lf 136350985551916))) (node (node (node (lf 112710479126669) (lf 16912449608) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 66526426767385) (lf 3350935)) (node (lf 117108525670533) (lf 136901614280857) (lf 123709823844512) (lf 3416479)) (node (lf 2080595991) (lf 1441187619047604256) (lf 974931) (lf 98966515908636)) (node (lf 125906229436549) (lf 1712209) (lf 3326217) (lf 17047126068)))) (node (node (node (node (lf 1597603) (lf 13893058618) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 14430134419) (lf 3375385)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 12148170915) (lf 1810525) (lf 3375445)) (node (lf 7896026202252887867526) (lf 139100906021037) (lf 130857387704486) (lf 12886007872)) (node (lf 35736342700049) (lf 46734143692805) (lf 2040024) (lf 12482723880))) (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 130303739125901) (lf 990910679573102740) (lf 3227941)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 123709890978005) (lf 3293535)) (node (lf 50031738724379) (lf 35738356244511) (lf 109412288176133265261609002) (lf 15436144742)) (node (lf 87650737709102135901454371) (lf 876635) (lf 139104127525053) (lf 100067101294636))) (node (node (node (lf 40134926016521) (lf 16644595832) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 66526426882133) (lf 3359031)) (node (lf 46731190509573) (lf 105015777091751) (lf 8265136760400524181660) (lf 3539315)) (node (lf 10478164982626875768844) (lf 140200551866551) (lf 1957999) (lf 10201137176)) (node (lf 55528894308389) (lf 14832738501) (lf 3285391) (lf 102266661453876))) (node (node (node (lf 253969) (lf 14362001487) (lf 253969) (lf 253969)) (lf 3288670225) (lf 123709622509721) (lf 3473729)) (node (lf 7822122132367603810436) (lf 1531963) (lf 15504023779) (lf 3539325)) (node (lf 6375596055) (lf 106115691389105) (lf 1007667) (lf 10469531676)) (node (lf 30239724216359) (lf 5436416017) (lf 3326221) (lf 13087719478)))) (node (node (node (node (lf 4630585349) (lf 125356808634426) (lf 4630585349) (lf 4630585349)) (lf 96218878664867) (lf 51133264076821) (lf 3522841)) (node (node (lf 14026940557) (lf 138552827412566) (lf 14026940557) (lf 14026940557)) (lf 12282388627) (lf 68725718605909) (lf 3539285)) (node (lf 10330320810210796666888) (lf 139101174472885) (lf 843817) (lf 589831)) (node (lf 123705863954589) (lf 125908377182341) (lf 16711876792) (lf 589864))) (node (node (node (lf 581639) (lf 1597512) (lf 581639) (lf 581639)) (lf 8707709974640019669132) (lf 103366625961301253300994070) (lf 3309867)) (node (node (lf 1220629) (lf 17047715964) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 121510733455517) (lf 3408225)) (node (lf 120407194837147) (lf 34638576148511) (lf 68726792478765) (lf 16912539772)) (node (lf 11476983971) (lf 1794243) (lf 139104060407996) (lf 13087637548))) (node (node (node (lf 1155085) (lf 2080963) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 66526426882121) (lf 3522871)) (node (lf 117108257235091) (lf 828762948696850582) (lf 12913153249393756454942) (lf 3424633)) (node (lf 8117414157133615939732) (lf 140200551833759) (lf 7449747505) (lf 123155503644696)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 3391749) (lf 12080185396))) (node (node (node (lf 9961593105864873607174) (lf 16644694136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105564995961004) (lf 136904298930329) (lf 3178821)) (node (lf 30238247673875) (lf 11585104751532957909018) (lf 1876069) (lf 10469212167)) (node (lf 12819112095) (lf 869298094524989600) (lf 1859795) (lf 13892812828)) (node (lf 127005875364007) (lf 123159329751244) (lf 3260687) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a460c27106d5 0x110a24ec49d09b2 0x13662c8810508ba 0x230e0d1819f0119) (w 0x1b74462c6ef0c99 0x232632b82cc918f 0x232e37686ef0db9 0x193a466c5a50b5d)) (q (w 0x1b6434545e38bc6 0x233e00283b90ba2 0x20e040808306c1 0x234625c84c90781) (w 0xb32469c6ef0d31 0x19ea46ac44f01f6 0xa1415648d78bce 0x236e14382aa91b3))) (q (q (w 0x142e8c5d30ba1 0x173c37485fa8ba7 0x4cc46ec00500fe 0x1b8433a48df826a) (w 0x195a471c6df11c3 0x239e33888e58df2 0x166a474c2e70b31 0x1bbc37648eb88fa)) (q (w 0x16c4477c67311db 0x23bc1b648f186da 0x23c60cc88f091e7 0x90411e81bb044d) (w 0x108c2018864847b 0xab247ac45108ea 0x179434e48f7850e 0x1a762f186f08bcb)))) (q (q (q (w 0x1b9247cc47910c9 0x74415548fb8bce 0x23fe25584e691fb 0x177603f85dd0c05) (w 0x17aa301c0f10581 0x1fc02d85f90dce 0x240636a857c8bd7 0x10c2481c4b10b61)) (q (w 0x194a06fc0df0826 0x1be437549058bca 0x15f42d886d5120f 0xd361a685c68dab) (w 0x1934484c6ef0c31 0x243620784469217 0x2192487c5e70ca9 0x12ec1e0491188c2))) (q (q (w 0x10442c249138996 0x196e370865a922b 0x44a48bc18f06e5 0x1b7a48cc1810172) (w 0xa4c16e46df8dc2 0x247609882fe9237 0x247e253819509cd 0xaf232fc5e70cbd)) (q (w 0xdca490c29901ca 0x1bbc35f49238ce6 0x249e27386ed124b 0x1b0a475c2ef11d5) (w 0x24a633c86c38d8a 0x171a495c8ef06e5 0x134c2de492d8662 0x24c62638430925f))))) (q (q (q (q (w 0x1432499c4f90b09 0x45249ac57f0856 0x24de16d82df030a 0xee42fd86e90d11) (w 0x1be430b493980fe 0x24ee09086578cae 0x143249ec4730b35 0x1b9c307493f89f2)) (q (w 0x20bc18f87e48c1f 0xc7c2de49418b7a 0x1894365863c9287 0x204438a80188c7b) (w 0x204622b85948e2b 0x1702422c8450031 0x1ba431d49458a9e 0x251e46286728c77))) (q (q (w 0x16ea4a4c3690552 0x249434c494b8a9e 0x25363708644924b 0x253e14c80dd0579) (w 0x190a4a6c94d0c9d 0x1ba431046438dde 0x178435f84ea8c43 0x254e201842492a3)) (q (w 0xc842dd495588ae 0x176430a49578a9e 0x18561a485c68bb3 0x191a4acc2970575) (w 0x179c31646478da6 0x256e36286f48c5b 0xb2a1a3c3470119 0x15d42d8495d850a)))) (q (q (q (w 0x25862d285b092bf 0x178449149638962 0x248e158864d8c9a 0xaea4b2c54f0e91) (w 0xf5c2dc4967864e 0x13dc286496987b2 0x25b64a382b092d7 0x259a314c6ef0c51)) (q (w 0x78c160496783c6 0x25c627b850892df 0x2324b9c3210b79 0xd44046425584aa) (w 0x25de1be8975869e 0x16524bcc58b0b29 0xc8c2de445b88b6 0x19ec47d859492f7))) (q (q (w 0x16f247dc3730cf7 0x25fe266897d8652 0x16f24c0c4cd0b79 0x261626989838632) (w 0x22f24c3c4970b79 0x5fc12a49898b8e 0x5ec12ac3070616 0xd161a2834682f7)) (q (w 0xc2a1a3c5710b29 0x1b742ca498b8446 0x171c41d498d8bc2 0x26462b78594931f) (w 0xd6e1ac835b0119 0x10924c9c58b11f5 0x19cc2b785e10d32 0xc122f0c37311f6)))))) (q (q (q (q (q (w 0xc3c183435386a6 0x1a2634483b8932b 0xd4a4cbc4f90a15 0xd5418343538442) (w 0xd4c046813d827a 0xd562bb85b086a7 0x1a6a4ccc2230609 0x266e378869b8dc2)) (q (w 0x119c156857b0849 0x100c220499d81a6 0x268637086f0933f 0x17362e686870771) (w 0x1dea343c9070cc1 0x250c3ba49078a5a 0x269620884349347 0x19a2465c8cb0b5d))) (q (q (w 0xd0c4d3c5ff0d96 0x1be435049a980fe 0x26ae06982b08d43 0x26b6262847b086d) (w 0x16ba4d2c4bd1349 0x16ba4d7c1991256 0xf416749b18ae6 0x23bc1b549b38076)) (q (w 0x169419989b58b5e 0x231e46382ac936f 0x26e62c781f90595 0x165a4ddc28711f9) (w 0x238430d49bd88f2 0x26fe362861c91c3 0x1a324e0c0730481 0x16522ebc3b90bae)))) (q (q (q (w 0x34c212468d918e 0x270e02c8126918f 0x6444e149c588ce 0x271e23c859a9387) (w 0x254a4e4c3950851 0x9d41b949cb872a 0x272623189c8939b 0x242434c49cf894e)) (q (w 0x27460c7836c9213 0x13aa345c68b0771 0x24a427549d387e6 0x275e06689c293ab) (w 0xb021edc3db0a1d 0x1b8431c49d983d6 0x276e17685988c73 0x26e24eec073047d))) (q (q (w 0x232232dc6750cb6 0x17a62f48591020a 0x49a464c0f10579 0x17ec03f49df9216) (w 0x179e2f3861e8bf7 0x16ba30dc6e10c35 0x256c30e461f8a82 0x270e23589c292b7)) (q (w 0x9ee13e827b0119 0x278608285910599 0x108a4f1c4750b35 0x15ec21149e59336) (w 0x40407f88dc93cf 0x27ae14282aa93d3 0x27824f6c5750845 0xa341b489ef91ce))))) (q (q (q (q (w 0x129421149f18666 0x27d6069812693e7 0x16c24fbc5830581 0x1bb24fcc9f31336) (w 0x32c156498d931a 0x1b1432982ac93f7 0x23442de461d8c3a 0x1eca468c85f110e)) (q (w 0x187409349fd8a5e 0x49447083728c3b 0x246e173891a93ff 0x280614a830f0581) (w 0x280e23280d30c39 0x28164f088e706d9 0x16c21dcc68f0771 0x281e2d2868f8956))) (q (q (w 0xab4504c9050845 0x1bb64a886ec9417 0x1644405495187e6 0xb4c2e24a0d9142) (w 0x283e27d858485a7 0x116a2f6c6d90bd9 0x1b64340445b8b12 0x1b9c2e580048d03)) (q (w 0x284e07d84489423 0xd5250ac3570b8d 0x16c24c6c571131a 0x15ac327c64f1342) (w 0x26364c6868d055a 0x26862bd856f0d19 0x282a327c64f0559 0x1ea250bc5710ade)))) (q (q (q (w 0x100c2214a198a5e 0x16c42ba84209437 0x287e2a285b4943b 0x1002510c6a10db5) (w 0xd7c046440187d2 0x244c3b54a2386ba 0x7443d549138f3a 0x14bc3ca4a2583b6)) (q (w 0x28a62018422944f 0x28ae2c4858b0ffd 0x1f2a516c491060d 0x1b2c2ff4a2f83ae) (w 0xd044d3807e8bff 0xd12132c26504ee 0xf0213bc349110e 0x1e9a1a0c71d0e4a))) (q (q (w 0x36432743458a5e 0x193e2c58a268693 0xd4a0e0c1c10b09 0x1d1a1a9c3150536) (w 0x171c412471d8a5e 0x269e2e387688e4b 0xb8a4f2c9e50b61 0xab2171c043008a)) (q (w 0x195434c89e793ce 0x1b9436e867d0dde 0x142e886228cab 0x1be448045d18272) (w 0x24060a083068d33 0x77c2e586e70c69 0x1be433045cb800a 0x173e2e780048cc3))))))) (q (q (q (q (q (q (w 0xa2c14481d50ba5 0xd2625883489463 0x184c2ffc5ff00fd 0x100c08284409467) (w 0x28d64f685b08883 0x89248cc0431231 0x10c08b425784ae 0xeae1c683aa822f)) (q (w 0x13f21d4c38d0751 0xfb42ae44fd8722 0xe961c583a48abb 0x106a1d0c38b0741) (w 0x114100441b871e 0x156e1f6855a8403 0x812101c0450405 0x10c0894205808a))) (q (q (w 0x45602181148227 0x1721f4c3e907fd 0xe2c1d140418082 0xe8e14b896680bb) (w 0x42a1ffc3570b91 0xec086410b8076 0x13861f384e0821b 0xe9a1fdc3e307f5)) (q (w 0xe402d43a7807e 0x137e1f384de80b7 0x138a26ec3e709b9 0xe0c1cc44e387ce) (w 0x10361c3840c8733 0x2042489c7a31225 0x11a44fa48118b12 0x110622c844092cf)))) (q (q (q (w 0x5ea2f5c0390bd5 0x118c4eb408b8116 0x275e01d89e882f7 0x12132c27504c9) (w 0x175400245db8bb6 0x9e2ef8026800b 0x1fa2eac5fd00fd 0x180403f45df8bf2)) (q (w 0x17e6303809a80ff 0x2ca04dc6050135 0x182c05945fd8c1a 0x2ce30480b28c03) (w 0x6da302c633036d 0x1a5420641b78c62 0x1236354848c881b 0x15f229bc6c90a6d))) (q (q (w 0x1be4059457d8dae 0x6de37c81b68167 0x1b4229bc6f90a6d 0x1b4c04d46078da6) (w 0x182636286a48137 0x17f22fcc6c50bf1 0x1b1424645fd8d8a 0x182e3778662891b)) (q (w 0x1812013c6ef004d 0x1b8430046058dde 0x183633e86488c03 0x177a318c6e70d5d) (w 0x1ba42f945df8dce 0x173e37485ce8be7 0x1842319c6e90d11 0x1b6431b46118db2))))) (q (q (q (q (w 0x103636c840c8c6f 0x1ada002c6cb0009 0x1ae403f46498d72 0x17be33785ee80ff) (w 0x189a2fbc66f0bed 0x19bc33646278cde 0x176e33785da8cc7 0x621c8c3910031)) (q (w 0xeec00c438b8716 0xe3e1c780188777 0x621c0c3810031 0xefc00c438d871a) (w 0x19b638c8018877f 0x62337c8410031 0x1efc00c467d907e 0x1a563ce80188d13))) (q (q (w 0x62352c85f0031 0x1de400c46a990a2 0x1ade42980188d5f 0x6235cc8490031) (w 0x209c00c46c58fba 0x1b2e3fb80188d93 0x62368c8570031 0x216c00c46d38eaa)) (q (w 0x6642680188daf 0xf0200ac0150781 0x5c1e0400d801a 0xf941c283a6802f) (w 0xeae1f583aa874f 0xe021d4c3eb0751 0x11c1c643818e36 0xde01b866c871b)))) (q (q (q (w 0x19f21e0c7230cdd 0x1c2434443eb8e42 0x19be38286948cdb 0x1aa233ec7430d49) (w 0x1c0435746898e6a 0x1a9639b86b68d2b 0x2112354c72d0d71 0x1c3436246af8e52)) (q (w 0x1ae638b86c88d6f 0x1b42362c7110d95 0x1bf436946c98e76 0x1b4639f86d68d97) (w 0x110200cc7310031 0x21404544418b22 0x1a2c2a381de8117 0x151e50885d30c6a))) (q (q (w 0x1aba369c38b0869 0xa1416646d7802a 0x1dac0eb87868db3 0x1b9e2c184348dc3) (w 0xc12374c5410f55 0x174a377c29b06ae 0xd237cc2890516 0xefa11ac237046a)) (q (w 0x1d7237ec2a30542 0x1d5a22fc45f08de 0x196222fc45f1222 0xa1436c82ad118a) (w 0x6423686ca8e03 0x1b2c23086a88e13 0x1c5e2ee86ba8e1b 0x1c66133853b1271)))))) (q (q (q (q (q (w 0x212c43c872f11b9 0xb2c2b582fc8e47 0x1ca614681f70426 0x1cd60fa81c9041d) (w 0x17e239bc9431059 0x275a39fc06107ea 0x494064873f0e6a 0x218c44580591386)) (q (w 0x18e4444872908ea 0x27c447286610c36 0x9a433886750cf2 0x210c19989d1031e) (w 0x1cdc39fc45110e6 0x1ff43c087c50b2e 0x1d6c3d288931122 0x274a39bc8190fc6))) (q (q (w 0x18123aac4a7032a 0x72410a82cb0ada 0x1ca414689d703ea 0x20f443087c11026) (w 0x49c026805900a6 0x2394330861b0242 0xdb433886730cea 0x1de647081268c0b)) (q (w 0x204c134805906e6 0x181630283330f72 0x1d923cec0cd031e 0x1f763ce87bf8b2e) (w 0x169c21184af0771 0xbec17e848b0aea 0xa342ed89d70426 0x1eba245c0ff019a)))) (q (q (q (w 0x172257c7dd0b2e 0x143428583d987b2 0x1dea3fbc4f70fbb 0x20fe3b588278a62) (w 0xe0c4eb44af895e 0x129c275842907c6 0x13bc4534841819a 0x1efc422c4650b2e)) (q (w 0x165c40344af895e 0x122a257c737095e 0xf8c01d8841067a 0x129c214838309d6) (w 0xbb441d47bf819a 0x21264a187de9083 0x203441189430fad 0x22ec4a187ea909b))) (q (q (w 0x214e2cb8851906e 0x1d4242bc1f513ad 0x250c3dd485b9286 0x5c00a86c890bf) (w 0x27a64a187f29223 0x138a257c4af10a5 0x1acc27584e90932 0x4044eb85d307ea)) (q (w 0x49406180d10e6a 0x11d43c281990c0a 0x1b0c4f087290f06 0x2394330861b0c72) (w 0xdac33886750cf2 0x1dec146833300b2 0x1dcc37f877d0eee 0xfd613484510f3a))))) (q (q (q (q (w 0x1e2a359c19913e1 0x1cd622883f50f3a 0x27d641889430fcd 0x1b0421483b109d5) (w 0x270c30c861b11a6 0x64425380cd1052 0x250c1d887de946f 0x234c360842909d6)) (q (w 0x33409386190c36 0x2122360c191094e 0x28dc360884980b2 0x11444a0847513ea) (w 0x250649689e08d83 0x48c41d861711ca 0x414146882900b2 0x278449687ee93eb))) (q (q (w 0x185c2de88e5063e 0x2124082828d0246 0x33422886c113ea 0x20e44ed87ec8d83) (w 0x268c3b746c18d82 0x1e32424c84d0d82 0x1b06424884d0d82 0x2142424c1f710ad)) (q (w 0x214639b87350d82 0x15c03083f70bf1 0x1440e9802680af 0x9e06b8063072e) (w 0x174c2ea819300ad 0x42408381f5004e 0x1d742c882cd0596 0x1d5c3aa875f08ea)))) (q (q (q (w 0x1d6437d875308a2 0x1ca433c86c30ce6 0xdac33888e50cc2 0x9e199828d04d2) (w 0x1d2c3a2876510b6 0x1cdc42887670e9e 0x1643fc4051895e 0xdcc33a861b024e)) (q (w 0x3342288269031e 0x1d343b889e900af 0x1cdc02887d51012 0x11443ce4051895e) (w 0x1edc42f81078eda 0x1443e887b50e92 0x10a2028c4af0e6e 0x1ea425384eb0766))) (q (q (w 0x49c3d384750f3e 0x234c30d86c313c2 0x19cc33a867911ca 0xccc0c789d10ce2) (w 0x1d1c066828d08a2 0x4244a187988213 0x1e543b587b10f5e 0x12bc02887930f2e)) (q (w 0x5c36b40518e6e 0x64e19385bc8213 0xfde00b80150d29 0x12be00b80150e29) (w 0x1d2a2fcc1930fad 0x212416541938326 0x1cde134836a8daf 0xca43aac5310fbd)))))))) (q (q (q (q (q (q (q (w 0x3840a447598b7a 0x1e023afc16502c2 0xfd62cb83f50e7e 0xfd43e281070b2d) (w 0x1d140138596820f 0x9e08387490eb6 0x20643a787350b2d 0x9e3ac80270f72)) (q (w 0x19d430d89c50fbd 0x1dbc066818f13a2 0x9c2de83270fc6 0x17e401381930666) (w 0xfc449c4107804e 0xa6407082bc8327 0xfd619585bc87e3 0x41a2fcc0ed02c9))) (q (q (w 0xaea013c02707ea 0x21ba083c29703c6 0x2714437473f8a62 0x3344e886750c36) (w 0x9e013873e8eb3 0x19cc3b7c27506d5 0x364156879d918a 0xa143ad83f50e8a)) (q (w 0x18f410d47d78666 0xccc3ce463d8272 0x215e06982ac90a3 0x214442b89fb0f01) (w 0xfd614287d707ea 0x1cdc33988c511f9 0x23f43e247378e92 0xfd439b885110ae)))) (q (q (q (w 0x9921fac2850666 0x19cc1b683730676 0x215c3b988c5031e 0x1c4c14285bd0656) (w 0xcc43924713902a 0x2314339836b0e4b 0x1c4c3dc885704d2 0xa141fa88190e9e)) (q (w 0x1c4e3ce88f687eb 0x1d9c41180d30666 0x9e01383f51126 0xfd607680e10d91) (w 0x153c39bc527115d 0x22ec3f583270b82 0x2114302479d804e 0x1cd43c5818f019a))) (q (q (w 0x1fac3ce87cf12fa 0x9c3b288911176 0x181406987128c0b 0x22443b288210666) (w 0x14c43ab4027804e 0x5400686b88c0b 0x1b044294713802e 0x20b43ec85bd0652)) (q (w 0xc8c36085968e6b 0x1cd44a187e30b7a 0x1cd620384228d83 0x1e7641485251065) (w 0xb143ebc2f30b31 0x32c3c04845854e 0x214646282a912f6 0x13ba429c17b0f81))))) (q (q (q (q (w 0x214c3e4885b88ea 0x214e4f087c70eda 0x64423287bf0241 0x209c03080630f7f) (w 0x26fc325866101a6 0x8c432986c30bca 0x744136822d042a 0xa3442b86510c8e)) (q (w 0x1e1442d878290bf 0x1c8c47a84ee9347 0x53c0998135138a 0x21dc2454133829a) (w 0x13bc2288475108e 0x26cc07f81010e46 0x4cc17f856b0e02 0x217c4d1806100c6))) (q (q (w 0x9b4118822d042a 0x17944df80d30a72 0x278432886470ca6 0x2394330872903a2) (w 0x4ce14688570c96 0x53613580610461 0x23944df813310a5 0xa3442b864b0ca6)) (q (w 0x16e42de83230642 0x15ac46f82fe8267 0x18c10a89d70db2 0x1984118822d00c2) (w 0xaa432886470c96 0x9b40a7c28d0196 0x196432586610e52 0x74406588510552)))) (q (q (q (w 0x210c43987c50f02 0xc8c29c81330e4e 0x21142de85b90642 0x171c3e94133851a) (w 0x122e2e3878e84d7 0x211620380ff0165 0x211c43b872b11b9 0x482428c4ef08ea)) (q (w 0x100c082842302a2 0x2114391885108b2 0x122c03080630f7e 0x8c411682f9042a) (w 0xcfc198828d04da 0x7443308539067a 0x263c190832304d6 0x26fc2f286c30c8e))) (q (q (w 0x215c32586530ca2 0x16f4198828d01a6 0x102c05940618b72 0x85c1dc85d313ae) (w 0x19403182f9042a 0x17541468231045a 0x9b419f833d0bba 0x192c3288647029a)) (q (w 0x7443c080cb0552 0x20b44b987c50646 0x184393884310e6 0x4cc2de85b90a72) (w 0xa3401386050d82 0x2ce298886c80c3 0x25da099c00d1221 0x16e20a8c37f04fa)))))) (q (q (q (q (q (w 0x1984394814f0a72 0x7444dd864b11ca 0xc7c19187eb0f16 0x1ce442a826d0b7a) (w 0x25cc3e7876510fa 0xcc44c4414f906e 0x9c030814f04db 0x285c02686d680c3)) (q (w 0x6442538a030242 0x53442d881d08ca 0x16e419185390ee6 0x203c4f0881b0b7a) (w 0x26fc32588e5102a 0xabc32886470ca6 0x1ee40e8828501a6 0x34257414f92e6))) (q (q (w 0x2134392814e84fb 0x203441088190e9e 0x18ba013c02700c2 0x5b40ce84df0c62) (w 0x484220848500a6 0x26fc30484230246 0x116432c865d11a6 0x1cfa030c1050806)) (q (w 0xfbc2784027804e 0x1d34474874a829f 0x67628f876282db 0x1662154c5270ec1) (w 0xcf63a882f985d2 0x19cc1b58331134d 0x142a205c8db118a 0x102c0e381d112ca)))) (q (q (q (w 0xcf40ce827509ee 0x1d3c3a6816d0552 0x146412d855c82db 0xa4c15d419d8a2a) (w 0x13dc28542a985ce 0x3342538422867b 0x6e4101440b88ca 0x185a257c2df04b2)) (q (w 0x15c2cb46178d42 0xc9c19487b70ee2 0x1e1202bc7d50b7a 0x170a317c199031e) (w 0x2d408a46c18aae 0xb6c16f81850daf 0x15c47487548e4b 0x27a43ea405782da))) (q (q (w 0x1d2e02b88e90e53 0x1ca43a582f90fb1 0x272202bc02700ae 0x129c0bd861911a6) (w 0x744491417b819a 0x23da3a5c7b90e53 0x153c2dc47558c9a 0x219a3a5c7550e96)) (q (w 0x165c23a87638a62 0x8c1e680668f73 0x8c42f987bf918e 0x1f042fd840303a2) (w 0x14c438f886510c2 0x119c22c88648fb3 0x153c3dc87d98fb2 0xdac19a85b90a72))))) (q (q (q (q (w 0x23142f286470ce6 0x34c47b86530ca2 0x14c440947b984ea 0x65c0c787b9101f) (w 0x34c3a581990316 0x75c491474b84ea 0x1e1a3dcc755103e 0x149c45148158a4e)) (q (w 0x1f6440cc59708ea 0x16e429c88150656 0x19cc1b583350b7a 0x194446285e50c8e) (w 0x9d406988f70ca6 0x207c29288128fb3 0x65c0c787d91027 0x1d2c3dc81990316))) (q (q (w 0x48a3a5c27501a6 0x28ba3dcc03b0072 0x341fb47d983a2 0x20cc295882887ef) (w 0x1c4e4158712902b 0x20ae41482f90ff1 0x101c09a80fd0bf9 0x1a2c1dc85d30bba)) (q (w 0xa1c10a8213042e 0x14c441540fd81a6 0x9ea09ac16d0e96 0xba41bf837d0696) (w 0x19403180fc82db 0x194c0a68231045a 0x7444d586510c8e 0x9c09a805680c7)))) (q (q (q (w 0x196298886280af 0xaaa07ec00d0211 0x15c0324109928e 0x224040828080af) (w 0x8c402f80aa826b 0x9fc2b4820b07de 0x170c1ae8a230aae 0x49c02488bd0b8e)) (q (w 0x161420a889d08b2 0x1f3c39d887f09ee 0x19dc30386730c86 0x9d41b986750c36) (w 0x147c45a405f906e 0x21fc2a6813300be 0x63c06685b90a72 0xca43c58737106e))) (q (q (w 0xa4c2de831f064e 0x17e3b28891100e 0x53620284990845 0x82e403834d1179) (w 0x2314339826d06d5 0x82c41b827511ee 0x1d9444887eb01a6 0x9c02b882100be)) (q (w 0x17e143885680af 0x22fa105c34d117d 0x19cc1b583310b8e 0x20e413a88f7118a) (w 0x224c3f680d30416 0x23a440488230ece 0x9c02b88bb1012 0x15e191876a804f))))))) (q (q (q (q (q (q (w 0x6641b6892d0f65 0x34c47b88c50ce6 0x155c1d885688417 0x9c41b583310b8a) (w 0x16e429c854f0f22 0x10941ca87ab0f66 0x1e7c23a87a70806 0x119c10587a909de)) (q (w 0x181c32985e50f3e 0x23dc46286730ca2 0x82e06982f90f32 0x3400b80150cdd) (w 0x1e941058746842b 0x82c47487928417 0x7a4161420b8f2e 0x10a41d9879e84db))) (q (q (w 0x6442538a0309d6 0x1e9c42d87a908ca 0x23942f286c31282 0xab43b5864b0ca6) (w 0x34c3d985bd0646 0x1d1c3cc89430f26 0x1e941058795051a 0x1e8c10a427f8f2e)) (q (w 0xc7e1b287d6842b 0xa9c193832900a1 0x82c13f85bd063e 0x9e01387b10f5e) (w 0x1461c383890d31 0x82e20284850845 0x9fe0c581770241 0xc7e131833506d5)))) (q (q (q (w 0xd2e0c5833706d9 0xdfe1c383830849 0x255421183c90969 0x1aac35a84dd0806) (w 0xece10585df0bfe 0x12662eb86ad0969 0xf2621183c90849 0xf9c27444dd8c66)) (q (w 0xe442c245fd87c6 0xca43b646ab871e 0xe4092474b864e 0xf2424c40398076) (w 0x78c4e080168f47 0x20860ca836c8fdb 0x208e0298197024d 0x2212415c6f90d15))) (q (q (w 0x267a426c3310b8e 0x21d407e48518b12 0x214e0cc836c81fb 0x5c00680150da1) (w 0xcfc166485f9106 0x8bc0e98066867f 0xf241dc41d3845a 0x21d62ba85a70b52)) (q (w 0x1752441c4f90a1d 0x212416648b5832e 0x14bc01348498596 0x23d620a858491bf) (w 0x1e7a488c2710f21 0x237c01389418a5a 0x213c3998938804f 0x1ef449c487b90f6))))) (q (q (q (q (w 0x24e23e1c7c30e0e 0x108246fc7b906fe 0x1b124aac3870706 0x150c2d649658532) (w 0x3b400c4973895a 0xbfa4bbc78501c2 0x11bc431498982de 0x267e0cb8372931f)) (q (w 0x217449c49a384e6 0x40419f49a78e82 0x384357433f851a 0x5dc27349b381da) (w 0xbd4161416982d2 0x1e2407086a485eb 0x1bc434d84209377 0x232e46585949393))) (q (q (w 0x275e378869b0851 0x27a62d28275135d 0x66413a892b0b61 0x129447849f58b4a) (w 0x280e23289f291e3 0x28a24fac4a513e9 0x9d448b4a1788b2 0xb9c14982be922f)) (q (w 0x12944eb85ac9453 0x38416049d788ca 0x11644a94a2f864a 0x1dc407686c492a7) (w 0x1e2407689ba946f 0x7ac0f7866c9377 0xaf41618299052e 0xcf41ec850c9473)))) (q (q (q (w 0x1564100800b0372 0xf6627b85190a2a 0x5422acc6090cb9 0x27242d841518636) (w 0x27124e4c405093e 0xee251dc0cd031e 0x14cc09c86278c4e 0x2c451ec2fd05fe)) (q (w 0x24240914a3f85fe 0x11d42cb4a41884a 0x80612d82009487 0x27a2522c5190a2a) (w 0x1a7415549e98a82 0x15040eb8a478b5e 0x54617681509493 0x173a495c92b0b69))) (q (q (w 0xe2a525c28f0522 0x13ba14fc29d053e 0xc41d24a4d896e 0x12be257891a949f) (w 0x5c403485f30bf5 0x13ba034c15502ae 0x125c0a74a518312 0x2314469899c829f)) (q (w 0x29560df822494a7 0x15664f085590881 0x2662480c2a31201 0x77415749998542) (w 0x94e1298a5483bb 0x248c1b9801d0ef1 0x251c02f4779819e 0x23bc2d74a5586da)))))) (q (q (q (q (q (w 0x2966303867694af 0x63619d818d06d9 0x296e3f885a51011 0x10c24d2c39f1349) (w 0x205c13e4a5d8b06 0x205e177859884fb 0x192a52fc47b0b35 0x24240904a618d32)) (q (w 0x1c02531c18f0846 0x231442b4a6581a6 0x170c12e855a94cf 0xf642ae4a698b8e) (w 0x13dc28a851904b6 0x1576407879684b7 0x165a3cbc47b0b2d 0x261c50b480f88e6))) (q (q (w 0x29ae46b8372930f 0x16f2536c46309d5 0xfcc5364a6f87ba 0x29c64a382ac94db) (w 0x2122539c03300b9 0x270a53ac57b0ade 0x92c4d449c38196 0x64a081c10314ef)) (q (w 0x12f4218419387f2 0x29ee207842e94f3 0x15a253ec4030879 0x19a52cc37114b2) (w 0x142253fc5df0be2 0x24a42744a7394e6 0x29ae53586c69503 0x13a249dc93b0db1)))) (q (q (q (w 0x153402e4a8387e6 0x17627c850d0a16 0xaaa542c1c70581 0x2a1e3398577118a) (w 0x49247fc19111fd 0x16c2544c36d11c2 0x12944fc4927924e 0x28c415649f98806)) (q (w 0x16842d74a318562 0x99c38c89391517 0x2a2e29d8a8a951b 0x16c442b85751411) (w 0x279a504c0d306aa 0x1bdc378890f0d36 0x1662504c0d31412 0x3041564a8f85d6))) (q (q (w 0x17ec2ea85cf0df2 0xaac06786f89523 0x125c2184a938562 0x277c1584a95817e) (w 0xf3c24d868a93bf 0x16c254bc5b10b5e 0x12a45464a998b46 0x2a762bb85ae9537)) (q (w 0xc9407889f71261 0x30c06885ce93ef 0x2a860788930953f 0x139a221c57b0885) (w 0x664273c465094a 0xa5c14c87149547 0xab454a85b0954b 0x7dc0fa88dc952b))))) (q (q (q (q (w 0x18cc35884de91bb 0x2aa62288596954f 0x9e438cc5430e31 0x12944af8a029557) (w 0x28224afc8ed11a6 0xdca556c4a508ca 0x168c38c4aaf8332 0x16ba558c5b10b6a)) (q (w 0x2a6a559c5a10a7e 0x2a6e19d8ab10936 0x2ac620784730861 0x1252376c6ed0b69) (w 0x3141564ab5827e 0x2ade04b89a8818b 0xab255cc27906e5 0x19d446286df068e))) (q (q (w 0x2a7415543478ce6 0x2a6255dc1db0a92 0x14f42d74a998946 0xc94301453d8b42) (w 0xd0415286aa957b 0x3d255fc015001a 0x2afa560c015001a 0x11dc0894abf802e)) (q (w 0xe34354844f088e 0xd0400a8017071e 0x113e0f389588227 0x49a1edc3df07b5) (w 0x4ca1efc05908d6 0xfda23bc87f0a9a 0xa544ca43f78efe 0x364065875a8eff)))) (q (q (q (w 0x17943788a3481b3 0x16c23adc6530bc6 0x60408a4959894a 0x64c2af85368303) (w 0x173c35884e28abf 0x16cc09b87188b9f 0xb0a09bc27902aa 0x3941c545b3864a)) (q (w 0x1f1238cc431085e 0x1f1a4cac82d04e2 0xc1a561c82f04e2 0x1e1a562c2950626) (w 0x1722563c68901c2 0x2e40c04ac984ae 0x64425586ec8173 0x10c02282de8303))) (q (q (w 0x10c41eb83a49597 0x125c2da43a58866 0x23b450e4acd91da 0x6543764a1d91a6) (w 0x12ec24a46ed8956 0x2b4650a855c959f 0xfcc0c04ad38b4a 0x114170418188d6)) (q (w 0x3b456342e18086 0x5040b14ad58f0e 0x11c1d44ad7862a 0x67627b819c8753) (w 0xb6a49bcacb126d 0x3bc3644ad98536 0x157e2b2855e95b7 0x221c00b80150cf9))))))))) (q (q (q (q (q (q (q (q (w 0x1c0619987008acb 0x10256ec2ef057d 0x12c453140418142 0x278432f857c94c7) (w 0x221c006856495bf 0x1c40a0867c8acb 0x2b8618a816502be 0x2a921d5c0470755)) (q (w 0x21fc0994aa5852a 0x21fe07889b28267 0x2142040c0810115 0xa64517408b88ae) (w 0x2116148884488af 0x2722428c28713f5 0x22144d349b38b46 0x176005805c934f))) (q (q (w 0x1fb2229c45313f1 0xe1c53a47ed864a 0x237601e88dc9393 0xeca0c9c3e30325) (w 0xf8c2af43b387ce 0x27e613c8a8c8abf 0x298a422c0c31089 0x169409b49fb819a)) (q (w 0x28be25e85b8826f 0x1b42531c1450929 0xb3253ac1e303d2 0xff41f046578cae) (w 0x72c2e94a8d8aa2 0x12a42da4ae383aa 0x17fc309810c95cb 0x2ba60eb854695cf)))) (q (q (q (w 0x2592575c145060d 0x149c3ca4965852e 0x30c39a4aed9006 0x2bbe06984228e6b) (w 0xc540a286fd1315 0x251619589449317 0xab206ac0d50df1 0x2bc646288ed06aa)) (q (w 0x1ea43d884a700ad 0x16e42a7832c80af 0x15ac2d74af38b7a 0x29be53785ba95eb) (w 0x21a223cc4790751 0x2be62938af78a62 0x2bee3cf85250f55 0x146c3d64afd95f2))) (q (q (w 0x147c456451b8f56 0x5a28dc51b0a4e 0x78c55e48ad8aa2 0x2bfe2a98016957b) (w 0x2c4c58073002d 0xa144f04b018022 0x1f7c29887929607 0x2c1e13a87a8960b)) (q (w 0x8fa584c47d0b2d 0x20d20f2c1e5115a 0x79428d4b0b8a3e 0x2c4c582231602) (w 0x22ea586c3150022 0x1eaa587c8af0a82 0x283a588c8690a62 0x242c0904b138542))))) (q (q (q (q (w 0x2c040f28b109217 0x44005898b0446 0x9441404b11862a 0x2c4211cc239038a) (w 0x15c41644b118a4e 0x94410242c985a2 0x9460ba8120840b 0x2bea168c5250f3d)) (q (w 0x88c58081e51622 0x4400583151316 0x46252892a8017 0xea20f2c4750751) (w 0x29bc2b24445888a 0xfb42e188869317 0x1354260801687db 0x9a40e8822c910f))) (q (q (w 0x2c06137893895f7 0xb22015c02b0481 0x7ac5004b1183f2 0x2c5e238890c962b) (w 0x2b8a58cc3331041 0x16b258dca970182 0x29ac54145ad9336 0xaea4cdc19904ea)) (q (w 0x2a7c1d9412b8256 0x35606a82b08767 0x16ba58ec4c51285 0x12cc2da4b1f8a8a) (w 0x150c2da4b218a86 0x2b962a18ae49647 0x2992592c159047d 0x66c55c4b27820a)))) (q (q (q (w 0x2cae0e78a909653 0x16ea596c32b125d 0xe544634b2f862e 0xb7e14d82de9663) (w 0x134c25e84cf07ed 0x134425f885e9667 0x22ea42fc8930f1a 0x2cd6448878b09a6)) (q (w 0x2cde44c854f0f8d 0x29262b585711491 0x15c4084c10906e5 0x1ff426987709673) (w 0x29c448b4b3b9012 0x227a538c5710196 0x2cf645d88a908ea 0x2cfe26484b90265))) (q (q (w 0x2d06432852b1131 0x219c32985e51405 0x34c29582af10de 0xabe0eb856f0ae2) (w 0x2d0e25d841514c5 0xcf2157c2af1161 0x219a5a2c1c70a72 0x280a5a3c46508ce)) (q (w 0x193442b45ad8b5a 0x293a5a4c2710c9b 0x293e217843112d2 0x2d2e21780310861) (w 0x15925a6c1cf0a8d 0xfda5a7ca6f0982 0xe7428843f78972 0x164444f439d83da)))))) (q (q (q (q (q (w 0x16443c145119012 0x2d3c2de4b518ee2 0x1a2429283ea969f 0x1fcc2c8882e96a7) (w 0x230e1f688c296ab 0xd4a046c3ed0119 0xfb412a435387da 0x25d61f6897484ab)) (q (w 0x288a1adc3ed06b5 0xfb400b4a2387da 0x9ee1f6827a802f 0x3200ac3ed0029) (w 0xfb43f6400d87da 0x5461f681508fdb 0x2afa0b6c3ed02d9 0xfb40894abf87da))) (q (q (w 0x2b061f68ac08227 0x2bfa456c3ed1159 0xfb45864aff87da 0x2e1f6800a961b) (w 0x1a3a1f6c3ed110d 0x14c4438468f8ad6 0x5dc08648878f66 0x184c4ff899b0876)) (q (w 0x1413a805908d6 0x66439e885910de 0x19cc4768a96800b 0x9d44d78aaf0a76) (w 0x218438f883d15c6 0x75c59c41778ad6 0x2a0a21dc8b104ea 0x27e43cf817908d6)))) (q (q (q (w 0x16bc2d885430936 0x19d4378837306da 0x15ac32985e30d86 0x664381879b0f42) (w 0x224c13a864c8c27 0x23b458d82ac8c9b 0x2ce429d8673118a 0x1c9c42189af155e)) (q (w 0x1934556827510e6 0x14ee2b585710332 0x1aac0a2839d0019 0xc541718901060e) (w 0xc7c2ae829b0016 0x151424f89390f92 0x25cc198816b0a72 0xdcc2d785b11516))) (q (q (w 0x19d437889a30ede 0x215c1a485e30f0a 0x21e444588a9160e 0x15c429d872f1096) (w 0x2ab43d242e38ad6 0xb8c3d4831f8f62 0xc7e29d831e85c7 0x22a43d48a491145)) (q (w 0x138a171c2e3063e 0x2a0c18fc4eb090a 0xdcc13385dd0d76 0x1b0c33a818d1652) (w 0x6361f986530bc6 0xdb21a4c4d909c5 0xe762f18675125a 0xb542c244d98332))))) (q (q (q (q (w 0x13dc28685190856 0x156a215c4730752 0x1614169829f010e 0x16e421a839f0a0a) (w 0x165c49a842b1666 0x1ec40e58004853f 0xbcc0e38887053e 0x3041b28119054e)) (q (w 0xaac05f80cf0196 0x221c2b884d9055a 0x6641ce8886800b 0x28943ec8790853f) (w 0x2cb421d87b085a7 0xaac06586e105a6 0x15c4002829f055a 0x155c52c40058332))) (q (q (w 0x14e42ae85c30666 0x2cb42dc83191586 0x32c5a88b33125e 0x21941f9818d055a) (w 0x11cc288872b10ee 0xb142c8859708a2 0x221c2b88199000a 0x1d8c3d4400586ca)) (q (w 0x165c14fc47b031b 0x1ffa002c005073b 0x164444d442b8b1a 0x163c215443b900a) (w 0x664540836c8857 0x22942c688968a0b 0x1eb42c687a68a23 0x200c2c888988a77)))) (q (q (q (w 0x1fe42c888648c9b 0x26bc5a28b388dc3 0x9d43b1856b0332 0x1612393c47b000a) (w 0x184c15581c7126a 0x146416a87270f52 0xbcc002857109ee 0x11ec1b28119054e)) (q (w 0x2bf42cb84730752 0x304298817685ab 0x2ce433988c5055a 0x144413a8199155e) (w 0x11cc23d82d50a76 0x1600285710b2e 0x5de435858d10c9 0xb5641482e90dc1))) (q (q (w 0x1e9c17485910f29 0xba432645118f32 0x163441a46139066 0x10ac21d4727905e) (w 0x10ee39382e90857 0x11cc288853105a9 0x184e295861285ab 0x1600282d50b2d)) (q (w 0x113216ac92d06d1 0x252a16cc5c705b2 0x224c3e287810656 0x1c9e2338b30889b) (w 0x223a3d6c2491271 0x20223ecc7fd0b1e 0x1132402c8b70b1e 0x9d45388b3903a2))))))) (q (q (q (q (q (q (w 0x14032444d8332 0x146416b85c6906b 0x40a0f2c1e505af 0x12844a4812100c6) (w 0x1a0c2fb87bf031e 0x8b411880230732 0x1ee432886471416 0x17941e488c706fe)) (q (w 0x194c4df88230ade 0x8e069857110ae 0x19d413a8aaf10cd 0x18e2b888570bc6) (w 0x153c43280230f81 0x18c437886108ea 0x13fc22882750a62 0x142428681c70a72))) (q (q (w 0x194c2f288c70726 0x15bc228857110ae 0x14c4414402389ee 0xba4162802300c7) (w 0x1bc429c8af48047 0x8c2b888570bc6 0x179446383930a12 0x15c441a88570ca6)) (q (w 0x13dc2cb84510ade 0x2abc0f287a88047 0x13dc2a7879104e2 0x1ec2081c2e90f32) (w 0x142429c810315ea 0x19d437888c70726 0x215c32985e30bca 0x15c427b80230f4a)))) (q (q (q (w 0x114400288870ade 0x11d444440238b2e 0x223c226858d1116 0x19d455787628207) (w 0x9d42b888570bc6 0x11d4298817683cb 0x1408181e502ef 0x5dc17141039616)) (q (w 0x8c08185ab000a 0x20c20bbc59705d2 0x34c5058a43094a 0x40c0bb882d0876) (w 0x1144002856f0ae2 0x40e01182e90b2e 0x1e440bbc271155d 0x1ec43b585bd0656))) (q (q (w 0x179433a8aad0816 0x194c2f184970f52 0x34c42b8a0b1486 0x40c3cc87a50a76) (w 0x142b785710046 0x8e174859708a2 0x1c9c3cf410395f2 0x1eac42b86530bca)) (q (w 0x15bc2b881030f4a 0x1dea011c023000a 0x102c298886f12f6 0xdd42e341038ade) (w 0x40c59e41e58b7a 0xf641d4843903ca 0xbcc00288870b26 0x125c08c82a70046))))) (q (q (q (q (w 0x194c2f280d31416 0x20d4228857110ae 0x14e457a85970ade 0x1bc446383930a12) (w 0x215c32985e30bca 0x15bc2b884f7106a 0x2002081c59708a2 0x201425288a50b1e)) (q (w 0x282c521849703ca 0x40c3ec843b01a6 0x14443856f0ae2 0xbcc1b2859708a2) (w 0x40e08c82a70046 0xabc2de8323104d 0x8c17984e50816 0x125c0818119054e))) (q (q (w 0x194c2f2856f1416 0x165c228857110ae 0x1b820f2c83501a6 0xbcc1b288190c26) (w 0x40c08c82a70046 0x40c4f981e48207 0x34c42b86530bca 0x11442b78571106a)) (q (w 0x15c2de41038b2e 0x1ea424b84a50f62 0x1e9452180d31416 0xbcc1b281030a22) (w 0x15c42cb84510046 0x1408c82a70ade 0x8e1238a90800b 0x3f202bc4c10429)))) (q (q (q (w 0x142cc40fd8982 0x222c2668780800b 0x79648287268207 0x112a118c52b1165) (w 0x16b2157c043008e 0x1405942e3894a 0x25043d743758a5e 0x1600283750877)) (q (w 0xdd629c81c70a1d 0xfaa225c29b0b09 0x1304099444d802e 0x119c43644a189aa) (w 0x144623884468a13 0x16f453784bd0ac9 0x14ee2a685b88a57 0x125c4b04571899e))) (q (q (w 0x5400b838a8b1b 0xe6e1cf839b0682 0x5400680170031 0x14ee264853a8b5b) (w 0x58c0be809d0351 0x1364156417d82be 0x134425f801489b3 0x1074599885e8c27)) (q (w 0x1b8626785ac8ca3 0x1a92393c9bf0241 0x1e3a003c00f000e 0x38c56d47819306) (w 0x1f66234898e8f7f 0x1da2402c52d10dd 0x22f42cc800505d6 0x1da44de8a0c9033)))))) (q (q (q (q (q (w 0x206640c88bd000a 0x14413c6050e8d 0x251c1b4482d951e 0x20d605987ae9063) (w 0xa9c3eb482d905a 0x1e542c887a690bf 0xf64293864c90d7 0x21ac215847908fa)) (q (w 0x217c4de885f0b2e 0x25621ecc819105a 0x15c3b5442b8ad6 0x44e006811280af) (w 0xdaa031c0630f31 0x1b2a326c33904ce 0x14943ab4819802a 0x1b042b4482d8ec2))) (q (q (w 0xf661ec88348d83 0x142cc82f1104d 0x16f2002c83507b2 0x14bc00243d98942) (w 0x20d625289608943 0x217e26084d50e25 0x206600680171031 0x2062435c0310a19)) (q (w 0x25040024819899e 0x3cc35540058942 0x44422444a181ca 0x262451f4111882e) (w 0x78c0f4867c882f 0x1ca613487289113 0x1caa06ac0d50555 0xfe01d803f1436)))) (q (q (q (w 0xdca06acae301a9 0x234c4f3488f84d2 0x13042d648a5918a 0x24161a3836a916f) (w 0x22c497ca210b29 0x1b4e1c786d28117 0x3124a0c4ab15e1 0xd8a062c0d50516)) (q (w 0x21404382e105be 0x23ea021c043008a 0x10ca022c7d304e2 0x19ba042c3a50066) (w 0xfaa043c1ef03ce 0x161206ac015001a 0x6e410042df852a 0xb22100c5190a2a))) (q (q (w 0x4aa01ec03b007a 0x4ae14a8b1503d6 0xb02170c4bd0dc1 0x284c166436383d2) (w 0x14561d4825a874b 0x9b2370c2ef0b35 0x60c0a3426d81d2 0x60e1508584828f)) (q (w 0x51e18281470615 0x160c2098087057d 0x25ce1aa89b892b3 0x25ee37c81cd0555) (w 0x9c44e9892906dd 0x42e519810a9313 0x29e24c7c9070f15 0x37415f499b8822))))) (q (q (q (q (w 0x1a141d349e78532 0x13542a985be874f 0x1a161948b4e8b7f 0x21c24e6c8d71399) (w 0x16ca4f9c8b30a4a 0x253c44445b381ce 0x1d4a444c3250b66 0xe1c1c18843118e)) (q (w 0x1d4e51684d6870f 0x12d61e484870969 0x1d4e2de8a6f0ea5 0x283620284070271) (w 0x9a40e8896d06d1 0xab424f882a92db 0x49a415c8c515e2 0x103434c4a13809a))) (q (q (w 0x2acc580440d8df2 0xa4c17382bc9443 0x28b6494836c944b 0x27b2424ca4b1091) (w 0x27541b84a3391a6 0x19ba1fcc27907f2 0x1e4400580e101da 0x6ec35549d58ed6)) (q (w 0xb9c1548043005e 0x27b2021ca25016e 0x18a430c47a38f46 0xfd600583f4947f) (w 0x2b1a509c0d11425 0x29263c387cb0016 0x1e2a538c03b15cd 0x28da1fac7cf07ea)))) (q (q (q (w 0x6e400c4a798016 0x289416d802f016a 0x2a0617382a91236 0x2f403984190029) (w 0x2f60a0817d15ae 0x17ea0bec1e7132d 0x78c3374997832e 0x3da547c79103d2)) (q (w 0x16c256dc02f016a 0x12b43194ae7893e 0x7a40f186c89603 0x2c2e2658164960f) (w 0x20aa58dc8ef1205 0x482415c8ed1516 0xe5c415495b92b6 0x282425680d314a6))) (q (q (w 0x28dc500439788ce 0x5222bc77108ae 0x95251bc4bb0996 0x2b5c598c15f00da) (w 0x1a9459cc141146e 0x1c4dd8a0103d2 0x3c59c4007961a 0x1a9601286f8801f)) (q (w 0x57a586c3fb0ad1 0x2b1a59cc141146e 0xaa451281e903c6 0x1a22563c787064a) (w 0x2b5450081e9001e 0xa543c387cb0016 0x1e444ea8a008f97 0x2b540078a8e95ab)))))))) (q (q (q (q (q (q (q (w 0x22d2007c29513aa 0x256c48148b58316 0x1f324adc18f019a 0x1e14a8789000e) (w 0x1e2656b80730029 0xae436287cd946e 0x1edc005845703d2 0x7a45004a378ee2)) (q (w 0x57c0d1825495af 0x28dc15c81450976 0xc9414a800b08ae 0x2a3a5a2c7b70e22) (w 0x1e4456a89d50f9a 0x106453147cd8ed6 0x2b543e68a8f0976 0x13344c144198ed6))) (q (q (w 0x2d5e521851496a3 0x3563e08aff01a9 0x113600a800d0899 0x2ae222ac4551395) (w 0x272e37c8a91116a 0x265a55cc28510ad 0x11a42ca49978316 0x1e8e2ba87a295ff)) (q (w 0x1f0c4fc819711f5 0x23b454587070f7a 0x2c2a5acc5950dba 0x1b24461813300e2) (w 0x2bac18289010442 0xdc2110c00b0e76 0x237a1b8c19704f2 0x272a105c27f0416)))) (q (q (q (w 0x2674436427f8512 0x215c4d5827f004a 0x1bc446b890f0d36 0x21f439c88550dee) (w 0x63c0668120933b 0x9fc01284249397 0x235c34689ab0af6 0x1b7446986e5121e)) (q (w 0x9fe06984690b2a 0x1c0a585c131060d 0xa2c1564b5b8a5e 0x1c7638e876496bb) (w 0x2af24b2c29312c9 0x13141704abd852e 0x2576002895c85c3 0x251236cc0050db1))) (q (q (w 0xc3c09549458982 0x4f614d813c8257 0x29922dfc32b0b7d 0x143804a65800a) (w 0x2c9e2c88b268e03 0x2a0202bc3dd00ad 0xcac1ec43dd8526 0x2a0618a8b3887b3)) (q (w 0x24ea346c0050d19 0x2c570493b800a 0x10e149804295c3 0x88256fc59115bd) (w 0x66c1fc4221862a 0xfe65a287708337 0x51a510c2611441 0x10142464b398446))))) (q (q (q (q (w 0x2d162bb82cc891b 0x29b25afca8f0585 0x129c0ca836f1252 0xfe61fc880086df) (w 0xa4c56280430609 0x21ac3ee49298626 0x3400b86aa90d7 0x2d8e10f81c496c3)) (q (w 0x13f232bc6571395 0x148c42744fd8386 0x245c488837296cb 0x2a045834911831e) (w 0x3a40f782be96cf 0x3cc07286ca96d3 0x2db630980bc96d7 0x2dbe460894713d5))) (q (q (w 0x266c4d689690429 0xce019838a935b 0x2a3a5b8c3111191 0x38c1c54b738826) (w 0x1c625bac42f1696 0x110c4f047199696 0x1f4653a87d08887 0x10c253ac0ef02c9)) (q (w 0x304518443196ea 0x110a518ca9315c6 0x110e08288e50d42 0x147628e851f0f3d) (w 0x147e14d82e716e1 0x80452289350305 0xc44301418389ee 0x1e2c1fa82209527)))) (q (q (q (w 0x10144f242218f9e 0x14fc1dc4405893e 0xa545494ae38a96 0x277e0e889de9527) (w 0x17a5b8c3f30a09 0x1db20f2c40303ca 0x1e423b6c311061e 0x223a5bac76b064a)) (q (w 0x1b5c48d4947928e 0xa4c392808904b2 0x4f408a408985ce 0x4f627c84a0822b) (w 0x96614983f1126d 0x88236bc2e10b79 0x41444e42218526 0x2dde13a87ae926f))) (q (q (w 0x1e0a5bcc1db16dd 0x109240dc81b0622 0x25ec2e949a19342 0xa1c53088f692f7) (w 0x142e539850a94c3 0x852539cb3102c5 0x1e44575816500e6 0x1a944d541658ed6)) (q (w 0x2b9e2d18ae68d4b 0xbd2598c27911f5 0x1c144808353151e 0xbd63b6876b0f22) (w 0xd0c08685d90cd5 0x23ec4c989ff0b12 0x23c17a805304e6 0xbdc19883650232)))))) (q (q (q (q (q (w 0x11a42c980c3017e 0x2d644ec8b648bb3 0x165436e88ed13f2 0x2c8e2568b2296b3) (w 0x23b457380bf16b2 0xe423485950dba 0x23ec2ca86e50bce 0x2d66234876d052a)) (q (w 0x276439985290e05 0x2d642c589a90e0e 0x1db414a82f70bb2 0x68c0b245d9817e) (w 0xa543b582f50f52 0x1c1e29781658eda 0x2fc1b28b59892e 0x27643c84b658b26))) (q (q (w 0x2d942da82750dd2 0x23b405f876d052a 0x1b7437186c309ce 0x11a408c88fb0b2a) (w 0x125c252870696cb 0x164c05f83650232 0x1ea4489816496f7 0x1bdc2f38125041a)) (q (w 0x4645bd85b1124e 0x2d942b5859306ca 0x16c20b2c0bf08d2 0x19cc476842b16b2) (w 0x2d942b5816506e6 0x164c2ec817502f2 0x2fc19883650232 0x8365478ad482cb)))) (q (q (q (w 0x17663b6876b1202 0x83e1638a85041d 0x29f41c28a8b0bad 0x2b9c25284ad09be) (w 0x16841e585d6858f 0x16c42da8a1d12aa 0x244e4768ae711a6 0x27644578ac71005)) (q (w 0x2bd42b0809a958f 0x244c25682c700d6 0x18442f98649021a 0x199c33286690cd6) (w 0xbdc4ff820f0686 0x344061876d052a 0x1a8433b827300a6 0x18e433988ed0ce2))) (q (q (w 0x2fc2ec89a30cea 0x20f446742c78662 0x1fd22b0c2cf03ea 0x1c6c3bb87bd06a6) (w 0x15841a186650c66 0xd542b585a11646 0x119c08e841f0b62 0x23944768ae7058e)) (q (w 0x17644d186710ce6 0xbdc1988075011e 0x269a03ac0d10186 0xcc4545811d8b8e) (w 0x171c3a042c795ce 0x2c8c03a82c68ac3 0xdcc01c8264858f 0xb1c37b88d70bce))))) (q (q (q (q (w 0xb1e19885d905ee 0x1f0c4ec854110f5 0x16c42da85a11646 0x19263b6829515ce) (w 0x107c32489cd0ded 0x2fc2ec8075058e 0xfe415e40758662 0xb1e3b68295144a)) (q (w 0xb1c4538221100d 0xd540db88ce8443 0x81c1e582c795ce 0x4944aa82110412) (w 0x15cc2d08a1d060a 0x1b1c2f386bd124e 0x23b425285b511a6 0xdcc23284e70d7e))) (q (q (w 0x88427386c711ae 0x1ec19d817502f2 0x3440b285d900ea 0xa5419880bf0186) (w 0x2c8c4fc40758eda 0xe41bf807b95ce 0x1b742f388d311da 0x162c4c985950dca)) (q (w 0x23c17a416588d2 0x81e2c983650232 0x275410387030bfd 0xcc40b283430cd2) (w 0x268a0b2c07505ee 0x592103c82311c2 0x158c57a41658a5e 0x19d437183730b2a)))) (q (q (q (w 0x186430d89bf11da 0x11a40b281750242 0x2c8c46f416580ea 0x23b430d8ae71516) (w 0xdcc339867511a6 0xcc42ec820704ea 0x83c08f420780ea 0x9cc33a861b0c72)) (q (w 0x1232104c9a300a6 0x1dfa107c5a3093e 0x2c8c08e42f58262 0x19cc4768ae71516) (w 0xa54104827506e6 0xcc42ec80750eda 0x1db43e588a2823b 0x47455483f48413))) (q (q (w 0x1dc208ec165040e 0x246c05687b714f2 0x186c08f80fb021a 0x268c02986110cea) (w 0x8844d4866707ea 0x11642b0811d0686 0x1d417b820708ca 0x2b619881650bb2)) (q (w 0x4764af86bf09cd 0xaa422b800b0ee1 0x7ac2938208840f 0x9ac103c76d040e) (w 0x5e408e822107ea 0x5942ec80ad0676 0x1c1a03ac33100ea 0x26ea056c59306ca))))))) (q (q (q (q (q (q (w 0x1404524897102fa 0x2fc07685e10726 0x16c429c8497015a 0x15ac2c3842b15ea) (w 0x46423488fb120e 0x2b61b9867311da 0x15cc2d08a85058d 0x1cd42da8955078a)) (q (w 0x12942758a130b62 0x1db414a822108ca 0x1eda08ec8ed11a6 0x6e41f54165840e) (w 0xaa416d80b5005e 0x27140b282e71236 0x47405f83f512be 0x186c36180ad0bb2))) (q (q (w 0x19c433986750cf2 0x91c125833906e6 0xcc403a807d049a 0x27ea017c76d052a) (w 0x1a203ac95b0aea 0x55c04b801b07a2 0x1a7c2f3862d024e 0x33448185b513da)) (q (w 0x1f603a803b0962 0x25c00d83cd00d1 0x1a6c09381570852 0x1bdc37885e70c5a) (w 0xec25880cd00fa 0x27b4481401b80ea 0xdcc33988d311da 0x6e25880cd0036)))) (q (q (q (w 0x1f0c43d830f13b1 0xa5413c8b230a82 0x12c42da8ae70676 0xee01789030b42) (w 0x2dc07b8a8f0055 0xec29c830f0efe 0xcc420e81190b6a 0x1e4412f84b10296)) (q (w 0xbd40aa402b805e 0x1e4401586f70c5a 0xbc25880cd0662 0xcc417b856104ca) (w 0x1dfc135402b8676 0x12c431481550262 0x47c00f805a8077 0x17b41a1807702ea))) (q (q (w 0xe0c2eb868b0cd2 0x554315869b084e 0x1e443bf8b230262 0x2b9c06682f70662) (w 0x15d42d082750962 0xac30c84671206 0x6c01d867306e6 0x6e198802f019a)) (q (w 0x55c0b880931351 0x6c37b862d02aa 0xec33983730056 0x12c406683310ac2) (w 0xea00dc2f7005e 0x91c1b9402b819a 0xbc01586730036 0x1624045401b8662))))) (q (q (q (q (w 0xbe138801a8057 0x19cc2b588ed163d 0x6c017837311f6 0x6ac564403b88d2) (w 0x15b40d982ce80d3 0x1f62a585b480eb 0x22e45383dd1001 0x10e40580431179)) (q (w 0x24e18383050b8e 0x2b642a891b0fe9 0x2d603c80770685 0x2de256854b1255) (w 0x1eca08ec3110915 0x15a42ab811f8b92 0xce419d8a7f012a 0x842b086770c0e))) (q (q (w 0xc14108822f045a 0x190c14a8331023a 0x211a04ac3730ce6 0x19a0abc8551486) (w 0x2d62fb8663016a 0x25404581570772 0x8bc116802105ee 0xcc408e83050422)) (q (w 0xdcc3398643052a 0x2562e3885c8117 0x74c0ba80790685 0x198c42280c30c02) (w 0x2541dc88cf0bee 0x8b4010808b0392 0xc140988211045e 0xcc42b0811d060e)))) (q (q (q (w 0x19d4338829505ee 0x22e1b986730c86 0x286c35883850c65 0xcec220810509be) (w 0x8405a415788b2 0x2b4117822d0772 0xc1c18280b90422 0x47414a82f70662)) (q (w 0x15d4045843902ae 0x4457a85af0aee 0x2b9c55980b70a8a 0x19cc350864311da) (w 0xec01783730ce2 0x4600d83310232 0x6c01785451255 0xfea008c0110962))) (q (q (w 0x1e412785690762 0x1e41278b0c8037 0x8bc010822c805f 0x1bdc422860d0ba6) (w 0x2c042da403b8dd6 0xee01d8ae71566 0x2b8c573820f0de9 0x6ac12b811e80f3)) (q (w 0xc1409882110076 0xa5408e8095060e 0x265c2b085450452 0x22e0c78561116a) (w 0x2a7c52580750da9 0x265c2d1849f01a2 0x110401f81570416 0x239435085e70d36)))))) (q (q (q (q (q (w 0x65c37586f70de2 0x100c21c83390332 0xedc2c8810508b2 0xe1435a84df076a) (w 0x110401f8a1b0bfe 0x65c0c586eb0d42 0x116421c83390332 0x22a03ac591020a)) (q (w 0x441b383310672 0x168427a85368117 0x83c29285cd03c2 0x18c434984e1005e) (w 0x17d42f885f30c6e 0x15a401083c700ce 0x1834303822f045a 0x1bac37b86f30dea))) (q (q (w 0x2d6125824f0a8a 0x8bc116802100cd 0x34403488ce816f 0x119c21240698186) (w 0x1b3400d802f00d2 0x2dc32286430d36 0x17342ba86930be2 0x2acc59185af0c66)) (q (w 0x4c402180b515ce 0x26a418383050496 0xa9c2b0811d012a 0x8a42a2829505ee) (w 0x46c21f40438662 0x26cc4a983ad09be 0x18c4349801b005e 0xf1c03385f10be6)))) (q (q (q (w 0x8bc11685690042 0x1a84306869b0c0e 0x1bac37b86f10de6 0x93c22c84030a8a) (w 0xeb4017401b8496 0x1a84366843d0ad2 0x2dc26f86410c86 0x175c2fb86910d6a)) (q (w 0x92c12783b90b9a 0xc4448081148043 0x843bb87f5015a 0x2b9c5598b2315ea) (w 0x116438189a90036 0x151402184390806 0xcc41b281190116 0x65c0c5818f05ee))) (q (q (w 0x6e00883670332 0x191c0db86f31361 0x7240fa822d0c82 0x84403c803b051e) (w 0x25418383050262 0x13842b08295023a 0x17542ee85fb0d6a 0x872010c5610bfe)) (q (w 0x12b416780b703ea 0x2acc2d785b50aee 0x1a9c32f860d0a8a 0x18fc2f884df0882) (w 0x17fc03f85df0d6a 0xbe5738591020a 0x95c01dc1c30b09 0x24042e283050836))))) (q (q (q (q (w 0x1d04188804395d6 0x10e403a802f0dfe 0xcc420e83390042 0x62c0c7829505ee) (w 0x441b38199032e 0x24a00dc01b0452 0x6c14a8331023a 0x6e008818f06ca)) (q (w 0x19f426580730bf1 0x266457589010aca 0x171c45587d30f1e 0x6c198876d052a) (w 0x440c4818f0332 0x6e256807c8023 0x27f2010c25707fd 0x46008802f925a))) (q (q (w 0x29f2033c0ed06c5 0x1652034c589125e 0x1d647686df15ea 0x15142b486cd0d9e) (w 0x2134008407984e2 0x1e5429887f88023 0x22e47488bc80fb 0x1574199892d1016)) (q (w 0x27e44cf40118022 0x24e5458b231272 0x1b7446b88ed15ce 0x29f443b40958dca) (w 0xbc00840ad87ca 0x2d64848a168023 0x2d6c3d0879b0129 0x110455c87e4812b)))) (q (q (q (w 0x1bdc48786eb0d42 0x4565a087a68173 0x116408ec1051215 0x19ca08fc0d31572) (w 0x9e43bc83731056 0x282425680d3032e 0x215c352895282af 0x1bdc378890f0d36)) (q (w 0x2ab4400416581a6 0x14b43ef41718faa 0x5ae0b582508357 0x1d520d9c6f113f1) (w 0x1bc404941b784f2 0x6e657380938cea 0x10e401f86170f71 0xf9c05641c388b2))) (q (q (w 0x1ce443e8092815b 0x24a0e4c6f115ce 0x1bc4573872b10ee 0x2bec4a689aa8127) (w 0x65c53b41d383a2 0x34c39481d30316 0x2c8c41541d38a8a 0x248c33981d511da)) (q (w 0x1a320f0c27506e6 0x81e06981f588d2 0x178c0dcc6f10371 0xce419d8ab90413) (w 0x217444287411016 0x82e49680110fde 0x3e40188a8d0ac9 0x2b840368aeb1202)))))))))) (q (q (q (w 0x1f4c0c4831506a6 0x149c0e981e11166 0x125c258878f0f66 0x82c162829b1412) (w 0x22143a0841d0232 0x2094069885d0e86 0x1fbc55688ab0662 0x21c2018c92d0022)) (q (w 0xc6496803108ce 0xcd419b820900bd 0x22143f7885d0062 0x46008892d0e82) (w 0x157a018c4a702a9 0x7c21285750af2 0x138c2748a830bd6 0x1ad40a6812706fe))) (w 0x1d38bfe 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,974901),(3,569520427085446293702431834140),(5,102815948365981),(6,14631403653),(7,4564007682800357715919140536254492),(8,562996687028084761),(10,14631403667),(11,14631403683),(12,1008895386771816544),(13,1711436583582408749),(16,9408681751339047674018),(17,3434420939639604184864141953612790400483901444),(19,8117522257818525302908),(21,4464535452587035107350),(23,991295),(24,85837312243812533516058644),(25,887299847174111366),(27,89070240825351),(28,1261056276323049479),(29,115460667695267),(30,170428463505415),(31,12618536781614682906631),(32,10805649540),(33,5172544351348069149967108021780637),(34,76773135770490740683579424),(40,1860053724232704050),(43,1139541012684013596),(45,9740205152083120300036),(46,1139536614034538659),(47,1387155418434150425),(48,51675685662887813990250139063127580692),(49,1572928),(50,14227767337),(51,6936791021115491459205),(52,4464535452587035107398),(58,15534036579835653750872),(60,37783396470467342312677421),(61,7707625160090007762328361745235974),(62,1490998),(63,14942214005766452543494),(64,846779546229547167),(65,864796144299327633),(66,8412688192243150135444),(67,1031423831544315944),(68,75263528301732463169962133),(69,139650259132536),(70,95668115996806),(73,69788810523874269647631144471775920153),(74,7646777942159643377491168905642009),(77,128451320029296518781566984),(86,12618536781614682906703),(89,16643981353),(90,10367484548424946360340),(91,6085386449600359341903236829511696),(92,115158080335456592256753689),(94,304929558425733114329430414417468262088851),(98,119997251088368065889673222),(106,9335119974269178150956),(108,954846687443263509),(111,990910679572750483),(126,9335047913376606036052),(129,9335047913369357680668),(131,846777897163530403),(132,2398315447853504561184),(133,1744480358463926014094042604896262),(134,10256777044239291965458),(136,118761685704851),(137,8302016730050466136150),(138,15302574166),(139,963870386017198226),(142,93392766584030482925821972),(143,3210116305033915269145),(149,8449586169694599356569),(153,136354073247864),(154,12886352031),(155,284375701607084907073009647046406994147816392953593862),(158,69219378954113222767190150),(163,65893393987040003075834002),(166,12544222869320035377172),(167,123705796304977),(168,77078208348275562740187270),(171,20770972496657815028379405520927334406),(178,983039544587026542780024561670),(180,12986944727638819987479),(181,10330573032681254363156),(182,75262753561000464883122310),(184,67706561323978722168455193),(187,1441205211434950681),(189,30528955996465789566951449),(190,129757741490339),(192,4612172460518357049369),(193,69823915668928824230764726),(198,1835104),(201,262472608100405034160608231430),(205,3579082729848245305361),(206,139653480751302),(213,12080586804),(217,69787005302761323715306171338552754182),(219,2398342471099462352913),(220,69787005290381922953512973069107535878),(224,124258908168355),(225,4353823461293957480455),(228,69789500125811069673892283026304647193),(233,11402871342433314679857088911484494302584552640972792207928399881245425670),(238,11363649242107861958661),(242,30528587061584316584075289),(250,4464494900946451767316),(256,1040455772025569445),(257,126455515504802),(258,126456052457639),(259,544982287713189913),(262,6899897515367228309532),(266,14631403560),(280,139653278146601),(282,71636086715060426458071173),(284,37554585569087032883868933296563028108),(286,71333560170801135491588236),(297,11544125607),(298,56826413405900393277423750),(299,131403183644834),(300,529895163116890722601903825048),(301,1040457422232666294),(310,6936804533563640979589),(315,869299743993495686),(317,869292046472691846),(318,119860459159610),(319,164716273426869998731593485596550228025350),(335,136903762026592),(340,1121499673590669476),(343,118761685926023),(356,1396149973036613654),(360,827432),(361,125355868725285),(362,1441292072853569568),(363,9408879933363896918199),(364,9408812373322172407991),(367,124258908332213),(368,139103053717600),(369,309521886043776930734474993684),(380,16711688375),(399,7140274767832844158814675718635550),(414,129757876101284),(415,11437512782895235981337),(416,14631403655),(418,14362288214),(419,1445722006745423892),(420,58160661639863601241189436544296140825),(421,1441187618846138393),(422,17114341559),(426,208915598639155),(429,1148522920890466438),(439,29319587400945799197491229),(440,1441187619047415825),(442,1031448572636012581),(448,89070240825411),(451,12544740816812287483957),(453,887298196832829572),(454,109412279795844),(455,950348591616016516),(456,1022406185653944452),(459,8458074315425119599540157458620422),(460,11953940561512800755716),(461,125908712857797),(462,16711852128),(464,125358554316997),(465,1139511872942612643),(466,767588114284240732905093390386),(467,215511124738119),(468,1753287),(469,1884359),(473,19737292142790171557908860174888274940958960720196609241120774),(476,15053020595190753755202),(477,923326993851793540),(479,986377388634980484),(480,89070240825423),(484,12544182333624451440660),(492,1139547056777699448),(493,1031448573240443021),(495,84628386370159656816549908),(500,15034097868),(501,89070240825416),(502,139103053308061),(504,846777897163399315),(506,74960300713624030427840540),(507,9335065932722917834780),(512,14027423888),(514,4612235507615612444692),(517,12544222866021097381913),(518,37729437877603243063081003623757857707406319992836),(523,3501383072076922303766703468608220092350824471),(524,8301877105808371941404),(536,66498890031626627358892166),(541,2031656),(544,12617996332616766644249),(545,1022574139008421547254860931097),(546,14564352199),(549,124258908332215),(550,14631403592),(551,1031427681110368419),(553,4612235510914080219156),(554,12544240881519320178708),(557,206716306989143),(559,117657945710681),(571,9335169524312118607992),(572,136903761911961),(588,2515281263158786803703400460992540),(590,106389051204313617468227613),(592,7859128224800230776966),(599,616563659587973295451982307478),(602,473729549459023703516738106775474431811604),(620,77072599961546025733398548),(622,65305221574669726230795419363173744660),(623,1576312652513886238),(625,1576312102422495262),(638,126459139874987),(642,29319919509901366918627353),(644,1116958684258934809),(645,1062975421309157580),(648,1013428127954256070),(650,1040457422366998710),(653,1884388),(654,103),(655,9187437918244606222493),(661,139654957015228),(669,139103590686925),(670,208915598762085),(675,11419197076555677939049360733958707010131013451780),(684,28412966877252667945926681),(685,16040902830),(686,1523770),(696,139103590588621),(702,15938536383717355175986),(710,208922041360443),(726,123159933714528),(729,6789217065776431997081),(735,139101979648157),(741,2028404381750012634529708617285636),(742,14352044320389790793794),(743,1927051767548320303795608844550148),(744,1825580282690812405835944039596036),(745,14647012050793696116740),(746,14610172612439680614406),(749,15089733908562725355524),(750,15089787958356128956422),(751,14351918195407746891782),(753,3449141),(754,3514709),(755,3547417),(756,15237402452140222726169),(757,193140408490553001469529890820),(758,3252489),(759,3350793),(763,3350797),(765,14462598659850004201478),(766,1585320401054588960),(767,14794640053176776130566),(769,7859159751647963676829),(770,10200883224),(771,3481969),(772,3514711),(773,3416379),(775,3186967),(777,121510330343571),(778,17114341563),(781,3449113),(782,26598323611591230288461832),(783,208915598884965),(784,3219739),(787,10441334576763365851202),(788,3416349),(790,3547421),(791,1008892082800304153),(793,14499618272979467206722),(795,3252517),(797,3219755),(798,17614096474918247351157474233877225490),(801,3416365),(806,175926222970927),(807,12214804599),(808,121510330073116),(810,13909259411126936313876),(811,19607898000342084483055836563415179286),(813,11843273600171703156777),(815,3547447),(816,3383611),(822,774708206148550700),(823,89070240825384),(829,176479737397336),(830,139648849559684),(832,3252549),(834,139654956753053),(835,3121467),(836,1026909785281298532),(837,14610298737421724516418),(838,544983936980631572),(839,1711436585864273949),(842,729668911339962396),(844,15237560108916392214578),(845,3449173),(846,3121461),(848,3383639),(850,8052879209406132567316154389045254),(852,963859390498111574),(853,801729803912790148),(855,954852191243370580),(857,29319661151889998012088345),(859,810737003167514676),(860,864780198695960640),(864,1657464857853296688),(865,3514721),(866,819744202422255670),(868,1116981777828708472),(869,729666712316706840),(872,1134996176338190460),(873,66498779121444518171295876),(875,139102516641888),(876,1396149973036736534),(879,3449209),(880,136903694655641),(883,990909029164671124),(884,125352715067432),(886,37782916796574630708518941),(887,1148521271623344298),(892,14647012061241271173124),(894,986391134744920196),(896,2398342472200383283220),(900,67705823328126532246773849),(902,64683508779089959310008409),(905,119860459208768),(906,837758600931737658),(907,12949965645805820968966),(908,66498890031626628634001542),(910,16644243480),(913,554626153516774707917492453380),(914,64684320575458385446764693),(915,15827702749603867836436),(916,2398315445104255696916),(923,136354743648297),(927,16912449577),(933,1139514621720625180),(937,626465367546576112881434509468),(938,2398342471100536193044),(940,5111474254942035743929053544161305),(941,11400650838089365364756),(943,4462669911486872444990746554245260),(945,15033172009),(951,175926223028265),(956,26598766346968594762637317),(959,855786745685713050),(960,1144053408338501660),(964,66498963701488990584733843),(971,16711950549),(974,15302393920),(977,3791295484243229327861710183860627337149382676),(982,17614096554156082120569493596040986630),(988,1261056275853246471),(991,9150544416351546679416),(998,68010120976011667515441180),(1000,9297974255401676275756),(1003,1121501872546807960),(1004,116556353445913),(1006,1031448573710205060),(1014,71334666952927559860641949),(1019,1040457422232387716),(1026,16912449657),(1031,16711868629),(1032,206716306907221),(1033,15302344762),(1034,125357210992681),(1035,16711590041),(1036,9335047916675744858136),(1037,7896057743388835266588),(1040,1441205211435089949),(1043,1245208),(1045,69288544791962579870113434342940262404),(1046,15302066200),(1048,1391648023146528800),(1050,1711436584387780667),(1055,1277980),(1056,1144051206966386752),(1060,4382518401253944540209882745913572929877098500),(1064,1387141124380139545),(1065,1441205211435089945),(1067,1387155418031472665),(1069,1121520017039089824),(1071,1139532214645792832),(1077,1031448573710205077),(1082,8276064954694311554513083642109972),(1087,815240603533221972),(1089,1062975419295498403),(1091,254),(1092,9371774751293301825689),(1095,1441187617906696224),(1106,15384998937023700443156),(1110,1067479020399337635),(1114,119686534126683053747281926),(1115,9335061429123290472544),(1120,175926223028269),(1121,1013405584475791494),(1122,3416373),(1123,102761941677051505598177305),(1124,7859159753297432559773),(1125,4612235524110300315736),(1126,208915598770235),(1127,2150158270771006118228631549427716),(1128,139654957113532),(1129,3416405),(1130,767587811868264345315175751730),(1131,3547457),(1132,169328482099220),(1133,169328750534692),(1134,1582191373794258791636246970105860),(1135,31060032041904160473561125012703293039438213578768),(1136,2629913),(1137,3088705),(1138,3383607),(1139,2629943),(1140,16711606453),(1141,136903493329049),(1142,3416445),(1143,3121473),(1144,37783433305407044301864985),(1145,209461327675424),(1146,124259512541362),(1147,169328750534676),(1148,1121515614495227976),(1149,4464643538976615301152),(1150,1387137825644060713),(1151,106390084249006641569308697),(1152,855787295844049043),(1153,1711436586065502237),(1154,36573252963067569612652564),(1155,10469974044),(1157,11400484171913575448596),(1158,118761685950662),(1159,3547445),(1160,1441246443120861209),(1161,126045311546572743385981006),(1162,124259512524978),(1163,1441187617638162457),(1164,100065961246871),(1165,1121500773102297238),(1166,11585253403306211369010),(1167,106389051217824416216391709),(1168,959370087072440467),(1169,2398315446753187594260),(1170,2892117),(1171,37783433305411993916342304),(1172,628950013702407149246022607029),(1173,4612172457769041264672),(1174,2089023),(1176,8302007727800892760212),(1177,125908175700131),(1178,1031443625975373988),(1179,9150548896854583746583),(1180,2150158270771006118235229424582662),(1181,217896187293811511616619069460),(1182,136903627808952),(1183,125907236061347),(1184,15385147560757058314260),(1185,139102986444981),(1186,1139536614504374429),(1187,1391648022005620768),(1188,160950945412883540674370338836),(1189,139103590383789),(1191,846777897163366547),(1192,14056855883913974325280),(1194,1531274456747122755),(1195,139103590424749),(1196,69218862436273609113763880),(1198,1396149973036736550),(1199,15385147560759205765140),(1200,208915598639163),(1201,1711436583582261277),(1202,99517815881782),(1203,84629271867924987473240072),(1204,16980222149),(1205,127008962543780),(1206,19647332203718386087362580),(1207,6936791021115491508372),(1208,129757876101316),(1209,940928126220059082455077281833),(1210,1148524020670529670),(1211,8264956585624875040796),(1212,206716306915383),(1213,983017480915911197966488092676),(1214,139102986346653),(1215,139103321890973),(1216,139103321948317),(1217,139102986395805),(1218,139102516633757),(1219,102768029566469341289062420),(1220,240188176162170665285416493088),(1221,139654957056188),(1222,4612231004565740625940),(1223,16644276252),(1224,206716306915411),(1226,954868685662224433),(1227,118477608307068424572575750),(1228,855787295844180131),(1229,1139531116745236628),(1230,7728212113521682807834774495019033),(1232,102763159175672818578137108),(1234,9335083946022519603333),(1236,193137688850243785514731831302),(1237,1387155418031357977),(1238,76473745582602680366432296),(1239,37783433354953237272592409),(1242,4612235516959917588528),(1243,4612172442925231693872),(1244,11437445230550093021225),(1246,16711868569),(1247,3514649),(1248,71334187369106840803901597),(1249,84628386370166254490329113),(1251,136903627571353),(1252,6287752498754880331020211216056324),(1253,84628054382822719511273494),(1255,102762421346442267177754644),(1256,1441187619047448601),(1257,12986944727638820331552),(1259,309521886043776930733535469588),(1260,8449455562006669402260),(1261,16711688373),(1262,71334187369105191335133341),(1263,217893466841728454031256485896),(1264,11437373172956055093273),(1265,136904298913976),(1266,37783433282890696774795284),(1267,828761848245592211),(1268,37782658542144952981594137),(1269,169328482099236),(1270,12544339963460102823956),(1271,11843201542577665228825),(1272,26296534919090384597680153),(1273,2080996),(1274,37782510914149167776735257),(1275,68010047306128971646927005),(1276,63140865323836744350787136037151031302),(1280,842272647731773588),(1281,102763306790157805840179220),(1282,26296534932601183614009369),(1283,1711436584387567645),(1284,4612100397977322299417),(1285,27808540860944495759736852),(1286,10404346509172259651611),(1287,127007687327907),(1288,14351864145614343290884),(1289,84628054382809525573066757),(1290,17114292407),(1291,12544200349122673451028),(1292,15033376864),(1295,208915598639149),(1296,517249968732870609721648218416342255255558),(1297,1148522920622030982),(1298,1121499673590669460),(1299,12214804534),(1300,1121496924677243028),(1301,117659958976631),(1302,194068164886560),(1303,139104060399829),(1304,119997251088368065889640454),(1305,15385138550811373772820),(1306,114860497212360430954651668),(1307,4564081959202862453233815617110044),(1308,8449455563656137965612),(1309,84627943648315082530856985),(1310,28683330126454147512456834814838538996538088325138),(1311,2335001),(1312,217903139613466025860607934472),(1313,16711950551),(1314,1040455772025569442),(1315,4612235516959112183844),(1318,1013430327178862752),(1319,9335079442972849905874),(1320,123709823844385),(1321,15384967403578830790681),(1322,25692072022796068251238425),(1323,176480005865580),(1324,33249444896445932046254112),(1325,1135009372893569078),(1326,990910679572963476),(1327,136904298897592),(1328,36876591371245432701624340),(1329,990912328639144093),(1330,3136225745947647483926),(1331,1878047777414856729),(1332,2089190),(1333,194068164771872),(1334,12986944727638619004960),(1335,16980222140),(1336,212949262803023434589264822288),(1337,4462595634781988683334969405374598),(1338,66498779238544706290942085),(1341,990910679707459780),(1344,68008977214817165452148883),(1345,12986944728738331959328),(1347,176479871082532),(1348,26598766387492194846162952),(1349,25502392427),(1351,815242252061605928),(1352,419240837358325359305714266051415610802180),(1353,959369537115160733),(1354,7708078285741688073339318464585778),(1355,980563363679120083354257047618),(1356,208915598630941),(1357,517249968874847473924858459855352206852102),(1358,208915598770227),(1359,118780098020886115820675078),(1360,8302007727800892956829),(1361,106390084249006641368277017),(1362,99517815881786),(1363,262472306053458110236139733022),(1364,2039897),(1365,2535571098588731946571302363709446),(1366,563003285439946777),(1367,1441205211434975257),(1368,1121517267924459668),(1369,208915598762029),(1370,990912328638914717),(1371,1582183947061197104456279076708358),(1372,1387155418165714969),(1373,14020912673430744506413),(1374,959366238043398301),(1375,981896881436541108),(1376,8043699249427864813717),(1377,963875884916981809),(1378,1139515171880214682),(1379,3813541193584317560260820763852828),(1380,1148522370128240802),(1381,101167352135815),(1382,229263006474348),(1383,1013430326775750810),(1384,17114259514),(1385,140200014487675),(1387,842272647731642501),(1388,855786745887121574),(1389,7822162666963474768021),(1390,9187293798107452743828),(1391,302086991478316143573624832025),(1393,123315045777652445849600045),(1394,208915598680141),(1395,208915598630997),(1396,93546062451159088094922321490890741448934485527674884),(1397,8080529691580627828893),(1398,15302311990),(1399,102762089264516544363667481),(1400,1878069770264682516),(1401,76473007690308537896304796),(1402,208915598860396),(1403,15301640233),(1404,1867817),(1406,228),(1407,1693419988264329241),(1409,11437373172956055117849),(1410,1474612),(1411,9150400307211321622648),(1412,16711852185),(1413,855787295844220955),(1415,1135043460841013357),(1416,11437445230550092947478),(1417,127007687401635),(1418,1031427131153162388),(1419,123709488275654),(1420,11806353092076055748637),(1421,1445724208050642973),(1422,1139534415078629557),(1423,208915598884909),(1424,208915598516253),(1425,208915598581837),(1426,584364524439560528934246506645),(1427,3210116308882340356121),(1428,175928370536465),(1429,3434452247611263752108058764759410025710010372),(1430,139102516519069),(1431,139104060137645),(1432,4464643538976615170065),(1433,139103053717532),(1434,9150580424255361155100),(1435,9335119972063175688236),(1436,539798683541831706846969430162),(1437,8154280603887161753628),(1438,9298136362446528184406),(1439,1139547060267884664),(1441,1013430327111540893),(1442,11437535333329435811862),(1443,123151275696153),(1444,25692071982258723265708057),(1445,990910679573217413),(1446,93546062451159088094922321490890741462446933677228036),(1447,139654956810397),(1448,139103321940125),(1449,125355198398596),(1450,963875885588340800),(1451,9187519006130461900982),(1454,169328347611155),(1455,56826302738939602538954792),(1456,981896880899375238),(1457,68310876637341842658328739),(1459,41210631874537498655249823196146466936),(1460,8449437547608159756421),(1461,7859128216003466666008),(1462,304928395351236802528041623586290516787347),(1463,2398355982999265583140),(1464,29319919509897518627930137),(1465,7859263334438519799848),(1466,851279838328455196),(1467,136347495440433),(1468,3726535070953660391469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a0f0ca19114d 0x138c10c8a830002 0x17b4093814d03a6 0x18fc2ff86b50baa) (w 0x545b0400180fe 0x8260cb8b30829b 0x532105c3271295 0x28fc018414d8682)) (q (w 0xc60cc80cd1396 0x1d4a107ca6f0265 0x29bc0a642198626 0x5ac55b8966843b) (w 0x1b9414382470bce 0x34c13a81d28443 0x1b0c2f289bf0c96 0x20e9c1990ca6))) (q (q (w 0x1be4533400184ea 0xd1c1108372845b 0x34c00285950d1a 0x199c11686728443) (w 0x26a41a18b290096 0x86c29a86988097 0x21d431d8003080e 0x17ec2ee8a7103a6)) (q (w 0x194c5a480970bca 0x17c14387550c96 0x4840b580050096 0x1a32025c0d3024e) (w 0xf9c034416b850a 0x70c22c822107ca 0x1a608f800501a6 0x47e4b4854d12e1)))) (q (q (q (w 0x74e26485530b71 0x22f2116c31311a1 0x1fbc14280cd03ea 0x22fc5a8878f045a) (w 0x202c19988250022 0x262a0faca43125a 0x2b141898219028a 0x2ca40004219852a)) (q (w 0x22143a08177155e 0x1b0c33a84650332 0x194c2f189bf0bca 0xcec19c8ab90c96) (w 0x8643f780d31156 0xccc41288a103ea 0x10741988011117e 0x102a000c92d1016))) (q (q (w 0xbc04541f59322 0x1a32017c92d0002 0x866412808b850e 0x4445f878f16a2) (w 0x24b4455846901a6 0x8bc0c78220845f 0x416288850e82 0x22f4234802f0fde)) (q (w 0x664110422f925a 0xb144428741045e 0x11a401787ef0002 0x22aa110c92d117a) (w 0x24b445082211486 0x2abc123804a8443 0x22143a086730c32 0x11940cc892d10ba))))) (q (q (q (q (w 0x129c3c088248097 0x2314452805f092e 0x34c11084650096 0x4445f802f0fde) (w 0x64968001058a 0xbe0c780cd02a9 0x444968685117d 0x2042025c92d0f1e)) (q (w 0x125c50b88d30dba 0x24b445f80010b7a 0x24b445e81558022 0x112110c04b019a) (w 0x12c0c78221064e 0x162422c8011117e 0x116000892d117a 0x1e3c0aa83190431))) (q (q (w 0x1fbc0698011117e 0x22f40008459008a 0x63c034404b925a 0x22f402287ef0096) (w 0x282a022c001125a 0x2094069804b850e 0xca418c84970fde 0x24b445f85bb0b72)) (q (w 0x422c84030022 0x2d240c4802680d3 0xa1c008841d0232 0x16dc3e9892d104a) (w 0x1fbc5a783190656 0x1a400888bf0d0a 0x272a013c92d0f1e 0x202c48d80fb016a)))) (q (q (q (w 0xcc418988250666 0x11644968011117e 0x9c06680450002 0x1f4c0e887b280d3) (w 0x243c41289ab165e 0x2bbc505869f050e 0x16e424b80690fde 0x4449688bf0b76)) (q (w 0x33400084590806 0x4140184069804e 0x2b1449481311016 0x24b445f833106ca) (w 0x11400084590022 0x2b6c5124031804e 0xccc405891b0552 0x46401880b5904a))) (q (q (w 0x1144968331083a 0x2d2018c0270296 0x46401888ab045a 0x24b445f8331083a) (w 0x9c0a580450022 0xccc474880a8063 0x22fc0188313104a 0xc60228011125a)) (q (w 0x18b44128b0b005d 0x282c34f8283050e 0xcc42de849715de 0x11642018011117e) (w 0x1fbc01380cd0002 0x1eca022c92d0062 0xc5c3e9818f0e52 0x33400888bf104a)))))) (q (q (q (q (q (w 0x24b401380310fde 0x79443840b5808a 0xbdc196854f1166 0xc43f78045016a) (w 0x24b445f836500d2 0x9c0a580010022 0x22ec4af88a68003 0x6c5738a208023)) (q (w 0xdb42b5867a8037 0xb02013c19911e2 0xa543e783f516ce 0x53c2b440318f16) (w 0x19dc47686070b6a 0x9c42a2836b0ce6 0x230c2e185570062 0x138a022c78b0e76))) (q (q (w 0xb3435a8aa30202 0x19e447289130d86 0x15ac2d186710ce6 0x1294478836d0aee) (w 0x11445380698332 0xd6445d887d0002 0x193413a8094808b 0x235c1b5836d0316)) (q (w 0x1144bc80010dca 0x9c413a87cc816b 0x2d444f88a91686 0x235c1b5836d0332) (w 0x402289790dca 0x1ddc3be807a816b 0xdac0c580b50f1a 0x235c476803d06da)))) (q (q (q (w 0x1b6c37286dd11ca 0x116022800112f2 0xfbc3398acd09e1 0x9c42a2807906d6) (w 0x19c1f886c480f3 0x1e43db8a370016 0x230c2e18b430aae 0x1ffc3b88711052a)) (q (w 0x1e4013880080f3 0x40228809100e 0x4043d6404586b2 0x19cc03a867480f3) (w 0x1d6138854506d6 0x1422034c00100d1 0x1162e3804508d2 0x2d62348465114d))) (q (q (w 0x105a022c0450ab9 0x2b9c2d785b1079e 0x239433088ed059a 0x482098c6db0dba) (w 0xf3c51e84170186 0x186c57385af0b62 0x19cc33a866111da 0x1694000836d0ce2)) (q (w 0x105c12482c88187 0x16c429984ad1272 0x198447682fd15ce 0x26dc338867311ca) (w 0x2ddc14685a506d6 0xa3400080c3032e 0x30e39c885510fa 0x132c25d85830299))))) (q (q (q (q (w 0x30c22884ef0892 0xd844618167030a 0x1e2c44e85c304ba 0x30e17b83650e76) (w 0x6c4299822b0c79 0x2b9c2d780ff048a 0xb2c17f82fd06d6 0x235c476833f059a)) (q (w 0x1b9436e88e50cc2 0x11a42c589790db6 0xa342d280010186 0x53e20a8ace8187) (w 0x171c0618a27100d 0x4c44bc40c3808a 0x212c43c828d0b16 0x30c05a8801114e))) (q (q (w 0x11400085a511e2 0x283424384228187 0x188443a82ff0272 0x9140cb89970bba) (w 0xdb41b580ff0236 0x234c16682cb067e 0x1b74472866111ae 0x44bc86db0dca)) (q (w 0x2024146858b08d2 0x1cf444088591176 0x1ea022c0450186 0x19c4375836b0696) (w 0x6c01840c38002 0xdb41b581890316 0x1a9c35188d711da 0x1ce442a887d0002)))) (q (q (q (w 0x1aec20284de8237 0x9144cb85dd153e 0xdb41b5828f0316 0x239446b89e10592) (w 0x116400086eb0dee 0x21f458f8131820a 0x23c272873910aa 0xdac0c5801a82ab)) (q (w 0x2394476867106da 0x5542bb89e10cb2 0xd641ad88c30062 0x408d84410b8e) (w 0x1ce442a887d0e76 0x15dc4f7401b8f16 0x40cc88f106da 0x4c446b83708063))) (q (q (w 0x46e01880010dee 0xc4453801b0ab9 0x12b40cb89388037 0xdac1a582430a6a) (w 0xbf457385b106da 0x239430588ed0ce2 0xa344f08adf0cb2 0x1ce4403801b0b4a)) (q (w 0x100c000887d10aa 0x91438b401b808a 0x110416483e509be 0xfc47281050886) (w 0x4c621c84590d42 0x4c43fa87fb00f5 0x2b9c0c581970332 0x23b401f836d06d6))))))) (q (q (q (q (q (q (w 0x1b9436e86a111ae 0x6c2c485950db6 0x11422c84390002 0x1ac454f84dc8037) (w 0x5cc29a81b509be 0xecc4cb41318912 0x9140c581970332 0xb241b6836b051e)) (q (w 0x239446b88d313c2 0xac36d86e50dba 0x41422c800112f2 0x220442c88bb1012) (w 0x6e022801b0e7a 0x13c403680a90481 0x2c3c24b87cf03d6 0x16bc2d885390a8a))) (q (q (w 0x9d41b5867311da 0xd7451185a51186 0x1cec50a85c70aba 0x6c000878b0f5e) (w 0x2c1c0dd80208057 0xd5c05f89010582 0x19cc2ae80110dde 0x664478836d0b4a)) (q (w 0xac1498001114e 0x1d7a008c01b0f16 0x861de84cb00de 0x2a3c1d080ed0069) (w 0x13dc1c8809f0146 0x23d450784f10286 0x156c20a84bb029e 0x288c4618021029a)))) (q (q (q (w 0xd5c1ae835f0526 0x14bc03a87050b86 0x420e83450b8e 0x9a010c90708d2) (w 0x2862013c4690002 0x252010c0270042 0xdb40c5836b04ce 0x16242ca86e511ae)) (q (w 0x84297800108d2 0x22ea008c01b0022 0x46008801b900a 0x26d2010c8f30b5d) (w 0xc943e782710a8a 0x1e2c188855d0b4a 0x1d45ba40278002 0x14bc01384690002))) (q (q (w 0x46008801b004e 0x4200dca430f51 0x1a43ca40279486 0xdb433c86c30bfa) (w 0x401387a90332 0x6c3d3402b8f4e 0x6e008802b08ca 0x23944768a9d13c1)) (q (w 0x15141b586710ce6 0x1e5420c802b84e2 0x17a406140458002 0x1c0c3cd87a1051a) (w 0x4022855d0f2a 0x1ea40188794808b 0xfc0984045808a 0x234c30482fd05fe))))) (q (q (q (q (w 0x19741f383890c16 0xb342ac8adf0cb2 0x100c21c8105051a 0x11400d403f88b2) (w 0xfa00dc01111d2 0xd64461403f8b4a 0x1aa40708a811202 0xa54396800b00ce)) (q (w 0xb2c03c82cc808b 0x16bc57a80b70aee 0x1f1c1ad8545011e 0x206c14a80450086) (w 0x17c4396872b0aba 0x211c43b8a8b0b9a 0x22645ab889a8087 0x1694146861f1372))) (q (q (w 0x23b45918ae70086 0x19c433988e50c86 0x9c3ff827506d6 0x6c0088001083a) (w 0xf8c1f38504804f 0x233a021c00100d2 0x10a022c291051e 0x1be3b1804388ca)) (q (w 0x257c3db80bf158d 0xc4433985450a82 0x15741b5892b052a 0x27d413a8199094a) (w 0x403780759002 0x6c00880270b26 0x1be2a089b6804f 0x290c3c2846500d1)))) (q (q (q (w 0x9c3be87710f06 0x34446e40278022 0x1e015800680d3 0x239403cc6710edd) (w 0xc440038b11012b 0x164401f4007820a 0x48c1488068807f 0x278416480ad070a)) (q (w 0x239435084430c36 0x65c3b786710cea 0x10e40008a890316 0x1a6082859108b2) (w 0x21241d3409f80b2 0x13402988e50886 0x1c7c3b780690ce2 0x116404f883d10c2))) (q (q (w 0x1c28980010b22 0x1394000803f0aba 0x1e013801b00fa 0x278405e849706a9) (w 0x239447689770d56 0x19c4339800b00ce 0x1dbc14a83110f92 0xfc398855d0056)) (q (w 0x41b281190062 0x164c000800700ea 0x1e013801b0022 0x18cc2e989971425) (w 0xa4414781f70d16 0xb245458b2315ce 0x2394476861b13c2 0x1dbc33886730cea)))))) (q (q (q (q (q (w 0x1bfc3be8771020a 0x9c22c80070eee 0x80a003c01b0002 0x23a4003401b8112) (w 0x1cfc3d840078022 0x201a003c0070023 0x722013c7eb164e 0x201c55c864d0bc6)) (q (w 0x1ea026c7eb10aa 0xf455c87e10fb6 0x1b74472890f11da 0x44bc86db0dca) (w 0x14133827e80a7 0x1f543fa870f0ff6 0x41b5804d00a6 0x1fac55c880680a7))) (q (q (w 0x25e400287d480cf 0x19d402640698b2a 0x19c53285e30202 0x13600087eb100e) (w 0x235c1b6818b00a5 0x13423480690dca 0xc4021404d8002 0x10e32681b88063)) (q (w 0x2a2433883af0885 0x414233800106da 0x168c08d40538b22 0x1ec35d80b909be) (w 0x4326836b0bba 0x2c8c5738aa680d3 0x1a8447684411516 0x65c03486710ce6)))) (q (q (q (w 0x2b9c022405380a6 0x23b44f08a8b1646 0x19c4339804f11ca 0x14c0c5836d1512) (w 0x119c52187e5020a 0x1f8438587db0fbe 0x24a022c4e50002 0x178c33a88470c9a)) (q (w 0x299455c8b270202 0x1752022c001008a 0x62c133807b02ca 0x55c339836d06d6) (w 0x1fe43ff8467072e 0x1f543fa870f0ff6 0x1160008a43008a 0x4042f186750085))) (q (q (w 0x21e43978a651572 0x5c401887e71096 0x1c02680450002 0x10e0b288b48063) (w 0x1ee4012887d1055 0x186c2338a53068e 0x12b446289ab0cea 0x116069867315e2)) (q (w 0x1faa026c1a31445 0x26744fc404f8356 0x127c256818b04ce 0x114504836d06d6) (w 0x215439c886d08ce 0x77a022c00110fa 0x140c508863504ea 0xe1c2d78271004a))))) (q (q (q (q (w 0x23b44d587b91342 0x1b7448785e711a6 0x15dc144828b0dca 0x11a4103890515fe) (w 0x13c00280d3008a 0x96000841d0232 0x1164f1847505b1 0x1e9a021c04313f1)) (q (w 0x1dbc3cf404f8ede 0x231402f8ad080a7 0x13dc16b40698ce6 0x1e6c02140758b32) (w 0x70c3b782670f42 0x127c256885b009e 0x142338a09092e 0x62c0c4836b01a6))) (q (q (w 0x4029800106da 0x2c140348025160a 0x23c2012c031000e 0x10e00087e715a6) (w 0x231a027c5a514c1 0x215c2bd86a5168e 0x6e445a85e30d36 0xdb41b5818b04ce)) (q (w 0x1cbc43c884b0002 0x7543d44053955a 0x23b44d58b231056 0x1cbc0298673118a) (w 0x2ab4069884b10f2 0x1c01880250086 0x14c41f540078022 0x3400a8215004b)))) (q (q (q (w 0x13041948a6f002e 0xd82018c00712fa 0x6642d6404382fe 0xc441f405386da) (w 0x20c1ea84008063 0x2c12034c5c709e2 0x29542ae40318062 0x9c44e407b8002)) (q (w 0xa1414387f0804f 0x20e12e836080fb 0x171c034817f0b86 0x2265a880698b72) (w 0x229a049c365099a 0x2bfc04fc7cf02ee 0x178c46286750dba 0x260c195807d10ae))) (q (q (w 0x27a051c0050b7a 0x229457f867307b2 0x2d405184970caa 0x228a04fc0d3000a) (w 0x20a051c8670a4a 0x105424a85c7027e 0x28c2a685ad0b86 0x225a041c5b91306)) (q (w 0x214c4008083164e 0x1f442b85e30cea 0x24c00083651306 0x229433980528107) (w 0x27c06980011552 0x130426a84970126 0x290c3c240538106 0x178c3c1867510a6)))))))) (q (q (q (q (q (q (q (w 0x1dc44c78ab9164e 0xc4003800100a6 0x169c2d487a280a7 0x14d424384988107) (w 0x20c34c82fd05fe 0x216c023804c8127 0x13626680450b8e 0x53a049c0ad0125)) (q (w 0xff40998083123a 0x288c27784f108a2 0x133427285ab0b8e 0x27e42a887d0e76) (w 0x85c109848711bd 0xf2404182fd05fe 0x22742018459142e 0x6240c58197013e))) (q (q (w 0x21f442a827106d2 0x13942d580010f9e 0x283425a8a0a813f 0x84c2ff86250d5a) (w 0xa1c04182fd05fe 0xda40c581971552 0x211c3e38ac30107 0x41b2872b10ee)) (q (w 0x139406980070b56 0x194c2f2864b0cc2 0xc402f85e30cea 0xf241c380928147) (w 0x28c2018459142e 0x1b7457f809f009a 0x1a844df85e50cea 0x194c2f188c50cc2)))) (q (q (q (w 0x157402f82870c96 0x4644c08b510656 0x1c2d58001083a 0x14c01880d3000a) (w 0x29c276404d89ca 0x216c02380939446 0x11e02285c708ea 0x1e1c2f284550ef5)) (q (w 0xcb402f854f0ca6 0x11c3c18a150ee6 0xa9c1b285bd0b72 0x13241fb404781a6) (w 0x134483878b008e 0x11e0298031000e 0x13640e819900f5 0x1b744298aff114d))) (q (q (w 0x17c2f188c50cea 0x1360028001009a 0x198406982710105 0x212c32985e50c96) (w 0x19d4429872f10f2 0x20e000805f0bc6 0xcac2df88b70b79 0x19d442980830f92)) (q (w 0x1342ae805f0bc6 0x1c2d58001142a 0x1e02380530062 0x1c3178a1500f5) (w 0x1e0188053008e 0x28ea018cb1b06d9 0x2bfa023c36911c2 0x136000836d11c6))))) (q (q (q (q (w 0x105424a83030b79 0x28ac02640538972 0x3fc313813a80f7 0xb340178b230202) (w 0x1694472862911da 0x15dc2b585a10b46 0xdb401886710ce6 0x21f442a88bb0962)) (q (w 0xbe0c78001100e 0x15ac2c580311011 0x63c000802f009a 0x19c1388830805f) (w 0x83c18b83130f9e 0x1a2029c00100a6 0x63c1b28053167e 0x14e003802f0b8e))) (q (q (w 0x63c029864f0099 0xc4c4c34053800e 0x19e30c855d11a6 0x164432b89cb051a) (w 0x9c44e8459020a 0x1ec0668001100e 0x1c0c7802f00a6 0x1ebc51d886c804f)) (q (w 0x2ddc1b486750c36 0xbe0008007031e 0x24408680b102a5 0x183c2f7805b00ee) (w 0x148c1cc867f0d06 0x272c093801f0a5a 0x234c30d84250792 0x19d42b785890c52)))) (q (q (q (w 0x14bc1b6804d0ce6 0x9c162802f08d2 0x1c066818f0002 0x19cc46981f4803f) (w 0xdb40f086750dbe 0x400f80b5005e 0x19ca00fc007031e 0x12c41b680311466)) (q (w 0x9a017c7b1004f 0x4003818f019a 0x63c000802f0eb2 0x195a018c007019a) (w 0x136000828d020a 0x19a023c275008d 0x4142c889cb009a 0x290c08a8aed019a))) (q (q (w 0x1c20e8a6916ae 0x7c3eb8031003e 0x11a018c11906ca 0x7a023c18f0002) (w 0x1e9a026c03111d2 0xeac0228865008e 0x116018801f000e 0x14e3c981e50f55)) (q (w 0x234c02f84550fd1 0x14c51d8619118a 0x9c4374053819a 0x63c000802f008e) (w 0x125c579402f819a 0x17a025c7930096 0x11c3ef82751062 0xbc50a855d0096)))))) (q (q (q (q (q (w 0x63c0a5800106ca 0x1340188007019a 0xbe28d80450806 0x13942c980271679) (w 0x3340c780010b2e 0x2cda013c01f000e 0x142c3f287a712da 0x13dc2cb853b08ea)) (q (w 0x116000841d09fe 0x9c0228a430229 0x13400380cd031e 0x2522013c01f005e) (w 0x1f7c13a81d7050e 0x1d4029879f10d2 0x10e41d48a150aba 0xc4026802f004e))) (q (q (w 0x1c066818f0002 0x9e00f8aa9003e 0xbe43380470f51 0x1a018ca2d14d9) (w 0xc2022c027005e 0xc6253818f0002 0x102c50989c90ff1 0x19d447288d30c36)) (q (w 0x66c1b686710ce6 0x4018879f10c2 0x1142538465031e 0x274c3ef4031800e) (w 0x19cc33c88a50d86 0x1504495404586da 0x63c0008044808f 0x62538465019a)))) (q (q (q (w 0x7e00f88e90061 0x1c00f8001005d 0x1e42000c887004e 0x2902003c76b001e) (w 0x41449d400f872a 0x58c04e815e803f 0xc2c1ac8224804f 0x2b22017c1411202)) (q (w 0x1b404640318376 0x239c36c4045847a 0x2362026c36d0097 0xac3f24053823a) (w 0x16e3cb87a88057 0x17e00087af0f4a 0x2302033cb791131 0x764548404b8096))) (q (q (w 0x19c3f2407593d6 0x111c58983aa80cf 0x24aa03bc40f0862 0x168c57188cf0952) (w 0x3042e985db152e 0x236455981cd03b2 0x19cc46288ed13d6 0x180a03dc199155e)) (q (w 0xa543d283050062 0xcc4199855d0622 0x21c0f3802e8063 0xbe54982950622) (w 0x15dc55889e10f4d 0x15242da85af092e 0xbe078802f0f56 0xbc2ae85a5163d))))) (q (q (q (q (w 0x19cc47288ed0f4a 0xc40cc836d0ce2 0xbe3c887b10002 0x734137826100e9) (w 0x1b644f5807b0202 0x443988430fc6 0x239401e8673118a 0xc60cc836d0ce2)) (q (w 0xd542d8856b0749 0x103c1578077092e 0x23b433888e508e6 0x1d60cc836d0ce6) (w 0x21dc423827100f5 0x239401e802b1606 0xae0cc836d0ce2 0xa342d28a950f25))) (q (q (w 0x11cc20780750aba 0x19cc47688c50056 0x24b4018819906da 0x178c33a81768057) (w 0xf6082804c8063 0x1ebc017802b0f61 0x2ca454d402b80be 0xac3c8402f955e)) (q (w 0x27ac0678b2a8057 0xbc37b890f11b2 0x17e19d83391652 0x73c2d184a9119d) (w 0xab4060897a80eb 0x16d42bb84a90d16 0x1e5203bcab30b5e 0x2614034402b8056)))) (q (q (q (w 0x52c2d58b3506ca 0x25f2034c0011122 0x40a585ab166a 0x1bf43df89a480f7) (w 0x170423b8aeb0542 0xcc4199855d0632 0x12142e740838e76 0x11ac4c48b710ef2)) (q (w 0x215439c843910da 0x73449b82710332 0x12c5b780ff0202 0x16ac59a88910106) (w 0x229a025c14b0002 0x27aa018c0690062 0x12c457408383b6 0x1ec3f580310106))) (q (q (w 0x1f3c03488a7100e 0x134c3d240318056 0x224445404b92fa 0x40a583650206) (w 0x260c53780fc80d3 0x1ee199855d0632 0x155c2dc853914b1 0xfcc4c485c3092e)) (q (w 0x165c228899510c6 0x1ec0cc800106ca 0x4015803100d2 0x1f9c35987e480d3) (w 0x9c42cb879708e6 0x174410982fa80f7 0x33c06081cd0e46 0xa34199870113d6))))))) (q (q (q (q (q (q (w 0x2314305872f1096 0x27c432c818b032e 0x225c13881051606 0xccc2cb879708e6) (w 0x27c43d340878906 0x664179893d04e2 0x15c455f807b010e 0x293a03dc3650232)) (q (w 0x27c2043c473081e 0x21c3f2808984e2 0x1ec3cb87e70332 0x402584d3130a) (w 0x1e5c44b40918296 0x20c3cb88a2813b 0x2745818659118a 0x19a041c4d3010e))) (q (q (w 0x21c04181990112 0x1ec048833309a6 0x52c03489850aba 0x401580310096) (w 0xfcc30386c080cf 0x2abc3fc80698cee 0x1ff43cb82711002 0x2cec2dc85390002)) (q (w 0xc42d5814b00ce 0xf2033c0010056 0x11cc3e487c70332 0x43e285970f2e) (w 0x1ed44c2855d0666 0x12c03387c50f6e 0xae000802b0062 0x23b415680cf00ed)))) (q (q (q (w 0x19cc2bb85a3118a 0x15141388177135e 0x1a2c2d18a968063 0x43cb87a4807b) (w 0x161428384348097 0xa4c07882bf12b2 0x125c018879305ce 0x5dc33988ed0b6a)) (q (w 0x1e6c3d0804b0f52 0x151400087a50e06 0x1ea413889ae80cf 0xb9c2ae8a5f0b4a) (w 0x152400087a50a3e 0x1ea2033c0670f56 0x19c3c9804b0062 0x1ec43d0879b0e06))) (q (q (w 0xae3c887af0056 0x1e5c3d4806902ed 0x43d282710f3e 0x134c018c5b90a72) (w 0x1ebc01587a50f22 0x2d142d7402b8002 0x19cc47288ed15ea 0x7a025c36d0ce2)) (q (w 0x19e0658451125a 0x16a034c9f10ab9 0x19cc47685b50956 0x43d285451222) (w 0xac3b587910f5e 0x440787a480b7 0x16f425e821c80ef 0x166a03dc313052a))))) (q (q (q (q (w 0x1ec179879300ce 0x1dc3d3827100d2 0x1e440c7805b0f62 0x1e943d787950ed6) (w 0xac00083650232 0x258434e88f680cf 0x1ee00087a480d3 0x15c4041c4bd0429)) (q (w 0xb52018c7910062 0xac42f1867504e2 0x1e4c065803105a6 0x63c02d87b111d2) (w 0x19c015876b0f22 0x2082015c7af00f6 0xc61998a0711de 0xa5450089990941))) (q (q (w 0xcc4199855d061e 0x121c067854680b7 0x16bc0d68533015e 0xbfc47b88db12c2) (w 0x198446288ed05fa 0x16941b686710ce6 0x6d410d4067850e 0x1024243804f0602)) (q (w 0x2a2c2d7863f1556 0x9e433086f100fe 0x1a43aa864b0bc6 0xa1c2d2800511ee) (w 0x2362027c335066e 0x102409c407f9216 0x6bc0d686990602 0x9e42fd8a910c42)))) (q (q (q (w 0x235c48783730556 0x1437586f70cc2 0x128c0d94087850e 0x1a43aa85e30966) (w 0xdca044c8f7066e 0x18a44768675026e 0x3ec09086190c36 0x63c19883371236)) (q (w 0x13e02780668123 0x2764f088e713a1 0xccc14681991409 0x28e2d2855c813f) (w 0x22603380cb0111 0x2db203bc0770f5d 0x16d2054c3150546 0xaac545861f00ea))) (q (q (w 0x17c33988c511da 0x15041428105009a 0xa5409e8b1480bf 0x2a84054820c80eb) (w 0x2b6114814b01e2 0x2be3cf86e90301 0x2b43b58a430f52 0x11cc207858500ea)) (q (w 0x1ec438283650232 0x245459c40ad852a 0x1d454980e50942 0xa5418781eb162a) (w 0x83400380a880eb 0xc3c114814b01e2 0x2a3c05d8084800f 0xcc402d877f0572)))))) (q (q (q (q (q (w 0x41411486e90096 0x1dac0c7870500ea 0x4641b2802b000e 0x1ec52f847b0f62) (w 0x2bc3d8404b8f5e 0x1c3b5804b0f52 0x46405687a700ea 0x1ebc03d802b06ca)) (q (w 0xba003c7950e0a 0x186430d88ed0cea 0xe7c01a8049024a 0x1eaa017c19903da) (w 0x19bc038802f00be 0x3043b5800b0152 0x1fc05f80cb019e 0x1e9c082845d009a))) (q (q (w 0x297c3d48199127a 0x1e54003879305e6 0x1ec01583650232 0x1c0c3cd87a10f5e) (w 0x2322003ca150f62 0x52c14982e716ea 0x27dc5b98930805f 0x12e078822908f6)) (q (w 0x1dc3d3828d0139 0x1c2ae87950666 0xbcc025876a809b 0x214c3d48a5f009a) (w 0xccc4f088e50ce2 0xd9408c8795051a 0x157403d87af0056 0x12e03b87a7000e)))) (q (q (q (w 0x274c09280c90bd5 0x26448d80fb0122 0x2abc2758331066a 0x235c2f386c310a6) (w 0x249c37b86f509b6 0x18bc22e84ab140e 0xbc52f876b0f52 0x1ebc015822905ce)) (q (w 0x1c0c3cd87a100f6 0x1ec4003855d0b4a 0xbe02580770f4e 0x8a44968a5100cd) (w 0x1c0c3cd87a10056 0x1e4c003855d0f62 0x131c3d7847b005e 0x1ac04d404b80f6))) (q (q (w 0xdcc2fb80550cee 0x12a455583b91272 0x16c42d78a8b0936 0xcdc3cf808707e6) (w 0x19c06780c1066a 0x12c3d48199009e 0x1e8401582290296 0x15742d287030f36)) (q (w 0x1e4c03b87a7000e 0x222025c7b1005e 0x1e4c025876b031e 0x1ec4003855d005e) (w 0x8a43d0879b0e06 0x20c2de40078056 0x7c3d3402f94de 0x166c49e833308a2))))) (q (q (q (q (w 0xd9408c879505e6 0x7e3c980010f4a 0x2b042e380931499 0x131423d81d3135a) (w 0xbc1938b2d0e0a 0x12c26c87a88097 0x1574065801f050e 0xbc19383170f26)) (q (w 0x1e94596876b031e 0x46401587af000e 0xccc4f0401f8002 0x9c12a402b851a) (w 0x1aac1738aca8097 0xe3a026c2930d92 0x1652027c1ef03ce 0x19d447686df0d1e))) (q (q (w 0x159c27540558ce6 0x165434786f50d86 0x15455784ab0332 0x1ad41a4405b88da) (w 0x24e42ff89a9070a 0x15d42d081790132 0x23fc27585fd078a 0x281c54c85b50b62)) (q (w 0x179c47686c30072 0x1b9436e86e30d42 0x2abc123805b0db6 0x66423684ab00aa) (w 0x17e262842e80b7 0xea2033c47314f5 0x43b4406b88e6 0x6c3924077912a)))) (q (q (q (w 0x206200dc2e70526 0x144c534407b897a 0x234c4768a3480ff 0x13ac1f988288107) (w 0x64435f84b108ca 0x33423284b10106 0x2260f585b2810f 0x1dd2048c29712dd)) (q (w 0x197c1674087810e 0xa4c25740938afa 0x13cc0fc80928133 0x26e2a887128127) (w 0x541c5838f085d 0x2761a08017001a 0x3bc071870d0d19 0x1c437e40a9817e))) (q (q (w 0x2b60a2816314e6 0x12a057c4ab143d 0x3045ae404b8282 0x12e151804a816b) (w 0x29d205bc8ad1105 0x1a1c2d740b980e2 0x29a445c40bb85fe 0x16c02a8820817b)) (q (w 0x1604435405588da 0x235202dc2c30576 0x118446540c391ca 0x7401140c98b22) (w 0xdb447d8175012e 0x140cc8121024e 0x7615682890562 0x57a011c0050819))))))))) (q (q (q (q (q (q (q (q (w 0xc342de40978c26 0x34613a8aae819b 0x2362072ca6b13a5 0x5c11340fb8eb6) (w 0x1c14298872081fb 0x40606781dc81ff 0xeaa011c1af0045 0x13dc05e41038a26)) (q (w 0x45628c80bc821b 0x2f208dc5170179 0x7f405e411d89f6 0x4960ff80bc8247) (w 0x2f2098c1fb0179 0x291405e4137867a 0x4f63fb80bc8277 0x2f209fc5130409))) (q (q (w 0x67405e414f84b6 0x55628a80bc82a7 0x2f20abc2010179 0x60c05e416392d6) (w 0x2f608f80bc82cb 0x26200dc5130035 0x144c27e40998a26 0x59e2868688823f)) (q (w 0x11a4384805f0d5d 0x1b2c1c5838f08a2 0xe34288405f81fe 0x59a0b8c0ff071e) (w 0xe2c33781f10a52 0x1b4a0b3c0ff0722 0x3fc05f80cb0ca2 0x112c0b586c482e7)))) (q (q (q (w 0x46402f838f0722 0x1ae400086af02e6 0x5ae07f85ab0d6e 0x5cc0b5808b0e29) (w 0x16ac35c80010d5e 0x17e35b811900be 0x17c2de832102cd 0x6644ef866c8117)) (q (w 0xfac00c8b2d00b2 0x1b4c228847b01ea 0x7c3578173013a 0xa941a686b90002) (w 0x1adc04586c90b0a 0xe3c1c883bb077e 0x22e07f81190b56 0x1b4c5b082b50b79))) (q (q (w 0x250c35c80010d5e 0x3fc1dd83bf0116 0xd4401f81128117 0x25fc1be86d10662) (w 0x259415982b5034a 0x1abc07c80f70526 0x1b2c27283bb077e 0x4ca01fc0ff0cfa)) (q (w 0x10c435b847b0152 0xeec1df84c701e2 0xe3458b8283071e 0x143c34440a981fe) (w 0x169406485230a72 0x2c7452f86d10266 0x3d44b282b70566 0xfc58b86a90152))))) (q (q (q (q (w 0xeec1c583bf071a 0xfe07f86cb0722 0xeec1df861504f9 0xfe33e803f01fe) (w 0x4cc32e870d0e4d 0x4142c88a5f059a 0x63c4b282b30666 0xeec1df869501ea)) (q (w 0x2c5c3548283017e 0xe3436580010d5e 0x1a3409940a981fe 0x1adc064c45108f6) (w 0x2a426380f10862 0x2fc1c783bb077e 0x1ae400086af0506 0x10c2054c0ff0d96))) (q (q (w 0x1adc07a84c70192 0x435780a9154a 0xefc141803f0d72 0x2fc365838f0776) (w 0x111c386403f81fe 0xfc35540a988a2 0x116c170403f81fe 0x4357867d0116)) (q (w 0xac4b286aa8193 0x1c5406486db11ca 0xe3c1c8805f05be 0x9f2015c0ff06ca) (w 0x30c33840c985be 0x25941998b190b16 0xac35486ab0506 0xd9402f838f071a)))) (q (q (q (w 0x435782e11666 0xefc064402b81fe 0x3fc1c783910776 0xbdc015808a8187) (w 0xd9402f867d0186 0x15242948b4c8057 0x168c29c850f0d12 0x16d406781c70b42)) (q (w 0x2bc44f580b50b62 0x243c47680c30d6e 0x162c2ca86e50dba 0x112c24b84510d8a) (w 0xe041c586d30866 0xe3c1c883c1006e 0xac36880010d5e 0x3fc1dd83bf04fa))) (q (q (w 0xe3c1c680a880bf 0x73c574408b81fe 0x16d415581010b46 0x2d455d83550b62) (w 0xfc00c40a98a7a 0xe0405f801d007f 0x1b4c08c83c1006e 0x1b9446b890f0bce)) (q (w 0x125c00086af0b2a 0x1c32061c0ff000a 0x30c064c70902e2 0x30e00086af0232) (w 0x1aa2078c44b04f9 0x131c00c845d088e 0x1144219809d01ea 0xeec1c583bf071a)))))) (q (q (q (q (q (w 0x1abc1538119071e 0x1aa207bc0ff0002 0x4843628447020a 0x2bc413e86190896) (w 0x131c00c819900d2 0x27405f80f5092e 0xe2c1df838d0866 0x4641c783910776)) (q (w 0x3dc00086af054e 0x1afc4e9409d81fe 0xdd415540f58332 0x2a41aa85b50d12) (w 0xe2c07a88c511da 0xe441e080370702 0x11ec00c83eb01ee 0x1b2400086af013a))) (q (q (w 0xa1c078403781fe 0x2fc029861d0d8a 0x16401b84970da6 0x641f586a90332) (w 0x3dc04e847b08e6 0xefc364867d000e 0x1abc1c783910776 0x6607f85ab0002)) (q (w 0x46406440378186 0x14e00c80010d5e 0x2fc476896100bd 0x142ca898d0dba) (w 0x6602980370032 0x53201bc1190115 0x14e2ca858b12ca 0x1abc369858d00bd)))) (q (q (q (w 0xfa02fc0ff0002 0x17c43f869500aa 0x408c86dd11da 0xdc02980190d6e) (w 0x6435b83bb077e 0x13435b403781fe 0x4ea00cc0370032 0x1c1c883eb0a42)) (q (w 0xe3401b85ab0cfa 0x7a00cc01901fe 0x962c9867d004a 0x1b44012802b0265) (w 0x3fc1dd83bf0032 0x9607f808c8033 0x952015c0ff04ed 0x3fc4ba403781fe))) (q (q (w 0x13607f835a807f 0xe3a029c0ff1445 0x3fc1df405581fe 0x22e07f827a80bf) (w 0x542046c0ff0d55 0x3fc0b6409d81fe 0x30e07f84a08153 0x1c62064c0ff0da5)) (q (w 0x3fc21840f181fe 0x1d607f807481eb 0xca022c0ff0089 0x3fc056403381fe) (w 0x13e07f804e815b 0x51a025c0ff0095 0x3de00982230016 0x4ea07cc3170dad))))) (q (q (q (q (w 0x11e4175815700ba 0x17608685970b32 0x3fe08e829d0b09 0x406172829316d1) (w 0x24d2089c10d0b09 0x3da027c413009e 0x262090c11d122a 0x53a04cc2ef021e)) (q (w 0x10ca099c59f08f2 0xb0c2c182970066 0x253c075847d057a 0x11e40a9403385de) (w 0x23d41cd41478b3e 0x9c01b815e829b 0xde0a08096804f 0x2b5a04bc539026d))) (q (q (w 0xa0c2c2413781e6 0x1ae03585968283 0x5463d0853110c1 0x6320a9c4750319) (w 0x68c0c6415f88fe 0x5ae263818c82cf 0x6320b6c4cb0319 0x11c40c641718986)) (q (w 0x5d625b818c82e7 0x6320bbc4bb0319 0x67c0c641798342 0x6060d3818c82ff) (w 0x6320c1c4ed0319 0x13c40c6418589de 0x63627283e88317 0x135a0c8c4e50901)))) (q (q (q (w 0x13940d4419789ca 0x67617382588337 0x24a05dc5a50175 0x54c2cd40938b1e) (w 0x29c0c1419f85da 0x4340a641a1830a 0x1d2400087ba829b 0xbf433080788347)) (q (w 0x1d34199828d00f3 0x1d1c2978765033a 0x10542e087670b4a 0x57407e8045156a) (w 0x270410881bf043e 0x78c192823b0482 0x384365800b0e9e 0x116073800101da))) (q (q (w 0x3f609f81310501 0x7142bf8495002d 0x564039806d01fa 0x84403c40fd8466) (w 0x1e62d2828d0666 0x1e411f815d01f9 0x2c3a7874d0e8e 0xfb44be40fd8002)) (q (w 0xaa407e813f8ece 0x1b2c14b81e3064a 0x3b407080e70002 0x87c0124045808a) (w 0x4073871c81fb 0x98c0854045808a 0x26dc0b780b104e6 0x54414683330176))))))) (q (q (q (q (q (q (w 0x7cc16582c90b22 0x1bec4dc811d038a 0x2543a6828d0666 0x78c3a6833300f2) (w 0x1e63a38539052e 0x1e4154852f0ec9 0x1d3c0f183250e8e 0x3b407086cb0016)) (q (w 0x4fc02280e70002 0x38407680010d96 0x16f2022c0e70346 0x3b435c807987da) (w 0x3f204ac32501c2 0x584052c135014a 0x52400b83db13ba 0x78c19287ed026a))) (q (q (w 0x5a058c4f90016 0x20cc44180b107ae 0x78c04a88390a82 0x14e407080ed0d72) (w 0x123c01d823e8163 0x5f435c403b82ba 0x15042e088388177 0x2c401d80bb1066)) (q (w 0xa5c0f183250a72 0x2c607080ed0d72 0x56c12080a5047d 0x3f62498584814b) (w 0x196403088d31405 0xa34201833113c2 0x2d8a085c80d0fe6 0x42c0c380250262)))) (q (q (q (w 0x29407e816100da 0x1554049803b023a 0x1fcc08b828d020a 0xc940a580bf0552) (w 0xa5c0f180e70ea2 0x100c21c83bd0f32 0x20cc04a88390b4a 0x3b435c800b101a)) (q (w 0x14a441b403b81c2 0xee3cc88330076 0x59c012821f0471 0xb3a036c15b02fe) (w 0x2d54146810500c2 0x14bc41b82a90fe6 0x58411b81c503e6 0xb8c0bb806d01fa))) (q (q (w 0x251405d88390b4a 0x10e4201803b09f2 0x1d44192814b017e 0x203414b81e301ce) (w 0x38407686b90016 0x23d201dc0b10f32 0x38407686b9052e 0x15545924061905e)) (q (w 0x13e408e811f092a 0x1ae40f1832500c2 0x10541de80e101da 0x5dc2de882f02ee) (w 0x24fc4194061864a 0x16944eb83930a4e 0x2fc03080791072 0x78c0738751064a))))) (q (q (q (q (w 0x3b435c800b101a 0xec058879901c2 0x29404d879c8077 0x3b435c81e3064a) (w 0x1c4a030c03b01c2 0x5240b0406d82da 0xf540c54093826a 0x1cc0494095802e)) (q (w 0x2c19280170fda 0x18401d806d012a 0x18607080ed0d72 0x275c1c980b71029) (w 0x1e441c85a500c2 0xc9405f80b10076 0x20340f180e70ea2 0x38407686b90016))) (q (q (w 0x39c0d180450f32 0x2400981f08077 0x4e0a885d48013 0x177a022c1510d15) (w 0x5442ff406182a2 0x1ce0a885dc80db 0x237203cc1510b99 0x54445a409382a2)) (q (w 0x26e0a88996812b 0x72052c151119d 0x54401e401d82a2 0x2c64de8154807b) (w 0x19f205bc15f0dc1 0x26608081e70132 0x279c33e84f90fb9 0x51c08088eb0132)))) (q (q (q (w 0x9e0a280268133 0x9205dc1530751 0x1bb2076c1790302 0xfc1bd40fd87e6) (w 0xfe0bc81810116 0xa34199865b0edd 0x42e02985c68117 0x1e9205dc0bb029d)) (q (w 0xa34502406580ca 0x104c33e41178666 0xa7c55e80b901ea 0xbbc44440f5864a) (w 0x6640ca87690f1e 0x3d205bc0b7023f 0x1dc0c7878f02d6 0x62408f80b70ed2))) (q (q (w 0x9bc1308012816f 0x13412e80428027 0x6142e185c700a6 0x104c02a40438342) (w 0x14e0b9890c809b 0x21b202ac4b10105 0xb9404c40f591f2 0x1d2c3c6409993e6)) (q (w 0x4c60ca8a6c823f 0x14842cb829f02a9 0x235c06841358872 0x1e4429887c0827f) (w 0x3145458044828b 0x24ca022cb211532 0x5cc22440c5853a 0x4b4020812e828f)))))) (q (q (q (q (q (w 0x4b642888128083 0x1dba097c29f0b35 0x24aa0a4c5b511de 0x25ca0a8c4ab032a) (w 0x19c433988e511da 0x5d40d0810a82a7 0x166417580b08217 0x1e0c018889e8163)) (q (w 0x3920aac199022e 0x205c3a8415984ea 0x576018874c82b7 0x5220b0c01f0e8d) (w 0x526199808b012e 0x566235819902b1 0xe320b3c0010ec1 0x5b600b800d002a))) (q (q (w 0x165a0b7c545148d 0x3943ab40bb8176 0x12ac0a9882081cb 0x24ac13a874682a7) (w 0x114407241778a82 0x1d440ca82750b2e 0x1bb2072c7470956 0x5120bcc3f30a82)) (q (w 0x7ac0a2417d8746 0x166417380ba82ff 0x6164ab81448303 0x1120c3c3270289) (w 0xc7c274404591da 0x62e4a581448313 0x512076c12501d9 0xc6c0a241258416)))) (q (q (q (w 0x6861928144833b 0x5120d1c3150289 0x78c0a241a583d2 0x6a61878144834f) (w 0xcba0d5c54f0289 0x154c0a241af8452 0x6ce19581448363 0x512038c0710289)) (q (w 0x8a412b41b59402 0x6ee11a81448373 0x51204ec09d0289 0x8a412940a98152) (w 0x70e4cc8144837f 0x5120e2cabd0289 0x2c540a241c993b2 0x2e0058144839b))) (q (q (w 0x5120e7cb2d0289 0x1d40a2412b8256 0x246048814480eb 0x512044c0890289) (w 0x2e40a240ad815a 0x41e08381448173 0x512004c2290011 0x4840a240f781ee)) (q (w 0x4de09b81448243 0x5120e9c26d0289 0x1e240a240f981f2 0x2de05b814483ab) (w 0x75201fc03f0289 0xe7403b4027804e 0x1da0a2c2ef1082 0x1de097859b02be))))) (q (q (q (q (w 0xb0c14c81a50cf9 0x22ca0eac107057a 0x202c09a8105001e 0x1c92007c0590806) (w 0xa4c054801b01da 0x1da40ea80bf001e 0x11440af88a1020e 0x166c0cf819d112a)) (q (w 0x20ec3d98871025e 0x272007c14500ee 0x3c176819d007e 0x6e0b38832801f) (w 0xb9c3a385210175 0xfe2cc82ef0eae 0x1d5c01f85250035 0x10742cc82ef001e))) (q (q (w 0x10740c08af8807f 0x16600780010f32 0x1e6402c85211051 0x3e007803f0002) (w 0x3c01fc39d00c9 0x187c4778916801f 0x1663a687711006 0x23b44f0861f0ec1)) (q (w 0x1dbc338867311ca 0x1e1c13a806e80ef 0x1be0d08771023e 0x20243b3809f113d) (w 0x3540ac807a813b 0x29bc2dd84bd092e 0x11cc04e81870b7a 0x1ec403dc00f0b2e)))) (q (q (q (w 0x1ec017409d91d6 0xbe04e88eb030e 0x157403a8af902c1 0xbc2c9807b91d6) (w 0x103c1d4813a805f 0x160409d409d8afe 0x15741cf806f0582 0x3cc0d28137086a)) (q (w 0x27e07884730752 0x14c43fc811710c9 0x2be2054c00f0332 0x11cc054855d00ea) (w 0x16ac003809d01e2 0xda03ac593005e 0xcc06187450096 0xa540d48137011a))) (q (q (w 0x72403b8746806f 0x1d740d0828d0666 0x12e2d287450e9a 0xafc06f81a50d29) (w 0xcc177847d0342 0xdc2ae802f0096 0x1d1a01bcab100ea 0x2974064847d013e)) (q (w 0x1d401b85830532 0xdc0758b6a806f 0x3ac56e403780ea 0xa5c0d481208097) (w 0x5344f48af680eb 0x157408b878300ce 0x1d140cc800700ea 0x69c0e287710096)))))))) (q (q (q (q (q (q (w 0x16ac2c98037052e 0x16201bc00f005e 0x52c033814d0062 0x16ac2c980070b4a) (w 0x52c2d5815480cf 0x16940a5805880eb 0x1662c985ab000e 0x1de0b189150735)) (q (w 0x19c02cc07500b1 0x12c03b806782ba 0x3c14b81a7023a 0x1da025c037005e) (w 0x20b2033c067021a 0x134078847300b2 0xdc033817f034a 0x23ac025802f001e))) (q (q (w 0x1d600c86ca80cf 0x1643b081790ead 0x1d407986e7073e 0x3c4228847308fa) (w 0x12c03385830532 0xde01b802f001e 0x1ea025c15910d1 0x11a01bc593006e)) (q (w 0x66424b804b04ea 0x164c4758827000e 0xbc2d5800f006e 0x58c2168596800f) (w 0x23a401b800702fe 0x3403a400780fe 0x3dc026400d802a 0x13200ac1a9026e)))) (q (q (q (w 0x14aa017c1a5034e 0x202a01bc007030e 0x22842ae82a9022e 0x10442078015005e) (w 0xcc3b480b70b06 0x7240424015800e 0x69400c402f8582 0xb9c15481071242)) (q (w 0x11e00380330ed2 0x10cc438839f0461 0xa5c14c867d01e6 0x30c017404b8f66) (w 0xbe00380150096 0x4840e1833102a5 0x164018855c80b3 0x12c01781c50f1e))) (q (q (w 0x1ecc0078037117e 0x1c023880b002a 0x15740b28230802b 0xea443881170a42) (w 0x202c00a84731142 0x2dc0198769008e 0x3a00ac0070f66 0x564438402f8062)) (q (w 0xbc40580990ed2 0x6842ae878f0956 0xdc45f80150352 0x18c00780070f66) (w 0x21c41c400793b6 0xbe0c381a1002b 0x217c3ba817b1051 0xc403740338b7a))))) (q (q (q (q (w 0x6a42ae82c5001e 0xde13a836e8063 0x2d7a023c19502ed 0x12e3a382ef129e) (w 0x19202cc52705a1 0x118c4a84067800e 0x12940ca896300df 0x3c3d88b750f3e)) (q (w 0x1d60d4855d030e 0x18c03380010096 0x1d9c07287448097 0x1d9c252814880cf) (w 0x3c03280010e9a 0x28a40258063000e 0x1de09281b50aba 0x1da00dc01b1119))) (q (q (w 0x164003801b02fe 0x1de04587fc8037 0x240c253819500dd 0x296c3b888090ff2) (w 0x4cc0c380770116 0x22451c8a290aba 0x1c007817f039a 0x6c177804b00c6)) (q (w 0x21a422889d280df 0x1b0c344810f0082 0x28a437a81a5034e 0x1e1c4018835032a) (w 0x6a40d080310aba 0x223400784a50096 0x16403788b1000e 0xc600d82ef00c6)))) (q (q (q (w 0x2444a781d30d11 0x1040c380308083 0x16400d82ef00de 0xaf414c8b528037) (w 0xbb416181a51472 0x6e00d819d0122 0xc614a81a90575 0x22c409e808b00e9)) (q (w 0x1b4408387d1000e 0x273a020c01b01ba 0x1044378a6d124a 0x3c3c684a7032a) (w 0x10600d80e7017e 0x1afc43281310f05 0x12e252808308a6 0x15443486bf14d9))) (q (q (w 0x43b086e108a2 0x12a02ac195094a 0x271c370845113da 0x1a6c02384a505de) (w 0x42a085b50de2 0x28c0254047894a 0x271c370812b08a2 0x11c02a806705de)) (q (w 0x400d803b017e 0x16ac007800700ca 0xc405189e4808f 0x1e0c22881a70806) (w 0x3744e386e10d2a 0x2fc3a282ef01d2 0x3c25280010036 0xec023800700ca)))))) (q (q (w 0x11e00380650036 0x1d9c0c3818b1059 0x11c00380650002 0x16f402f81968097) (w 0x3c0c3817d14de 0x37407482ef000e 0xcc401b40558036 0x10440482dd0f62)) (q (w 0xa5c018855d0f1a 0x15436887d110de 0x3a406e86e10252 0x3c023804b05de) (w 0x1c032801b0076 0x63 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(2,974901),(3,136903493328940),(4,98967120666669),(5,102815277228076),(6,981896879825682497),(7,136901345148972),(8,2064508),(9,14610114067294798987270),(10,76169410888060816362831897),(11,14631403683),(12,729663412841750553),(13,136901345574956),(14,3568538506166380563053765629552914523060600838),(15,1148483880039546905),(16,4612235516959917588512),(17,37729437877598590521691979848138297912028869738500),(18,11678236816),(19,544750443698973219149466198060),(21,106115691405456),(23,475426103508721067370020700185),(24,1121501872478756908),(25,5131925055522198404370573774102553),(28,1261056276323049479),(29,7084364962158684577836),(30,119697676230352541602906178),(31,16710893652),(33,1148538865755619424),(34,1032535084664100760854926172166),(38,117112149655684),(39,1031443625975374005),(40,1860053724232704050),(41,118211795796064),(43,1139541012684013596),(44,101),(45,8449563652246419710116),(46,9335174023512558084198),(47,120407396073604),(48,1751925545827958790),(49,1572928),(50,1736788),(52,563000534916046868),(53,16711852231),(54,1805968741356404742),(56,86321126219820),(57,1841997538375368710),(60,1751958535203815490),(62,102266795630643),(64,846779546229547167),(73,163424709428498568361369796612),(74,14610114065644726198278),(75,125905088127078),(77,14462540113055049785350),(82,262470491963644302907209203716),(86,66499000599488434212601900),(87,1711436584387452957),(88,1121522215524966502),(89,16643981353),(90,169328347652115),(92,66498779238544706290884652),(93,9187509989582471741536),(94,139103590522982),(98,125908175741091),(102,139102986444987),(104,1441205211434917913),(108,954846687443263509),(122,977365239832690760),(124,1139527816263237676),(125,37782326460230224411271188),(126,37782916796574630238756893),(127,115461003173990),(128,1031424932129742981),(129,1630311),(132,2398315447853504561184),(133,9408825884671816949856),(134,15369789542),(136,118761685704851),(137,125908175700070),(138,124258102853734),(141,130857051668582),(142,15235047526),(145,100616522457190),(150,11364221272378262659097),(151,136903493353568),(153,75264081834660713387466854),(157,1017922379652022374),(159,1950111969327783961),(160,15168323635),(163,968391031967105120),(167,1031440876189433958),(168,4612172460517820334109),(171,1017922379652046950),(173,1121501872478748696),(176,1148501475916783656),(177,125907236061286),(180,12986944727638819987479),(181,121510330343520),(182,14631403719),(183,4612235486722341052452),(184,121510330736736),(185,119311441764448),(186,121510733455456),(192,9187509989582404632672),(193,120960776274016),(194,139103590424620),(196,871615572245188707933000826910),(197,139103590383660),(198,14027423841),(200,1117012018962038881),(201,262472608100405034160608231430),(205,7084274890716094791777),(209,103916399468588),(213,139104127590444),(215,9298023808194401501229),(216,139104127393836),(217,139100905775148),(219,2398342471099462352913),(220,131403116462125),(221,71636086706040582014279724),(223,11476983853),(224,124258908168355),(231,139102516387884),(260,4464643538976615112721),(335,136903762026592),(380,16711688375),(421,1441187618846138393),(454,109412279795844),(460,11953940561512800755716),(461,125908712857797),(495,84628386370159656816549908),(501,89070240825416),(541,2031656),(546,14564352199),(550,14631403592),(551,1031427681110368419),(559,117657945710681),(590,106389051204313617468227613),(654,103),(686,1523770),(696,139103590588621),(741,2028404381750012634529708617285636),(744,1825580282690812405835944039596036),(754,3514709),(755,3547417),(770,10200883224),(777,121510330343571),(778,17114341563),(781,3449113),(784,3219739),(795,3252517),(816,3383611),(832,3252549),(845,3449173),(865,3514721),(872,1134996176338190460),(876,1396149973036736534),(883,990909029164671124),(886,37782916796574630708518941),(916,2398315445104255696916),(923,136354743648297),(938,2398342471100536193044),(951,175926223028265),(1004,116556353445913),(1043,1245208),(1046,15302066200),(1055,1277980),(1065,1441205211435089945),(1091,254),(1095,1441187617906696224),(1122,3416373),(1126,208915598770235),(1131,3547457),(1133,169328750534692),(1140,16711606453),(1142,3416445),(1149,4464643538976615301152),(1150,1387137825644060713),(1159,3547445),(1163,1441187617638162457),(1164,100065961246871),(1167,106389051217824416216391709),(1169,2398315446753187594260),(1174,2089023),(1177,125908175700131),(1178,1031443625975373988),(1184,15385147560757058314260),(1187,1391648022005620768),(1191,846777897163366547),(1194,1531274456747122755),(1198,1396149973036736550),(1200,208915598639163),(1217,139102986395805),(1229,1139531116745236628),(1249,84628386370166254490329113),(1261,16711688373),(1295,208915598639149),(1303,139104060399829),(1304,119997251088368065889640454),(1323,176480005865580),(1329,990912328639144093),(1347,176479871082532),(1349,25502392427),(1366,563003285439946777),(1367,1441205211434975257),(1388,855786745887121574),(1394,208915598680141),(1400,1878069770264682516),(1406,228),(1410,1474612),(1412,16711852185),(1445,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1e640c580331065 0x56c0038065005e 0x56c00a8031001e 0x6c007803b0062) (w 0x1e4ed800700ca 0x3e028869712a9 0x218a006c0170019 0x224a00ac7570002)) (q (w 0x250200bc7670002 0x2c1f5401b8196 0xc62a180a4805f 0x24ca019c1690125) (w 0x71c04b4037852e 0x1060b981108077 0x112023c1950e51 0x2b9401e4045918a))) (q (q (w 0x23144768a311516 0xf613a8aaf0ce6 0x20fa025c0710069 0x5844434055839e) (w 0xbbc2c982ed0f32 0x184c01340678b32 0x1be4a388fc804f 0x295a03ac5c7110d)) (q (w 0x1be03783730aee 0x10a00ac0151051 0x5c41c404382ea 0x1de1e98182802f) (w 0x11b42288171085e 0x46422f87d9081e 0x1fe496888680f7 0x11445a5804107d5)))) (q (q (q (w 0x117c3ec840f08da 0x40c07f40418232 0x103c236804100a6 0x10608c845f0fb2) (w 0x51c48c84950899 0x117c3ec840f08da 0x10608c804100f6 0x1ec02081750899)) (q (w 0x20fa020c46d0fb2 0x7440b740538982 0x4c29f815080f7 0xe6433f868100f2) (w 0x127406b84db0786 0x1084211891f09d6 0x1bc437a869b0d86 0x12942018195015e))) (q (q (w 0x1e61ab88868027 0xc2041c615110d 0x233406781cb090e 0x236c05a8a8b0b62) (w 0x231447682ff055a 0x1dbc33886730cc2 0x8a018c2870b4a 0x82413c810908c2)) (q (w 0x1894310806d0136 0x142e881390c46 0xc0d683010002 0x198419a8337050e) (w 0x18404a81b68007 0x77c06086350c6e 0xcd419b80030b96 0x102001c887003e))))) (q (q (q (q (w 0xa1c028402388de 0x19ca020c0050b4a 0xa8c0134045808a 0x1940008826804f) (w 0x38c077805e80a3 0x16e2030c00b015a 0x1b600681b1099e 0x12f42dc81ab1059)) (q (w 0x149c00f408580da 0x42c1794087910e 0x21a2044c29f025e 0x19d430d80891386) (w 0x22bc0d9883f122e 0xa9c1b280870b7a 0x221c00f806d097a 0x1b451781ab010a))) (q (q (w 0x1560c78054810f 0x64c0c484390321 0xc03985a70d76 0x18440f834b11b6) (w 0x32c4cd883f0366 0x120c00e80bf019e 0x824399884f0b26 0x1b6c29181ab0a5e)) (q (w 0x179c48788fb04ce 0x235c1b686e30d86 0x16e400285950dca 0x154043806d097a) (w 0x3e40964003810a 0x243c00181cf107e 0x6ac00285950dca 0x1b425e80850b72)))) (q (q (q (w 0x2140438023010e 0x760b8800c8007 0x403281190005 0x14b4297879e8007) (w 0x15603f88528047 0x8c4438531003d 0x38c017406190de 0x186c41f83df01de)) (q (w 0x19cc33a855d0036 0x66455787290eaa 0x40328597053e 0x221c00f8275017e) (w 0x11448b402f8046 0x1160118887003e 0x221c00f802f0165 0x124025402f8046))) (q (q (w 0x114401381270032 0x20fc21b81a30016 0x2bc400d861b092e 0x248c3398675038e) (w 0x4032827501a2 0x221c00f8729005e 0x662ae81990046 0xa7c21b80430039)) (q (w 0x6e059888706ca 0x403281190032 0x8c0178887003e 0x19408c801a8033) (w 0xbc443801f0002 0x1514037401b8046 0x8c443801f04d2 0xf84006401d8332)))))) (q (q (q (q (q (w 0x214c5438020804f 0x14e40dd83050662 0x29c01a81c7004e 0x2e4040819b0142) (w 0xd94208804d00e2 0x68c00581990232 0x157437380cb107e 0x4032802f003a)) (q (w 0x19421a80190036 0x32005c02f0002 0x19425f811909a2 0x32c41f800b0002) (w 0x4fc37b400b8032 0x660118887003e 0x10430d80390079 0x221c00f86710cea))) (q (q (w 0x114402a81990046 0x644b08497086e 0x2c017800100ca 0x314403400b8036) (w 0x157402f80310666 0x104424a8a630286 0x20fc1cf816b0736 0x1ce42938045115e)) (q (w 0x7c000806510aa 0x660058023110e 0x22400683d700ed 0xa9c1b28019053e) (w 0x221c00080650232 0xf2005c0610016 0x7c298883d0e3e 0x1840058023110e)))) (q (q (q (w 0x20fc06580468017 0x221c00f800b0006 0x236c2ae40198046 0x19400c84d31306) (w 0x19cc46281d10002 0x2c001801f111e 0xe0cc8023110e 0x1cdc0018001007d)) (q (w 0x660118887003e 0x15c400680890165 0x7c00580030032 0x40328023110e) (w 0xe15383650232 0x164c443860502c1 0x2c2405840038006 0xaac01d85b48017))) (q (q (w 0x2a006c8c511da 0x221a001c0030a3a 0xd444434019869e 0x76070883e8037) (w 0x20fa00fc31d107d 0x6cc41f40218646 0x9e0a581ae8047 0x46a017c11d0381)) (q (w 0x92018c1bf0372 0xb7200cc01b0032 0x1e456c401b80f2 0x16ec02b85bc804b) (w 0xbc43d740238046 0x1b640478032806b 0x1d4198801912ba 0xce01a87468033))))) (q (q (q (q (w 0x10ea011c0230f61 0xd621d80b30a5e 0x2bf201cc1ef15f9 0x24d457e403b889e) (w 0xfe0b18afc807b 0x2bf2020c0bd15f9 0x43457e404380b6 0x11e0a78afc808b)) (q (w 0x2bf2024c13315f9 0x17457e404b8202 0x13e0278afc809b 0x2bf202ac11315f9) (w 0x60457e400b8016 0x16e05d8afc80af 0x2bf202ec18515f9 0xc57e4037806e))) (q (q (w 0x4e02c80128007 0x2c12006c00d15f9 0x1c001c0630006 0x45401e802e800f) (w 0x165c03581570276 0xbe01a804505f2 0x1ac02780370275 0xbc00188e90b2e)) (q (w 0x55a017c045006a 0x14c2de4037871a 0x253c00d8026807b 0x6e1728293021e) (w 0x48c01d8025004d 0x12c172801b0da2 0x9625280688037 0x62013c02f00c9)))) (q (q (q (w 0x1d3401986590d7e 0x31c06980db001a 0x12942d28025001e 0x166422880050b26) (w 0x165c041807d0aba 0x14c40114005806a 0x2c14013800510de 0xca002c0350006)) (q (w 0x164c55685a500f6 0x9c0088003160a 0x20c2ae807d000a 0xd40018b050b32) (w 0x360058034800b 0xbc006800500b5 0x7415e4005806a 0xe401b400f8532))) (q (q (w 0xbb401d8043001e 0xd40178045003e 0x43028066801f 0x14007806300ca) (w 0xd40058035005e 0xd417c80028003 0xd400088e90002 0x165568b048003)) (q (w 0x114400280fb0e99 0x3401a8b050b2e 0xbc06c84a70022 0x2c1400680270002) (w 0xbe401a802f00b6 0x1601a89db006a 0xd4001802f00ad 0x151423180fc8017))))))) (q (q (q (w 0x360328017002a 0x255438f801301e9 0x1bc4376869b07e6 0x1c2c98a1f0a8a) (w 0x3e22884a700c6 0x1674007801b0091 0x194005800d05de 0x140318003000e)) (q (w 0x601a802f0002 0x11c0b680210079 0x104017859905d2 0x2aa001c001006a) (w 0xc24015837906ee 0xa4066830d0922 0xe341528031005a 0xe4c01f8009037a))) (q (q (w 0xab432985e50852 0x50400180d9094e 0x11140b6802700aa 0x2c142288047031a) (w 0x165c02d805d0082 0x1142cc82e905da 0xbc01a8001009a 0xc02880628007)) (w 0xbc01a8001009a 0xa3a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h52 h56 h58 h63 h64 h84 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4043,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z964 u84 84),(R (R Z2060 u100 100) u120 120),Z3388⟩,⟨⟨(R u71 Z320 71),Z4128,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1233 u84 84) u120 120),(R Z2274 u100 100),Z3635⟩,⟨Z499,(R Z1472 u30 30),(R u52 Z2553 52),Z3898⟩,⟨(R u71 Z742 71),Z1659,(R u121 Z2943 121),Z3971⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1051,(R Z2138 u58 58),Z3443⟩,⟨⟨(R u71 Z365 71),(R Z4146 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1279 121),Z2336,Z3716⟩,⟨(R Z569 u28 28),Z1541,(R u52 Z2657 52),(R Z3916 u100 100)⟩,⟨Z794,(R Z1759 u100 100),(R u57 Z3110 57),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4083,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1128,Z2193,Z3527⟩,⟨Z443,(R Z1339 u122 122),Z2365,Z3760⟩,⟨Z631,(R Z1577 u63 63),(R u56 Z2764 56),(R Z3937 u63 63)⟩,⟨(R u65 Z851 65),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z3209 u122 122) u125 125),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z261,(R Z4103 u100 100),Z261,Z261⟩,Z1184,Z2233,Z3589⟩,⟨Z472,(R Z1392 u123 123),(R Z2407 u63 63),Z3861⟩,⟨Z702,Z1600,(R u56 (R u52 Z2871 52) 56),Z3954⟩,⟨Z888,Z1957,Z3331,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u57 Z2076 57),Z3401⟩,⟨⟨(R u71 Z330 71),Z4132,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1244 57),(R u37 Z2291 37),Z3663⟩,⟨Z512,(R Z1497 u125 125),(R (R Z2588 u116 116) u122 122),Z3902⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R u57 Z3002 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4067 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R Z2143 u58 58),Z3452⟩,⟨⟨(R u71 Z370 71),Z4151,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1309 u28 28) u30 30),Z2343,Z3739⟩,⟨Z576,Z1545,(R u52 Z2662 52),Z3922⟩,⟨Z809,(R Z1813 u100 100),(R u57 Z3124 57),(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u7 Z1141 7),(R (R Z2219 u111 111) u123 123),Z3534⟩,⟨Z451,(R Z1362 u28 28),Z2369,Z3801⟩,⟨(R Z651 u69 69),Z1583,Z2771,Z3941⟩,⟨Z865,(R u37 Z1910 37),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4108 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,Z2239,Z3610⟩,⟨Z480,Z1427,(R Z2460 u64 64),Z3868⟩,⟨(R u7 Z710 7),(R (R Z1627 u28 28) u30 30),(R (R u56 Z2883 56) u64 64),(R Z3959 u63 63)⟩,⟨Z907,(R u101 (R u71 Z1988 71) 101),Z3341,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u121 Z2096 121),Z3425⟩,⟨⟨(R u7 Z335 7),Z4137,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3689⟩,⟨Z535,Z1532,(R (R Z2593 u116 116) u122 122),Z3906⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),(R u57 Z3015 57),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1102 u30 30),(R Z2166 u122 122),Z3477⟩,⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2348,Z3752⟩,⟨Z599,Z1553,(R u56 (R u52 Z2666 52) 56),Z3926⟩,⟨(R u1 Z823 1),(R u52 Z1830 52),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3997 u84 84)⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,(R u71 Z1161 71),Z2223,Z3568⟩,⟨Z455,(R Z1366 u28 28),Z2373,Z3829⟩,⟨Z667,Z1589,Z2798,Z3945⟩,⟨Z875,(R u37 Z1915 37),Z3321,Z4015⟩⟩,⟨⟨⟨Z290,(R (R Z4113 u63 63) u100 100),Z290,Z290⟩,(R u56 Z1197 56),Z2250,Z3614⟩,⟨Z485,Z1439,(R (R Z2485 u111 111) u128 128),Z3876⟩,⟨(R u7 Z719 7),(R (R Z1631 u28 28) u64 64),(R u57 Z2922 57),Z3963⟩,⟨(R Z911 u84 84),(R u56 Z2025 56),Z3372,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1044 u5 5),(R u121 Z2109 121),Z3433⟩,⟨⟨(R u7 Z344 7),Z4141,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1271 121),Z2330,Z3708⟩,⟨Z546,Z1536,(R (R Z2644 u116 116) u123 123),Z3912⟩,⟨Z777,Z1735,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4077,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,Z2170,Z3510⟩,⟨⟨(R u65 Z424 65),(R Z4161 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1328,Z2358,Z3756⟩,⟨(R Z621 u5 5),Z1558,Z2753,Z3933⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4001⟩⟩,⟨⟨⟨Z161,Z4099,Z161,Z161⟩,(R u71 Z1172 71),Z2227,Z3574⟩,⟨Z459,Z1373,Z2383,Z3854⟩,⟨Z683,Z1594,Z2850,Z3949⟩,⟨Z881,(R u101 Z1937 101),Z3326,Z4019⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u56 Z1202 56),Z2259,Z3618⟩,⟨Z490,Z1461,(R u121 Z2523 121),Z3881⟩,⟨(R u7 Z725 7),Z1638,(R u57 Z2926 57),Z3967⟩,⟨Z926,(R u56 Z2031 56),Z3382,(R Z4038 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z966 u84 84),(R u57 Z2067 57),Z3390⟩,⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,Z2276,Z3641⟩,⟨Z500,Z1476,Z2560,(R Z3899 u84 84)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z3972⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1054,(R Z2140 u58 58),Z3445⟩,⟨⟨(R u71 Z367 71),Z4147,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1280 121),Z2339,Z3718⟩,⟨(R Z570 u28 28),Z1542,(R u56 (R u52 Z2658 52) 56),Z3919⟩,⟨Z799,(R Z1760 u100 100),(R u57 Z3111 57),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4085,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),Z2194,Z3528⟩,⟨Z444,(R Z1340 u122 122),Z2366,Z3762⟩,⟨Z632,(R Z1579 u63 63),(R u56 Z2767 56),(R Z3938 u63 63)⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨Z264,(R Z4105 u100 100),Z264,Z264⟩,Z1187,Z2234,Z3591⟩,⟨Z473,(R Z1393 u123 123),(R Z2408 u63 63),Z3863⟩,⟨Z703,Z1603,(R u56 (R u52 Z2872 52) 56),Z3955⟩,⟨Z895,(R u37 (R u7 Z1962 7) 37),Z3333,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4049 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u52 Z986 52),(R u57 Z2083 57),Z3405⟩,⟨⟨(R u71 Z331 71),Z4133,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1245 57),(R u37 Z2296 37),Z3665⟩,⟨Z515,(R Z1498 u125 125),(R (R Z2589 u116 116) u122 122),Z3903⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),(R u57 Z3003 57),Z3977⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1080,Z2145,Z3454⟩,⟨⟨Z386,(R Z4152 u63 63),Z386,Z386⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2345,Z3742⟩,⟨Z588,Z1546,(R u52 Z2663 52),Z3923⟩,⟨Z811,(R Z1814 u100 100),Z3158,(R Z3993 u84 84)⟩⟩,⟨⟨⟨Z152,Z4089,Z152,Z152⟩,(R u7 Z1143 7),(R Z2220 u123 123),Z3563⟩,⟨Z452,(R Z1363 u28 28),Z2370,Z3823⟩,⟨Z652,Z1585,Z2773,Z3942⟩,⟨Z866,(R u37 Z1911 37),Z3317,Z4011⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4109 u100 100),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1194,Z2241,Z3611⟩,⟨Z482,Z1430,(R Z2461 u64 64),Z3873⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2919 57),(R Z3960 u84 84)⟩,⟨Z908,(R u101 (R u71 Z1997 71) 101),Z3351,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4053 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u121 Z2100 121),Z3427⟩,⟨⟨(R u7 Z337 7),Z4138,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3690⟩,⟨Z540,Z1533,Z2594,Z3907⟩,⟨Z772,Z1712,Z3052,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1105,(R Z2167 u122 122),Z3479⟩,⟨⟨Z410,(R Z4157 u63 63),Z410,Z410⟩,Z1317,Z2349,Z3753⟩,⟨Z602,Z1554,(R u37 Z2710 37),Z3927⟩,⟨(R u1 Z827 1),Z1831,(R (R Z3182 u30 30) u64 64),(R (R Z3998 u63 63) u84 84)⟩⟩,⟨⟨⟨Z158,Z4094,Z158,Z158⟩,(R u71 Z1167 71),Z2224,Z3569⟩,⟨Z456,Z1368,Z2374,Z3830⟩,⟨(R Z673 u30 30),Z1590,Z2799,Z3946⟩,⟨Z876,(R u101 Z1932 101),Z3322,(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z293,Z4114,Z293,Z293⟩,Z1199,Z2252,Z3615⟩,⟨Z486,(R Z1441 u84 84),(R u57 Z2490 57),Z3877⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2923 57),Z3964⟩,⟨Z917,(R u56 Z2028 56),Z3373,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4057,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),Z2112,Z3434⟩,⟨⟨Z360,Z4142,Z360,Z360⟩,(R u121 Z1274 121),Z2332,Z3710⟩,⟨Z547,Z1537,(R u56 (R u52 Z2648 52) 56),Z3913⟩,⟨Z778,Z1755,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4078 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,Z2189,Z3519⟩,⟨⟨(R u65 Z431 65),Z4165,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1336 u122 122),Z2359,Z3757⟩,⟨(R Z625 u5 5),Z1559,(R u56 Z2755 56),Z3934⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4002⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,(R u71 Z1174 71),Z2229,Z3575⟩,⟨Z460,(R Z1389 u123 123),Z2389,Z3858⟩,⟨Z689,Z1595,(R (R Z2855 u117 117) u120 120),Z3951⟩,⟨Z882,(R u101 Z1938 101),Z3327,Z4020⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4120,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1210,Z2261,Z3619⟩,⟨Z493,(R Z1468 u30 30),(R u121 Z2529 121),Z3895⟩,⟨(R u71 Z733 71),(R Z1654 u128 128),(R u57 Z2928 57),(R Z3968 u100 100)⟩,⟨Z956,Z2033,Z3384,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z968 u84 84),(R u57 Z2070 57),Z3395⟩,⟨⟨(R u71 Z327 71),(R Z4130 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3644⟩,⟨Z503,(R Z1495 u125 125),Z2573,(R Z3900 u84 84)⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1072 u69 69) u117 117),(R Z2141 u58 58),Z3446⟩,⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1282,Z2341,Z3722⟩,⟨(R Z571 u28 28),Z1543,(R u56 (R u52 Z2659 52) 56),Z3920⟩,⟨Z800,(R Z1761 u100 100),(R u57 Z3112 57),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2198,Z3530⟩,⟨Z446,Z1341,Z2367,Z3763⟩,⟨Z635,Z1581,(R u56 Z2768 56),Z3939⟩,⟨Z859,(R u37 Z1908 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨Z267,(R Z4106 u100 100),Z267,Z267⟩,(R u56 Z1189 56),Z2236,Z3608⟩,⟨Z476,Z1423,Z2435,Z3864⟩,⟨Z704,Z1606,(R u56 Z2875 56),Z3957⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),Z3337,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4050,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u52 Z989 52),Z2086,Z3408⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4134,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1248 57),Z2299,Z3666⟩,⟨Z519,Z1530,(R (R Z2591 u116 116) u122 122),Z3904⟩,⟨Z768,(R u101 (R u65 Z1698 65) 101),(R u57 Z3013 57),Z3978⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1098 u30 30),Z2154,Z3458⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2346,Z3746⟩,⟨Z595,Z1547,(R u56 (R u52 Z2664 52) 56),Z3924⟩,⟨(R u1 Z817 1),(R u52 Z1824 52),(R (R Z3179 u58 58) u64 64),(R Z3994 u84 84)⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,(R u7 Z1146 7),(R (R Z2221 u111 111) u123 123),Z3564⟩,⟨Z453,(R Z1364 u28 28),Z2371,Z3827⟩,⟨Z654,Z1586,Z2796,Z3943⟩,⟨Z869,(R u37 Z1912 37),Z3318,Z4012⟩⟩,⟨⟨⟨Z287,(R Z4111 u100 100),Z287,Z287⟩,(R u56 Z1195 56),Z2242,Z3612⟩,⟨Z483,Z1433,(R (R Z2482 u111 111) u128 128),Z3874⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2920 57),Z3961⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),Z3353,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u121 Z2102 121),Z3428⟩,⟨⟨(R u7 Z338 7),(R Z4139 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1268 121),(R (R Z2325 u111 111) u125 125),Z3701⟩,⟨Z541,Z1534,(R (R Z2641 u116 116) u123 123),Z3908⟩,⟨Z774,Z1726,(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,Z1109,(R Z2168 u122 122),Z3488⟩,⟨⟨(R u65 Z415 65),Z4159,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1320,Z2353,Z3754⟩,⟨Z605,Z1555,(R u37 Z2719 37),Z3928⟩,⟨(R u1 Z830 1),(R u37 Z1875 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨Z159,Z4097,Z159,Z159⟩,(R u71 Z1169 71),Z2225,Z3570⟩,⟨Z457,Z1369,Z2375,Z3833⟩,⟨(R Z675 u30 30),Z1591,(R (R Z2800 u117 117) u120 120),Z3947⟩,⟨Z878,(R u101 Z1934 101),Z3323,Z4017⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4115,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u56 Z1200 56),Z2255,Z3616⟩,⟨Z487,(R Z1445 u84 84),(R u57 Z2506 57),Z3878⟩,⟨(R u7 Z722 7),Z1633,(R u57 Z2924 57),Z3965⟩,⟨Z919,Z2029,Z3375,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z2117,Z3437⟩,⟨⟨(R u71 Z362 71),Z4144,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1276 121),Z2333,Z3713⟩,⟨Z550,Z1538,(R u56 (R u52 Z2653 52) 56),Z3914⟩,⟨Z782,Z1757,(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4079 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,Z2191,Z3522⟩,⟨⟨Z436,(R Z4166 u63 63),Z436,Z436⟩,(R Z1337 u122 122),Z2361,Z3758⟩,⟨Z628,Z1564,Z2758,Z3935⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4003⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4101 u63 63),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u71 Z1175 71),Z2230,Z3578⟩,⟨Z469,(R Z1390 u123 123),Z2404,Z3859⟩,⟨Z696,Z1597,(R (R Z2856 u117 117) u120 120),Z3952⟩,⟨Z884,(R u101 Z1939 101),Z3328,Z4021⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4126,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1222,Z2265,Z3620⟩,⟨Z494,(R Z1469 u30 30),(R Z2537 u117 117),Z3896⟩,⟨(R u71 Z736 71),(R Z1655 u128 128),(R (R u57 Z2929 57) u58 58),Z3969⟩,⟨Z958,Z2052,Z3385,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,(R u57 Z2074 57),Z3397⟩,⟨⟨(R u71 Z328 71),(R Z4131 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1242 57),(R u37 Z2285 37),Z3661⟩,⟨Z509,(R Z1496 u125 125),Z2577,Z3901⟩,⟨(R Z754 u111 111),(R u37 (R u1 Z1677 1) 37),(R u57 Z3001 57),Z3974⟩⟩,⟨⟨⟨Z61,Z4066,Z61,Z61⟩,(R (R Z1075 u69 69) u117 117),(R Z2142 u58 58),Z3449⟩,⟨⟨(R u71 Z369 71),Z4150,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1288,Z2342,Z3724⟩,⟨(R Z572 u28 28),Z1544,(R u56 (R u52 Z2660 52) 56),Z3921⟩,⟨Z804,Z1788,(R u57 Z3123 57),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),(R (R Z2217 u111 111) u123 123),Z3531⟩,⟨Z450,Z1358,Z2368,Z3764⟩,⟨(R Z647 u69 69),Z1582,Z2770,(R Z3940 u84 84)⟩,⟨Z864,(R u37 Z1909 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4107 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1191 56),Z2238,Z3609⟩,⟨Z478,Z1424,(R Z2458 u64 64),Z3866⟩,⟨Z705,Z1614,(R u56 (R u52 Z2878 52) 56),Z3958⟩,⟨Z899,(R u37 (R u7 Z1973 7) 37),Z3339,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z991 u28 28),(R u121 Z2093 121),Z3422⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,(R u57 Z1250 57),(R u101 Z2307 101),Z3670⟩,⟨Z522,Z1531,(R Z2592 u122 122),Z3905⟩,⟨Z770,(R u101 (R u65 Z1703 65) 101),(R u57 Z3014 57),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1100 u30 30),(R Z2164 u122 122),Z3469⟩,⟨⟨(R u1 Z392 1),Z4155,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1312 u28 28) u58 58),Z2347,Z3750⟩,⟨Z596,Z1550,(R u56 (R u52 Z2665 52) 56),Z3925⟩,⟨(R u1 Z821 1),(R u52 Z1828 52),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3996 u84 84)⟩⟩,⟨⟨⟨Z156,Z4091,Z156,Z156⟩,(R u7 Z1149 7),(R (R Z2222 u111 111) u123 123),Z3566⟩,⟨Z454,(R Z1365 u28 28),Z2372,Z3828⟩,⟨Z661,Z1588,Z2797,Z3944⟩,⟨Z873,(R u37 Z1913 37),Z3319,Z4014⟩⟩,⟨⟨⟨Z288,(R Z4112 u100 100),Z288,Z288⟩,Z1196,Z2243,Z3613⟩,⟨Z484,Z1436,(R (R Z2484 u111 111) u128 128),Z3875⟩,⟨(R u7 Z716 7),(R (R Z1630 u30 30) u64 64),(R u57 Z2921 57),Z3962⟩,⟨Z910,Z2011,Z3359,(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4055,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u121 Z2106 121),Z3432⟩,⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1270 121),Z2329,Z3707⟩,⟨Z543,Z1535,(R (R Z2642 u116 116) u123 123),Z3910⟩,⟨Z775,Z1727,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R Z3983 u84 84)⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,Z1112,(R Z2169 u122 122),Z3491⟩,⟨⟨(R u65 Z418 65),Z4160,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1322,Z2356,Z3755⟩,⟨Z609,Z1556,Z2722,Z3930⟩,⟨Z833,(R u37 Z1885 37),Z3204,Z4000⟩⟩,⟨⟨⟨Z160,Z4098,Z160,Z160⟩,(R u71 Z1171 71),Z2226,Z3572⟩,⟨Z458,Z1372,Z2377,Z3841⟩,⟨(R Z678 u30 30),Z1592,Z2806,(R Z3948 u100 100)⟩,⟨Z879,(R u101 Z1936 101),Z3324,Z4018⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1201 56),Z2256,Z3617⟩,⟨Z488,Z1447,(R u121 Z2516 121),Z3879⟩,⟨(R u7 Z723 7),Z1637,(R u57 Z2925 57),Z3966⟩,⟨Z922,(R u56 Z2030 56),Z3380,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1050,Z2130,Z3439⟩,⟨⟨(R u71 Z364 71),Z4145,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1277 121),Z2335,Z3715⟩,⟨(R Z567 u28 28),Z1539,(R u56 (R u52 Z2654 52) 56),(R Z3915 u100 100)⟩,⟨Z788,Z1758,(R (R (R Z3104 u116 116) u122 122) u128 128),(R (R Z3987 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4080 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1127,Z2192,Z3524⟩,⟨⟨Z440,(R Z4167 u63 63),Z440,Z440⟩,(R Z1338 u122 122),Z2362,Z3759⟩,⟨Z629,Z1565,Z2762,Z3936⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),(R (R Z3208 u125 125) u128 128),Z4004⟩⟩,⟨⟨⟨Z247,(R Z4102 u63 63),Z247,Z247⟩,Z1182,Z2231,Z3579⟩,⟨Z470,(R Z1391 u123 123),(R Z2406 u63 63),Z3860⟩,⟨Z701,Z1598,(R u56 Z2869 56),Z3953⟩,⟨Z887,(R u101 Z1941 101),Z3330,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4127,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1230 u84 84) u120 120),Z2268,Z3632⟩,⟨Z496,(R Z1470 u30 30),Z2541,Z3897⟩,⟨(R u71 Z739 71),(R Z1658 u128 128),(R u121 Z2942 121),Z3970⟩,⟨Z961,(R (R Z2058 u100 100) u120 120),Z3386,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
