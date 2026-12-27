import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126459138850916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 12544200349672429731860) (lf 3522835)) (node (lf 2214731785) (lf 26941055115281) (lf 68725718556749) (lf 3211615)) (node (lf 118209782210711) (lf 35738222026805) (lf 1071984270166999238) (lf 100065759117336)) (node (lf 123705863954589) (lf 15369543813) (lf 1859763) (lf 138550679928886))) (node (node (lf 11074084997) (lf 57727112224777) (lf 118761685926086) (lf 3457321)) (node (lf 12013707411) (lf 3557187619) (lf 139103053717661) (lf 3211631)) (node (lf 119307817394325) (lf 68723570745373) (lf 16712016103) (lf 105563585773596)) (node (lf 2617548835) (lf 972891882010476680) (lf 16712007896) (lf 117660629778496))) (node (node (lf 22541666230281) (lf 10994736874783114616866) (lf 136903762043093) (lf 3522871)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 123709555343520) (lf 3375485)) (node (lf 837756402579759250) (lf 140200551866551) (lf 7315693613) (lf 125355600674856)) (node (lf 24741763391493) (lf 15906480325) (lf 1024097) (lf 15435874371))) (node (node (lf 9887797121270329483268) (lf 1433647) (lf 136904298930329) (lf 3195211)) (node (lf 6641530511650192507012) (lf 11437512784544503578662) (lf 13134568226422340206628) (lf 1105999)) (node (lf 6375858207) (lf 581699) (lf 131407076245678) (lf 123157382692916)) (node (lf 99517145063557) (lf 6107603027) (lf 3482023) (lf 125358553464916)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 121510599237781) (lf 3490073)) (node (lf 11879456909) (lf 97318524526761) (lf 139103322218715) (lf 3375461)) (node (lf 7896026205551422750854) (lf 68723570860085) (lf 7047274597) (lf 13087473688)) (node (lf 88521223381137) (lf 1630279) (lf 8121147479) (lf 13893058618))) (node (node (lf 13221666949) (lf 10920940892388331929608) (lf 118211594469526) (lf 3457325)) (node (lf 14161207443) (lf 3691405331) (lf 9298167940976811344028) (lf 3482023)) (node (lf 972861642219094152) (lf 34638576148511) (lf 136904835899561) (lf 126454307012636)) (node (lf 11476967587) (lf 1044953874766004360) (lf 2072701) (lf 136352327729216))) (node (node (lf 92919001325701) (lf 102266259726498) (lf 123709622509721) (lf 3350935)) (node (lf 117108525670547) (lf 1387141674136125460) (lf 7181475939) (lf 3473789)) (node (lf 51129237020685) (lf 140200551833759) (lf 139104127590605) (lf 17047027752)) (node (lf 55528894341157) (lf 663631) (lf 8120967233) (lf 16913031292))) (node (node (lf 112711552966797) (lf 4228243499) (lf 104576584825608357357961242) (lf 3244369)) (node (lf 1237015) (lf 104465887019174) (lf 128108474179749) (lf 14362402902)) (node (lf 10671579287) (lf 1630403) (lf 1007735) (lf 138550545711156)) (node (lf 125906229502117) (lf 14430150867) (lf 3211529) (lf 17047388244)))) (node (node (node (node (lf 1597587) (lf 17047683192) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 990909030104334484) (lf 3178785)) (node (lf 11879587985) (lf 97318390276241) (lf 139103053766813) (lf 3506533)) (node (lf 48930482233353) (lf 35738221977645) (lf 7047274537) (lf 125354526933016)) (node (lf 123705863938193) (lf 8486466157489704943750) (lf 7986667575) (lf 125356808634426))) (node (node (lf 319495) (lf 1044931881915957412) (lf 48934106603545) (lf 3424565)) (node (lf 46731190509587) (lf 12550840499) (lf 12913153249393756454942) (lf 3252619)) (node (lf 32437673631771) (lf 140200686117051) (lf 7181459499) (lf 100066832859176)) (node (lf 12013854883) (lf 1794243) (lf 2072796) (lf 14227767363))) (node (node (lf 10268844169) (lf 97318390292645) (lf 15101272277) (lf 3547567)) (node (lf 117108525703317) (lf 99517816152213) (lf 106993846205060452603936802) (lf 10470088732)) (node (lf 720662262378037388) (lf 106115691323553) (lf 130307430383788) (lf 13892943916)) (node (lf 99517145063587) (lf 1695943) (lf 3195139) (lf 16643981391))) (node (node (lf 1302673) (lf 16040468655) (lf 120960977617050) (lf 3473749)) (node (lf 30238650343447) (lf 1531963) (lf 1062975421309026468) (lf 15301927012)) (node (lf 53328528793629) (lf 55531042086981) (lf 1007715) (lf 13087719478)) (node (lf 8412490009117514285188) (lf 14430134419) (lf 3244301) (lf 136353804124246)))) (node (node (node (lf 2483101701) (lf 1384489) (lf 103367511405016791359471638) (lf 3162407)) (node (lf 1204243) (lf 864788446912512144) (lf 139103322218701) (lf 3457383)) (node (lf 10330573015638421438472) (lf 68723839311901) (lf 8121032745) (lf 17046896664)) (node (lf 123708011454617) (lf 15638143175) (lf 2040040) (lf 17047175226))) (node (node (lf 1368199) (lf 1044931881915941000) (lf 66526963769429) (lf 3359031)) (node (lf 46732801155093) (lf 12282388643) (lf 123709890961569) (lf 3473785)) (node (lf 120407194837147) (lf 140200686117039) (lf 7315742765) (lf 13892911144)) (node (lf 55528088969251) (lf 6241755149) (lf 17114710206) (lf 15033172035))) (node (node (lf 24740957921293) (lf 792728653582860428) (lf 14564368537) (lf 3211591)) (node (lf 99516339626117) (lf 99517749035156) (lf 1035953273856082082) (lf 12214919222)) (node (lf 4228128799) (lf 106115624206496) (lf 7449960495) (lf 17047060524)) (node (lf 125906229436579) (lf 123709085556881) (lf 3326211) (lf 2080847))) (node (node (lf 927837191354318982) (lf 16040452263) (lf 51133398294557) (lf 3408215)) (node (lf 100615985504407) (lf 104466155454634) (lf 108203214755541699262988326) (lf 16912539772)) (node (lf 53330676293657) (lf 15369609413) (lf 811059) (lf 123157516910646)) (node (lf 30239724216359) (lf 51132995624981) (lf 3260687) (lf 126458870415456))))) (node (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 12544182333624451366932) (lf 3375385)) (node (lf 3288473609) (lf 3288703017) (lf 68725718556701) (lf 3318163)) (node (lf 6715326495144419672198) (lf 68723839311931) (lf 1071984270166999206) (lf 102264782405656)) (node (lf 106113677910169) (lf 125908377247941) (lf 1728691) (lf 17047142454))) (node (node (lf 10000375941) (lf 10920940892388331929636) (lf 118761685926038) (lf 3522857)) (node (lf 14161191059) (lf 3557187603) (lf 139103053652125) (lf 3285391)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 136904835915945) (lf 13087506460)) (node (lf 6644129827) (lf 1044949476048404616) (lf 8389615675) (lf 123158187999296))) (node (node (lf 9739988966106397196292) (lf 102816082665643) (lf 119311441764505) (lf 3359035)) (node (lf 99516071190675) (lf 1482805) (lf 1013430876934635680) (lf 3391869)) (node (lf 981886983952621714) (lf 140200551866543) (lf 8389500973) (lf 126455112319016)) (node (lf 55528357437477) (lf 15906611405) (lf 1024065) (lf 16643981379))) (node (node (lf 95117487743109) (lf 3288719399) (lf 16711884953) (lf 3244363)) (node (lf 7822122132367603810436) (lf 11437512784544503578646) (lf 13134550210374361710628) (lf 1695879)) (node (lf 10805829787) (lf 680003) (lf 139654017433774) (lf 125356405981236)) (node (lf 125906229469349) (lf 5704933395) (lf 3514795) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 990910679573217476) (lf 3522841)) (node (lf 10805715081) (lf 106114751783085) (lf 123709890977949) (lf 3391845)) (node (lf 1253401) (lf 33539064438813) (lf 66527500755045) (lf 116558433779736)) (node (lf 106113677893785) (lf 12027664488512300269574) (lf 8121147447) (lf 116560715481146))) (node (node (lf 13221798021) (lf 10920940892388331913224) (lf 1777753) (lf 3522861)) (node (lf 12013756563) (lf 3959840803) (lf 9298167940976811278492) (lf 3359091)) (node (lf 972865490711134344) (lf 106115691405495) (lf 15638241449) (lf 136349911810076)) (node (lf 12013838499) (lf 12175328519692063703106) (lf 14020088513050138345532) (lf 138551351017536))) (node (node (lf 10268778629) (lf 1417261) (lf 16711885015) (lf 3375425)) (node (lf 117110136283283) (lf 1387137825643986964) (lf 6778806307) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 9371806279240076607646) (lf 139104127590573) (lf 102266124582956)) (node (lf 55528894275589) (lf 647239) (lf 794689) (lf 2080963))) (node (node (lf 918828891648401540) (lf 4228243495) (lf 14832853203) (lf 3375445)) (node (lf 17044108140563) (lf 104465887019158) (lf 1062977070778040516) (lf 15033171975)) (node (lf 12819095707) (lf 1728707) (lf 974947) (lf 17047126068)) (node (lf 125905692565637) (lf 14698586323) (lf 3227913) (lf 123159664394326)))) (node (node (node (node (lf 1597603) (lf 17047715964) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 990910679573102740) (lf 3277089)) (node (lf 14027071633) (lf 106114751766673) (lf 123709890928845) (lf 3539301)) (node (lf 10330573015638421454868) (lf 35738221977629) (lf 8121032805) (lf 126454038577176)) (node (lf 123708011454621) (lf 14027382981) (lf 2039929) (lf 126456320278586))) (node (node (lf 581639) (lf 8560081976655523119240) (lf 66526963769431) (lf 3473717)) (node (lf 29139004497941) (lf 12148170915) (lf 1843297) (lf 3375481)) (node (lf 32437539397651) (lf 106115691372719) (lf 109412288176133265261609002) (lf 102265856147496)) (node (lf 8338730055520019054755) (lf 119860593524930) (lf 16980476124) (lf 14228676692))) (node (node (lf 11342585993) (lf 130303739125925) (lf 136904298930389) (lf 3178821)) (node (lf 99516071190661) (lf 12148162724) (lf 15504023779) (lf 11275395112)) (node (lf 990879889489084564) (lf 106115624206496) (lf 138554371571884) (lf 123156845821996)) (node (lf 125905424130211) (lf 1958095) (lf 3227907) (lf 16644694136))) (node (node (lf 1433745) (lf 11745452199) (lf 1810525) (lf 3490133)) (node (lf 47832447000599) (lf 94905178124558541550665770) (lf 1062977070777794724) (lf 16643981319)) (node (lf 18143888220177) (lf 55531042021381) (lf 1007699) (lf 13893025846)) (node (lf 1368103) (lf 14698569875) (lf 3162383) (lf 138552827412566)))) (node (node (node (lf 4630585349) (lf 22542605918217) (lf 103367511432038939215052822) (lf 3211559)) (node (lf 82814444134824463330082835) (lf 1466419) (lf 123709890863261) (lf 3539303)) (node (lf 88520954929301) (lf 33538661785629) (lf 136904835916005) (lf 92369446043676)) (node (lf 123708011454609) (lf 14027366537) (lf 2040024) (lf 13087801408))) (node (node (lf 1630343) (lf 32438747504683) (lf 53332287332377) (lf 3408183)) (node (lf 46731190509573) (lf 12282388627) (lf 123709823844560) (lf 3539321)) (node (lf 102814874558611) (lf 140200686117023) (lf 59930565189677) (lf 116559507521576)) (node (lf 55528357404707) (lf 14027432133) (lf 2089150) (lf 15033983072))) (node (node (lf 24740957888517) (lf 1062946280693907596) (lf 136903762026649) (lf 3227975)) (node (lf 117108525670533) (lf 12148048020) (lf 1876069) (lf 12483354682)) (node (lf 6375596059) (lf 106115624206496) (lf 7449927727) (lf 100067638165556)) (node (lf 99517413531813) (lf 15101206673) (lf 3350935) (lf 2080975))) (node (node (lf 1187857) (lf 16040583343) (lf 68725718605853) (lf 3490135)) (node (lf 118208171548823) (lf 104466155454618) (lf 131407277777123) (lf 2080775)) (node (lf 87046201075363972919820304) (lf 13758931077) (lf 679987) (lf 125356540198966)) (node (lf 56628540153895) (lf 51133264076869) (lf 3326223) (lf 136354475212896))))) (node (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 12544200348022960848916) (lf 3408153)) (node (lf 5435957257) (lf 4362477609) (lf 68725718491165) (lf 3514795)) (node (lf 7895918115861830975622) (lf 33539064504365) (lf 1044962122311188646) (lf 105563317338136)) (node (lf 123705863954585) (lf 125908377182341) (lf 15168323762) (lf 105565599039546))) (node (node (lf 11074117765) (lf 89464347790445215167578120) (lf 972895731106496662) (lf 3309867)) (node (lf 10403111059) (lf 3959873587) (lf 9298167940976811344076) (lf 3441009)) (node (lf 7969714099905612644488) (lf 1564735) (lf 15638257833) (lf 13892812828)) (node (lf 87650737709102135901454371) (lf 1044953874094915720) (lf 8255266875) (lf 125357211287616))) (node (node (lf 9740061023700435124228) (lf 102815948431523) (lf 15101272279) (lf 3391803)) (node (lf 117108257235091) (lf 11363464594523139899412) (lf 1859683) (lf 3416479)) (node (lf 1286173) (lf 140200551866527) (lf 68726792429645) (lf 136350717116456)) (node (lf 55528894308389) (lf 14832738445) (lf 991329) (lf 16644595832))) (node (node (lf 95118293082253) (lf 4228259887) (lf 6376104027) (lf 3293515)) (node (lf 7822230218758660702340) (lf 11437512780695877238806) (lf 13134568224772871192612) (lf 14228185172)) (node (lf 10805829783) (lf 811075) (lf 909361) (lf 126455917625396)) (node (lf 125905424130181) (lf 6107619411) (lf 3547567) (lf 136353669906516)))) (node (node (node (node (lf 1335431) (lf 17047535718) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 990910679573217428) (lf 3490077)) (node (lf 11879456905) (lf 106114751783081) (lf 139103053766869) (lf 3424613)) (node (lf 18143619768329) (lf 68723570860077) (lf 57731273498665) (lf 117657945423896)) (node (lf 123705863938201) (lf 12027736546106338197510) (lf 7986798679) (lf 117660227125306))) (node (node (lf 73735) (lf 92919941079177) (lf 53332287348821) (lf 3375413)) (node (lf 1220629) (lf 3959840787) (lf 9298154428528259072156) (lf 3473779)) (node (lf 972865490711117960) (lf 106115691405487) (lf 16712016041) (lf 138548935098396)) (node (lf 15235063971) (lf 1679555) (lf 16980476124) (lf 17047224384))) (node (node (lf 11342520453) (lf 90673421238059478307651620) (lf 14564384921) (lf 3408193)) (node (lf 86321931657349) (lf 11363464594523139899412) (lf 7181492323) (lf 3383707)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 130307497500845) (lf 105564659515436)) (node (lf 88253503491431971867082756) (lf 778319) (lf 3162371) (lf 14228774996))) (node (node (lf 385041) (lf 11879702695) (lf 14832853147) (lf 3391829)) (node (lf 30238247673875) (lf 100617260679318) (lf 1062977070778040484) (lf 15033491552)) (node (lf 12819095703) (lf 1859779) (lf 974931) (lf 102266795671606)) (node (lf 125906229436549) (lf 14295916691) (lf 3178765) (lf 125358687682646)))) (node (node (node (lf 873787397950718084) (lf 8486285992611741450374) (lf 1761367) (lf 3359011)) (node (lf 14027202705) (lf 106114751733905) (lf 139103322218709) (lf 3359079)) (node (lf 10330573011789929414664) (lf 68723839311925) (lf 7047258153) (lf 136349643374616)) (node (lf 106113677861009) (lf 14564253893) (lf 1693419988264484952) (lf 136351925076026))) (node (node (lf 1122439) (lf 1044928033423917192) (lf 53332287348761) (lf 3506485)) (node (lf 46731190542357) (lf 12148170899) (lf 53332690051105) (lf 3408249)) (node (lf 50031738724379) (lf 106115691372703) (lf 1941613) (lf 105564391079976)) (node (lf 1351717) (lf 5436448837) (lf 16980476124) (lf 14362001475))) (node (node (lf 11342651529) (lf 97318390243469) (lf 123709622493337) (lf 3195205)) (node (lf 117108257235077) (lf 12148162708) (lf 15369789603) (lf 11543830572)) (node (lf 990879889489084556) (lf 12953567408) (lf 1957999) (lf 136350985551916)) (node (lf 99517413499043) (lf 12396644407632502292496) (lf 3252619) (lf 16912449615))) (node (node (lf 1433735) (lf 16040452267) (lf 53332555817045) (lf 3539285)) (node (lf 100615582834835) (lf 94905178124558541550665754) (lf 1892455) (lf 16644104312)) (node (lf 53328528777241) (lf 11953868503918561476612) (lf 1007667) (lf 116560447045686)) (node (lf 30239321546787) (lf 8043744303020015894674) (lf 3211535) (lf 17047404630)))) (node (node (node (lf 4630618117) (lf 57727112241189) (lf 119311441748119) (lf 3375401)) (node (lf 10134659219) (lf 3691421747) (lf 139103322218653) (lf 3441003)) (node (lf 88520954929289) (lf 68723570810925) (lf 15638257893) (lf 100066027552796)) (node (lf 8264866511433774596240) (lf 15638077577) (lf 16712007896) (lf 13893107776))) (node (node (lf 1122313) (lf 32438613270563) (lf 66526426865689) (lf 3473719)) (node (lf 46732801187861) (lf 12550824099) (lf 123709823844512) (lf 3187075)) (node (lf 120409073885339) (lf 105015911309487) (lf 8389501029) (lf 117659019165736)) (node (lf 55528894275619) (lf 14832771277) (lf 17114710206) (lf 15301640259))) (node (node (lf 42334217805837) (lf 1062944631225090188) (lf 16711950553) (lf 3342663)) (node (lf 117110136348821) (lf 1499191) (lf 59930162274341) (lf 12886007872)) (node (lf 4228112407) (lf 12953452704) (lf 13503516619794991923246) (lf 102266661453876)) (node (lf 95119098552453) (lf 1728595) (lf 3416479) (lf 117661971955796))) (node (node (lf 1140957193) (lf 1450033) (lf 68725987057749) (lf 3539287)) (node (lf 118209782161559) (lf 104466155389082) (lf 128108608643239) (lf 2080903)) (node (lf 87046201075363972919787536) (lf 15369674949) (lf 13651140118577370775602) (lf 126456051843126)) (node (lf 56628540137507) (lf 48933972254741) (lf 3358995) (lf 138553498501216))))) (node (node (node (node (node (lf 1335429) (lf 17047519332) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 12544200349672429617172) (lf 3473689)) (node (lf 10805715085) (lf 3288670225) (lf 123709890978005) (lf 3342691)) (node (lf 7896026205551489900678) (lf 33539064504349) (lf 1908841) (lf 10201096216)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 8121147495) (lf 13087752250))) (node (node (lf 11074183301) (lf 10920940888539839889416) (lf 118761685827734) (lf 3440941)) (node (lf 12013723795) (lf 3691405347) (lf 8265136760400524181660) (lf 3457393)) (node (lf 972865490711134356) (lf 34638576148527) (lf 16712016101) (lf 123155772080156)) (node (lf 11208532131) (lf 1044953874766020744) (lf 8255135803) (lf 126456722931776))) (node (node (lf 92918464454789) (lf 95669055742114) (lf 136904298930391) (lf 3244349)) (node (lf 99516339626131) (lf 1387141674136125476) (lf 6913040483) (lf 3441021)) (node (lf 51129237069837) (lf 140200551833775) (lf 68726792429613) (lf 138549740404776)) (node (lf 55528088969221) (lf 15906480269) (lf 991297) (lf 16912449603))) (node (node (lf 95118293049477) (lf 7449485359) (lf 6376087579) (lf 3342667)) (node (lf 7822230220957683957892) (lf 11437512784544503480342) (lf 13134568226422339960868) (lf 14362001415)) (node (lf 12819112095) (lf 1614019) (lf 13577299093589848621104) (lf 136351522422836)) (node (lf 99517413499013) (lf 5839151123) (lf 3178761) (lf 138552693194836)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 972894631594852500) (lf 3522845)) (node (lf 14026940553) (lf 106114751766697) (lf 121510733455517) (lf 3457381)) (node (lf 48929945346057) (lf 68723570860061) (lf 8121032807) (lf 123155503644696)) (node (lf 106113677893777) (lf 15503909063) (lf 7986798647) (lf 123157785346106))) (node (node (lf 188423) (lf 792726454291169416) (lf 66526426882133) (lf 3391797)) (node (lf 46730922074131) (lf 12282405043) (lf 9298167940976408625308) (lf 3539315)) (node (lf 1269787) (lf 106115691405471) (lf 1117020816129425576) (lf 17046929436)) (node (lf 11476983971) (lf 1794253) (lf 2072812) (lf 1597519))) (node (node (lf 92919001391241) (lf 90673421238059478307602444) (lf 136903762043033) (lf 3522881)) (node (lf 99516339658901) (lf 1387141674136010772) (lf 6913024035) (lf 10201653272)) (node (lf 121506840682645) (lf 11806208975238779502624) (lf 139104127393965) (lf 13087637548)) (node (lf 95119098552483) (lf 909391) (lf 3187075) (lf 15033172047))) (node (node (lf 9961593105864873607174) (lf 12819243183) (lf 14698569883) (lf 3424597)) (node (lf 47830433718291) (lf 104465886920854) (lf 1044961022799544484) (lf 15301640199)) (node (lf 18144022470681) (lf 1613893) (lf 974899) (lf 105565330604086)) (node (lf 6641602578041397330052) (lf 14698602707) (lf 3195149) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 8486322024707295297670) (lf 103367511432038939215151126) (lf 3309861)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 123709890928797) (lf 3408231)) (node (lf 10330573015638421454856) (lf 68723839311917) (lf 66527500738601) (lf 138548666662936)) (node (lf 123705863905425) (lf 14564335815) (lf 16712007896) (lf 138550948364346))) (node (node (lf 1237127) (lf 1044931881915957384) (lf 66526426882073) (lf 3522869)) (node (lf 46730922074117) (lf 12550856883) (lf 6510338081) (lf 3449251)) (node (lf 102815008792731) (lf 140200686117047) (lf 7315742821) (lf 13087604776)) (node (lf 24741763391523) (lf 6241755205) (lf 2089198) (lf 14362894422))) (node (node (lf 6198790635083801870468) (lf 130304007577765) (lf 16711885013) (lf 3227973)) (node (lf 117110136316053) (lf 99517749035156) (lf 15504007331) (lf 12214255623)) (node (lf 990879889489035404) (lf 12953567392) (lf 7449960551) (lf 138550008840236)) (node (lf 125905692565667) (lf 15101206733) (lf 3293443) (lf 16913129596))) (node (node (lf 1433759) (lf 12819226791) (lf 68725718605909) (lf 3359063)) (node (lf 118207768879251) (lf 105015911276715) (lf 108203214782563847118798886) (lf 16912449543)) (node (lf 53328528744465) (lf 11953940561512599404548) (lf 811091) (lf 117659958689846)) (node (lf 56627600613411) (lf 1744981) (lf 3244303) (lf 125359358771296)))) (node (node (node (lf 10000343173) (lf 57727112241161) (lf 119311441649815) (lf 3408169)) (node (lf 10403094675) (lf 3959857203) (lf 139103053717709) (lf 3457387)) (node (lf 88520954912905) (lf 68723570810909) (lf 128108608659625) (lf 102265050841116)) (node (lf 1335331) (lf 1044953874766020804) (lf 16712007896) (lf 116561118134336))) (node (node (lf 22541666164741) (lf 58827831877675) (lf 123709622509781) (lf 3506487)) (node (lf 46732801122309) (lf 12550824083) (lf 123709823778976) (lf 3219847)) (node (lf 120409073868947) (lf 105015911309471) (lf 7315693645) (lf 123156577386536)) (node (lf 29140078370853) (lf 15906513101) (lf 1024121) (lf 15302418532))) (node (node (lf 9887797112474236461060) (lf 1062946280693858444) (lf 15101272217) (lf 3162443)) (node (lf 117110136283269) (lf 34638307680295) (lf 13134568226422340206660) (lf 1597575)) (node (lf 6375596055) (lf 565315) (lf 140203773452463) (lf 105565196386356)) (node (lf 125905692598437) (lf 5839167571) (lf 3449251) (lf 123159530176596))) (node (node (lf 2214731789) (lf 3288719401) (lf 53332555767837) (lf 3359067)) (node (lf 118209782145171) (lf 102816283967642) (lf 131407277777095) (lf 92369177608216)) (node (lf 106113677910173) (lf 14295801989) (lf 1859795) (lf 136351656640566)) (node (lf 56628540203047) (lf 51132995510293) (lf 3490067) (lf 17047486560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a40ac37d0815 0x13da219c7dd0866 0x10622adc1ff0ab6 0x205e2c880f3086a) (w 0x6060c8818100f1 0x1ad440cc6c50c5d 0x207636286b49037 0x16b240fc5df0c61)) (q (w 0x1ac43314821892a 0x208e00083ab0ba6 0xeca412c0ad05b1 0x19b2413c4890932) (w 0x179432748298d8a 0x20ae14e82c88c9f 0x18cc416c6a90d1d 0x174a418c4e1105f))) (q (q (w 0x17c42e9c0010baa 0x5340a580610266 0x174435f85f480c3 0x4c42eac00100de) (w 0x5340a5805b0266 0x1400781f08297 0x7c63668638800b 0x161234ac6cd0d29)) (q (w 0x7c4359483387e6 0x20de22d859a906b 0xb22361c6c50d85 0x11842604839853e) (w 0x178c339483b832e 0x20f640f86c68ce7 0xb5241fc1c5058d 0x179435d4841815a)))) (q (q (q (w 0x1e2421c6370b2a 0x85a422c1870336 0x7241634847835e 0xb1a425c31d1093) (w 0x176c2fd484d837e 0x19412f45db80de 0x17cc35e85e68bf7 0x15f2427c06f008a)) (q (w 0x65c03c46ab8d56 0x3141f6840c90a3 0x2156339863490a7 0x181242bc3370b75) (w 0x18da317c62f0d8a 0x122c1d946378bca 0x14d42d748598936 0x134c28f850290b7))) (q (q (w 0x217e15782ea90bb 0xb52320c5e50c81 0x1672430c2b50196 0x146c2cc445b88b6) (w 0x218e19285ba8b3b 0x1612432c4a10b61 0xf0c2a9486789aa 0x17d435f866090d3)) (q (w 0x180a435c06f0756 0x44c31cc6390d9a 0x1106220859a90db 0x8d2437c1f10c39) (w 0x1fc2438c52b03c6 0x1682439c463089a 0x1b6c00a48758a4e 0x1adc34646db8f0e))))) (q (q (q (q (w 0x1e1e06280148d1b 0x21de23184590fc9 0x16823d9c7b30029 0x152c2da487988c6) (w 0x21f641486b490f7 0x193243fc313069d 0xc4c43f82c51032 0x19362a585ae858b)) (q (w 0x21fe14781db045d 0xb52440c6b70c4d 0x21e2441c2b50186 0x220431848858a5a) (w 0x221e1c785049103 0x222618f84830b55 0x21d2445c4730b65 0xf7c201488d88c6))) (q (q (w 0x103a448c42f111f 0x1e1e2bf84d50f0e 0xe9c1d283bb070d 0x224e1f5840c8777) (w 0x1e4444ac3310b75 0xacc1694897900e 0x226e0e882d29133 0x1e244ec6c50d15)) (q (w 0x2074345489f851a 0x18a63548628903b 0x18ca307c5e50c1d 0x59c03c48a18bc2) (w 0xccc17748a384de 0x19c2453c209114b 0x1e2454c68f0d52 0xa74170432f865e)))) (q (q (q (w 0xb2c41784e29157 0xd9c1b483a4915b 0x138a458c015115f 0xb2a285c4c70a16) (w 0x18dc16548b3853a 0x22de1be84ee916b 0x1b2245cc4570b41 0x11742d046c98d52)) (q (w 0x22ee1f6840e8b43 0x1ae245ec38f0849 0x16ec3ff48bf8bc2 0x230e10682349183) (w 0xb62462c1d505a5 0x206c45948c783aa 0x232e26984ea9193 0x100a466c8550599))) (q (q (w 0x82403c48cf90aa 0x234e19582ea91a3 0x235611b81a70471 0x235e19c833b00f1) (w 0x12742d848d986ae 0x237623985b091b7 0xd52144c28900f1 0xcb419748df851a)) (q (w 0xcbe12282fe865b 0x1e2470c13705fd 0x22ca1a1c343068a 0x23021a2c6750c6e) (w 0x1662460c18502ce 0x178c30648e38a5a 0x183619e82f88bc7 0x13b2330c6610755)))))) (q (q (q (q (q (w 0xe3c21448e589aa 0x23a61be84ea91cf 0xbea306c2430c19 0x183403c8137067e) (w 0x183612282f8867f 0x1b1c337c6b70cdd 0x9e413882368d6f 0x62c0c687a291d7)) (q (w 0x1d9c0e2880291db 0x23c641782c691df 0xe3c45e857f0a09 0x9ec13a82f891e7) (w 0x131c27048f58ac6 0x23e607e88bc91ef 0x173e2e7865f0755 0x197e048827100f1))) (q (q (w 0x103a47dc5bf0e59 0xfac20548fd81aa 0x240607c807891ff 0x16c2481c3ef0841) (w 0x1c943918827904e 0x23ee47d85c50e4e 0x24160f2838509dd 0x134c1be851d09dd)) (q (w 0x24261f58410920f 0x8d2485c09100f1 0xac4169490d83ca 0x24461e183b2921f) (w 0xbea489c31d058d 0x19da48ac2b70656 0x2e416746778d9a 0x24262468908922f)))) (q (q (q (w 0x88a40dc81b058d 0xb8248cc50d03f6 0x23ca48dc58f03f6 0x147428248f38a42) (w 0x214248ec4d3071e 0xa7c4264185830a 0x15c42704851860a 0x1b1c347891f8b56)) (q (w 0x18c431985df0bc2 0x18c61c084ee8bbf 0x922304c6850c11 0xb82490c273035e) (w 0x8aa491c1f9064e 0x81417441c18382 0x47608e822e840b 0x62c2d983c702ad))) (q (q (w 0x249605c8402878f 0x2032493c51f09d9 0x11842cd49298b0e 0x24b6227859a9257) (w 0x100a497c0fd05d5 0x1382498c4e30aee 0x44a499c4c70a82 0x44a0bcc43b02f2)) (q (w 0x227430f44b5896a 0x19b43458930926b 0x198e33183aa8cdb 0xbb2345c58b0f05) (w 0x22a4201493781fe 0x16542b5856d09c6 0x177633685dd0d6a 0x1002336c1e305a5))))) (q (q (q (q (w 0x16241ef859510fa 0x22a610682e890fb 0x166a2f0c5e10c41 0x11742cd493988c6) (w 0x22fe45f86209277 0x165249ec5210b2d 0x20bc166481b9036 0x17d62fa806e905f)) (q (w 0x1a3a2f2c5e50c15 0xa2c03c460b8d92 0x1644171468f8526 0x111c2cd46c981e6) (w 0x16ac35b8400927f 0x188645086208d6f 0xb2c450c57b0801 0x20e618488389283))) (q (q (w 0x17524a1c1c51165 0x244a4a2c0f101da 0x15cc2004947853a 0x252e23e84009293) (w 0x13824a6c0550749 0x15d42bc85ab0c16 0xb5c2c1840e929f 0x1f2c3ed882692a3)) (q (w 0x254e14e82e4904f 0x255608c862f0591 0x143448c893509c1 0x14541154935898e) (w 0xac416c4957838a 0x10ec05c895492b3 0x199e33383aa92ab 0x10024adc3150f59)))) (q (q (q (w 0xd524aec2c910aa 0x47c02b495f851e 0x244208fc08b003e 0xdac2d885af08d6) (w 0x17ae35885ea9223 0x232bc6b10cad 0x55a2e6c6bd0b9a 0xb324b0c0650312)) (q (w 0x8da4b1c29f0612 0x9140d9496580a6 0x73c122825892cf 0x25ae1a085ba92d3) (w 0x25b62b7856d12b9 0xbba026c04d1219 0xebc254490d841a 0xf7c20c44a9895e))) (q (q (w 0x25be46b85ba895f 0x1e24b8c0fd0255 0x227a1a4c3470692 0x162c3be489f852a) (w 0x25d614e884c92e7 0x25de0e481bf0e81 0x25e64a785df058d 0x25ee19a833300f1)) (q (w 0x1e24bec46b0841 0x3e4468497f82da 0x1002468c2eb05d2 0x1884111498187be) (w 0xd624c2c2cb1307 0x261e46b80790516 0xd62256c1450959 0xd9c1c349898662))))))) (q (q (q (q (q (q (w 0x16242c58776870f 0x10e421787ea9317 0x263e14e891a931b 0x264621c843d0e1d) (w 0xcb22fcc6a30bf1 0x109a351c3310fb6 0x1b8c1d94993871e 0x1c41a546df8dbe)) (q (w 0x1dcc42c434b80e6 0x1af430846e38ee2 0x5422f9c06f0be6 0x6c42c2461188da) (w 0xcfe15b833e90b3 0xcdc37e87db12f5 0xf0c1e2825a932b 0x228645082c8878b))) (q (q (w 0x1a1a080c10105d5 0x426885d90c92 0x1a1e36686aa89a3 0xbaa355c13b05f5) (w 0x15e4270499781fe 0x228e04888a29333 0x962321c6cd0c85 0x1744000499b8492)) (q (w 0x17e62fc806e8ba3 0x105a4a6c38f1299 0x140220bc3df01e6 0x131c27b499d871e) (w 0x47e01a811e933f 0xe424d0c275048d 0xdb426c439186d2 0x158e1e9856289b3)))) (q (q (q (w 0x10ca1fac36b07e9 0xe410b4433931a 0x84e01c8212842f 0x8522b0c3d30ac1) (w 0x9cc42342158072 0x41e01b810684e7 0x422081c0370205 0xdc0824109806e)) (q (w 0x15e01a8056820b 0x197a423c2b31189 0xf241ea465f87a6 0xe2e019838a8793) (w 0x10a1c6c0330719 0xb40224043805a 0xdd61af8374808b 0x15721eac3cd0961))) (q (q (w 0xd7c1bb44b1879e 0x806018820086ef 0x21c2101c0310405 0x112c479455d80aa) (w 0x156e2c7855a90e3 0x105a1e3c4a3078d 0xb442744178862 0xeee45783ba909f)) (q (w 0x23d23c3c36d0f0d 0x10bc43e48af87a6 0x2316017894490fb 0x20a5c30b0295) (w 0x175c00045d98bb2 0x1be2fb806e8003 0x26a2ebc5ff0135 0x180404d45f78bfa))))) (q (q (q (q (w 0x69630a81a48137 0x11a21d5c6650755 0x1a7c29944698cfe 0x14ce34e85328bfb) (w 0x15f22ffc6af0af9 0x1b342fb457d8d5a 0x69636681a48bef 0x1a62234c6cd08d1)) (q (w 0x1aa435346018d52 0x17f635485fc8c2b 0x175a332c6850cf5 0x1b1432245d78d0a) (w 0x18ae328862a8c8b 0x26a311c6510c45 0x1af430c409b8ca2 0x17be35f85ee8c33))) (q (q (w 0x1742328c6bf0ca9 0x1afc33045d18d7e 0x196e358865a8cab 0xeaa000c6830001) (w 0x19242ec43ab8d06 0xdb61b680148bb3 0x521b3c3670029 0xdac00a43ad875a)) (q (w 0xda61b4801486d7 0x521d8c3b10029 0x1d3c00a46498f5e 0x19ee39b80148cc3) (w 0x5233fc7cb0029 0x1c8c00a46838f7e 0x1a663db80148d0b 0x5234ec79b0029)))) (q (q (q (w 0x1f1400a469f8ee2 0x1aa638480148d4f 0x52356c7c90029 0x441d940158f76) (w 0x2600483b28023 0xe2a009c0130765 0xd841c6438b86c2 0xe2e1e5838a86c3)) (q (w 0xe421b0c3cb06c1 0xe4139438d87a2 0xda601d836884e7 0x19821c8c6e10c91) (w 0x1b4c33d43b38daa 0xf4637e867e8797 0x1a12324c6f10d05 0x1ba434c46618da2))) (q (q (w 0x19fe37287b28cf7 0x1a7a341c6dd0d39 0x1bd435346858db2 0x1a7636786a88d33) (w 0x5234fc6f90d59 0x164420b40158dda 0x1a9e008867e882f 0xbfa09fc13f0761)) (q (w 0x4fe1d8813f057e 0x1042354c29d05c5 0xaf417f46ad8b06 0xbf209fc46d027e) (w 0x4de1968079026e 0x4da17ec4c90d0d 0x25a09bc28b0526 0xd0417c4047808e)))))) (q (q (q (q (q (w 0xf042084097856e 0xa8c2e946af8786 0xaf41d842a18542 0x206431d42a3857e) (w 0xa7435482c90d63 0x1f3c37585d48d7b 0x29408446bf8f72 0x1c414b40a582d2)) (q (w 0x5a625e87fa80e3 0x1062362c1c31265 0x2312366c63f0cca 0x4434c46cf83ea) (w 0x218c36446d18026 0x1b3e0fc86ce8da7 0x1982353c0130d4d 0x1b6a36ac0130022))) (q (q (w 0xe8236ec0130022 0x112c3f946e1871e 0x1ba60da88248dcb 0xeca376c57f0841) (w 0xdaa378c0110026 0xec1f783f10026 0xb52384c4270846 0x165a391c2b5018e)) (q (w 0x1d3e29087378896 0x1a0a164c0b90591 0x1dc600980110012 0x1bc23cdc3e30801) (w 0x16412746f18012 0x3b42fb40598502 0xfc11345f787c6 0x8f426781a48f5f)))) (q (q (q (w 0x1040bb8118899f 0x1ac635882ca8f67 0x2362368c0090da1 0x1b723dbc35d0526) (w 0x112c43a46dd8012 0x105c25a84008f77 0x18d433b86090ce6 0x3cc1ef843b0c5a)) (q (w 0x1bc32d8360896b 0xca419381fb0082 0x1b241728419022a 0x18d40f886770c12) (w 0x3cc2c882a50c5a 0x16e413885608f7f 0x141413c85628f8b 0xabc16947c98a02))) (q (q (w 0x2a605485848f97 0x10ec05a847f0801 0x23ce0638682904b 0x1a1247ac6770c05) (w 0x1dcc00980090022 0x251604e81049267 0x263617482ed02da 0x16b24d1c1c309c1)) (q (w 0x143427049a58a6a 0x180431949a7898e 0xbc01681149353 0x1b5600486d4805b) (w 0x1dc24d2c9a509c1 0x3ac2eb47718f3a 0x174c2ed83e30266 0x8ec11f86630cce))))) (q (q (q (q (w 0x3ae05c829f047a 0x1e4a2ebc4790801 0x1a3a3cec521098e 0x26ae1ae8357066a) (w 0x17c11f85cf0bd9 0x3aa2e7c24f049a 0x93c126805d00b6 0x18cc314863500b2)) (q (w 0x249202ec1bf122e 0x18dc33982cb0af6 0x3ae27186930d22 0x140a2f6c0090d4d) (w 0x138411184c503e6 0xde428e84ea8d4f 0xf8423a8400935b 0x14dc26484e088eb))) (q (q (w 0x26c604f80e4935f 0x1dfc4d9c8571021 0x26de42b8812936b 0xf2a4dcc45d1279) (w 0x26ee00480130022 0x26ea4dec1e705b5 0xdc432a47398e72 0x5ea4ddc9af09ce)) (q (w 0x1194200417b8be6 0xd7c201446587c2 0x119423445f386c6 0x11a61f0813508f2) (w 0xede20083b70805 0xdb42c249bf8caa 0xabc16a436d86d6 0x1d4c0f487f69383)))) (q (q (q (w 0x17d42ac86629387 0x1a722acc5d10ba6 0x1b6a4e2c0c701b2 0x272606389c781b2) (w 0x1d6a4e5c1b909c1 0xa7c16449cd8b16 0x1040b98118939f 0xa06140822a93a3)) (q (w 0x1a7a2f6c7cd0bd9 0x1f5c00980090022 0xf8c05784028f9b 0x14dc26e86670bb2) (w 0xcdc17543e38a7e 0x26ec29f865489bb 0xca41714537935e 0x169c1db86668faf))) (q (q (w 0x8aa2b9c5730b4a 0x13e2333c03f038e 0x1b3c17149bb8716 0x7d411146cf85c2) (w 0xfc0e049d3836e 0x27561f785848383 0x275e2c588570e61 0x2766269851d09d9)) (q (w 0x1a1a4e5c4cb1395 0xad434244d189a2 0x31c06c801493b7 0xc243af49dd8e4e) (w 0x71c49849df8606 0x278644e882906e6 0x271a4f1c1e905a5 0xb4c16d82b50566)))))))) (q (q (q (q (q (q (q (w 0x198c26585d2938f 0xa9407887d693cb 0x248e15289228faf 0x279e06c80c70cfd) (w 0x1faa4f4c4c91345 0xad42c249eb871e 0xc9c03749ed87e6 0x10ec4a549ef8652)) (q (w 0x1d9629087649297 0xd724f8c33706ad 0x75447949f38526 0xabc3e582d5004e) (w 0x27d6218898091e7 0x27de15a82b30d31 0xb624fcc2af05ad 0x10c444749fb818e))) (q (q (w 0x3fc1f888bc911f 0x1c7406c868493fb 0x2806332863e93ff 0x1404109c2790425) (w 0x151c4d14a038a0a 0x281e15a82d4940b 0x79c0ea86db1392 0x1d743a5871f138e)) (q (w 0xc5e18a83170632 0xdf4277857f081d 0xa9c15485d08633 0xa0c2a08934854f) (w 0xf9c41146db8386 0x14ec4f443e587ca 0xbac108890087cf 0x12f23a5c97b05d2)))) (q (q (q (w 0x29c0844901890e 0x27264fa86e4938f 0x1b924f4c1650205 0x17940ba811301e6) (w 0x1eaa372c43b0cea 0x26de3fe85cb136e 0x11fc05a86e51391 0x166c3fe89b70f02)) (q (w 0x3ae0e280ea8dcb 0xb2a372c93b0dc9 0x15e42bb88cf919e 0x234a075c1c501d6) (w 0x9c07148d3856e 0x272619d85ba936f 0x28063648a01082d 0x1832355c2bf0d55))) (q (q (w 0x6c467460d857a 0x72c16548cf8032 0x282632c838a8397 0x282e13b82790b71) (w 0xc3439088f30e99 0x23ce3c2830f13be 0x103a181c303062d 0x78c16d431788b2)) (q (w 0x1b7624f86dc941b 0x1b72507c5830819 0x134c28246dd891a 0x14a629485989423) (w 0x1b72509c1750225 0x156c46246dd8f12 0x1b7636e85b08ab7 0x1382075c0b901d5))))) (q (q (q (q (w 0x1af23c4c5070f3a 0x9ec2b0479d8172 0x250a50ac5bb0b6e 0x45250bc0b9096a) (w 0x166a31cc2e50c72 0x27043ae4a198896 0xd7250dc0ad0172 0x287e0c78a1d852a)) (q (w 0x1582399c52d0e65 0x28862dd85b70672 0x6d40e282d30eb9 0x216c3c44a2389c2) (w 0x20b442d8a228f13 0xabc23989f50ce2 0x1e342838a1b0b62 0x1e4c263878b0e06))) (q (q (w 0x166450c89390a42 0x16dc3cc4a1b8f22 0xa6c4204a238aaa 0x190441482e513ea) (w 0x288c27b869b0d2e 0x7ec07985b108e6 0x1c0c2838a1b0eda 0x131c3c6858d0f16)) (q (w 0x286449c85210f26 0x1e2234bc7910b32 0x1e262cc8671105a 0x1e24420c8dd13e9) (w 0x1a5c3ae81c50172 0x1c0c50c878d0f22 0x1664293878b1272 0x1a5e36e85990e66)))) (q (q (q (w 0x16dc2dd83470ac1 0x1c0e1e185b08dbb 0x24f2399c5af0aa2 0x12342d8475d88ae) (w 0x1e2e14e883e8f13 0xb223c6c5230b31 0x12d614e80b9096a 0x20fe2bd856d0d9d)) (q (w 0x23f249ec1c5134d 0x76c16948fd86fe 0x21b643686a8934f 0x5fc50dc68f06a9) (w 0x266a4f8c9f1066e 0x8d2511c1dd00ce 0x22e2512c01f004e 0x71411148b98a5a))) (q (q (w 0x17043c74a278a2a 0x5fc4bd8a1a9453 0x71447b4a1b831e 0x266416348f78a7a) (w 0x187c40c889d1333 0x28ae29e81c512ae 0x1742516c53d09cd 0x16ea517c0af016e)) (q (w 0x109c1f8810302da 0x11745144a318842 0x1a5e34b87970b36 0x1752514c21b0229) (w 0x1b222eac1f903ea 0x1794320811702b2 0x1a041ea4a3381e6 0x28de2908598946b)))))) (q (q (q (q (q (w 0x165251cc5710b55 0x62c1ae4a3b903a 0x1b4e14e86d2947b 0x134c48e82131339) (w 0x63c0bf8078947f 0x290e0e284e69483 0x98e133826309ed 0x99e09681650251)) (q (w 0x16e227bc0f90255 0x1382522c55f0672 0x22fc2ca481d903a 0x12542d848bf8446) (w 0x177c4a78912948f 0x3e41774a498392 0xa54146897b00f2 0x279626489e49497))) (q (q (w 0x15bc2bc881d0b29 0x29362bb84de903b 0x28a41724a4f8806 0x294605e887c9453) (w 0xdb2529c3d30b6d 0x4400486df0582 0xfcc04f847094ab 0xfce0098a54813f)) (q (w 0x226252ac30b05e9 0x1244071489983b2 0x1c00785b1091a 0x58e0b1890a94af) (w 0x242e3e985490da1 0x1b5252cc5c50ffd 0xda428246d58e4a 0x1c9626981e503a6)))) (q (q (q (w 0x1eaa49bc2bb126d 0x1c2a52dc31f0626 0x1eb252ec0bd0166 0xae41b44a5f8b96) (w 0x298e24189f494c3 0x1c32532c0550471 0x299e385870f085a 0x29a621d84310fd5)) (q (w 0x29a43ef84350fb9 0x14242704a6794ce 0x29ae29e8a69898e 0xd52536c8570f01) (w 0xe411b4a6f8656 0xf041c34039806a 0xb540e889fe870f 0x29c638e872305a6))) (q (q (w 0x25ea44dc2b31135 0xe4174823700a6 0x81615c82048073 0x861188021046d) (w 0xb324fdc2b513f5 0x29a2539c31d0392 0x20be2a081c9105e 0x1ada53ac5610b6d)) (q (w 0x29de1ef8483016a 0xd741aa83391481 0x155c11f853294f3 0x17042e187a28a67) (w 0x9b426982168aaf 0x2894014823909de 0x290253dc007003e 0x29f61aa8357051a))))) (q (q (q (q (w 0x29fe0e4854114d1 0xadc104833d05d1 0x25ec0808078867b 0x147c50841018b02) (w 0x83429280389423 0x14ac02640398b02 0x149401c8886809b 0xe642114039841a)) (q (w 0xa3408043998852 0xe3c01c8505052a 0xba201cc525041a 0x1a62080c32b056e) (w 0xaec34c40db81b6 0x1f941f487f0910f 0x4c00883d09503 0x182c2d54a838fb6))) (q (q (w 0x3cc21a8a128c17 0x23e0478056950b 0xb1a133c2670211 0x19042ff46218c42) (w 0xb92543c6c90bff 0x1ac614e80b90d62 0x2a0a0d7c1af0429 0x1e52541c7db0012)) (q (w 0xec1c647958d2e 0x1b463e986d0871b 0x2712378c7510de1 0x3744f34751819e) (w 0x26b626989ac8fa7 0x17da181c30311e5 0xaac26745f78552 0x23ce28e8a3e899f)))) (q (q (q (w 0x23e2392c51f0e49 0xd8c1f248f9889a 0x27160038a2287cb 0x11a247bc51111ed) (w 0x2fc46744698b4e 0xd8e1b1883e919f 0x25ba2eac0310ba9 0xf3c2ac483f94a6)) (q (w 0x17618d805c879f 0x28aa2acc0af0bed 0x1cc2b045f78a2a 0x279e24685ac92df) (w 0x2f41ef842d12b9 0x1ba42714a2388fe 0x1ba633a86930806 0x7ec4a189a909f1))) (q (q (w 0x26a628684c70b1e 0xaf426b81cf12cd 0x1eac2e587fc92cf 0x28fe22484bc9457) (w 0x28ee2638a3b1345 0xd5c137808d12fd 0xbea01ac03506ba 0x754342497f827a)) (q (w 0x20f42d54685818e 0x250241ec5a312c6 0x10408b49419052 0x276a0bbc17712c7) (w 0xa7c53949db8566 0x22d645a86ba94a7 0x27fa544c3850d59 0x2a2e16d82d30566))))))) (q (q (q (q (q (q (w 0xd4419d814302a1 0xd5c0bf865e951b 0x18440ab4a8f8b72 0x29e45478351151a) (w 0xb4436c87730f06 0x2a2c4ed80250562 0xfd2012c1450e46 0xfdc52b85850896)) (q (w 0x17143bf43518b36 0x27fc2e0878106a2 0x12fa1a8c0cf028a 0x2541a887790dc6) (w 0xd741ab826f052e 0x36434289ff035a 0x2a2c01282d514e2 0x1de21fac1450e46))) (q (q (w 0x6b41fa819306a2 0x9416a89ff1516 0xbe2012c1450e46 0x16fc3c043518662) (w 0x1de42e0878087eb 0xac35684970942 0x37454582d513b6 0x514012877510c2)) (q (w 0x1846057879a804b 0x1002342c0b713c1 0x207416546e38172 0x55403289868ee7) (w 0x4f4151832e8f37 0xcbe15882d48547 0x1d0a40ec7030b5d 0x2002284c7410a12)))) (q (q (q (w 0x142628485150a22 0x4a4f0c54d0025 0x12842da89ff8a9e 0x295e00680070546) (w 0x1c15180690025 0xa743644069801a 0x201449a880a94e3 0x972545c7470f02)) (q (w 0xe32546c1d713c2 0x2a3e1d483a10a42 0x2a2e3d582851515 0x203a548c4570b35) (w 0x204a549c7ab0b8e 0x203a54ac8110b7e 0x1eaa54bc8030a7a 0x16fc3b44a998b8e))) (q (q (w 0x25a414882889537 0x81c4b34289801a 0x2a7618a876e92cf 0x204254fc5c30f51) (w 0x16fc2e187a906a2 0x2a8612282bd1522 0x1eac551c3511025 0x2a844078aa58b8e)) (q (w 0x91415e8a9114ae 0x127409b87a294af 0x171c4ff85b304b6 0xa8c15e8aa50b8a) (w 0x1a4122800d000e 0x2464437898e9543 0x2a9605c871490df 0x4a370c44b0dc1))))) (q (q (q (q (w 0x3400382a30946 0x9c42b14aa78b66 0x1c5c50b87fc8ac7 0x16863c087470b42) (w 0x10b420188551285 0x2a3c3fe80ad06de 0x1684231883b024a 0x158c04b8781014a)) (q (w 0x23404a83df05fe 0xe3c14c87f30122 0x1484281850504e2 0x4dc0d681a7057a) (w 0x201452b87e704b6 0x3400382a3151a 0x7543b48aa1101e 0x9740e78aa70e8e))) (q (q (w 0x21ba052c069048a 0x25c17c8781064a 0x294092c80b1026 0x2a9c40287690e8e) (w 0x6d40ea81cf04fa 0x2a3415e825d04b6 0x1c151824500d2 0xc9430640a5801a)) (q (w 0x83c455878084b7 0x13142b581b303e6 0x227449e84e11016 0x71430e861f03e2) (w 0x6cc26b812484bb 0x96c12e822303e6 0x145412282bd038a 0x15e42b582e084bb)))) (q (q (q (w 0x7c444e84e104e3 0x7cc111861d0c3e 0x24d440584d70366 0x100e079841885ff) (w 0x10ac3f983890b22 0xdbc1d486e10746 0x2541b1827109be 0x9b414c807b011a)) (q (w 0x135c29081b303e6 0xbfc0e382190faa 0x19dc0f8827d0a2a 0x9c630f889d0c3a) (w 0xb9c15380f31411 0x7ec2c7891b09f2 0x1a54138880b098e 0x1f1c37b861d03e2))) (q (q (w 0x9f428a82ff038e 0xdbc370880a84e3 0x193c34a86e90ab6 0xc8c04a834f0c96) (w 0x9843f986470532 0x3cc086810f0ba6 0xb8417382a9118a 0x1f1c3ea86f706c6)) (q (w 0x145410c87ab04fa 0x436020803d0ed2 0x10ac087c3df0805 0xe8c1d487f30712) (w 0x9b414c80950dc2 0xa9e26b85210366 0x156c0bc893b0ff9 0x137c1b782a71016)))))) (q (q (q (q (q (w 0x227430086090cca 0x43431d863d0c7e 0x1f1c3ea82f1033e 0xf417f81c70432) (w 0x145413e82290082 0x1f2c3c087ab04e2 0xeea086c2bd0ed2 0x202c225838f0a42)) (q (w 0x67e2c8858f0fe6 0x179407981790ff9 0xea433e87f308ba 0x23404a82a70dc2) (w 0x14840d9826d0532 0x4320bcc7ab09ae 0x5e440584c703f6 0x1f2c15e87810432))) (q (q (w 0x23402b410d8ed2 0x1c5c12d810d033e 0x25643c080ad019e 0x86412e87690f96) (w 0x9141258007028a 0x15e13e88050fce 0x15c3a388e10511 0x14d415e813704ae)) (q (w 0xe1c55089ff101e 0x1a45468a57014a 0x1c00682a3048a 0x436290850280af) (w 0x12f209bc7471516 0x55c0728a2b08c2 0x27fc4078a57001e 0x3400382a3014a)))) (q (q (q (w 0x15c12c81d51542 0x4a072c24500d2 0xa8c02b80e5078a 0x396122800d000e) (w 0x1c5c50b86e10fe5 0xefc0c4808b0ffa 0x157c00983430302 0x14d43c08137115e)) (q (w 0x2a8440788050fce 0x1d1c5468a57070e 0x6b40d381b512d2 0x15c12c81d50ed2) (w 0xa8c05289ff00d2 0x39417c800d000e 0x432072c2bd048a 0xaf40728097115e))) (q (q (w 0x6b40d38aa1101e 0x914034805704b2 0x1c15180a513fe 0x1eac1428125001a) (w 0x1d1c5468805057a 0x7543b481b512d2 0x914034805704b2 0x1c15180a513fe)) (q (w 0x2944ff8aa3001a 0x1c1518245057a 0x18bc0894007801a 0x71c1b98a2c80af) (w 0x2e438840698a2a 0x57408940a58fc2 0x287c1968a7c81cb 0xf4c2db87da821b))))) (q (q (q (q (w 0x128c2488012824b 0x714478893c826f 0x6060e2822682f3 0x6263e589b71381) (w 0x67e0ee802304bd 0x6b602185eb00dd 0xb3a0d9c24705f1 0xfb41b541d5837e)) (q (w 0x8a60ec81ed044f 0xd4a122c1c50ee5 0x175417242478316 0x430b81cc84b7) (w 0x736079879c8003 0x1caa12ec31b1055 0xc54189880f10ca 0x123424f86d484bf))) (q (q (w 0xdf420942718942 0x1fc448e880284fb 0x188411542899012 0x21ec3aa42998ade) (w 0xf5c1cf42a38622 0x122436842a786f6 0x232a154c5b10932 0x27f434c890b0702)) (q (w 0x111428e820f1206 0x1fc44048289071e 0x145427042e79006 0xbfe42a82ca85e3) (w 0x6fc18282830531 0x2b41b788ac8533 0x15ac2b7840b081a 0x123424f86d08647)))) (q (q (q (w 0x1b441538698865b 0xe3c481850509ae 0x834292844513fa 0x20742488a82854f) (w 0xd3e4ad88128687 0x1e5418183010f55 0x11b40a143038b26 0x204a0a1c15102ae)) (q (w 0x1ca21bdc759063a 0x1e9a1c3c71d0b1e 0x1e021e2c76f0b1e 0x20c416343d3953a) (w 0x1e609280788807 0x236219fc125067d 0x4944224419824a 0x61609281848943))) (q (q (w 0x2342262c1251221 0x49446b44df824a 0x156e092898689f3 0x228a1a4c1250691) (w 0x4944bd4563824a 0x4e09280128af3 0x1a3a2d0c1250e11 0x49400845eb824a)) (q (w 0x2609280088023 0x1d2a300c1251355 0x4943db460d824a 0x18760928a408c2f) (w 0x286a310c12513e1 0x4941f9462f824a 0x18f60928a4a87e7 0x1a0b1c12502c5))))))))) (q (q (q (q (q (q (q (q (w 0x4943cd4007824a 0x192e0928a788c8f 0x27fa327c12513c1 0x49444f468f824a) (w 0xe609280388dc3 0x43201ac1250069 0x49409b410d824a 0x4de2c6880a824b)) (q (w 0x532374c58d0eed 0x4dc3f9401d803a 0x1df42c887ee826f 0x1ba62c786e8829b) (w 0x1c263f6858d1001 0x1ca63fc858d0fd5 0x1d0e3a1858d0e79 0x13823a5c0130cf5))) (q (q (w 0x16343d3477390b6 0x1ba40a6479b8f42 0x1ba623989a4829b 0x16ec2db896f0691) (w 0x163c3f143498076 0x163c3c0479d8eea 0x117439447b79016 0x1f72400c44b0fb7)) (q (w 0x26923eec7e30b1a 0x163c3bc47e38a2a 0x20c62c687f49017 0x20ee26981df09dd) (w 0x1ce2422c8311019 0x1274397485b8922 0x28dc400486f8ffe 0x20c243dc5cb0b36)))) (q (q (q (w 0x20c63ff880d088e 0xbfa44fc5270b31 0x1d0c05c8401038a 0x15b42b787dd0e12) (w 0x11cc2cd842b0896 0x2a4444f852d0b62 0x1d2217fca370b32 0x18bc30047098a5a)) (q (w 0xc7c2c7872f0f06 0x1eb4409880d06f6 0x9d40d7437b8dfa 0xd0404b82e90b72) (w 0x25e1e28303056e 0x1e5419887c506a9 0x25c2c987b70612 0x25c42b887b06f6))) (q (q (w 0x1eaa04bc87b06f6 0xa3c1d941af8b82 0x4341aa8003001a 0x1e541c383310d56) (w 0x1edc184831f063a 0x25c2c981af10ae 0x28dc43d82ff06f6 0x2e423e896c812f)) (q (w 0xbfc2e08136835f 0x6bc3f44137946e 0x6bc3cf43039026 0x6bc3ce437b8f56) (w 0xc0c1bd88570f6e 0x166c21581370882 0xbfc04b8a3710f6 0x4de42b814c812f))))) (q (q (q (q (w 0x166c04b8a370fb5 0x6be42b8778829b 0x24fc3d187f90b1e 0x25c51b8831029a) (w 0x109204bc59b10f6 0x204201bc0370076 0x5363d680970b8e 0x1fea17fc5cb0f51)) (q (w 0x25c3d483038b96 0x1e8a1c3c5c506f7 0xdec1c384418b8e 0x18be15c8886870f) (w 0x1d0e25184910da1 0xc4c151879d8e56 0x1f1646e896c8547 0xa8c52387e50172))) (q (q (w 0xb9c51842a3812e 0xb9e3f884f5071e 0x16ec2db827b0ac2 0x1f94151842b0862) (w 0x1ea408584db148e 0xa8e1c3814d012e 0x14d4319882d05e1 0x15bc12f8821058e)) (q (w 0x15ac3f1425f8ad6 0x18d433986e308e6 0xb2c319882d0ada 0x200c12f87e50172) (w 0xb0c15188ef0ade 0x25c3a287a9070e 0x1f7646d872a8fb7 0xa144ab8111058a)))) (q (q (q (w 0xb2c31985e1012e 0x1f6c2dd83250ade 0x23bc12f87e50172 0x53416182a31006) (w 0x25c3d48745070e 0x5362e1880e8223 0x44604b87a90222 0x16fc3d5425f8b8e)) (q (w 0x12641eb84ba850b 0xe3c22289030ee2 0x16243d085870f4e 0x4441c3825f050a) (w 0x97e19685b08223 0x170440742a3812e 0x12ee3fd8097058b 0x12ea3edc5c10ff5))) (q (q (w 0x1dca151c0970546 0x18cc416856b0a2a 0x16bc246890a8977 0x123c36847738b62) (w 0x25c15187e4891f 0x124418d872a9063 0x16bc326890b0eaa 0xb1443dc7c50b62)) (q (w 0x221e21d80b9012e 0x1b8c40784730fc5 0x18cc339882d1296 0x200c47782cb0c6a) (w 0x15b42b5856f110e 0x10ec05c80970586 0x1f8e04b87fb1062 0x16c440e848d1505)))))) (q (q (q (q (q (w 0x221e2a485ac9063 0x162c08885c5035d 0x215c3be48a38fc6 0x440098366915b) (w 0xe0e1c283830dbe 0x1f8a0f7c00903dd 0x4c00a47e394b2 0x1f8a457c0110012)) (q (w 0xc7c4ae47e39146 0x25c43d48a38906 0xcdc3bf48d18172 0x235e40485bb0b1e) (w 0x2344215843105ce 0x20444078a470fca 0xb9e26d80970216 0x1fd428e838f0f91))) (q (q (w 0xb9c49484d30b12 0x24008874a8f93 0x234642b898a8e97 0x50246cc499110d) (w 0xfbc4ea84710156 0x1df426989330912 0x16ec19b833b0662 0x161c46d88d911a2)) (q (w 0x1f242c58a6d0b16 0x10fc19140ab85ce 0x1b8a173c49507d2 0x18cc339882d0dd2) (w 0x2e421e82cb0c6a 0x145c3fa82e70fd2 0x204c4038589038a 0x15b42b5856f1022)))) (q (q (q (w 0x4443f180ab012e 0x164442b877e8157 0x28c2191c09705cf 0x1114404856b871e) (w 0x16ec19b877f0b1e 0x25c08583230fe2 0xf6c22284c08dd3 0xce436c84a100f2)) (q (w 0x23442dd83370676 0x44405586e90b16 0x1b662df80ab8fc6 0x228a374c0971022) (w 0xfca3e4c56d0ade 0x128425e89010926 0x16ec19b83310672 0x1fc4540843f006e))) (q (q (w 0x25c16187e50646 0x1b441f78470806f 0x15aa191c4bf07b2 0xc8c239895d0856) (w 0x18b432182f5025e 0xc2441c88090fe2 0x1e54250858f0b22 0xcc419c84f90efe)) (q (w 0x15bc2dd8325066e 0x2e4085856d0ad2 0x2ac04b86f5006e 0x1b6408887e30dd2) (w 0x1d244eb8110806f 0xde04b80370e8a 0x16c2055c2bb14c1 0x296440841118922))))) (q (q (q (q (w 0x25c181412f812e 0x8340558a108607 0x128624f88ae8647 0xe5620683950821) (w 0x2aa173c2e70fe1 0x160410685050042 0x6bc2e282a28043 0xe1c09782a30b16)) (q (w 0x1fc42c688088547 0x161c2c487ee8ad3 0x26c40ab45698ad2 0x1d0c4e280650c8e) (w 0xc1439587550c3a 0x13e43708795060e 0xb0c2dd833b0662 0xdec0858a450dea))) (q (q (w 0x25c01b812f0546 0x90c30e89888b03 0x1a640da806704b2 0x259c355828f0596) (w 0x1e543aa86370662 0xc2418e872b0cea 0x160440787c91296 0x1bd401b856d0ade)) (q (w 0x1f9405c87fb0876 0xdec04b812f0546 0x11f42d8880e80cf 0x10ec033896d08e6) (w 0xa8c3f280b90ff6 0x153c2fd4067812e 0x1a6409e81dd0da2 0xcfc35582fb0522)))) (q (q (q (w 0x1e541a082b7000e 0xc44180872b0eaa 0x1e40786f50626 0x1dfc18188570f51) (w 0x25c03388090b1e 0xc1c3904067825e 0xc043cb42438f0a 0x6bc2e280668547)) (q (w 0xe1c033858b025e 0x11c1ec8a8280cf 0x55409e813b07a2 0xcfc0c8829100ca) (w 0x21bc3ac879912ce 0xc4c18883010e5e 0x11e25986fd0f5a 0x1c7a003c0070f51))) (q (q (w 0x236c12183130602 0xdc02385bb0682 0xc54003404780ce 0xa8c3d540078f52) (w 0x277c18a8784825f 0xd3c4b582c3025e 0x1a2c4084047808e 0x1ea418987dc825f)) (q (w 0x236c38e4191812e 0x6442c5876f0626 0x203a121c04700ce 0xf4c2c587a9062a) (w 0x11e04b80470486 0x1e4a121c9291021 0x161c3d3830112d6 0x11c1218037000e))))))) (q (q (q (q (q (q (w 0x161c4b94007812e 0xf1418a87b70322 0x1e0338047000e 0x19a023c0c901b5) (w 0x10c43e240c9948e 0x1fc406487e50172 0x25c1538097000e 0x1e82003c067006e)) (q (w 0x1412064c5890b8e 0x1114292838f0dda 0x83403380070192 0x5343d44007806e) (w 0x646003809701b7 0x64400382850b8e 0x646222856a800f 0x16443f8812f0216))) (q (q (w 0x1c03380970efe 0x162c2e3876e825f 0x90a003c12f000e 0x163c3bf812f8dba) (w 0x90e04b80071012 0x162c3be8097025d 0x1e00382430b0e 0xb9c097c8570321)) (q (w 0x19c04b88110216 0x25c40888d7000e 0x1bf401c4097800e 0x1a2c49485890fea) (w 0xde01b8007012e 0x25c01b812f11a1 0x22b40858067000e 0x25c2c3858b006e)))) (q (q (q (w 0x118c38c8007800e 0x48a01bc8110b36 0xbb40108a250ac6 0x86024820d05de) (w 0x1c3a01cc5cb0ffd 0x12649680070b96 0x1c4a033c92d0e09 0x1ca204bc70d0b1a)) (q (w 0x124097c79b0b96 0x1c51b812f00ce 0x25a033c9b90093 0x12400380671256) (w 0x1fea024c049127e 0x5342e580678552 0x124097c7a9012f 0x11241a484268093))) (q (q (w 0x30434c419181fa 0x279c2504243819a 0x1c6a148c8210b5a 0x20741f942a390b6) (w 0x440098648854f 0x4434e42a98012 0x1c042c787128603 0x275448589d88607)) (q (w 0x23cc48e81b1034e 0xde4277431189a6 0xcfe2a686d0862b 0xd260f281d30d31) (w 0xd3e38c892d1089 0x1c51b830310ae 0x1c09b834e8607 0x166c51b8303089e))))) (q (q (q (q (w 0x60c03c41378092 0x7ac2784183832a 0x83c1744303870a 0x1e21a7c62f0d32) (w 0x24744ce805104f2 0x8da13cc4d30a3a 0xd721bdc20d0c7a 0x2b40918385811a)) (q (w 0x12442b8036870f 0x4dc3b987e4878b 0x16ec19d827887a7 0x1fc402486f50256) (w 0x1c5401b877f0b22 0x9e61e28137000e 0x16ec27c838710f5 0x12437a82790856))) (q (q (w 0x4dc0038715006e 0xc443f8427987a6 0xc4609b877f0b22 0x235411c80270d31) (w 0x4b4188851f0dc2 0x3dc07d86f50092 0x1fc4003871504f2 0x4dc1e2877f0b22)) (q (w 0x12401a827881f7 0x1cac3a185b0870f 0x6c4508831087a7 0x16ec2c283310582) (w 0xe1c07d841d083e 0x16443f8827901ee 0x12416183c50efe 0xdc00381370e2a)))) (q (q (q (w 0x16ec01b40fb89a6 0x1241c2812a8363 0x9e600381370e2a 0xb2c05680350259) (w 0x9e42b788ef0976 0x200c16181b109f2 0xdc522818301f6 0x4dc37a80070e2a)) (q (w 0x1b841ae40fb8092 0x6c419d80fb0e8a 0xdc37a8a450306 0x12409b80070e2a) (w 0xf143bf859110e6 0xde00381370e2a 0x204207dc4490fb5 0x9e609b804905ce))) (q (q (w 0x5a2160c35d0091 0x2b441e85c108e6 0x1d1409681bf0a86 0x17ac370808d0eaa) (w 0xcec00387150582 0x1e5418486f509f2 0x12440881b10662 0x3ec09b8037101e)) (q (w 0xdc40780070e2a 0x60a01bc279026e 0x1244088037148a 0x1c09b87150dea) (w 0x20242c789b4806f 0xde0248137006e 0x12650880ab05d9 0x23601b85c70f59)))))) (q (q (q (q (q (w 0x8610680210091 0x12601b85190531 0x1bf402486010eb1 0x4ac01e88d30f32) (w 0x1a2c2c487f501fa 0x23401b80070e32 0x243402785788093 0x1bf409580490e92)) (q (w 0x2342c487f501fa 0xdc34580070e32 0x112452c80368093 0x1c642c487f50092) (w 0x2292024c037000e 0x12404681830422 0x1bf42c487f501fa 0xdc34580070e32))) (q (q (w 0x2362e380368093 0x1c12055c0070e0a 0x171401b40fb8b8e 0x5a604687a3026f) (w 0x28fc24c80090b41 0x109c1f7803b030a 0xd1c2de403b8846 0xec14241858abe)) (q (w 0x1e843b780fd030a 0x16240558169011a 0xee01b80490b16 0x3ea046c0c9006d) (w 0xec04681690892 0xc0201dc037000e 0xea046c0090026 0x1de2024c04910ae)))) (q (q (q (w 0xdc2c580490b8a 0xef424489328157 0x11240cc84c1097a 0x1c024898b0e02) (w 0xec05580370b16 0xdc2c583f48077 0xc8a01dc0490076 0x1fe2024c20d009a)) (q (w 0x1c4c3be81370322 0x162c01d85691252 0x1c01b85930b0e 0x7440f08698800f) (w 0xee0f383d0806f 0x13606180d30d31 0xbc01984af0dcd 0x11fc05e89808157))) (q (q (w 0x3ee0f380148193 0x4de0a1816b02a1 0x29420b4c49102a5 0x20a4450418588fe) (w 0x124445741919032 0x33406080148363 0x7440f0801484f3 0x131c2868a0483a3)) (q (w 0x15d42b88402850b 0xb0606a86988533 0xb9e1be852b0749 0x1c9446142ed80aa) (w 0xb3a180c20d0a3e 0x7641e543118392 0xdcc271432383da 0xe161588584868f))))) (q (q (q (q (w 0x141428081a70425 0x4f609e81688427 0x12820b4c0bd1055 0x7b434c4387891a) (w 0x71c1a343c583b2 0xeec01583a4868f 0x100e0fd899e87eb 0x20ca20ec52110f1)) (q (w 0x34c4de441f857e 0xaf615e8584884f 0x1c8c07dc0fb05b5 0xda224c72713ba) (w 0x13416d82d5056a 0x2fc0e5444f9136 0x11f642a84068397 0x2fe05f83730396))) (q (q (w 0x13ba0d0c1a10401 0x220c00a42018a3e 0xad406182d68943 0x73c10382328977) (w 0x138e32c83608467 0x12ba280c54f0b65 0x3543c344e389c6 0x30c06983d081ab)) (q (w 0x241c114840e8ad3 0x7b416d422986fa 0x15be32883768ad7 0x2322b8c8191281) (w 0x1ef22bcc4a30922 0x16061b2835f09ca 0x7840ed82b50765 0x78644d82db05aa)))) (q (q (q (w 0xece3da88710f81 0x452224c8470891 0x221a2c6c4af11ea 0x36434f45a18946) (w 0xa943ca45ad8e5a 0x17ee0ec88e48b7b 0x1876263850d1345 0x1d12191c1e30645)) (q (w 0x9c1b54037806e 0xe14487832f0146 0x211c02682d4865f 0x18f6027812c870b) (w 0x16b2323ca4d0809 0x24ca2d6c72d018e 0xa7416446498a9e 0x34c061869e8593))) (q (q (w 0x10162bb84048187 0xe1a345c2af13b5 0x1c4554387892a 0x1aa600386a8892b) (w 0x23f2355c51f1075 0x134c10046d988b2 0x1ac600386b08403 0x25320e6c5910399)) (q (w 0xf0c15146dd889a 0x100e28684028547 0x1af2373c0071035 0x1c43646bd800e) (w 0x1bb60f28a7a8dd3 0x82299c5a50a65 0xd944f240218a3e 0x1c362868a3a8e03)))))))) (q (q (q (q (q (q (q (w 0x16ca389c591150d 0x1b7238dc3bd077e 0x10b406446dd8a4a 0x100e2c784028193) (w 0x1c32299c5390a65 0x113c3b345398b0e 0x191a227c7450e2a 0xdb229fc3710a7e)) (q (w 0x246a1b6c0090026 0xd9a2c3c4c70bfe 0x35418c458f8056 0x3561be852b116e) (w 0x1f4a160c0c50581 0xc6616d82d30566 0x17fe06f80cb0d31 0x1dc13b894510bd))) (q (q (w 0x16c213bc2af131a 0x32c1e24647870e 0x7fc0fe88c48e1b 0x1f0a0fec2e105c6) (w 0xcfc3aa41ff8766 0x18b433b8416867f 0x10c407980568767 0x39202bc0b90592)) (q (w 0x126c3fe40e582b2 0x7dc26741598e5a 0x70c11141b7836e 0x441b641f78a2a) (w 0xf861f0840086db 0x15821b6c6df06d9 0x14a439f427584ea 0x257238fc7f7099f)))) (q (q (q (w 0x209c3ff4721853e 0x1a0451789be8e4b 0x56c29881a307aa 0xbcc17a80ab08ce) (w 0xd9432288290cca 0x1c4c31d863f079a 0x3cc15282e31402 0x168c21883df082a)) (q (w 0x56e1a082e88157 0x852055c5910155 0x144436241a384ee 0xa7414f876c84ef) (w 0xf3647d872a86cb 0x25a1eac1b10b61 0x2d453140978b8e 0x14c6302882908cf))) (q (q (w 0x25c322ca371429 0x158627a8560812f 0xe404b893b1021 0x1b2201cc5c7012e) (w 0x6c204bc595106a 0x31c1e841b18946 0x170c3f340c781b2 0x1a0622b88748947)) (q (w 0x265a278c38309e1 0xabc17446c58576 0x57e0af86a88e27 0x241c0ec81ed06d1) (w 0x7b40ec836a8e53 0x4a613381288e5b 0x15420fbc28303ed 0x15340084267875e))))) (q (q (q (q (w 0x1d0e2e287a88aa3 0x26323a4c0b51509 0x28520d1c2af0346 0xc14163476d8b3a) (w 0x244a3b7c29f0392 0x6fc14e81fb1306 0x24140e982268ee7 0x89e2698907102a)) (q (w 0x9d617c82750b71 0x19a217cc4f51429 0x9fc43546698cae 0x59c09b4287850e) (w 0x1e1615988c68efb 0x96a298c5310e91 0x250a12dc2a50fae 0x1e4e2c585171086))) (q (q (w 0x88a2aac5550acd 0x86c0d04223837e 0x86e4168a7e8343 0x102a3b7c76f0c66) (w 0x24008836706d6 0xda2205c6df0026 0x14ac176890503a6 0x2744f440d581aa)) (q (w 0x151c305411b8236 0xd540ca86a285db 0xbb4142460b86ba 0xcdc07a82ea85db) (w 0xfc407b84248f37 0xb34440824e81ef 0x213a212c1bf0506 0x9ac51480190102)))) (q (q (q (w 0xb2c08a811301ca 0x18dc2f28a7105ca 0x1c335867503e2 0x1e8607980b9053a) (w 0xf2c13c84390f25 0x30406680ad0cfe 0x3be07784e28183 0x8d213cc4d3124d)) (q (w 0x247a11ac0550a4a 0x266a21cc89d0d86 0x1b0e2f5807900ca 0x1b823c9ca151019) (w 0x1e9e1ae8357066a 0x6923dac0df05b5 0x69626581f5047a 0x44a3dbc2b10cd9))) (q (q (w 0x258a0b7c0f102de 0x4cc2ac417382e6 0x248c03785d30267 0xac41a8455983e2) (w 0xd4614181c08563 0x110e1f484430819 0xb1e14f8309058d 0xd741ab82930d45)) (q (w 0x1f1622689708f83 0x3f43e288a70305 0x171400a47c580aa 0x6ce19281b28f93) (w 0x1be23e9c47707c1 0x6fc37346f98b7e 0x122424c86de8fb7 0xc00585b10f92)))))) (q (q (q (q (q (w 0x2f44ae4003801a 0x1be2005c29d0626 0x148453a40038006 0xc37a80750b32) (w 0x16743c940038dfa 0x1d627a852e801b 0x1e4a189c4f50719 0x13d426c438d89a6)) (q (w 0x136627e879289a7 0x1e4a27dc4fb0f25 0x140c3c944fd8a0a 0x85e27a82168a07) (w 0x9ca10ac4f50429 0x14743c9427389ea 0x147629087928a0b 0x1e4a290c5250f25))) (q (q (w 0x147c3c945238a46 0x146e28d87928a3f 0x1e4a27fc4ff0f25 0x135c3c9420d841a) (w 0x14962af879289af 0x1e4a1c7c38f0f25 0x81c3c9420f841e 0x82e1058792840f)) (q (w 0x1e4a108c2110f25 0x24743c9452f917a 0x167648387928abf 0x1e4a36fc74f0f25) (w 0x27643c946a78d4e 0x1be64d687928deb 0x1e4a37ec9eb0f25 0x280c3c9460d8c1a)))) (q (q (q (w 0x1e363c687928e9f 0x1e4a3aec75d0f25 0x232c3c947c991e6 0x1f8e27a8a208fbb) (w 0x1e4a3f7ca450f25 0x239c3c947f991f2 0x142627a85089013 0x1e4a406c9930f25)) (q (w 0xdec3c940218042 0x1b7636e879286f7 0x1e4a355c6ab0f25 0x1243c9434f869e) (w 0x206e42e87928093 0x1e4a400c4f51001 0xc043c942138426 0x8ce11987928603))) (q (q (w 0x1e4a100c2010f25 0x22a43c942298452 0x1ca639487929043 0x9d211ac2350f25) (w 0x13d40d1427589ea 0x9e613c87928347 0x1e4a20ec41d0f25 0x170434f4227844e)) (q (w 0x15d42bd86b689eb 0x1b1c4a485aa8aeb 0xb3431a881f0ce6 0x120c05e831f0aea) (w 0x1e4e0598a128aeb 0x752413c457081d 0x10f42ca41d58636 0x1e600180789067))))) (q (q (q (q (w 0x1a8a3c3c0030f0d 0xc20c46a38006 0x197e001865e8833 0x13e226fc00309bd) (w 0xc2ad44f98006 0x158e00185628ab7 0x4fa1d6c0030759 0xc1b5413f8006)) (q (w 0x20d600188b086d7 0xd9a1d8c0030761 0xc2f543678006 0x180600186008bd7) (w 0x185a306c0030c19 0xc31046178006 0x20ee001883e8c43 0x192a0b1c00302c5))) (q (q (w 0xc370464b8006 0x436001810c8dc3 0xdea010c0030041 0xc0c1437b8006) (w 0x8a600182288307 0x182a197c003065d 0xc06a460b8006 0x163e001858e81ab)) (q (w 0x89a396c0030e59 0xc36142278006 0x1f0600187c08d87 0x1e9a3e2c0030f89) (w 0x1042ed40038006 0x178432e82630302 0x18b4319838b0d2a 0x26a44c280f301e2)))) (q (q (q (w 0x1c05c86b11166 0x3c60fd84c7053a 0x60413280830359 0xb944c7815d1232) (w 0x20e0fd829d000e 0x9b40b2809100f1 0x9c070409186ae 0x60648b870e82bb)) (q (w 0x1fac42b86d30ef1 0x1e8c3ff859f0896 0x60431681f10072 0x29fc0e4831d0a3a) (w 0x191c3fe41818e1e 0x98e3268752835b 0xc1c1664265860a 0x3c628a80f08717))) (q (q (w 0x1e8442045db8dbe 0x1fac53381af0172 0x1c3c3d187df0f9e 0x6be3fe81ad0ffe) (w 0x1e8c0d787e30dbd 0x6be01c89390ffe 0x1e232ec64d0fed 0xa0c11146d381f2)) (q (w 0xf1c09e88ae8447 0x2b405e872711da 0xd3442b87791166 0x258409c855a827b) (w 0xf1c457849102a6 0x2b405e872711da 0xa7c42882cb0ea6 0xd3431b813d0f1e))))))) (q (q (q (q (q (q (w 0x22bc37e89028273 0x2b41fe83c70a16 0x20ea09ec42f0856 0xf1c457849112c2) (w 0x30409285b082a7 0x30610c875302a6 0xdbc1d0809506b1 0x139c01e83311076)) (q (w 0x1504115878f0dfa 0x304141830514fe 0x1654217842b0d26 0x1c28c81390d76) (w 0x4961a688ed0fbe 0x17a20a9c5a107a9 0x1f4021805f0bde 0x49411584250036))) (q (q (w 0x10cc09e8145053a 0xa0c00386bb0b2a 0x3042a084e706e2 0x146438781390d26) (w 0x17843ef81530fee 0x1fdc09e88b30c66 0x1654219869302a6 0x1f7c38781390d76)) (q (w 0x1f63bc80070a32 0x30648c85650805 0xc9435480e91019 0x1a6c06085bb0856) (w 0x178431681f10866 0x1c9c05e88b30c66 0x4e400386bb0b2a 0x157a092c5190fbe)))) (q (q (q (w 0x1d4c11181f303f6 0x178409287f70c9a 0x1c9c05e88b30c66 0x1654219877900fa) (w 0x146438781390d76 0x1fe203ec7df000e 0x160c15c8a0b042a 0xcdc07e892f05de)) (q (w 0x1aec2ca843300fa 0x1c3fe87ff0272 0x146410c870f0fbe 0x1fda03ec1af0ff6) (w 0x3f60e281bf04c6 0xc4203ec7fd00fa 0x182c3c741258636 0x215c52c4139860e))) (q (q (w 0x6d4373413d8ff6 0x8dc117842b0a0e 0x13e40c1804f0256 0xb8407481f30672) (w 0x13e00383250d7a 0x15429588eb0b71 0x60c3f78a7f0fee 0x13c4af835b0ea6)) (q (w 0x18cc0f8882d0ffe 0x4f43bc81690c5a 0x1e3c05e8139053e 0x1f7c51e860b0e4e) (w 0x27243ff404f8ff6 0x1f439f804f0dc2 0x4f2027c1af0e1e 0x14c119407d835e))))) (q (q (q (q (w 0x6d40fe86c30a42 0x7c431b88b30396 0x144c41986b30d76 0x9943a987270fee) (w 0x1ee43e78305060e 0x1b8414e80b9000e 0x1fda029c78f00f6 0x7cc28785130abe)) (q (w 0x7c435a82e11066 0x73431688190fd6 0xce419880530592 0x16ec192833b09f2) (w 0x1f43bc829d0ffe 0x13c3ef80070ffa 0x25fa029c1af0ff6 0x7543c787270656))) (q (q (w 0x15243a988af10a2 0x14d412287f70a96 0x1ad4445857080fb 0x1cfc07e87fc8273) (w 0xa6c03e40fd80a6 0x18dc07e82cb0272 0x1ff428c88330d76 0x1f7c21e80b9000e)) (q (w 0x1cfc0d787fb009e 0x2324419407d80a6 0x2e4003851901fa 0x6bc3fd804f0fbe) (w 0x1f43bc80530e7e 0x6bc22087fa809f 0x1ffa027c1ad009e 0x116406a405390ae)))) (q (q (q (w 0x65419984de80fb 0x58a06ac5830306 0xcac48a8357051a 0xdfc4a840fd94de) (w 0x218400a81d101be 0x1654419842b0fbe 0x7443da41398e1e 0x74209ec861002a)) (q (w 0x1d8416a82db056a 0x175c4114153809e 0x138404c85770996 0x1f3c0da81d1135e) (w 0xdcc1b886eb0f72 0x218c3ff4163949e 0x8fc18582f3035f 0x176441180010ae6))) (q (q (w 0x13c37587b90f9e 0x1ad441486431322 0x1f7c38786b30266 0xa3c49082588003) (w 0x40dd875310fe 0x8c099870109c2 0xad423480e3003e 0x243c169878f0536)) (q (w 0x293c1b8837302c6 0x2b410c86eb0f9e 0x26440a989dd028a 0x20a4359813d0fbe) (w 0x144c09c86b5113a 0x14c3bc858b0e1e 0x602787611136 0x269c0cf82b501c5)))))) (q (q (q (q (q (w 0x14d42a08753051e 0x27740a2813d0002 0x13c3b0889b02a6 0x38c29586ec8003) (w 0x43fb866d056a 0x4f40a989dd028a 0x14c02787611136 0x1d8406984a08003)) (q (w 0x54c00080d3809e 0x110402787611136 0x4e61c685848003 0x1de207bc38f01ed) (w 0x16c43fe405380a6 0x3ee06980fa827b 0x226400a80d30ad5 0x34e02787611106))) (q (q (w 0x1ff40a9c24b0e65 0x211c07d40d381a6 0x1d8444180d30ea6 0x6bc36740d3809e) (w 0x1aec0f885e513a2 0xa6c2c588330d66 0x79c0c482d30ef2 0x540a280b5002e)) (q (w 0x1ee43e788470892 0x264428c804f0ec2 0x34c38781ad0fbe 0xd8a00ac0010e7e) (w 0x1d4a00bc401035e 0x6c43fe4015802a 0xa1c45f40fb827a 0x5bc1f089af0baa)))) (q (q (q (w 0x1794414889d13a2 0x162c41986bb0d6a 0x2d42ee837106e6 0x85440441638a32) (w 0x3fc36289370666 0x1fac1f881630ef2 0x3ec39380b510fa 0x1ee43e781b51386)) (q (w 0x1d842e387a30dd6 0x4f42398519009e 0x1c3c0d687df1322 0x3c000873f01a6) (w 0x17f207fc0150132 0x1afc1e7882304d2 0x14fc0dc83e30d9e 0x1ee43e781630d0a))) (q (q (w 0x1acc0f886b90dd6 0x17940b789d1113a 0x15ec4a483e10d76 0x1ad441484010aee) (w 0x197428c858b1066 0xb643bc8727015a 0xad407f87cb13f6 0x1d843a980150132)) (q (w 0x4f423987fd009e 0x1c3c0d687df1322 0x56000873f01a6 0xd8c3c782610365) (w 0x70420085590d7e 0x20a44e8816f13a6 0x1ad40f885e50c46 0x162c41986b30d76))))) (q (q (q (q (w 0x92c37587b90f9e 0x1e8c3938053016a 0x4f423985190b8e 0x1c3c0d687df1322) (w 0x1cfc00a828301a6 0xad404c800f0002 0x1ff40d8804f0ec2 0x70400b4053827a)) (q (w 0x1794311882913a2 0x1acc35d86b503e2 0x2d43bc858b1066 0x14c07d87270312) (w 0x1c3c4c880150506 0x146409e847301a6 0x1cfc02787610f9e 0x60d687df0002))) (q (q (w 0x5600085990ff5 0x3cc099817304b5 0x68c4e0401783e2 0xcbc34b80170ef2) (w 0x9dc3a9884709a6 0x147440084c7068e 0x179441680150a0e 0x27d433586750ce2)) (q (w 0x11cc3dc87cf0fee 0x1c9c3ef80b50856 0x238c39f8a190fd6 0x4f407d870f035a) (w 0x13c3b080010ff6 0x166c00087fb113e 0x1fec49c80010ff6 0x1db43ff40018002)))) (q (q (q (w 0x170c00040158ff6 0x1ca40658228802f 0x14e471873e809f 0x2682065c51d0b31) (w 0xd542dc81a904a2 0x34e48783310562 0x3ee2c985a30f2a 0x161c1ef8a190fd5)) (q (w 0xcdc3bc880b054a 0x34c34b85bb064a 0x1ffc07d80530196 0x2a443ef80390f46) (w 0x227c3fb40538002 0x26043f5405380a6 0x3ee2cd892d0856 0xb3207fc58f081d))) (q (q (w 0x14a43fd41338bbe 0x58e2df87fa827b 0x21243fb80010a52 0x18ec40c884d0e7e) (w 0xa740008753063a 0x2124426871e82e7 0x6263fd8001063a 0x4f439f891b0019)) (q (w 0x1fea09ec29d0ff6 0x439f82850196 0xa740c48633105a 0x1d4c0b9813d0fee) (w 0x29a43c687fa833f 0x1fdc2a381c9033e 0x18cc4168001027a 0x1d4c14e81730312)))))))))) (q (q (q (q (w 0x5ce2df8000827b 0x148c43c413d827a 0x15f41fc85aa8313 0x1c9c086878f0b46) (w 0x20dc53987df017a 0x1a3441686370d8e 0x6242638a6b0d26 0x1e8c14e831d000e)) (q (w 0x1fdc0e480010a86 0x42e187530a52 0x1fdc14280ca821b 0x1dca0c4c0010ea6) (w 0x42cc800d0a0e 0xa0c319882d0312 0xc74086873f12ea 0x40b180010ea6))) (q (q (w 0x58e0df84ce821b 0x15c0b0807f02f5 0x1fac3ef8575082e 0x165c3dd86810856) (w 0x1c3c00087cf0dd6 0x93c13485c30a4e 0x14a439f8283049a 0x18b431986770c52)) (q (w 0xa7418e81631226 0x1f7a02bc0010a86 0x20b40c08a690eba 0x1fdc0e4884b0c66) (w 0x4340b987fb00ae 0xa7400087530a86 0x120c4ae4057827a 0x314207407f817a)))) (q (q (q (w 0x1de442b8556821b 0x15e3ff800100ae 0xdea09ec1730ff5 0x18f20b1c52100aa) (w 0x14ac3184181832a 0x6561c784208313 0xed41ba86690791 0x4f6029813c833f)) (q (w 0x1fa02bc0570ec2 0x9d203fc7eb07be 0x1ffa0d4c2b70682 0x1e8c02b828f0c96) (w 0xcc43ff41ad802e 0x1e8c02b828f06aa 0x112c03f4017802e 0x22e42cf87df0856))) (q (q (w 0x1c9c000830f0a5a 0x14c3b0829f035a 0x5c3c781730ff6 0x82408e88a6802f) (w 0x26541aa407f8306 0x4ce4a78132823b 0x1c9c3d188ed0831 0x15c3d188ed13e6)) (q (w 0x19cc07d41738e4e 0x120c05e88390c6a 0x4f43b087df02e6 0x42df87fb0b86) (w 0x1f7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033401440),(1,106115154387104),(2,1026915284316102803),(3,974901),(4,14631403653),(5,227807566732857315861169872925),(6,16711983206),(8,14631403667),(9,14631403683),(10,125909114749024),(11,15033770080),(14,703177750153868048357413519365),(16,8449433037409784873062),(18,869294795788623926),(22,1261056275853246471),(26,106113610735753),(27,9150400302811999830056),(28,65),(29,9371761236095836373138),(33,1188963496839159812),(34,1188972292932182020),(35,9150544416351546679416),(36,1031424931995656294),(38,9150400301163202388088),(39,8449581680389831172198),(41,136904231526496),(43,15033794656),(44,742796666782169733297973993489),(46,9866139701226494640779349021149481066978768789510),(48,212522434562944746281378621978594027842483066687766532),(51,139104864895072),(52,13134644785965663854597),(55,14610172612439680614406),(56,797232803100295327),(58,1117020815994716263),(60,11678236816),(62,8449626716384091381906),(63,58337423097463289532391577),(65,28319894875150207070693977752442600052751813623812),(70,119860458881048),(71,941344691298836612),(72,869299193566781591),(75,2454463747326441799827081155461145),(77,130869245464505973024653331),(79,120960977117331),(82,8412670144302153113621),(84,124256760553619),(85,2535538911241274398373068421914649),(95,30528771542542449228791813),(96,108209781791927237838446628),(97,9297974253752878801020),(99,1144013822027341973),(100,12544222867120810532893),(101,2039910),(105,140200686084277),(106,7785395294450169946265),(109,138555109671032),(114,10330573032681254363156),(117,257522056795314166893839196185),(119,7951551351285401217082552576319507),(120,17115859179574143443727028005953019910),(123,972895727280873574),(125,9408848400466903302203),(126,106115422937257),(127,65289853518012018033066130),(128,106115422937254),(129,819742003801809042),(130,963857191877664914),(131,963870386419859607),(132,963870386419851410),(134,7969952822025031721107),(135,846786653429897556466059370521),(136,16980336797),(141,100066363891861),(142,106115154444432),(143,92369782481033),(146,11363649242107526488084),(148,65289890285392777876488328),(151,16644571256),(153,2535568626940742411780187117355028),(155,57733070796056225020788876),(156,125908175700070),(158,15033868384),(159,995415926722871428),(161,56220954281838906400981132),(165,25942680003081725013854013281011702741382419578886),(166,138555109081153),(169,16980410413),(172,9298154421375527026716),(173,1148520721599053990),(174,6641571046246063448210),(175,11437409201753074081823),(177,869295344739098726),(180,11363577188362450542621),(183,84628054247696038992486420),(187,84628386437713650757320721),(188,32644797613770723155132457),(189,1947304459941199242945950717706246),(192,7969862727489610219665),(193,106114550341785),(194,36573843403006862437031965),(196,1031448570824523909),(200,126033911292098154500366356),(202,118761685925990),(207,3542153209055784599556),(208,10847144907794593128457),(209,529893651848868175432467521639),(210,8376885248029760738274355913719843),(212,140200283398247),(219,15237474508084322050083),(234,11363433064927097757716),(240,99517144924204),(247,65893984251321865720864930),(248,3383607),(251,1333121018059104294),(255,6124994638393220186179),(256,1031432078150107238),(257,10847144912193109418018),(258,104465886945443),(259,92919941062758),(261,96218610196582),(262,100616656707686),(263,100616522457190),(264,100617059360870),(265,70126036357782601903415398),(267,819750800901554279),(269,1914086473259720749),(273,10920940895137379459110),(275,70126147137344930680479846),(276,8449581680388622942310),(282,761199607497826406),(289,9150314730021503279224),(291,869299193499590809),(302,11363442076524667445268),(303,139104865656952),(307,130307430506668),(312,139103053717532),(313,100067035111527),(316,1062975417483559014),(318,1031445275444158612),(320,89464347776934416151093256),(322,13134644787066249257001),(323,2150158270771006118236879430336518),(324,9150332724075624693846),(328,139104060350560),(332,37178453918299658996064292),(336,14647012061241271173124),(337,9335119975916029411356),(339,1139530564975902900),(340,125358956970084),(350,124258908332195),(352,9150544416351278243960),(354,138555109081185),(355,1387177408666705956),(356,11363577188362450542617),(371,8449581680389763965064),(374,309521885859327508242703425577),(376,13134568224772870971428),(380,2089063),(382,124826092412248034099478578),(383,136352327729249),(384,8449433037409314996326),(385,8707894651364685750405),(393,14362927207),(394,1044961022799618212),(395,959382182505422996),(396,99516809453652),(401,1031423831544315944),(406,1139547059999383672),(414,102816619552937),(415,9150652539580336504876),(417,139654957080733),(418,1535757713060167700),(419,107598235323386772274356229),(420,9150616477794412150904),(421,1144019321196298385),(423,74960411403094023478378598),(424,10920940890739064381445),(432,21878325319),(433,6287752498754880331020211216056324),(434,102266795630643),(435,108312768168068),(436,109412279795844),(437,116009349562500),(438,14631403698),(442,1459212463857246212),(443,1459221259950268420),(449,125908712857797),(450,9150400309960637620344),(451,139103053717600),(453,93089465064845414636953620),(454,15369789542),(455,14430036070),(456,89070240825423),(458,990909030104359060),(460,128107534762134),(469,14942340130748496445506),(470,112710814679172),(472,120407396073604),(473,11400511223751936237593),(475,12544182333624451440660),(477,70126110225840184721735812),(482,9150616484391481917560),(485,756693807639068712),(486,16644276252),(488,139648849559684),(489,139104864895004),(496,12544200351321898524692),(498,262469585527588075253608267780),(499,13134563722822712401961),(505,981896881436541108),(506,70126110225840184721973384),(514,12544231877068844466196),(517,990911779286196428),(523,12617996332616766644249),(526,16711360614),(527,124259512311955),(530,267413184328516435352175673356),(531,99517413400709),(540,1032479775680835256241600561188),(545,990910129816936596),(551,1116958681775538200),(557,136904768659609),(562,12544213862120780636180),(563,12544348967910376710169),(570,12544222869320035377172),(574,11400502217102437416980),(583,9150580473189266333816),(586,1396149973036736550),(593,138552692867137),(596,1135030266232471708),(598,9298154428528259072029),(599,103367511405016791560798230),(600,1648378493627318318),(602,29319661241962540315353113),(605,99516809420947),(610,2072787),(616,37726371519691933470824745679074433960165406457860),(617,125359560605799),(619,15235047526),(620,128108339716198),(622,1148524020133937302),(623,7010587004609315938448),(625,970648358311206203257147531286),(632,8707894651365021622436),(634,1134996176338190433),(635,7969817686545936883848),(636,140200686117008),(637,131407277744230),(638,1044959371652808806),(639,131407277514854),(640,139102986543277),(641,1071984269830963302),(642,15638241382),(644,125355600715879),(653,136904835899494),(654,16712015974),(655,128108473950310),(656,15637749862),(658,140203772993638),(663,972895731106103398),(664,37782510923167361879220249),(665,15495746963707577983021),(667,7971868418978875625020946746196004),(668,36573991003988746660323369),(671,881516070503235680685217390612),(680,1067479020399337619),(682,13577880057941779415088),(683,15033958525),(686,1031423831812915353),(687,125908511146086),(688,16040444007),(689,12819243169),(692,1144013822027309205),(695,1769969634238832644),(696,126033911292098154030465044),(700,1139532212296941592),(704,1603406818917769252),(710,2393542236975084175330592359088136),(718,125908376911974),(726,9297974253752610160668),(734,102262634897459),(742,14351864145614343290884),(743,224496517633718386492145986908729745885438107503951876),(744,14499438098204019703812),(745,14647012050793696116740),(746,1582191373794258791636246970105860),(749,338956962504375272575185489328891016454150),(751,765084727195193116863389728804),(752,3481897),(753,3514653),(754,3547417),(757,106114751766686),(758,119860996178004),(761,1531272257522393108),(762,14462598659850004201478),(763,37782658375505168960921608),(764,14794640053176776130566),(765,1062977070777671843),(767,9150544426797242687608),(768,106115154419872),(772,3514649),(774,7121267469050499432550),(775,3547421),(776,12544200349672429264915),(778,3481969),(779,140200685969568),(780,3186983),(782,13134568225872583958569),(784,1148524020133896349),(785,3547433),(788,3481901),(789,3547437),(791,1116993324915392632),(792,1044961022799282309),(795,3547445),(796,2393542227302386202213211216969736),(800,3547447),(801,3383611),(802,2089209),(803,16980287584),(804,9335119974267702583350),(805,140200685994141),(806,16980418733),(807,1067479020399337635),(808,3219781),(810,14499618272979467206722),(811,3252549),(813,3252551),(815,131403519107230),(816,729668911339962396),(817,14610298737421724516418),(818,3514711),(819,89464348029139843910148101),(822,125906229543081),(823,3449173),(825,3514709),(827,3383639),(829,963859390498111574),(831,954852191243370580),(833,864780198695960640),(834,1032473428561955796012945842181),(835,15237560108916392214578),(837,99517815881782),(838,3449189),(839,1139541012483776675),(842,3383655),(843,16711630906),(844,1116981777828708472),(846,729666712316706840),(847,1134996176338190460),(849,106115691405456),(851,484611276759048336351303370976077159931940),(852,1396149973036736534),(853,1031432078418583654),(854,990909029164671124),(855,1067470223769706644),(856,25691703047370651400871958),(859,2535603290470436162648534027829268),(862,2287666511357753344020),(866,118210252169363),(868,11437373172956055093273),(870,93998336303003415255498774),(871,421969742677092898114105378711087295365124),(872,136354073247864),(873,824254399589310608),(874,119860458913820),(876,117112082473093),(877,463926290647719977),(878,968381683366830182),(879,16711868518),(880,106114751733918),(881,102762089264516544363667481),(882,9298280477632254681113),(883,36573843362459620236214308),(884,217896187293811511616619069460),(886,8560320674582800539781),(888,119860459044908),(890,129757741351014),(892,129757741686886),(896,250093812170447533423001124868),(897,16980484301),(900,139654688743464),(902,74961850384259005312835704),(905,104465887043750),(909,16980254925),(912,227807566732857313112659238932),(913,12147990675),(914,17047724128),(918,1031440325292630162),(921,16980410540),(923,16712007895),(924,119860459012136),(929,136352327540800),(932,84628386433234242399084569),(933,119861130395734),(935,70126036357782601903390822),(936,815240603533221912),(942,16711852134),(946,1121524412400320564),(950,17114800357),(951,463926290916220973),(952,119860459208768),(958,57733070791552625393418380),(962,99517413482644),(963,69219378967641615043338372),(964,16980336853),(965,11363649245956488470569),(966,16711491686),(969,84628386437720248095547414),(970,12483231802),(973,9408708772937214402707),(974,1139547059998621724),(976,844301706370777187001479634969),(983,89464347758918368374235141),(985,84628386437713650757304337),(986,117110136406149),(987,125906632220841),(989,16711983319),(991,420603628787006256175701531918310716899334),(992,106115422855328),(994,968380035039043737),(996,8449577159745693040742),(998,138553096503420),(1001,12544348970109601751060),(1003,11437512782895235981337),(1005,299612924825269208975067684905),(1006,1062977070777794662),(1009,17114341479),(1028,118211594076262),(1030,118761685434470),(1034,1031445275444158674),(1035,103366736637259346346434585),(1036,3416373),(1037,1071982616738316390),(1038,2072781),(1039,3449141),(1040,855784546461098086),(1042,12544222866021097381913),(1043,1121513419298078868),(1044,3416405),(1045,1387141674270367764),(1046,3481957),(1047,31133566367624708634288148),(1048,17047724245),(1049,13872496543862660702233),(1050,8560262116790984835204),(1051,16711852185),(1053,17114341520),(1059,12148121763),(1061,11363757354887399489581),(1064,1387141124380270633),(1065,990910679572750483),(1067,17114341559),(1068,124258908168355),(1072,14295670931),(1073,2089023),(1074,16980287645),(1075,125908175700131),(1076,138554371711148),(1077,2150158270771006118235229424582662),(1083,119307280253012),(1087,7121258459103539544200),(1089,12147957907),(1090,16711491737),(1092,114852565098906732856778781),(1094,16711983257),(1095,12544177830023884120084),(1096,12544330953511867547668),(1097,990912329042010260),(1098,17114341563),(1099,125357278396474),(1100,15369412771),(1101,12148088995),(1102,3416421),(1103,2040037),(1107,869295345141883030),(1113,1387138925356941332),(1114,1697886199932551188),(1115,1044961022799683748),(1116,16711852201),(1117,972894630654935187),(1120,88521357598816),(1122,1582191373794443236556237485244420),(1126,12580949703387970306068),(1127,26599504347338682325344261),(1129,106115422937238),(1130,1044931881915932808),(1135,106115624198313),(1137,2039977),(1140,1062977070778040533),(1143,9150611980239077974053),(1144,1607818055877279780),(1147,13134644787066249322537),(1150,972894631594500229),(1151,990912329042010308),(1154,8560320698775009304709),(1156,1139531116543770772),(1157,9335169524312118607992),(1159,12550840484),(1162,106115422937242),(1163,11363577188362316185625),(1164,89464311135655545251635236),(1168,12483649703),(1169,11437512782895236112425),(1170,102761941677051505598177305),(1174,16711868569),(1176,7221379649562506678158901750562836),(1180,2039961),(1182,13134568225872584024105),(1185,11363649243207575085076),(1187,11363757329598632009764),(1191,309517654655852345188011106340),(1192,7969952814327443783828),(1193,11437512780696078565398),(1194,240186059508878591315727818760),(1199,106115624181929),(1202,1044931881915957393),(1210,11363464595622852927529),(1211,1026913077574344741),(1212,309517654655852345188011122724),(1214,995415928669397190),(1218,257507548283359593711190442004),(1226,106115691372688),(1228,881506399244266231986502672420),(1229,56221544649715656311455884),(1235,99517749108905),(1236,31133566412661804620914708),(1239,1603340298196131876),(1241,136352395354232),(1242,136352394838070),(1245,886463599936530901493638414374),(1248,12282405012),(1251,963870387829194903),(1253,13134568226422339739683),(1254,819754096349077556),(1255,11363577188362718978073),(1256,84628054184644544429195281),(1265,125906229543085),(1270,124259512262803),(1271,119686534117683002794442758),(1274,12544200349122673451028),(1275,1116992225403764856),(1276,100617461989524),(1283,12147916947),(1286,125906229469332),(1287,990910679572963476),(1291,250093207596888775321025060889),(1292,2040023),(1294,106114214789265),(1297,29319661241962540181110813),(1298,1044928033423794309),(1299,10920927384338698674214),(1303,118780098020886115820675078),(1305,1072082673599152034199323746312),(1306,1765463836863447070),(1308,14020088505352952971324),(1313,107598382910851808959569961),(1316,309517654655852345188011122733),(1321,93091900251240875354857492),(1322,777463219196379063835288641562),(1325,1135012663307706397),(1326,954846687443263509),(1327,17047224417),(1330,1044931881915941017),(1331,1008923978503487577),(1332,1603340847884836900),(1333,1603350193733672996),(1339,2535603290470288584192343247396889),(1343,1603338098971156525),(1345,17047437516),(1346,84628386433217747979804692),(1348,8449599694786998206597),(1352,2040021),(1353,138555109671036),(1354,17047716088),(1355,1135043460841013357),(1356,138551351017593),(1357,138550545686580),(1359,136352327770232),(1362,9150269673679700271125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac29e87bb0fed 0x1fec2d184671112 0x1b1c31a86730b7e 0x3ec38789cf103e) (w 0x4f43b080010612 0xf7c3df41738fbe 0x1f3c37587eb14ce 0xc244e780170e7e)) (q (w 0x1f7c07d870f0172 0x18843bc813d0ec2 0x155c02b81730e4e 0x1eec3fd40578002) (w 0x5ce02b80010b7e 0x5cc3fb88f70dbd 0x273c319882d00ae 0x16fc3fd80fb0e1e))) (q (q (w 0x409e87610612 0x1ffc3ef80170e7e 0x1e3c44a87fe80af 0x15e000855700ae) (w 0x5207dc38909f9 0x1fea00ac0010b7e 0x402b85bf0eba 0x1e3c0d4877880af)) (q (w 0x18dc31182c70182 0x23dc34486930d2a 0x543fb81c500ae 0x1d843ff80170e7e) (w 0x42df87fb00a6 0xdf422c87868003 0xe5c1c9840e802b 0x14e17c87d8802f)))) (q (q (q (w 0x1f5202bc45d0001 0xe3c27e40c18b7e 0x440048390827b 0x152437c41738026) (w 0x6b62e286468353 0x20d7c4510001 0x114c00041938326 0x6ce22380008363)) (q (w 0x20dcc4610001 0x127400041c188aa 0x6360c680008397 0x20e6c4970001) (w 0x126400041d187ae 0x82624d800083fb 0x210ac4930001 0xf64000423387b6))) (q (q (w 0x94622f8000848b 0x212dc4450001 0x6640004261887e 0x98e25c80008333) (w 0x2132c4870001 0x122c00042698912 0x61e0c3800084eb 0x20cdc19b0001)) (q (w 0x130c0004197832e 0xa6e25e800084ef 0x2158c4bf0001 0x12cc25440018982) (w 0xb1e25984a48573 0x12aa165c4b3094d 0x12cc0ce42d38966 0x3de22680f6833b))))) (q (q (q (q (w 0x692113c51f044d 0x9a40b941a58376 0x5ce2e285b103fa 0x5ce0b980cb0fa1) (w 0x5ca0ddc1b10b35 0x7f42d9405380a6 0x6ce0d9859a82e7 0x23a213dc27b0ac1)) (q (w 0x23a170c505071a 0xe7c0f181ed01ae 0xdf42ce8229074a 0x13e28281af009e) (w 0x1f54047c5c100ad 0x12ea114c59b00a6 0x3043e842ef83c6 0x2029c0530452))) (q (q (w 0x1612060c2330336 0x4c0f7422988de 0x3860a280e083df 0xa6a038c07700e1) (w 0x2a943f240778332 0x2e445a883285f3 0x52e029814a8613 0x1ba188c0531189)) (q (w 0x14c331406f80a6 0xd0602985f4865f 0x19521acc0530bf1 0x14c1d5437b80a6) (w 0xe4602985ce86ff 0x21aa1c9c0530a6d 0x14c02e439780a6 0xe7e02986ce80bb)))) (q (q (q (w 0x27ba0bdc05302f5 0x14c1f243a180a6 0xd8e02983628757 0x1c021dac0530ba9) (w 0x14c14343c780a6 0xf2602987a0850f 0x20a078c05301e1 0x14c2ed408380a6)) (q (w 0xf3e0fe877080a7 0x4a20bdc08102f5 0xcba094c44310a6 0x20521eac3750cae) (w 0x17b21ebc3eb04ca 0xf662d8881d04d2 0xf6e3f3881d0bd9 0xf8e0c3819b00f1))) (q (q (w 0xf6c2d885cb04d1 0x170c069879f0fce 0x16c21edc0d30f3e 0xf6c3f443e584d2) (w 0xff61c7897c87b7 0x16fc3f2808f0b35 0x17142cc87e4811f 0x153c2f685b104d2)) (q (w 0x266a200c08f0fce 0x100e30b83390ac6 0x16140f382b50cfd 0x211c27d80870806) (w 0x16dc30b87e309f2 0x172c3f4879f0b76 0x16c4235826907b6 0x23c3f3854f0bda)))))) (q (q (q (q (q (w 0x16bc25143db8802 0x13e41aa440187b6 0x10660c3819b0bd6 0x16bc30b87e70b82) (w 0xf6c200879f0fd2 0x10ce0f486f48803 0x10063f384010e65 0xf662df83d90fcd)) (q (w 0x10fe4ca819b0005 0x172c220c0570b35 0x23e04784008887 0xac21dec3bd0001) (w 0x227c047440188e6 0x11162e2808f8fca 0x23e22283d9011d 0x8601080f50601))) (q (q (w 0x204a180c7090b31 0xf662df85c50e4a 0x11162cd85c10361 0x254a223c52b116d) (w 0x71c3d74449800e 0x1664534851c88a3 0x1c6448b8633105a 0x201c29a81c51272)) (q (w 0x114e40985af0c9a 0x1e0c50b80530fe9 0x114c1838799122a 0x1bec0e289390e32) (w 0x11b4134864d100e 0xd0c397881d1506 0x1e0a029c8130b62 0x19d415785e5150a)))) (q (q (q (w 0x1fd426989f50b0a 0x16644238a190a3a 0x9a423980530ed6 0x193440e8a8308d6) (w 0x16c41a1872f016a 0xc0441887e91026 0x24643c140539026 0x1b8c056876b1382)) (q (w 0x1a44311867313ea 0x70c30e82830d26 0x10ac3fa880707be 0x166c50c85270a3a) (w 0x1d6454887e90b32 0x16c429a847300a6 0x14e40983010b5e 0xbdc13984d90b09))) (q (q (w 0x9641178239098a 0x257c35180870116 0x3f63e0828f01fa 0x4b2117c5df0f15) (w 0x10141a342398306 0x159a05dc0bb06e6 0x83408042738962 0x96012871c85ef)) (q (w 0x5ec08a43018eb6 0x1b841aa417b8226 0xd0e001843f030e 0xd1e02a84590259) (w 0x622202c38d09d9 0x116440a418983ca 0xa361468182887f 0x20340f980e90891))))) (q (q (q (q (w 0x81c09e4453827a 0x72c2d8445589ae 0x65c119800088bb 0x11861f6836a88bf) (w 0x1f92233c305105d 0x1b4c09344698582 0x1b82236c1830302 0x1fa237c35b09ee)) (q (w 0x4aa03fc003051a 0x2042146c05504a2 0xb4c205448789ba 0x137a244c3b1075a) (w 0xa7c1c5448b8c5e 0xaec07a84868717 0x69c0ad88108577 0x11ba0adc2b700fe))) (q (q (w 0x1540d3c19904a2 0x229c0c18122856f 0x32410d867088df 0x1fc40b187e5056e) (w 0x86401b87670f8a 0xcac39583491006 0x56c34c81dd0eaa 0x11b210dc07f0576)) (q (w 0x86c0138459067a 0xaec03f815b0d32 0xccc36c848a804f 0xd1c236818101aa) (w 0x119c3aa40d588b2 0x3540568469039e 0xd24401816307ee 0xaec01b8767053e)))) (q (q (q (w 0x69a06ac21900fe 0x19cc40880c9066e 0x1f9405e838b0c6a 0x1cac013879501aa) (w 0x1f143f88055036a 0x1fc15d80370ece 0xcdc40840278432 0x3e43708247006f)) (q (w 0x356013805508de 0x9c06a82050485 0xc4c1fa4027806e 0x14b445c888d08c6) (w 0x1fc0b180550f8a 0x7040964027804e 0x171412840378332 0x17140cc800280ff))) (q (q (w 0x4c41cb4003804e 0xdec51a4027826a 0xac206ac3b708ca 0xa4096413184d2) (w 0x56e239829a8053 0x58e06480bd1199 0xcd44ca86e112c9 0x4be4d9812e8303)) (q (w 0x1d520d3c48d11fd 0x73e3aa859b00ae 0x1d5400687e30eb1 0x172c0e742058e66) (w 0x73a102c2050e9a 0x73e10287570b82 0x117a102c2690de1 0x1354223421b84a2))))))) (q (q (q (q (q (q (w 0x91e29084548487 0x60610685210301 0xade3ab85bf039d 0x3fe1f486c501fd) (w 0xaf2048c09106a9 0x17140e742bb89aa 0x89e0d78226839f 0xf5a15ec0d70825)) (q (w 0x9842064335835e 0xf8c14d433d87d2 0x35c0288238868f 0x9440cc812c8473) (w 0x16c41e182048693 0x73e15b81cf0b5e 0x8162dd80c109f1 0x1ec41d42b784b6))) (q (q (w 0x1de128807687af 0xfa61f482610845 0x90a1fac1c909cd 0x9a41e7424383a6) (w 0x4960598124879f 0x16a42e280531021 0xc42b87190686 0x9c613885b08687)) (q (w 0xd5c1ae833b0dc1 0x5b41378078881b 0x5b61ab835d0696 0x10340c1833911bd) (w 0x1fc4183816284df 0x1d9c39587e50f2a 0xe940498028881b 0x16aa014c3a70776)))) (q (q (q (w 0xe43af409382b6 0x1d942cc43a58fc6 0x185c0e743a5874a 0xe961d2876a874f) (w 0x20821ddc601039d 0x133429940498092 0x1f340e586d48847 0x72c0fe81588397)) (q (w 0x41ce859e82b3 0x5b438c81b90256 0xb6a000c7c10c2e 0x1c8c3a8877d04aa) (w 0x20b6c5eb108e 0xd743e0816d0572 0x2ac3fa400186ae 0x1cbc4098697061e))) (q (q (w 0xb6c12a815082db 0x1e0c0b680c702a3 0xc943e086170366 0xd741ab85eb02d6) (w 0x1804000808f108e 0xeb41d882c68003 0x1c8c0a880d902db 0x5ac42380010572)) (q (w 0x61ab835d0bd6 0x122206cc0dd02a1 0xb6a06fc0df0812 0x218442380df0076) (w 0x406c81bb01bf 0xd741ab85eb02d6 0x16ec06f40018c2e 0x17ac2b1818702fe))))) (q (q (q (q (w 0xec416981ba81b3 0x211c16d81e7075a 0x10242cd40df90c2 0x192c01d40df81be) (w 0x218406c80df0632 0xee000884707ee 0x53c16d81e702d9 0x36642381930e46)) (q (w 0x36415c82630b35 0x85a000c0010076 0x77c0e7403b91aa 0xa7c1838a2281b3) (w 0x141c2cc880281bf 0x2e4218858c829f 0x14540a7415181e6 0x6bc25787e4829f))) (q (q (w 0x45a0b5c2050856 0x5ac21a841b096e 0xb8c31f86090cca 0x16441988795054a) (w 0x136c14485bb01e6 0x7cc1c684fd0712 0x7ec10f814f0a0e 0x1f9443282c482d7)) (q (w 0xd040ba8a2f0e56 0x28cc08b811502ee 0x7e4018867d0bca 0x3cc3e1821f03ea) (w 0x10d43d4816b05be 0x53c26d81fb0512 0x1abc247416d83e6 0x5d4056872b072a)))) (q (q (q (w 0xb1208ac117022a 0x1c343b34117865a 0x45c1ca80ad1166 0x22dc08a86051032) (w 0x12bc1ee87e505c2 0x87421a816d102e 0xe3427e8389043e 0xa2407985910a0e)) (q (w 0x7cc0a784db03f6 0xd1c1e186d0822b 0x45e17081af066a 0x174c51983d700dd) (w 0x12bc05b80af0cfa 0x45c3f284310b1a 0x3cc0b582df022a 0x87c0fa81f90062))) (q (q (w 0x140c29284fd0712 0x1ea43e18507071a 0x136c0fd82890b22 0x812037c1f3029e) (w 0x1c542e080af84a2 0x6a440787a900de 0x4560a781fb0da2 0x12442dd83310819)) (q (w 0x45e3b3829d0b62 0x220c02683c505b5 0xcb421f416b9132 0x203c0b5811707d6) (w 0x1c5405781150b82 0x1ea4144841500de 0x7cc0a784db043a 0xc6c511406f83f6)))))) (q (q (q (q (q (w 0x240088368815f 0x141c2cc41158026 0x75c0e7406f80de 0x53e21981ce822f) (w 0x9da037c03900dd 0x47e1d4827d023e 0x3cc36484310d99 0x1bc408416b87be)) (q (w 0x1454006880682db 0x14640fd816d00de 0x1be13a8158801b 0x5660798a2f09c5) (w 0x5f20b6c2690551 0x29920bbc3590c26 0x20520bec52b03be 0x171412d41cb835e))) (q (q (w 0x7b4282863083af 0x7a60f481ce83bf 0x81613481fd0119 0x16c210bc1e30629) (w 0x215c38c4205840a 0x1260c08048843b 0xd020c0c64d039d 0x172c102421f8726)) (q (w 0xb2a10ec21d0e0a 0xd2a131c5b1103a 0x134c27d819d0b6e 0xd541ae89ed02ce) (w 0x8140f382570d3a 0x166410e81110b5e 0x15e42d8421d908e 0x185c043840284fb)))) (q (q (q (w 0x1ccc2dd8847043a 0x81441d827d04c6 0x146a10ec71901a6 0x166438c821d0fc6) (w 0x2544396840e843b 0x1b6400a427d81ae 0x27409640158afe 0x220c34f409d8256)) (q (w 0x96612c81ce8573 0xa020afc16102bd 0xd8c41241618082 0x40404888d28503) (w 0xa4c0e742c78656 0x76e0ed81ce8527 0x73a0f5c1eb039d 0x7740e741e783ce))) (q (q (w 0xb4e2a581ce83bb 0x73a16fc54f039d 0x92c14b43158a9a 0x1ae125806a852f) (w 0x73a147c28f039d 0x95c0e7425384a6 0xc66125855284af 0x73a145c28b039d)) (q (w 0x18c0e7425584aa 0x19603281ce80c7 0x73a195c87f039d 0x278c0e743418bd6) (w 0xd2e4d381ce868f 0x73a1acc95f039d 0x1a3c0e743638c9e 0xe161c281ce872b))))) (q (q (q (q (w 0x73a1cec785039d 0x92c00243ad8aa2 0xf5e1258868800b 0x73a1eec847039d) (w 0x92c0f744038d56 0x102621381ce83df 0x73a038c24b00e1 0xf6c0e740fd81fa)) (q (w 0xc0e18181ce87b7 0x73a206c501039d 0x10640e744158c92 0x92e12582668833) (w 0x73a000c001039d 0x1db4125417d82fa 0x16c440e85af0596 0x99e1b184ec839f))) (q (q (w 0xf42165c461081d 0xb5416d82b503ce 0x1b942d6436387ba 0x10641d343d18e2e) (w 0x106601c87a4881f 0x2de1b980b71261 0xb6c0f38a070d05 0xd7220dc443073a)) (q (w 0x98c2d7818b04ae 0xec4548844109ea 0xb6c0f382d5056a 0xd8a213c41b073a) (w 0x16bc12b83638c96 0xec4548844104c6 0xad416d81e7073a 0x106a12bc41b05aa)))) (q (q (q (w 0x5fc0ab426386c6 0xb6c13182550682 0x620d82570002 0x19842988a190cf5) (w 0x2a4433f84410002 0x1a7c34584270d3a 0xb5415a839d04ae 0x1eb2000c2db03ce)) (q (w 0x1cba12ac4430c8a 0x31c3c187f50a62 0x166428e81a300a6 0x1f8c28e40c78216) (w 0x110404780c70b32 0x9541ee8a910002 0x17041e840c791c6 0x31e50c80c68347))) (q (q (w 0x23c220821d0345 0x9541ee80c71522 0xe9c2b440c78002 0x4063825507ba) (w 0x68c090859a8347 0x16c2000c001018e 0x16fc3d580c7879e 0x25a090c5c70b8a)) (q (w 0x12d438840978b16 0x71407841a38fda 0x3c605c89a90066 0x139201dc03b046d) (w 0x15141b884811472 0x8de1d982c8843b 0x70c2a383210871 0x95e322872e84ab)))))))) (q (q (q (q (q (q (q (w 0x60c199828b06a9 0x95c1e642638776 0xa2e2d282fc84af 0x20d2164c3b5144d) (w 0x148402a824701ee 0xbf60cc83a685ab 0xc620bec28f02f9 0xacc43343338782)) (q (w 0x8e6039823886c7 0x116406b88bb04f9 0x9fc101427d86fa 0x4dc03883528407) (w 0x170402941378286 0x2042029ca5f1022 0x1c62029c0530882 0x14e40880531272))) (q (q (w 0x95a0a1c1fd0819 0xd409341fd8326 0x49e1288349006b 0x4ca029c3d900a5) (w 0x4ce18f8483017a 0xb520e6c1cd04ad 0xfb418b427f889a 0x1f61be807d018a)) (q (w 0x88a062c3810db9 0x34412b42d583f6 0x50c0b685b081a3 0x2b401a812c8287) (w 0x63412b40359286 0x6361bf862482db 0x14d42a185af0e8d 0xc8c3da83ca862f)))) (q (q (q (w 0x1d1a191c8611132 0x4191844502a6 0x2b420086b68647 0x13e40448095026e) (w 0x1c8c325819306ae 0x1bfc1ef8a7704ae 0x17040d981b90e7a 0x418b830d0b46)) (q (w 0x166c21583230e76 0x164c02980d30f2a 0x34e13487388113 0x34c0e781110e71) (w 0x2243a3881d0b62 0x226191800100a6 0x22604480390e69 0x2732069c0dd04ad))) (q (q (w 0x29ac3a040dd800e 0x16e402941118e8e 0x64e2dd8052826f 0x1d9a037c14500dd) (w 0x70420541b3874a 0x8ec01341b9870e 0x1382013c2f314aa 0x41a0e7c4c90a76)) (q (w 0x41e0b2811b067a 0xbd412081350319 0x14643ed411b85e6 0x1d1c1138804826b) (w 0x1eaa0b2c5190a26 0x218c029418d8072 0x8ee18e8974844f 0x6e2120c52500a5))))) (q (q (q (q (w 0x9620dcc2910a92 0x9a6195828f1242 0x79c0f0801f0046 0x8e0378256803f) (w 0x1e52037c49104ad 0xb440ae41e1861a 0x11e0d580470142 0x6ca0aec5151005)) (q (w 0x88431c4125824a 0x2e407984310d62 0xe420f3c29d001a 0x10941dc86330c52) (w 0xc14390885100ba 0xf1202ec283053e 0x1c42110c90f1106 0x8840ae42918a2a))) (q (q (w 0x13420aec30f0f2a 0xf7c02d823f047a 0x93c1268591054a 0x3dc0da877f0fe2) (w 0x1a6416b80990f36 0xd1c37987c3009a 0x1e541c681df13ee 0x200c13e87e50442)) (q (w 0x13bc1bc83188133 0x18ac04c81d90bf6 0x120c2d586c10d96 0x1f9414185430b46) (w 0x88413e83470f2a 0x5742d480530a0e 0x200c1c681df13ee 0x4b204cca9f0a2a)))) (q (q (q (w 0x95a07bc051032e 0x94407b415782ae 0x57617e805281ef 0x16a42e0840f1529) (w 0x10244fb4197953e 0x65c4074221870a 0x2662868098832f 0x1fb211ec5c11009)) (q (w 0x16543d2842f056e 0x5a440c86b50b8e 0x95a11fc7630b16 0x1f8428c823f08ba) (w 0x2254029423f80a6 0x75605981d4849b 0x14a137c26f00a5 0x112436b427d8b6e))) (q (q (w 0xb12017c02f0062 0xc628882e11216 0xefc01881af023d 0x242c19f831907ae) (w 0xb841be85070432 0x11a402340318a22 0xb12023c1ab07ee 0xcd42c280471212)) (q (w 0xe342ce803107d6 0x14a018c51106fa 0x244175404790ae 0x1032048c2af0e26) (w 0x9943e6411f893e 0x118408641ab842a 0x5600a807c821b 0x1f608489c70151)))))) (q (q (q (q (q (w 0x85a054c1c10579 0x411041098a56 0x77e1c681de842f 0x99a0d2c2ab0349) (w 0xd7c1ea4221822e 0x79e2c881e684cf 0x29da155c4310791 0x1c0a842b78862)) (q (w 0x5ae2c8816a82a3 0x59204bc437012d 0x112c0ca41658a1e 0xa60288028832b) (w 0x352016c02d02f5 0x71404140518be6 0x3562c881588107 0x14a013c30b004d))) (q (q (w 0xcc40294159866e 0xaf619c805282f7 0x95a029c33b00a5 0x33c12b413b8276) (w 0x62e0c58256819f 0x95a0c7c18f04ad 0x19412b40cd819a 0x5fe0bf825680cb)) (q (w 0x95a13ac27504ad 0x55412b42098412 0x5060a2814082ab 0x38a073c14501cd) (w 0x5140ce40e3828a 0x9f413d8192828b 0x1b2212bc0cb033b 0x3940164227844e)))) (q (q (q (w 0xf1a072c3110d52 0x24f4178839301de 0x19dc339882d0fa6 0x1c31686350c66) (w 0x10c405c81c50a2a 0x12c066812c81df 0x11cc12a81cc8097 0x3440e6841284ab)) (q (w 0xb46132889284f7 0x290a117c1c5045d 0x1d0a16bc1c511e2 0x4843d442f184ae) (w 0x1940aa42f384ae 0x5560c5835c80cb 0x1fc43ca80df0365 0x135c42c40df8fca))) (q (q (w 0x7860f0880e85eb 0xaf602982bd00f1 0x266217ec1fd06b9 0x1e02185c81f0d1a) (w 0xa7c14e879705ee 0xafc09d82fa853f 0xbbc0ef869e8277 0x8c418c828e85df)) (q (w 0x78c0848405031a 0x18640d04231871a 0x22cc172865304d6 0x233c31b864106ee) (w 0x5ac25781510cfa 0x54605c83df01e6 0xaac1db889101f6 0x16241c683df0172))))) (q (q (q (q (w 0xf5c201416b886e 0x1f9c170837d02ca 0x12414f878102d6 0x8c43b480390f56) (w 0x171428c87470e2e 0xe34283813d0fe6 0x5ae2878513100a 0x8d451281d30d3d)) (q (w 0x33440c825c8343 0x81c224869f0c76 0x2b407481a103e6 0x6641a4828d013a) (w 0x843c0825102fa 0x31413f402180aa 0x3160108a98813b 0x143c2e285070ed2))) (q (q (w 0x144c40285190e8e 0x157410382ee819b 0x144c402850f019a 0xd1a066c5190e8e) (w 0x101434f82b50632 0x141c0f1810903be 0x81c2898805071a 0x14643a380cd02d6)) (q (w 0xedc2b741098a1e 0x1f9c2f483df124a 0x6404088b7008a 0x18e44598113036a) (w 0x20a440c829d100a 0x112431f86090c76 0x7340b2408181e6 0x171405980b90fce)))) (q (q (q (w 0x4243b480cd0e2e 0x162c21b808082cb 0x167411682e68103 0xfc40c4836a82fb) (w 0x96c1c784210343 0x1da40b280810fe6 0x81c10687810212 0x33438b816b03e6)) (q (w 0x20141c687470b8a 0x141c289850f0a32 0x1da43db8796819b 0x7c41728449054a) (w 0x3a4084c8330d66 0x7cc0be852f0fce 0x81c0d0838f0b16 0x1e0404e8717071a))) (q (q (w 0x201406681d7041a 0x1c5c2c5810882cb 0x1f9c2e281ae8213 0x33438b80f30212) (w 0x1fc106878103e6 0x1eac0c5812a80ff 0x1da43f385c9030a 0x7c422480e9018a)) (q (w 0x1da421785950d66 0x5402a82ef0fce 0x81c0f9852b019a 0x1fc10687810b16) (w 0x5c0568080818b 0x8b41d484610ed2 0xdf4482817d03c6 0x3cc08487e70b3a))))))) (q (q (q (q (q (q (w 0x1fcc03f80c50e2e 0x81c106878102ca 0x1d1c29580cd03e6 0x1e5a00bc805071a) (w 0xc9418d83050276 0xa7c3c080970dce 0x1da401c87ab0092 0x100c0da81e30d3e)) (q (w 0x16741be8243120a 0x1fe21b838d0a56 0x1acc33b80fb095d 0x1243c080f30b2a) (w 0x10dc03f87e7031a 0x1fcc2c480cd0e2e 0xe343a3852b027a 0x1714010818c8093))) (q (q (w 0x5c024855d0ed2 0x5e3a388050a56 0x4da010c15906b5 0x90414b40498482) (w 0x101203fc13706b6 0x1bc15440818632 0xaa2062c5b1103a 0x16bc07dc81d0496)) (q (w 0xaf2095c0010213 0x4ac11e413b852a 0x66c50e412b8882 0x5962df8802827b) (w 0xa4c15e416b8256 0x4720c2c35d02fb 0xeec0bf818f0682 0x2460ac8090823b)))) (q (q (q (w 0x8e20c6c0470ef5 0x66409341d788b2 0x4ac2e28802824f 0x5ac08488048257) (w 0x201409581428213 0x27d2084c10902d6 0x9343ca412b8556 0x4243b180c5060e)) (q (w 0x81e15e819282d7 0x5ae0b585c50285 0x1d8c0b58305112d 0x288c3f6416b8212) (w 0x200c4968143018a 0xb7c15487890fc2 0x98c3bd829d0b5e 0x8fa106c1090ec6))) (q (q (w 0x98c3bd820d0b8a 0xaa43c4816b0e82 0x83608485af05be 0x1d8c0d183990e6d) (w 0x1e4c074818d0212 0x11ac21d81910c0a 0x16c40a180c508e6 0x2943f0816b1006)) (q (w 0x16bc16f82a90f12 0x4243b1820d0e22 0x18dc415818c8323 0x64428c88330d76) (w 0x1f841068711014a 0x1c16f82a90f12 0x1d042d781090ec6 0x5641ab419182d6))))) (q (q (q (q (w 0x8b649c8802841b 0x17140848647047d 0x8342e281988463 0x8b40b582310ef6) (w 0x1104401420d8e82 0x26140fd86de845b 0x1d0438881a30172 0x8d60848763053a)) (q (w 0x18cc2f082d50eb9 0x9c4084876303aa 0x1c444bb82350fc2 0x1d0414181090ec6) (w 0x1b7c0d187e083ab 0x4243b185090eba 0x200c106816b03aa 0x1720eac22d0322))) (q (q (w 0x4043f6879107be 0xd4411181f31432 0x19cc2f087b308ea 0x245c31a86330c12) (w 0x1d8c3de86ef0172 0x141c2cd842b0212 0x115c3f0405d8b32 0x7543bd859b00ba)) (q (w 0x16bc29a8803045a 0x1c440c8897702d6 0x1d040848763041a 0x1740b5823080bb) (w 0x9bc02ec18d0e82 0x94c0ee813e8203 0x3a41cc40fd81fa 0xb7435e81a30076)))) (q (q (q (w 0x1dea01dc1090ec6 0x1e44183803b0686 0x11ac039808b01fa 0x16c43f080a5028a) (w 0x59c3c48143018a 0xd641ae82a9064a 0x4243b1828f05be 0x174401878d0b5e)) (q (w 0x2e4095403b8202 0x16bc07d803a80bb 0x16bc07d81428077 0xee20c803b0b8a) (w 0xe5a039c3bf0751 0x7f40c240a58b4e 0x73414d40c58326 0x5f41ab40fb8362))) (q (q (w 0x8f207ec18b06ba 0x5ec1ab41018076 0x81a095c1fd0213 0x106402b813f8182) (w 0x40401d880502ca 0x16fc12b8a9e8077 0x50e011829a8203 0x1eaa0a2c1011531)) (q (w 0x81438b41018202 0x1b4042827282cb 0x10e2f486a10086 0x174423c80b107c1) (w 0x272c00d80430726 0x185411583e709ce 0x1ae43118829113a 0x165429c86bb0d6a)))))) (q (q (q (q (q (w 0x70c28b8589085e 0x26401d401b8a82 0x216063810080db 0x21204cc5c701b5) (w 0x85c38a40858072 0x56c11740c78002 0x96c09f40db8a2a 0x4fe08e87808203)) (q (w 0x1cea062c0c50109 0xd452985ab07f2 0x1a3434386370d8e 0x13842d186890d26) (w 0x4ac26385090f2a 0x1c04281fd083a 0x6cc18e829d0392 0xd602b803b0a8e))) (q (q (w 0x20b41c983e70085 0x11dc2fb83730d4a 0x1b6c16b830b0c66 0x25d4148822f0506) (w 0xd437f87070e16 0xec0e4831d0a8e 0x107201ac1b3053a 0xd43a381650db6)) (q (w 0x39201ac0c50076 0x272c0b081f907f6 0x7dc1a88a4907ea 0x151c18e81c90a2a) (w 0x18d4304862d03e2 0x212c319882d0bc2 0x142072c0b9053a 0x1cf20adc1cf02be)))) (q (q (q (w 0x39408886df044e 0x18b40f88085069a 0x212c319882d0b02 0x3142a381c9053a) (w 0x67c2aa40e58076 0x14741fa81610d4e 0x5e428a828306a2 0x20b430a80e50e76)) (q (w 0x151c42586330bc2 0xec06281c9063a 0xd60d98035053a 0x7f401a80570285) (w 0xe4c0214035810a 0x8bc0e785f708ee 0x72428a828300d2 0xa7418e854702f2))) (q (q (w 0x8ec3198615105a 0x2e40ad40438f86 0x10c0f38431046e 0x20b408087f107be) (w 0x18d431981f10ce6 0x1f9411d831d0c5a 0x72401a8745101e 0x314042803b0366)) (q (w 0x10e0678126806b 0x19cc06a8051082d 0x1a4433b81a50516 0x10c41ef85910d12) (w 0x10e433c4051854a 0x1a621883ff01aa 0x181c1cb85e102c1 0x1a435b802d08ee))))) (q (q (q (q (w 0x73c27389cb06e2 0x2ac193832900a2 0x9343ca81e10b46 0x1f0c1a685150db6) (w 0x203c2a381c30de6 0x1fc421883df01e6 0x10c38a8101011e 0xec01a84410e8a)) (q (w 0x1472016c0c5010a 0x4ac2cf87950ede 0x314042803b00ae 0xc4c01440358366) (w 0x9b41a7807900ea 0xbac17480f901ea 0x404128804b0c5e 0x2140ac81fd0042))) (q (q (w 0x223c1b980ee8043 0x20b436387f1043a 0x18cc40f81010ce6 0x1c5417c89170c6a) (w 0x1dfc18e85470042 0x1f0c379880f0fca 0x6cc0e480350e8a 0xb406280850076)) (q (w 0xb0c04883008043 0x86042802d0042 0xa604281fd01f6 0x9ec13b839b006d) (w 0x7340fe81c101a2 0xa841ba82d6805b 0xee402f85f10cae 0x189c020803f049e)))) (q (q (q (w 0xa0c524830b0bee 0x151c18e81c90a2a 0x1bcc407802d0e2a 0x6cc01487450f86) (w 0xfdc06280850076 0xac03540298042 0x104c11981d105b2 0x55c0d78277141e)) (q (w 0x840e6802901a6 0x8604281fd018a 0x71428a853d0265 0xae02387808053) (w 0x6ca016c6df0e79 0xa63a2803b0052 0x5dc2e980b10295 0x69419483a1064e))) (q (q (w 0x83c02680f6806b 0x1dfc15787130c1a 0xdc40138325006a 0x16405d81cf09ce) (w 0x183c315866f0d1a 0x1b0436586c70c86 0x1e542d185ab05da 0x664036894f0212)) (q (w 0x1c540e185470642 0x2141a6803b018e 0x9e24186f30f86 0x1f9415b81010fe1) (w 0x1e5454b85a3061e 0xa40138085049a 0x11043a2880f0fca 0x41c14d40278042))))))))) (q (q (q (q (q (q (q (w 0x6ec013402987d2 0x1c540cc80da806b 0x1d1401d831f010a 0x85413286d0806f) (w 0x65a014c2610052 0x80c333403f806a 0xdec30d826708a2 0x20b452189cb135e)) (q (w 0x11ec24286330bc2 0xc7c0598979059e 0x14543e181b311de 0x10649e87450076) (w 0xde01d8547006d 0x954273836f0151 0x10e2a381c3113a 0x7ec025c2bd00fd))) (q (q (w 0x187c141822503ae 0x1b4096803d0086 0x70c01b81b301ae 0x2140cc803b0e8a) (w 0x2144da87150382 0xd440780270042 0x16f43644037807e 0x9da021c32502f6)) (q (w 0x66c119863b04aa 0x64c0d782bd0086 0xb7401487f10a2a 0x1d14042803b0216) (w 0x18cc41680408053 0x1d141fb81b3024a 0xdc014803b0a8e 0x84013880f007e)))) (q (q (q (w 0x98407f4041806a 0x10c03881048087 0xf8c4fc835b000a 0x1c4c10782110bfe) (w 0xabc042815905d6 0x15b41d589ba800b 0x196c2e982ad0136 0xcbc02d8149028e)) (q (w 0x18ac1418423049e 0x11ec2428695036e 0xbb434486930d1a 0x1426382850a1a) (w 0x1e540f980e90b46 0xabc163871305d6 0xa43bf81590082 0x151c19080370216))) (q (q (w 0x1bcc407803f0386 0x9c01a87450f86 0x16042803b0042 0x5740b240218b7e) (w 0xa60d5829a804f 0x8401340358382 0x8c03b4027810a 0xef42564037810a)) (q (w 0x94403b87f307fa 0x1f1c37b87e70036 0xa0c0b280370332 0x1d1c01d80270db6) (w 0xd404280050042 0x840b280850332 0x6c010802a8037 0x10ac060401b810a))))) (q (q (q (q (w 0x3a41f487e6804f 0xe7c17181c7016e 0x1fcc0f88829113a 0x165404b86b30d6a) (w 0x1e5c03d8027054a 0x1f1c192817b057a 0x1e040c9858b0a2e 0x843a3803b010a)) (q (w 0x214023801b000a 0x64c09e82bc800b 0x197a002c085000a 0x6e1ab8355030e) (w 0xb4404f814108e1 0x1f92010c26507d6 0x1fc40d9877f00ba 0xd740a98292804f))) (q (q (w 0x21400282bd0336 0x1400d8136800b 0x172c1788005810a 0x412f401b800a) (w 0x16bc15185b08057 0xde1f78808806b 0xfe48486ad06d9 0x552020c32d0251)) (q (w 0x10e0c583570276 0x203c3f288770081 0xb342e080ad017a 0x29fc14e86930c6e) (w 0x10c02a81c90636 0x113c00188850efe 0x1400d88850216 0x142e2803b0432)))) (q (q (q (w 0x10649c877e8007 0x102021c9390e89 0x171402186db008e 0xc00d80050076) (w 0x1362e280048007 0xb12028c0890e89 0x1dbc3ca40578b8a 0xec00d81b3049a)) (q (w 0x63c15e4059809a 0xb1202dc35506ba 0x9202fc05111c6 0x54c02f80910db6) (w 0xec002801b00b2 0x1b9422b808e804b 0x170438b880f0b36 0xc02c8153004a))) (q (q (w 0xe00285c5000a 0x203a012c5c10009 0xe00181530196 0x16640786e50e2d) (w 0x171400285c10005 0xa3c02d4003800a 0x1d1a01ac03500bf 0x6c001803500be)) (q (w 0xc07e801a806b 0x23407885ec80bf 0x16c4037811d082a 0x6c02f85af103a) (w 0x87a034c03b0006 0x248c3eb87b308ea 0x1824339882d0f2a 0x18d4319824d03e2)))))) (q (q (q (q (q (w 0x71400389430c5a 0x10ec0d986f30f86 0xbe44da85150e2a 0x1d2a035c1b30fca) (w 0x2450b836b032a 0x2342f683950022 0xb7c2d8806f082a 0x17c03585af023a)) (q (w 0x6c002803b00d2 0x1fca02fc1b30006 0x1c5c0788a170dbe 0x203c3f3813f01fa) (w 0xec0d9803500be 0x1714001801b000a 0x9bc0214035800a 0x2ec04140438036))) (q (q (w 0x7c433985e1105a 0x18b431a86330066 0x2f428689431352 0xc13180408067) (w 0x11fc019405f8036 0x1ae49c87e480d3 0x1401d805f00d2 0x29202fc0430216)) (q (w 0x7fc030811b02e2 0x7d40fc80e9060e 0x1aa43ca807b03e6 0xc940bd82bd092a) (w 0x64c14e847f017a 0x32405d853f135e 0x178c339882d005e 0x18d431981f10c86)))) (q (q (q (w 0x71413189430c5a 0x10428a847f017a 0x10c02f806b04c6 0xd4002803b0366) (w 0x142e2801b0006 0xe8c38d86d0805f 0xdbc290838f006e 0x44c203803d01d2)) (q (w 0x18d430286730232 0x10ec0ba88b30ae2 0x179c022404188fe 0x3b418385cd12aa) (w 0xaf4374879500f6 0x2fc0ba832502f6 0x64c14e847f0876 0x1c540138041037a))) (q (q (w 0x6cc52e87c30de6 0x1063c6877f08fe 0x1cc437f805d0059 0x11fc0d980410e8a) (w 0x1cec3c687e4805b 0xb60ce8047005a 0x11d44d782870591 0x20b40b789d10c22)) (q (w 0x181430f83710ce6 0x3ac05f86350c66 0x145414e89430ae2 0x1bcc38a877f0876) (w 0x10623f81c50f86 0xa641b884c90235 0x340fa82d709c2 0x71400384951246))))) (q (q (q (q (w 0x1b7c3bb400d860e 0x190c4168581001a 0x58c316863303e2 0x1e541b283070716) (w 0x14d40c9832502f6 0xc00280410b5e 0x67401d81c514ba 0x3600d80470036)) (q (w 0x178c16b801d073d 0x18b431a830703e2 0xa744a1879500f6 0x1dd4192817b057a) (w 0x16c423980470326 0x5d42d785150a6a 0xb4006870b0f62 0xec0d9800714ba))) (q (q (w 0xbc00d8035000a 0xcc3c0400d809a 0x22143a3841d008e 0x1714085847f101e) (w 0x1643f3401d8ed2 0x343f3801d009a 0x6c002803b006a 0x762e2825e801b)) (q (w 0x209a016c005106e 0x44004836708c2 0x743c4811f0026 0x24008802d01c2) (w 0x14138811f0f12 0x2a4440740098006 0x26026800d0012 0xd2c487801f13ed)))) (q (q (q (w 0x1714000805103b6 0x36001801b000a 0x44c3f880e9006d 0x2d421d81750e92) (w 0x20a434282808023 0x44301860503e2 0x64c19282bd00f6 0xf6c28a843b033a)) (q (w 0x1b4406383d30efe 0x4002803b0056 0xc40e80910b5e 0x36026800d0036) (w 0xaf4043808b04d1 0xa3c1ac835d02f6 0xaf41ab401183b6 0x42e2880e8037))) (q (q (w 0x10241ee82b88003 0x340008004803b 0x16a000c0030012 0xd52001c0530682) (w 0xc1ab817f0682 0x601280008007 0x162d8806f054d 0x13a004c4db0001)) (q (w 0x16fc0d980010b82 0x1da42e2804e801b 0x36006880f0002 0x7e000838d09e1) (w 0x2012c37d0001 0x78c000402b86f2 0xbe2798000805b 0x2019c4ed0001))))))) (q (q (q (q (q (q (w 0x13a4000403589d6 0x10618a80008077 0x2021c00906ed 0x7b4000404583b2) (w 0x13e0f28000809b 0x2028c1d30001 0x19b4000405989de 0x176506800080b7)) (q (w 0x202fc8e90001 0x242c00040618dda 0x1ae44c800080d3 0x2036c0090511) (w 0xf1400040718706 0x1e61d6800080eb 0x203dc72d0001 0x804000407f8df2))) (q (q (w 0x2162af80008107 0x2043c7c90001 0x141400040898b3a 0x23637a80008117) (w 0x2047c7dd0001 0x9e40004091871a 0x26e40d8000812f 0x204fc1a90001)) (q (w 0x53c00040a58312 0x2b619a80008153 0x2058c2e10001 0xaec00040b38272) (w 0x2de0ef8000816b 0x205cc1cb0001 0x88400040bb822e 0x3060c08000817f)))) (q (q (q (w 0x2062c3030001 0x7a400040c7867e 0x3461698000819f 0x2069c0d90001) (w 0xd8c00040d583d6 0x5600a800081b3 0x2018c0310001 0x6e400040db9512)) (q (w 0x206040800081c3 0x5a072c00902a1 0x27400040098012 0x60d08000802f) (w 0xd2006c0cb0019 0x84c1b4807900e2 0x35405d80d30122 0x1e604580ad006b))) (q (q (w 0x12a04ec0890b82 0x7340fe82770466 0xf5c05c404b835e 0x13c290846100be) (w 0xc62027c09100a2 0x2c404581af00e6 0xa0c115803d004a 0x178402787450062)) (q (w 0x16fc3bf89470c66 0x170404e800d036a 0xf62d480318112 0xc6c3f984370269) (w 0x864109804b071e 0x22c04480790012 0x1eac3c0829d0122 0x12e01e87170072))))) (q (q (q (q (w 0x12a027c24d0f2d 0x12e0d6800d0b8a 0xf4025825f101d 0x32c01c82f3008e) (w 0xf6048874e8073 0xec2025c2650535 0xfac20f80b511fa 0x17e02087cc80a3)) (q (w 0x2ec01d810d0d3d 0x17c062801f006a 0x171c3d581990096 0x2442df85c50382) (w 0x1e616280738072 0x2ec01d82c10595 0x31c062801f006a 0x70404881990096))) (q (q (w 0x203c03c8a9f0072 0x934090403580e6 0xee12682f3029a 0xe40cc813d0035) (w 0x7042df80288037 0x24a014c0390332 0x8ec2d1881f0d8e 0x1d143ca81e10a86)) (q (w 0x6c014880f0efe 0xe40e080350332 0x3602b803b001a 0x2a4a00dc20b0135) (w 0x36023800d0062 0x36006809905e5 0x69c0f740298182 0x9422c8089013e)))) (q (q (q (w 0x96014800d0072 0xa627e82f50079 0x5601c80150049 0xec2012c0910051) (w 0x27b405980d901b6 0x35c04883eb091a 0x1c0c00f40298072 0x104401f83ed00f6)) (q (w 0xe4014807101ae 0x2304010816c803f 0x704070804b00a2 0x3401c80910b8a) (w 0x34196801e8043 0x116a006c0150042 0x3601c800d0a3a 0x22c1c782130119))) (q (q (w 0xb404b40158122 0x1841b38082803f 0x226c02e802d056a 0x2ca010c52100b6) (w 0x90400d4029857e 0x2610c80088037 0x17c009802b005d 0x7cc22480e9006e)) (q (w 0x22c04380850176 0x1f402981928057 0x28405180b2805f 0x154017812301ce) (w 0x3404880a5002e 0x1200dc01b0306 0x6e00d8005849a 0xcc017c33300b1)))))) (q (q (q (q (q (w 0x1a7a018c08b0122 0xba019c2db009a 0x2440438015008a 0xa434c402f8116) (w 0x24405282470002 0xa61f780b28003 0x6d41b7847d0599 0xd62908097011e)) (q (w 0x15c2e2879d0b69 0x1a403785b08073 0xe62e280570072 0x1c54005801b0f51) (w 0x1fc401383df085a 0x6cc02b877f0002 0x17143f2803908fe 0xd140644001801a))) (q (q (w 0x5404687f1036a 0x343f28039017a 0x17140d9877f0002 0x21c1f782f48017) (w 0x34405787f100da 0xe4000800b00d2 0xa7402b800d0fca 0x62e2877f0366)) (q (w 0x171402b800505fd 0xe3c1f78024800b 0x5c38a400b8116 0x1f94216843b0fe2) (w 0x29c34c4015801a 0x29401b8029048e 0xd403480df0122 0x1dfc14e8057002a)))) (q (q (q (w 0x343f280bd08fe 0x43ca8005060e 0x4a00ac5c50366 0x5406f80870016) (w 0x3404f8001000a 0x1a62000c5c500ae 0x11ac4f680d9016e 0x2442d785b100d2)) (q (w 0x602b80010b8a 0x8a002c5bf0011 0xc2438b80770b7e 0x1d1c066829d037e) (w 0x342df87e70f02 0x1406e80010006 0x13a001c1451536 0x1fca005ca5b060e))) (q (q (w 0x1ad42ca842f0056 0x5a4316881903e2 0x1e0400687e70016 0x114a005c5bf019a) (w 0x10bc0f887f30116 0x25d409a862d0856 0x1d1c14e800b0636 0x142df87e70f02)) (q (w 0x24406e80031536 0x2040084003801a 0x24401680590782 0x452002c01f0a42) (w 0x2dc01e836713da 0x22c04880cf00b2 0x81a005c0a90082 0x2fc114827500ca))))) (q (q (q (q (w 0x7f4048800b0566 0x38c1ce40118116 0x3405b800b001e 0xc00480108017) (w 0x7400585bf0002 0x2a642df80030012 0x1454c40098b7e 0x1fcc1c4810e800b)) (q (w 0x22c018802f0426 0x1acc33b843d0122 0x1e042c580cd1066 0x16002800d0fce) (w 0x220c03580c30065 0x16fc00480050e2e 0x4c41f940038006 0x64c15e819b0466))) (q (q (w 0x4001809f049a 0x263818172800b 0xf2002c0050241 0x2408a80130116) (w 0xc002802107ca 0x82436840038002 0x18e400c8042800b 0x19640f986510d62)) (q (w 0x3941c4836109fa 0x3cc1558481124a 0x1fc401383df0862 0xa7400387e50122) (w 0x3417c87150efe 0x40404580030366 0x91436840078002 0x40018193057a)))) (q (q (q (w 0x81a004c0010562 0x4003800b8436 0xbf2003c003101e 0x64c15882bd012a) (w 0x22007c1fd04ea 0x14000800f03fa 0x160018001001e 0x204031834104b1)) (q (w 0x36427f824906d2 0x2ac3f883ef0852 0xaf43ca8103061e 0x904192817b00a6) (w 0x27b413e819300ea 0x343f28091075e 0x1c3bf8715101e 0x1e00280030002))) (q (w 0x66c1f182bd0091 0x1fa004c0010012 0x1c00484ad0786 0x2a002c00d000a) (w 0x203c54f80050002 0x400180670006 0x4bc09080470003 0xce80cb0002))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h56 h58 h63 h64 h92 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4153,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z940,(R Z2140 u58 58),Z3410⟩,⟨(R u7 Z339 7),Z1194,Z2346,Z3752⟩,⟨Z538,Z1501,(R Z2641 u123 123),Z3943⟩,⟨Z788,(R u100 Z1754 100),(R u121 Z2943 121),Z4048⟩⟩,⟨⟨(R u65 Z64 65),Z986,(R (R Z2217 u111 111) u123 123),Z3512⟩,⟨(R u65 Z421 65),(R u57 Z1244 57),Z2374,Z3820⟩,⟨Z585,Z1520,(R u100 Z2681 100),Z3965⟩,⟨(R u1 Z814 1),(R u100 Z1866 100),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4071⟩⟩,⟨⟨Z158,(R Z1046 u5 5),Z2252,Z3579⟩,⟨Z467,Z1282,(R (R Z2486 u111 111) u128 128),Z3873⟩,⟨(R Z646 u69 69),Z1592,(R u56 Z2766 56),Z3993⟩,⟨Z876,(R u101 Z1937 101),(R u64 (R u56 Z3278 56) 64),Z4093⟩⟩,⟨⟨(R Z270 u5 5),Z1129,Z2268,Z3663⟩,⟨Z487,(R Z1363 u28 28),(R Z2563 u58 58),Z3919⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2855 u117 117) u120 120),Z4027⟩,⟨Z904,(R u57 Z2070 57),Z3335,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4159,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,Z2156,Z3437⟩,⟨(R u71 Z363 71),Z1209,Z2358,Z3775⟩,⟨Z545,Z1507,(R u56 Z2648 56),Z3947⟩,⟨Z795,Z1765,(R u57 Z3002 57),Z4055⟩⟩,⟨⟨(R u65 Z70 65),(R Z995 u28 28),(R (R Z2222 u111 111) u123 123),Z3531⟩,⟨(R u65 Z428 65),(R u57 Z1251 57),Z2378,Z3830⟩,⟨(R Z596 u92 92),Z1565,Z2688,Z3975⟩,⟨(R u65 Z843 65),(R u100 Z1870 100),Z3158,Z4076⟩⟩,⟨⟨Z181,(R (R Z1075 u69 69) u117 117),Z2256,Z3613⟩,⟨Z473,(R (R Z1311 u28 28) u58 58),(R u57 Z2493 57),Z3877⟩,⟨Z670,Z1598,Z2796,(R Z3998 u63 63)⟩,⟨Z882,(R u37 (R u7 Z1962 7) 37),(R u64 Z3283 64),Z4100⟩⟩,⟨⟨Z293,(R u7 Z1143 7),Z2299,Z3691⟩,⟨Z493,(R (R Z1389 u92 92) u123 123),Z2583,Z3924⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z4032⟩,⟨Z908,(R u121 Z2093 121),Z3352,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4166 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R Z2168 u122 122),Z3469⟩,⟨(R u71 Z368 71),Z1220,Z2365,Z3782⟩,⟨Z564,Z1511,(R u56 Z2654 56),Z3954⟩,⟨Z799,Z1817,(R u57 Z3015 57),Z4059⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1018 u92 92),Z2227,Z3566⟩,⟨Z447,(R u121 Z1268 121),(R Z2406 u63 63),Z3854⟩,⟨Z602,Z1583,(R u37 Z2719 37),Z3982⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4085⟩⟩,⟨⟨(R u100 Z185 100),Z1103,(R u100 Z2260 100),Z3620⟩,⟨Z479,Z1322,Z2511,Z3898⟩,⟨(R Z699 u94 94),Z1640,(R (R Z2802 u117 117) u120 120),Z4007⟩,⟨Z892,(R u101 (R u71 Z1997 71) 101),Z3319,Z4126⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1165 71),(R (R Z2325 u111 111) u125 125),Z3712⟩,⟨Z499,Z1447,(R Z2592 u122 122),Z3928⟩,⟨Z762,Z1729,(R u57 Z2923 57),Z4037⟩,⟨Z913,(R u121 Z2106 121),Z3375,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z970,Z2194,Z3498⟩,⟨Z387,(R Z1233 u120 120),Z2369,Z3789⟩,⟨(R Z572 u28 28),Z1516,(R u56 Z2665 56),(R Z3959 u63 63)⟩,⟨Z803,(R u100 Z1852 100),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4064 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1022 u92 92),Z2235,Z3572⟩,⟨Z456,(R u121 Z1276 121),Z2474,Z3862⟩,⟨Z629,Z1588,(R u56 Z2757 56),Z3989⟩,⟨Z868,(R u37 Z1914 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4089⟩⟩,⟨⟨Z261,(R Z1123 u94 94),(R u100 Z2264 100),Z3644⟩,⟨Z483,(R (R Z1339 u94 94) u122 122),(R Z2537 u117 117),Z3906⟩,⟨(R u7 Z713 7),(R (R Z1656 u94 94) u128 128),(R u56 Z2810 56),(R Z4016 u63 63)⟩,⟨Z899,Z2052,Z3327,(R Z4130 u63 63)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1174 71),Z2336,Z3718⟩,⟨Z525,(R (R Z1495 u94 94) u125 125),Z2618,Z3936⟩,⟨Z777,(R u100 Z1750 100),(R u57 Z2927 57),Z4043⟩,⟨Z922,Z2124,Z3386,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4155,(R u65 Z19 65),(R u65 Z19 65)⟩,Z943,(R Z2141 u58 58),Z3432⟩,⟨(R u7 Z340 7),(R u56 Z1195 56),Z2348,Z3756⟩,⟨Z540,Z1504,(R Z2642 u123 123),Z3944⟩,⟨Z790,Z1755,(R u121 Z2944 121),(R Z4049 u63 63)⟩⟩,⟨⟨(R u65 Z66 65),(R Z992 u28 28),(R (R Z2219 u111 111) u123 123),Z3515⟩,⟨(R u65 Z422 65),(R u57 Z1245 57),Z2375,Z3823⟩,⟨(R Z593 u92 92),Z1525,Z2682,Z3967⟩,⟨(R u1 Z830 1),(R u100 Z1867 100),(R u57 Z3112 57),Z4072⟩⟩,⟨⟨(R Z163 u36 36),Z1051,Z2253,Z3589⟩,⟨Z469,Z1288,(R Z2487 u128 128),Z3874⟩,⟨(R Z651 u69 69),Z1594,(R u56 Z2768 56),Z3994⟩,⟨Z877,(R u101 Z1939 101),(R u64 (R u56 Z3279 56) 64),Z4097⟩⟩,⟨⟨Z285,(R u7 Z1135 7),(R u100 Z2269 100),Z3665⟩,⟨Z488,(R Z1364 u28 28),(R Z2565 u58 58),Z3920⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2856 u117 117) u120 120),Z4028⟩,⟨Z905,(R u57 Z2074 57),Z3337,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R Z2164 u122 122),Z3439⟩,⟨(R u71 Z365 71),Z1210,Z2359,Z3776⟩,⟨Z546,Z1508,Z2649,Z3951⟩,⟨Z796,(R Z1787 u36 36),(R u57 Z3003 57),Z4056⟩⟩,⟨⟨(R u65 Z71 65),(R Z996 u28 28),Z2223,Z3534⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),Z2379,Z3833⟩,⟨(R Z597 u92 92),Z1580,(R u100 Z2689 100),Z3977⟩,⟨(R u65 Z845 65),(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58),Z4077⟩⟩,⟨⟨(R u100 Z182 100),Z1076,(R u100 Z2257 100),Z3614⟩,⟨Z476,(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3879⟩,⟨Z675,Z1605,Z2797,Z4001⟩,⟨Z884,(R u37 (R u7 Z1971 7) 37),(R u64 (R u56 Z3284 56) 64),(R Z4102 u63 63)⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1146 7),(R u101 Z2307 101),Z3707⟩,⟨Z494,(R (R Z1390 u92 92) u123 123),(R Z2588 u122 122),Z3925⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),(R u57 Z2920 57),(R Z4033 u63 63)⟩,⟨Z909,(R u121 Z2096 121),Z3353,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4167 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,(R Z2169 u122 122),Z3472⟩,⟨(R u71 Z369 71),Z1222,Z2366,Z3783⟩,⟨(R Z569 u28 28),Z1512,(R u56 Z2658 56),Z3955⟩,⟨Z800,(R u100 Z1845 100),Z3052,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1019,Z2229,Z3568⟩,⟨Z452,(R u121 Z1270 121),Z2435,Z3858⟩,⟨Z605,Z1584,Z2722,Z3983⟩,⟨Z859,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4086⟩⟩,⟨⟨(R u100 Z186 100),Z1109,Z2261,Z3632⟩,⟨Z480,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2516 121),Z3900⟩,⟨(R Z701 u94 94),(R (R Z1653 u92 92) u94 94),(R (R Z2803 u117 117) u120 120),Z4010⟩,⟨Z894,(R u101 (R u71 Z2000 71) 101),Z3321,Z4127⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1167 71),Z2329,Z3713⟩,⟨Z503,Z1469,(R Z2593 u122 122),Z3933⟩,⟨Z769,Z1732,(R u57 Z2924 57),Z4040⟩,⟨Z917,(R u121 Z2109 121),Z3382,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z973,Z2195,Z3500⟩,⟨Z410,Z1235,Z2370,Z3792⟩,⟨Z573,Z1517,Z2675,Z3960⟩,⟨Z804,(R u100 Z1857 100),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1025,Z2236,Z3574⟩,⟨Z458,(R u121 Z1277 121),(R (R Z2482 u111 111) u128 128),Z3864⟩,⟨Z631,Z1589,Z2760,Z3990⟩,⟨Z871,(R u101 Z1932 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4090⟩⟩,⟨⟨Z264,(R Z1126 u94 94),Z2265,Z3645⟩,⟨Z484,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2541,Z3908⟩,⟨(R u7 Z720 7),(R (R Z1657 u92 92) u128 128),(R u56 Z2813 56),Z4017⟩,⟨Z901,(R u100 Z2055 100),Z3328,(R Z4131 u63 63)⟩⟩,⟨⟨Z334,(R u71 Z1175 71),Z2339,Z3722⟩,⟨Z526,(R (R Z1496 u94 94) u125 125),Z2621,(R Z3937 u63 63)⟩,⟨Z782,(R u100 Z1751 100),(R u57 Z2928 57),Z4044⟩,⟨Z926,Z2128,Z3390,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4156,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R Z2142 u58 58),Z3433⟩,⟨(R u7 Z341 7),(R u56 Z1200 56),Z2349,Z3763⟩,⟨Z541,Z1505,(R Z2644 u123 123),Z3945⟩,⟨Z791,Z1758,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4050⟩⟩,⟨⟨(R u65 Z67 65),Z993,(R Z2220 u123 123),Z3524⟩,⟨(R u65 Z424 65),(R u57 Z1248 57),Z2376,Z3828⟩,⟨Z594,Z1553,(R u100 Z2683 100),Z3970⟩,⟨Z833,(R u100 Z1868 100),(R u57 Z3123 57),Z4073⟩⟩,⟨⟨(R Z164 u36 36),Z1054,(R u100 Z2254 100),Z3591⟩,⟨Z470,(R Z1309 u28 28),Z2488,Z3875⟩,⟨Z652,Z1595,Z2770,Z3996⟩,⟨Z879,(R u101 Z1940 101),(R u64 (R u56 Z3281 56) 64),Z4098⟩⟩,⟨⟨Z287,(R u7 Z1137 7),(R u37 Z2278 37),Z3668⟩,⟨Z490,(R Z1365 u28 28),(R Z2566 u58 58),Z3922⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),(R u64 (R u56 Z2868 56) 64),Z4029⟩,⟨Z906,(R u57 Z2076 57),Z3339,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4161 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R Z2166 u122 122),Z3456⟩,⟨(R u71 Z366 71),Z1213,Z2361,Z3778⟩,⟨Z551,Z1509,Z2651,Z3952⟩,⟨Z797,(R Z1788 u36 36),(R u57 Z3013 57),Z4057⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z999,Z2224,Z3563⟩,⟨Z440,(R u57 Z1254 57),Z2380,Z3839⟩,⟨(R Z598 u92 92),Z1581,(R u100 Z2693 100),Z3978⟩,⟨(R u65 Z847 65),(R u101 Z1890 101),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4078 u63 63)⟩⟩,⟨⟨(R u100 Z183 100),Z1098,(R u100 Z2258 100),Z3615⟩,⟨Z477,(R Z1313 u58 58),(R u57 Z2499 57),Z3881⟩,⟨Z678,Z1606,Z2798,Z4002⟩,⟨Z885,(R u37 (R u7 Z1973 7) 37),Z3317,Z4115⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1161 71),(R u101 Z2311 101),Z3708⟩,⟨Z496,(R (R Z1391 u92 92) u123 123),(R Z2589 u122 122),Z3926⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),(R u57 Z2921 57),Z4034⟩,⟨Z910,(R u121 Z2100 121),Z3372,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z966,Z2170,Z3477⟩,⟨(R u71 Z370 71),Z1225,Z2367,Z3784⟩,⟨(R Z570 u28 28),Z1513,(R u56 Z2660 56),Z3957⟩,⟨Z801,(R u100 Z1846 100),(R (R Z3076 u28 28) u58 58),Z4062⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1020 u92 92),Z2230,Z3569⟩,⟨Z453,(R u121 Z1271 121),Z2439,Z3859⟩,⟨Z609,Z1585,Z2753,Z3984⟩,⟨Z864,(R u37 Z1906 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4087⟩⟩,⟨⟨(R u100 Z187 100),Z1114,Z2262,Z3633⟩,⟨Z481,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2523 121),Z3902⟩,⟨(R Z702 u94 94),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2806,Z4014⟩,⟨Z895,(R Z2033 u36 36),Z3322,Z4128⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1171 71),Z2330,Z3715⟩,⟨Z522,Z1470,Z2594,Z3934⟩,⟨Z771,(R Z1734 u36 36),(R u57 Z2925 57),Z4041⟩,⟨Z919,Z2112,Z3384,(R Z4146 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z974,Z2200,Z3508⟩,⟨(R u65 Z415 65),(R u57 Z1239 57),Z2371,Z3805⟩,⟨Z577,Z1518,(R u100 Z2676 100),Z3963⟩,⟨Z806,(R u100 Z1863 100),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4069⟩⟩,⟨⟨Z141,Z1028,Z2239,Z3577⟩,⟨Z459,(R u121 Z1279 121),(R (R Z2484 u111 111) u128 128),Z3866⟩,⟨Z635,Z1590,(R u56 Z2764 56),Z3991⟩,⟨Z873,(R u101 Z1933 101),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4091⟩⟩,⟨⟨Z267,(R Z1127 u94 94),(R u100 Z2266 100),Z3651⟩,⟨Z485,Z1341,Z2560,Z3910⟩,⟨(R u7 Z722 7),(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2832 u63 63),Z4018⟩,⟨Z902,Z2064,Z3331,Z4132⟩⟩,⟨⟨(R u7 Z335 7),Z1182,Z2341,Z3724⟩,⟨Z529,(R (R Z1497 u94 94) u125 125),Z2624,(R Z3938 u63 63)⟩,⟨Z783,(R u100 Z1752 100),(R (R u57 Z2929 57) u58 58),Z4045⟩,⟨Z932,Z2132,Z3401,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4157 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,(R Z2143 u58 58),Z3436⟩,⟨(R u71 Z362 71),(R u56 Z1201 56),Z2356,Z3774⟩,⟨Z544,Z1506,Z2647,Z3946⟩,⟨Z794,Z1763,(R u57 Z3001 57),Z4052⟩⟩,⟨⟨(R u65 Z69 65),(R Z994 u28 28),(R (R Z2221 u111 111) u123 123),Z3530⟩,⟨(R u65 Z427 65),(R u57 Z1250 57),Z2377,Z3829⟩,⟨(R Z595 u92 92),Z1564,(R u100 Z2687 100),Z3973⟩,⟨(R u65 Z840 65),(R u100 Z1869 100),(R u57 Z3124 57),Z4074⟩⟩,⟨⟨Z179,(R (R Z1072 u69 69) u117 117),Z2255,Z3601⟩,⟨Z472,(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3876⟩,⟨Z661,Z1597,Z2771,Z3997⟩,⟨Z880,(R u101 Z1941 101),(R u64 (R u56 Z3282 56) 64),Z4099⟩⟩,⟨⟨Z290,(R u7 Z1139 7),(R u37 Z2291 37),Z3670⟩,⟨Z491,(R Z1366 u28 28),(R Z2567 u58 58),Z3923⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2882 56),Z4031⟩,⟨Z907,(R u57 Z2080 57),Z3351,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R Z2167 u122 122),Z3458⟩,⟨(R u71 Z367 71),Z1219,Z2362,Z3780⟩,⟨Z555,Z1510,(R u56 Z2652 56),Z3953⟩,⟨Z798,(R u100 Z1799 100),(R u57 Z3014 57),Z4058⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1017 u92 92),Z2226,Z3564⟩,⟨Z444,(R u121 Z1265 121),Z2381,Z3841⟩,⟨Z599,Z1582,(R Z2695 u120 120),(R Z3979 u63 63)⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4083⟩⟩,⟨⟨Z184,Z1102,Z2259,Z3619⟩,⟨Z478,(R (R Z1314 u28 28) u58 58),(R u57 Z2503 57),Z3896⟩,⟨Z691,(R Z1627 u28 28),Z2799,Z4004⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),Z3318,Z4118⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1163 71),(R u101 Z2320 101),Z3710⟩,⟨Z497,(R (R Z1392 u92 92) u123 123),(R Z2591 u122 122),Z3927⟩,⟨Z759,Z1712,(R u57 Z2922 57),Z4035⟩,⟨Z911,(R u121 Z2102 121),Z3373,Z4142⟩⟩⟩,⟨⟨⟨Z35,Z969,Z2193,Z3495⟩,⟨Z386,(R Z1231 u120 120),Z2368,Z3786⟩,⟨(R Z571 u28 28),Z1515,Z2662,Z3958⟩,⟨Z802,(R u100 Z1849 100),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1021 u92 92),Z2233,Z3570⟩,⟨Z455,(R u121 Z1274 121),(R u64 Z2445 64),Z3861⟩,⟨Z628,Z1586,(R u56 Z2754 56),Z3986⟩,⟨Z865,(R u37 Z1910 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4088⟩⟩,⟨⟨Z188,Z1115,(R u100 Z2263 100),Z3635⟩,⟨Z482,(R (R Z1338 u92 92) u122 122),(R u121 Z2529 121),Z3905⟩,⟨(R Z704 u94 94),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u56 Z2807 56),Z4015⟩,⟨Z897,(R u100 Z2048 100),Z3325,Z4129⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1172 71),Z2335,Z3716⟩,⟨Z523,Z1484,Z2616,Z3935⟩,⟨Z776,(R Z1735 u36 36),(R u57 Z2926 57),Z4042⟩,⟨Z921,Z2117,Z3385,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z980,Z2205,Z3509⟩,⟨(R u65 Z418 65),(R u57 Z1242 57),Z2372,Z3806⟩,⟨Z583,Z1519,Z2677,Z3964⟩,⟨Z811,(R u100 Z1865 100),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4070⟩⟩,⟨⟨Z155,Z1032,Z2250,Z3578⟩,⟨Z460,(R u121 Z1280 121),(R (R Z2485 u111 111) u128 128),Z3868⟩,⟨Z644,Z1591,(R u56 Z2765 56),Z3992⟩,⟨Z875,(R u101 Z1934 101),(R u64 (R u56 Z3275 56) 64),Z4092⟩⟩,⟨⟨(R Z269 u5 5),(R Z1128 u94 94),(R u100 Z2267 100),Z3661⟩,⟨Z486,Z1352,(R Z2562 u58 58),Z3914⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2850,Z4019⟩,⟨Z903,(R u57 Z2067 57),Z3333,Z4133⟩⟩,⟨⟨(R u7 Z336 7),(R u56 Z1189 56),Z2342,Z3733⟩,⟨Z535,(R (R Z1498 u94 94) u125 125),Z2626,Z3940⟩,⟨Z787,(R u100 Z1753 100),(R u121 Z2942 121),Z4047⟩,⟨Z935,Z2135,Z3408,(R Z4152 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
