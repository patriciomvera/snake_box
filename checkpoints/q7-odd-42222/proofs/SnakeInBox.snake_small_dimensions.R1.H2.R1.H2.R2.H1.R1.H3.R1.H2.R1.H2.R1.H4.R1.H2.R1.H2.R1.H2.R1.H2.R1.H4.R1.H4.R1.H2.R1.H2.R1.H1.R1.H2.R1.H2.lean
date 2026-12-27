import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2172703 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9298167940976811344076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1286173) (lf 1024113) (lf 1286173) (lf 1286173)) (node (lf 1450033) (lf 17046929436) (lf 1450033) (lf 1450033)) (node (lf 1614019) (lf 15436873824) (lf 1614019) (lf 1614019))) (node (node (lf 84122371432581) (lf 1013431976714698912) (lf 84122371432581) (lf 84122371432581)) (node (lf 106113677893785) (lf 3522841) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685058213) (lf 14362771508) (lf 12685058213) (lf 12685058213)) (lf 1925339)) (node (node (lf 1220629) (lf 62129722662957) (lf 1220629) (lf 1220629)) (node (lf 55528894341157) (lf 3318163) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550750362) (lf 125357211287616) (lf 12550750362) (lf 12550750362)) (lf 123709085524113)) (node (node (lf 1253401) (lf 1085498367919587504) (lf 1253401) (lf 1253401)) (node (lf 1333091880732491784) (lf 2080775) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 139100906021021) (lf 1884239) (lf 139100906021021) (lf 139100906021021)) (lf 123709622493385))) (node (node (node (lf 1204359) (lf 123710025195735) (lf 1204359) (lf 1204359)) (node (lf 8117414157133615939732) (lf 925761) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106114751783085) (lf 15436415016) (lf 106114751783085) (lf 106114751783085)) (node (lf 117111747322053) (lf 15436906596) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 95118293082253) (lf 195719848296484) (lf 95118293082253) (lf 95118293082253)) (node (lf 123708011454621) (lf 3522861) (lf 123708011454621) (lf 123708011454621)) (node (lf 1507478) (lf 17047126068) (lf 1507478) (lf 1507478)) (lf 14832738501)) (node (node (lf 46732801187861) (lf 139104127639725) (lf 46732801187861) (lf 46732801187861)) (node (lf 6641602578041397330052) (lf 3482023) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 17047224384) (lf 68723570860085) (lf 68723570860085)) (lf 186923151433748)) (node (node (lf 101715631349909) (lf 2072757) (lf 101715631349909) (lf 101715631349909)) (node (lf 129205167038635) (lf 105563317338136) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557073053) (lf 123159530176596) (lf 106115557073053) (lf 106115557073053)) (lf 122060556427418))) (node (node (node (lf 13221568645) (lf 140202833862815) (lf 13221568645) (lf 13221568645)) (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (node (lf 132504104607917) (lf 13087637548) (lf 132504104607917) (lf 132504104607917)) (node (lf 7896134315035445444742) (lf 16913318012) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 3288604689) (lf 127558852591782) (lf 3288604689) (lf 3288604689)) (node (lf 1335331) (lf 3473717) (lf 1335331) (lf 1335331)) (node (lf 12953526453) (lf 131953878499386) (lf 12953526453) (lf 12953526453)) (lf 1695943)) (node (node (lf 7822122132367603810436) (lf 139104127393965) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745435815) (lf 3473789) (lf 11745435815) (lf 11745435815)) (node (lf 68723839311925) (lf 1884355) (lf 68723839311925) (lf 68723839311925)) (lf 122060287959238)) (node (node (lf 7969822190145161560200) (lf 2072701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 90673421238059478307602444) (lf 131951596797976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9298010295745849426076) (lf 17047388244) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68725718556701))) (node (node (node (lf 1368199) (lf 123710025212113) (lf 1368199) (lf 1368199)) (node (lf 106113677910173) (lf 3293455) (lf 106113677910173) (lf 106113677910173)) (node (lf 1482805) (lf 15436447788) (lf 1482805) (lf 1482805)) (node (lf 1695949) (lf 17047715964) (lf 1695949) (lf 1695949))) (node (node (lf 7674638256168252833928) (lf 132506789404841) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (node (lf 12416524441) (lf 13893107776) (lf 12416524441) (lf 12416524441)) (lf 123709085556937)) (node (node (lf 14429659287) (lf 132507192058031) (lf 14429659287) (lf 14429659287)) (node (lf 15503581351) (lf 15033491552) (lf 15503581351) (lf 15503581351)) (node (lf 106115557187757) (lf 15436677192) (lf 106115557187757) (lf 106115557187757)) (lf 119311441764505)) (node (node (lf 120407194837147) (lf 2089198) (lf 120407194837147) (lf 120407194837147)) (node (lf 11879702695) (lf 14362574876) (lf 11879702695) (lf 11879702695)) (node (lf 106115490054304) (lf 16107880560) (lf 106115490054304) (lf 106115490054304)) (lf 123709890928797)))) (node (node (node (node (lf 1106053) (lf 9298167940976811344028) (lf 1106053) (lf 1106053)) (node (lf 85837127663781805736280084) (lf 1024097) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 26941189365801) (lf 105564391079976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1630403) (lf 131956428636256) (lf 1630403) (lf 1630403))) (node (node (lf 92918464454789) (lf 1013431976446263456) (lf 92918464454789) (lf 92918464454789)) (node (lf 123705863938201) (lf 3522845) (lf 123705863938201) (lf 123705863938201)) (node (lf 846777897163456660) (lf 123157382692916) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398220994)) (node (node (lf 29139004497941) (lf 68726792429613) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119098552483) (lf 3514795) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548349) (lf 15436611648) (lf 1548349) (lf 1548349)) (lf 132506252353681)) (node (node (lf 1261021641035644936) (lf 1085498367650955440) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 32438747504683) (lf 2080903) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115557138605) (lf 2080847) (lf 106115557138605) (lf 106115557138605)) (lf 123709622493337))) (node (node (node (lf 1597587) (lf 140202833862875) (lf 1597587) (lf 1597587)) (node (lf 8117414157133615939724) (lf 794689) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 132504104607919) (lf 131952670539816) (lf 132504104607919) (lf 132504104607919)) (node (lf 8412670172895966150788) (lf 131956697071716) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 95118293049477) (lf 1062977070777794724) (lf 95118293049477) (lf 95118293049477)) (node (lf 106113677861009) (lf 3309873) (lf 106113677861009) (lf 106113677861009)) (node (lf 12349390998) (lf 14362820666) (lf 12349390998) (lf 12349390998)) (lf 15906611405)) (node (node (lf 117108257235091) (lf 132507057823949) (lf 117108257235091) (lf 117108257235091)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (node (lf 33539064438813) (lf 1753283) (lf 33539064438813) (lf 33539064438813)) (lf 186922681532436)) (node (node (lf 6789122479188201341064) (lf 1876181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1053937981860438178) (lf 14362542104) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 139101174472877) (lf 15436775508) (lf 139101174472877) (lf 139101174472877)) (lf 1810525))) (node (node (node (lf 11074117765) (lf 140202699612375) (lf 11074117765) (lf 11074117765)) (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (node (lf 106114751733905) (lf 13892943916) (lf 106114751733905) (lf 106114751733905)) (node (lf 1477224663142154248) (lf 2080998) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 11879456905) (lf 132506789404901) (lf 11879456905) (lf 11879456905)) (node (lf 11208532131) (lf 3506485) (lf 11208532131) (lf 11208532131)) (node (lf 12416622745) (lf 17047175226) (lf 12416622745) (lf 12416622745)) (lf 1827023)) (node (node (lf 7822230220957683957892) (lf 132507192090855) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15503532199) (lf 3539325) (lf 15503532199) (lf 15503532199)) (node (lf 68723570810925) (lf 2080963) (lf 68723570810925) (lf 68723570810925)) (lf 122060287959190)) (node (node (lf 32437673631771) (lf 1711436585126035516) (lf 32437673631771) (lf 32437673631771)) (node (lf 8707709976289488486540) (lf 17046896664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1581121) (lf 15034138720) (lf 1581121) (lf 1581121)) (lf 123709890978005))) (node (node (node (lf 1630343) (lf 123710025212065) (lf 1630343) (lf 1630343)) (node (lf 106113677910169) (lf 3408153) (lf 106113677910169) (lf 106113677910169)) (node (lf 169328817643556) (lf 131952938975276) (lf 169328817643556) (lf 169328817643556)) (lf 1794253)) (node (node (lf 10134659219) (lf 128108608430249) (lf 10134659219) (lf 10134659219)) (node (lf 29140078370853) (lf 3473749) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 116561118134336) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353741)) (node (node (lf 14429642899) (lf 140203907735727) (lf 14429642899) (lf 14429642899)) (node (lf 8486285992611741450374) (lf 1884167) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557187741) (lf 131954818023496) (lf 106115557187741) (lf 106115557187741)) (lf 123709622509769)) (node (node (lf 102814874558611) (lf 2089182) (lf 102814874558611) (lf 102814874558611)) (node (lf 16040468655) (lf 123155772080156) (lf 16040468655) (lf 16040468655)) (node (lf 106115489988768) (lf 16913186940) (lf 106115489988768) (lf 106115489988768)) (lf 139103322218701)))) (node (node (node (node (lf 1335429) (lf 9298154428528259072156) (lf 1335429) (lf 1335429)) (node (lf 85837127663781805736230924) (lf 1024065) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 26941055115281) (lf 14362673192) (lf 26941055115281) (lf 26941055115281)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893))) (node (node (lf 24740957921293) (lf 1013430876934635680) (lf 24740957921293) (lf 24740957921293)) (node (lf 106113677893777) (lf 3408169) (lf 106113677893777) (lf 106113677893777)) (node (lf 12349390998) (lf 15436513332) (lf 12349390998) (lf 12349390998)) (lf 14027432133)) (node (node (lf 46731190542357) (lf 132507057873125) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119098552453) (lf 3457381) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222026805) (lf 131954281152576) (lf 35738222026805) (lf 35738222026805)) (lf 1744981)) (node (node (lf 1261025489527685128) (lf 2072805) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 102816082665643) (lf 85772107743256) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115557138589) (lf 2080975) (lf 106115557138589) (lf 106115557138589)) (lf 123709622395033))) (node (node (node (lf 1597603) (lf 140202833862871) (lf 1597603) (lf 1597603)) (node (lf 8117414157133615890572) (lf 3195139) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97318390276241) (lf 17047027752) (lf 97318390276241) (lf 97318390276241)) (node (lf 1630279) (lf 17047519332) (lf 1630279) (lf 1630279))) (node (node (lf 9961593105864873607174) (lf 130857454854342) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 123708011454617) (lf 3391797) (lf 123708011454617) (lf 123708011454617)) (node (lf 12349390998) (lf 123157785346106) (lf 12349390998) (lf 12349390998)) (lf 14832738445)) (node (node (lf 86321931657349) (lf 139104396091597) (lf 86321931657349) (lf 86321931657349)) (node (lf 11342766243) (lf 3416479) (lf 11342766243) (lf 11342766243)) (node (lf 35738221977645) (lf 15033983072) (lf 35738221977645) (lf 35738221977645)) (lf 990910679573102740)) (node (node (lf 7969714099905612644488) (lf 1876149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (node (lf 139101174472861) (lf 131955623329876) (lf 139101174472861) (lf 139101174472861)) (lf 68725987057749))) (node (node (node (lf 1122439) (lf 1843297) (lf 1122439) (lf 1122439)) (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 132504104607913) (lf 14362705964) (lf 132504104607913) (lf 132504104607913)) (node (lf 8560262142083443769540) (lf 138554572243056) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 11879587985) (lf 128108608659657) (lf 11879587985) (lf 11879587985)) (node (lf 11476983971) (lf 3522869) (lf 11476983971) (lf 11476983971)) (node (lf 12953526441) (lf 13087801408) (lf 12953526441) (lf 12953526441)) (lf 1958095)) (node (node (lf 1237015) (lf 140203907735787) (lf 1237015) (lf 1237015)) (node (lf 11745419427) (lf 12886007872) (lf 11745419427) (lf 11745419427)) (node (lf 68723570810909) (lf 14362935368) (lf 68723570810909) (lf 68723570810909)) (lf 118761685827734)) (node (node (lf 32437539397651) (lf 139104060407996) (lf 32437539397651) (lf 32437539397651)) (node (lf 8707709974640019669132) (lf 94568469331996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 106115288670369) (lf 15302574180) (lf 106115288670369) (lf 106115288670369)) (lf 123709890977949))) (node (node (node (lf 1122313) (lf 1013431976714764496) (lf 1122313) (lf 1122313)) (node (lf 123708011454623) (lf 3473689) (lf 123708011454623) (lf 123708011454623)) (node (lf 169328817643540) (lf 17047060524) (lf 169328817643540) (lf 169328817643540)) (lf 1925325)) (node (node (lf 10403094675) (lf 1941613) (lf 10403094675) (lf 10403094675)) (node (lf 55528357437477) (lf 3490133) (lf 55528357437477) (lf 55528357437477)) (node (lf 12617998506) (lf 14362869824) (lf 12617998506) (lf 12617998506)) (lf 123709085556881)) (node (node (lf 14429708439) (lf 140203773485287) (lf 14429708439) (lf 14429708439)) (node (lf 10920688686960707141640) (lf 1884295) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 103916399599773) (lf 17047289928) (lf 103916399599773) (lf 103916399599773)) (lf 123709622509721)) (node (node (lf 120409073885339) (lf 17114710238) (lf 120409073885339) (lf 120409073885339)) (node (lf 11745452199) (lf 15436316700) (lf 11745452199) (lf 11745452199)) (node (lf 106115221553312) (lf 2080982) (lf 106115221553312) (lf 106115221553312)) (lf 123709890863261)))) (node (node (node (node (lf 1597573) (lf 9298167940976408625308) (lf 1597573) (lf 1597573)) (node (lf 121508719730837) (lf 925793) (lf 121508719730837) (lf 121508719730837)) (node (lf 91882494649641645491191824) (lf 123156577386536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 55531042054213) (lf 17047486560) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 24740957888517) (lf 195720318328868) (lf 24740957888517) (lf 24740957888517)) (node (lf 123705863938193) (lf 3457321) (lf 123705863938193) (lf 123705863938193)) (node (lf 1507494) (lf 131953475846196) (lf 1507494) (lf 1507494)) (lf 14832771277)) (node (node (lf 46732801155093) (lf 139104396091627) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517145063557) (lf 3506533) (lf 99517145063557) (lf 99517145063557)) (node (lf 33539064504365) (lf 138551351017536) (lf 33539064504365) (lf 33539064504365)) (lf 186923151433796)) (node (node (lf 1261025489527668744) (lf 2072789) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102815948431523) (lf 94568200896536) (lf 102815948431523) (lf 102815948431523)) (node (lf 139101174472885) (lf 14363033684) (lf 139101174472885) (lf 139101174472885)) (lf 14832853147))) (node (node (node (lf 873787397950718084) (lf 123710025162911) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 127008023060679) (lf 16108011632) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 927837191354318982) (lf 130857454854310) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 123708011454609) (lf 3424565) (lf 123708011454609) (lf 123708011454609)) (node (lf 1360022) (lf 15436562490) (lf 1360022) (lf 1360022)) (lf 8707854109071898083468)) (node (node (lf 117108257235077) (lf 139104396091565) (lf 117108257235077) (lf 117108257235077)) (node (lf 127004935774371) (lf 3441021) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738221977629) (lf 1884227) (lf 35738221977629) (lf 35738221977629)) (lf 122610110881991)) (node (node (lf 7969822190145161576584) (lf 1745077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 90673421238059478307651620) (lf 15436283928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 139100905906333) (lf 138552693194836) (lf 139100905906333) (lf 139100905906333)) (lf 53332555767837))) (node (node (node (lf 1237127) (lf 123710025212121) (lf 1237127) (lf 1237127)) (node (lf 53328528777241) (lf 3211535) (lf 53328528777241) (lf 53328528777241)) (node (lf 132504104607889) (lf 123156845821996) (lf 132504104607889) (lf 132504104607889)) (node (lf 8560262142083443769480) (lf 17047617648) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14027202705) (lf 132506789404873) (lf 14027202705) (lf 14027202705)) (node (lf 93469629776035) (lf 3547567) (lf 93469629776035) (lf 93469629776035)) (node (lf 12953526425) (lf 109964048269376) (lf 12953526425) (lf 12953526425)) (lf 1712209)) (node (node (lf 10671562903) (lf 140203907735783) (lf 10671562903) (lf 10671562903)) (node (lf 15503515811) (lf 1753223) (lf 15503515811) (lf 15503515811)) (node (lf 106115557187765) (lf 123158724870216) (lf 106115557187765) (lf 106115557187765)) (lf 123709622509781)) (node (node (lf 102815008792731) (lf 17114710238) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719399) (lf 102265050841116) (lf 3288719399) (lf 3288719399)) (node (lf 106115490054320) (lf 1884374) (lf 106115490054320) (lf 106115490054320)) (lf 123709890928845))) (node (node (node (lf 40134926082057) (lf 1013431976714764448) (lf 40134926082057) (lf 40134926082057)) (node (lf 88521223381137) (lf 3490073) (lf 88521223381137) (lf 88521223381137)) (node (lf 169328347742228) (lf 105565196386356) (lf 169328347742228) (lf 169328347742228)) (lf 1794255)) (node (node (lf 10403111059) (lf 68727060930661) (lf 10403111059) (lf 10403111059)) (node (lf 55528894308389) (lf 3539285) (lf 55528894308389) (lf 55528894308389)) (node (lf 12617998490) (lf 123158187999296) (lf 12617998490) (lf 12617998490)) (lf 132506252353737)) (node (node (lf 7895918115861830975622) (lf 1085498367919587536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1333088032240467976) (lf 16107233392) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 139100906021037) (lf 15034081376) (lf 139100906021037) (lf 139100906021037)) (lf 119311441666201)) (node (node (lf 981871590655615122) (lf 17114710238) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16040452263) (lf 131951865233436) (lf 16040452263) (lf 16040452263)) (node (lf 869298094524989600) (lf 125359358771296) (lf 869298094524989600) (lf 869298094524989600)) (lf 139103322218653)))))
set_option maxRecDepth 65536 in
private def p2172703 : Prog := (q (q (q (q (q (q (q (q (w 0x5ea1cdc187038d 0x8121cec1690152 0xb2416241a18342 0x89c1d0c2b1073f) (w 0xa3416582968747 0x1d40398001005a 0x60428083004e 0xaf2013c1c30441)) (q (w 0x2bc01740738526 0x2ec08d4075813a 0x21603982b28107 0xad2110c2cd0535) (w 0x7d40d1428d852a 0x63c11841f583fa 0xa4e14a82a283fb 0x8a214bc2910561))) (q (q (w 0xa8e08f829b8742 0x75215ac2c905a1 0x95c13c41d5831e 0xa2c1448382857b) (w 0xb46106827a8597 0x4f21d2c21104f5 0x1dc09f43a781ca 0x46a03bc3a7005e)) (q (w 0x4721d3c2290742 0x51408d43a9808e 0xeb602c81d48757 0xd601a80fb005d) (w 0xbe21d7c05903a5 0xba1d8c30105a2 0x9da08bc1170216 0xaf417f43b384ae)))) (q (q (q (w 0xec417d828705ff 0x8b21d8c30105fa 0xede12b83b5831e 0x97a1dcc20903a1) (w 0x4ec0be43bb848e 0x1fa089c0ab0226 0x8c201ec03d03ce 0x3d203fc18f046a)) (q (w 0x20a07ac15f01d2 0xb3c1394083828e 0xa7a0a3c2af051e 0x334093415f8586) (w 0x77c1d68392819b 0x8d614d83aa8463 0x19a147c0470395 0x25e04b829b803e))) (q (q (w 0x8a214fc0590251 0x72c15d8291058a 0xabe0f781c88397 0xa9a15dc0d3024d) (w 0xa5415042918522 0xa8615a82c4852b 0x47a14bc297054d 0xd22110c221055a)) (q (w 0x53c1a442a782a2 0x2140e442b58602 0x8b2162c11d0587 0x39c05b422d84ae) (w 0x7ac02382c2816f 0x54c023811d823a 0xb3e069812a8587 0xbc1d5c0570251))))) (q (q (q (q (w 0x4ec089812701a2 0x81c0cd820281a3 0xd7c16c80d08227 0x1ac00e80dc81a3) (w 0x45c09380570196 0xb3415282810706 0x21c1968083055a 0x5f40bc810102b6)) (q (w 0x44c050835f05b2 0xc1c05d8271038a 0xcfc176813701a2 0x5f200ec2830586) (w 0x4dc1d54057826e 0x2ee0ce81a08107 0xbc00b801500dd 0x34611181b30422))) (q (q (w 0x77409dc20d075d 0x9ec10682ea82b7 0x3aa0cdc01d0586 0xf40298141000a) (w 0x21c01d81710176 0x344019807100de 0x86410b821101f6 0x5e40be827b04f2)) (q (w 0x9c408c8137015a 0xcf2019c0ed038a 0xcc01dc27b041a 0xa7a00ec01d0336) (w 0xf61be8033826e 0x69c0ca406f803a 0x1bc1a440718352 0x7600e82c305e6)))) (q (q (q (w 0x1be05080ad0225 0x21e017810902f5 0x802050c1810315 0x4fa05dc199033e) (w 0x67c10240d183ce 0xe9404340eb8332 0x5540a482f6810f 0x3ee141833e81db)) (q (w 0xe1a0a0c0bf0715 0xa0c1c141718506 0x60412d82788303 0x29404c8171005e) (w 0x9c40e280bb02f6 0xb6204cc0fb02d2 0x4440c040bb8506 0xa0407d80bb0132))) (q (q (w 0x6400b812e8133 0x60612a82788177 0xd0a074c0e90279 0xcf4106827f04ba) (w 0xce419a81f50692 0x3a60ae80e88317 0x4920c5c18b0131 0xbc092c0170032)) (q (w 0x6d413c83648333 0xbc1d283968337 0x43c0cd828105be 0x62c1ce81110212) (w 0xa041a240998132 0x554024811c8317 0x71401d8112823b 0xee1a4809904e2)))))) (q (q (q (q (q (w 0x1aa0cec281072d 0x5c001801500a6 0x12416240158012 0x714037805680a7) (w 0x6b4079405784e2 0x1d410280e50356 0x5640bd80d10176 0xb12035c0eb0226)) (q (w 0x14c1724075808e 0x7ac076807501da 0x9c40e2805700d6 0x15e09b812880a7) (w 0x4dc00a8083005d 0x424037810f01d6 0x4640e2827100a6 0x67416f8086802b))) (q (q (w 0x44408780eb0502 0x9c40e2811300a6 0x174094406b82b2 0x2740ba819880df) (w 0x42408780eb00d6 0x14c13881c50226 0xa0403a82f080d7 0x44400a806b01da)) (q (w 0x7ac04c803b00a6 0xc6c0c081f4802b 0xa0c18e8281062e 0xc3a01dc3130622) (w 0x7400a83150066 0xec08e82f480a7 0xb9a01dc01d002a 0x7400a803b00a6)))) (q (q (q (w 0x7603d813e802b 0x4a201dc20b04f5 0x60c0c8405380b6 0x6600c80da80b7) (w 0xd202fc01700bd 0x92407a4035836a 0x60a5800080d7 0xae2016c2990059)) (q (w 0xadc15440758592 0xb6160802c8107 0x3a043c353001d 0xd2c007409986a2) (w 0x36e19a800e81a3 0x68a007c34d001d 0x1c0d1400b8016 0x3600681a2800f))) (q (q (w 0x21a02dc1b100b5 0xb7404c408785c6 0x34616b80d08133 0x3a06dc2d501b5) (w 0x57403b400f85b2 0x8e011803880ef 0xe61c980d7010d 0x36a03ac0750539)) (q (w 0x36e006800b000e 0x96082802501e1 0xaba072c1870451 0x2f411340eb808a) (w 0x21604280ea81db 0x5e206dc33901b5 0x9941a040f182d6 0xe3405f811e81e7))))) (q (q (q (q (w 0x36c126834481eb 0x4260988126820b 0x5e2089c20d04f9 0xaac083411d8262) (w 0x8340e8402d805a 0x56606b822e820f 0x5d61ab818f06e5 0x3b2083c18f020d)) (q (w 0x58c0bf41818486 0x5a40bd417f8222 0x6ec11241118222 0x2fc151416983ee) (w 0x61c1474183808e 0x35e06b812e8323 0x4a20ccc1870305 0x8cc11640918122))) (q (q (w 0x5dc0488034833f 0x94c117409182f2 0x68e12983b48343 0xcb4089c2570225) (w 0xcbc195828b0666 0x34c09c8126834f 0x69c14483308353 0x6ae0f58274834f)) (q (w 0xa1c1c341ad847a 0x4600880a08363 0xfe01f809300bd 0x16a02fc06f005d) (w 0x8ec0fe401b8036 0x92413a405b81a6 0x2c043409382de 0x9ca050c365001a)))) (q (q (q (w 0x1d4032416f8542 0xa5c08d40658326 0x2b405182b480eb 0x2d605a80188327) (w 0x2861b280070141 0x224015807b010d 0x68a015c15d011a 0x30418e4089846e)) (q (w 0x23611e824f044e 0xe4a05bc0c3016d 0x722060c25304aa 0x57409e40c3808e) (w 0x50419340e781ce 0x2fc1c441418616 0x33c05b415d864a 0x7fc0b08274816f))) (q (q (w 0x1d603a80e0819f 0x6520d1c19906d9 0x3720d9c237037e 0x98406580b90202) (w 0x91412981a10456 0x90407640b98466 0xe2c0d1835a8197 0xe240cc835881bb)) (q (w 0xd9c0cc837481db 0xe8c08f410186aa 0x25a0d0c0bf047e 0xc401640978442) (w 0xb60318067011e 0xe62018c2a70731 0xba033c31d02a6 0x66c03b402f8336))))))) (q (q (q (q (q (q (w 0x23e0cd811680ef 0x2a006c19b0019 0x66c003400b8336 0x17e0cd805e800f) (w 0xc0208bc257045d 0xdc20a9c38703fe 0x66e186838d0332 0xd72048c09104f1)) (q (w 0x96c017419b8336 0x6d614583868347 0x62405041c98692 0x76c0c780890366) (w 0x74614283988313 0xe320f3c34904ce 0x6cc13281850306 0xe4c0c78289072e))) (q (q (w 0xdc40e8837d03b6 0x7420c1c34903ce 0x79c0cd81f584ca 0xd2418681c90306) (w 0xd1412381048307 0x79e11b83b6820b 0xe120fec2370459 0x99c100c28b050a)) (q (w 0x80c07d83468407 0x63c0cf420384ce 0xd12102c36706da 0xcdc103c28703ce) (w 0x9941a08199042f 0xd1a10cc33d0686 0xc0c10c82218506 0x80c0c1828b0676)))) (q (q (q (w 0x86615e82ca8407 0x60c101833f0702 0x95c11b825e8407 0x9ac102836a8453) (w 0xddc0cf8378840b 0x95c1b6401b8036 0xecc1ca422d86d6 0x8be10682650722)) (q (w 0xde2102c2050036 0x8fe1bb823b857a 0x83413b82670459 0x41a11fc23f045b) (w 0xdbc1c8837b03c2 0x99c0804107847e 0x44c1ca41e1845a 0x41c0f0839106f6))) (q (q (w 0xa241018183040a 0x1c0684107850a 0x8a4105824d0016 0x6fc0ac83bb04ee) (w 0xddc1bc823704ae 0xb440c1415986f6 0x80c14481590406 0x6c08041e18306)) (q (w 0x8160e2822f0203 0x37413b825701d9 0x784080820d040a 0x41c14481c50306) (w 0xd12076c2850406 0x4061a382810226 0x41e19e834304ce 0x36c0fd81b90439))))) (q (q (q (q (w 0x36e0c781db0772 0x36c19b819901e5 0x8341a1827704ba 0x404083833b067a) (w 0x60c0768343067a 0xb4418240db8406 0x36e06d82030306 0xe1c13382830731)) (q (w 0xa1c1bc40ed86e2 0x50404b40f3857a 0xaf4021811906b6 0xa1c1ca409785fe) (w 0xe141c88101857a 0xa0c083c0ed04ce 0x66614083828307 0x60c0dcc381057a))) (q (q (w 0xe02083c10701da 0xa1c1b641838506 0x41c1b4836b057a 0x60c1c840ed81da) (w 0x37c07b802c820f 0x30a03ac075005b 0x1cc1cf808d0356 0x6c415982b1072e)) (q (w 0x9941c680bf023e 0x11c06d839902da 0x994080408d81da 0x37c132839081bf) (w 0xe1207bc08d01bf 0x3de07b818384ca 0xe7c06181ad044d 0x47c15982b100e6)))) (q (q (q (w 0x79c1c581410357 0x4640b682870476 0x234076804701b6 0x406046810101ee) (w 0xe240ae816d0355 0x6b602381190722 0xdfc0b680bf0355 0x3b402380db070a)) (q (w 0xaf406e41ab81ee 0x6b40e28101050e 0x36c076808d01ee 0xa0c0dc408d8356) (w 0x3d2046c08d02e2 0x3ac15f828d04ca 0x11c1c383990602 0x37c06ec08d01da))) (q (q (w 0x21408f40df8306 0xa1c0a082ff010b 0x11c08c80f303ce 0x37c06e808d01da) (w 0x57404282fc81d7 0x25a042c0470232 0x21406e80eb050e 0x216076808d01be)) (q (w 0x25e11e816b04e9 0x32c11381eb062e 0xac4039839f0186 0xaf408f83830566) (w 0xe041c2837f017e 0x36c06e80df010a 0xb12042c0ed008e 0xbec06ec1f102aa)))))) (q (q (q (q (q (w 0x11c04680850506 0x9941cc408581da 0x2c00680d0811b 0xb441bd4007800e) (w 0xec12e80068017 0x2a006c37704f2 0xc72068c08d04ca 0x32c11381eb012e)) (q (w 0x1cc1cf83970186 0x61415982b10366 0x72c0c781db023e 0x99c1b8819b008e) (w 0xe641c680bf06fa 0x36c04280d10726 0x89c04b83148187 0x47c158839f0196))) (q (q (w 0x7ec1338367008e 0xdd4006823b017e 0x30c00582d106ee 0x2e04280db01a2) (w 0xba006c10f00ed 0x1fc0e0809781b2 0x19c074833280ff 0x2e2061c2710292)) (q (w 0x1cc148828f030a 0xea415982b1033a 0x2e600f83930186 0x5411281bb0339) (w 0x346054817306e2 0x19c0bd800d0665 0xb8c13881430292 0x28405c835c801b)))) (q (q (q (w 0x87c107820900fe 0xdf41c982e3044a 0x19e02380dd0602 0x4bc0138079012d) (w 0x67402a820903d2 0x7c05c80630142 0xb8c03381db06ba 0x374180837d0726)) (q (w 0x9e1358371008e 0x6bc11580130191 0x44412581bb01ae 0x18c0ce80550466) (w 0x3440ed835d003e 0x1cc1478185004e 0x341d482b302be 0x5406e83010152))) (q (q (w 0x4641358371008e 0x2c04280db02e6 0x8ea006c37d0726 0x4e16883770502) (w 0x360058085001a 0xc040c280c3074d 0x560208043039a 0x60400f802d01c1)) (q (w 0x57c148839f06ba 0xe5c15982b10112 0xb8400a81a1023e 0xdf405f839306c6) (w 0x25414d835c802b 0xacc0b4818902be 0xe4c0d0811f072e 0x9e1be81d7017e))))) (q (q (q (q (w 0xc040d280a90449 0x9c0208043039a 0x9e1be81d70142 0x87404a81b700c9) (w 0x1541ae801f043e 0xee40e9818d031e 0x75c00a80270412 0x561be839302e6)) (q (w 0x72c1cb81850365 0x11c0ed818f0342 0x2c04283710336 0x341c680bf0726) (w 0x7c03a402786fa 0x57c148824306ba 0xacc15881470312 0x5540d0811f072e))) (q (q (w 0x7cc0f583010086 0xdf4013801503f2 0xd8c1c9838d017e 0x21406d817305c2) (w 0x2a006c00d0016 0x2e042800d0026 0xc2415e82870615 0xb440058307061a)) (q (w 0x2e005830d060a 0x360698135024d 0x72400580138726 0x7e01f812e802b) (w 0xcac00f8161027d 0x7e0a7814505f2 0x7a013c2670721 0x7e1bb837b01a6)))) (q (q (q (w 0x34c016c239022d 0xb2c0058015004e 0x9c1338346804f 0x9c07d8285004f) (w 0x36006800a804f 0x99c0834027804e 0x7c19e4027804e 0xa2c1438344803f)) (q (w 0xd0a01fc015057a 0xfe01f80438516 0xe04069802d0595 0x54005803f067e) (w 0x26201fc00d005b 0x242001c0090006 0x4d406680030286 0xbf40b680908013))) (q (q (w 0xb140f681ef0722 0x4d406680030012 0xfc1b58381008e 0x2c00a8027005a) (w 0x1ac0de80a08007 0x1ec04380c50046 0x434014808b00fa 0xccc05b8077014e)) (q (w 0x5141808153063a 0xb8c1a4814f029a 0x7a004c143042a 0x184138800905a2) (w 0x7a004c0030016 0xc4168833d02a2 0xc00580610012 0xddc16880028013)))))))) (q (q (q (q (q (q (q (w 0xd72004c0090726 0x99402d838d0322 0xdc41d482b300e6 0xdf4005800904ce) (w 0xde4144833c8013 0x5600182bd05a2 0x7441a440098012 0xdea004c0150012)) (q (w 0xb441c94015850a 0x26001800906ee 0x22005c00b0026 0xb441bb4009801a) (w 0xe001800b0012 0xe9a004c139059d 0x982005c0bf030e 0x9da006c25f006e))) (q (q (w 0x7ac1cd40138426 0x2ac04d802e803f 0x9e1d080ca8047 0xc32014c23106b9) (w 0x7d41a4402d8012 0xdf40ea835c8063 0xc74073802a806f 0x69c020830102a6)) (q (w 0x8d40e5814f029a 0xdc401b8187074e 0xbcc1be805904ce 0x72410a83490006) (w 0x744018838d017e 0x164004402b8692 0xde0ee81b48063 0xd24018830d0056)))) (q (q (q (w 0xae1be800305e6 0xc6001803d05e5 0x16402580390255 0xc4015403986fa) (w 0x1a402780388057 0x12406e808c8063 0x28c180826b06e2 0xc179802b0392)) (q (w 0x86c01881cc8073 0xc61be805903a6 0xc41b881870051 0xe3405f83a7030a) (w 0xdf40e481930072 0xa6015800305e6 0x4dc01180d90259 0xd2401b80288047))) (q (q (w 0xdf402c802b0046 0xb400182f305c6 0xc179837d00b2 0xc14582ec8047) (w 0xa2408982f08053 0xbac17480230052 0xa2c1b940298006 0x1b2016c33d0057)) (q (w 0x1dc0268021013e 0xc613282008043 0xc419f82650441 0xa2c13383688063) (w 0x53c1d840378402 0x74010800e8073 0xc5c19680e70176 0x5340a280390516))))) (q (q (q (q (w 0xb2a007c0590286 0x61c1ab817503fa 0xa2c1bf80bf074e 0xc40148023001e) (w 0x8a007c0370056 0x3c19f833d040e 0x95c0098104803b 0xa1c0f5834504ea)) (q (w 0x39416380730736 0x99c19d801d066e 0xcfc19e80230286 0xc40078341017e) (w 0xcec0c38216803b 0x8c00e83a704ce 0xd0405f833f067a 0xcfc1108031001e))) (q (q (w 0x944003400f801e 0x7fc04980cf0076 0x1e17c83150656 0x53c0a681450276) (w 0xa240ac401d8046 0x2fc1d3818706aa 0x99c1b3826506ea 0x3c00e82710046)) (q (w 0xa4011813b0052 0x4ec00a401d801e 0xa400e800f0046 0x5409d833c802b) (w 0x3e0118029001e 0x5340a2800706f5 0x6a003c151029e 0x1c00583750512)))) (q (q (q (w 0x78c0f2836706aa 0xc19e82eb005a 0x8a003c00f0046 0x1cc00f40158432) (w 0x3940a182c704ea 0x67c1a080bf0016 0x4c13b8105039e 0x8c143834504ae)) (q (w 0xcdc0ec833b067e 0x3c00182e903be 0xcfc1108015000e 0x8c00382d1002a) (w 0x2e0928090800f 0xcc003400f826e 0xaf414382f08027 0xa1c1b9401585da))) (q (q (w 0x54009801b8476 0xc52009c0230006 0x3c40a1811b004e 0x4dc056800f017e) (w 0xb441bc82eb06ea 0x8c1328003057a 0xde2003c0070026 0xaf4168837b0502)) (q (w 0x1e0118013000e 0x3e00381a90609 0x241858287060d 0x5400d82bd00b2) (w 0x1e01180070006 0x26001800f05d5 0x1c00482d10045 0x16402b8043000f)))))) (q (q (q (q (q (w 0x1c1bb800305de 0xbbc0ad83768013 0x241c083930006 0x1e1948003800e) (w 0xba004c0fd0169 0xa7a007c01700ba 0x8440d140138266 0xc8200ac27b04f2)) (q (w 0x5e168837b04d2 0x6e14582690709 0xa1400d828b0645 0x5e0018285002e) (w 0x5c1cc8269000d 0xc1924017850a 0xe2413683248037 0xe441348324803b))) (q (q (w 0x861348398803f 0x52011c0b3024d 0x5608a817d015e 0x4071810301dd) (w 0xb4c1498083004a 0x60a5824304e6 0xc82012c003063d 0x90c0b740278006)) (q (w 0x55c00d40298302 0x5c1a1402b827a 0xe0400a838e805b 0xb7414182810726) (w 0x46400f802d0262 0x3fc13c8392802b 0x5401681090032 0x25405e80008063)))) (q (q (q (w 0x58c047817d0632 0x1441408123071e 0xb6c040804503e2 0xdac1b0834f05ba) (w 0x4c4037805304de 0xcbc058800505de 0x4c18480310056 0xb408480150012)) (q (w 0x608c801f003a 0xbf40b280a502f1 0xc406a800f0002 0xb409881290212) (w 0x6407c81768003 0x4840118099018e 0x4c408480530002 0x600d8377005a))) (q (q (w 0x95c0004005857a 0x3e11980008013 0x200ac2370001 0x63c000401984b2) (w 0x7606c80008037 0xc9a000c2bb0001 0x2ec017401f8006 0xae05d808e8047)) (q (w 0x17a016c0bb0069 0x9a4191402f8176 0x2018c3850006 0x6640184001826a) (w 0xc400283868063 0xc2019c0a90063 0x834018403583ee 0xe60df8030806f))))) (q (q (q (q (w 0xc201dc1c30061 0x75c018403d83b6 0x1061048030807f 0xc2021c09d0061) (w 0x8940184047815e 0xc611180308093 0x8c015801904c5 0x6c01e81948033)) (q (w 0x34085802e8057 0xe34122800f04c2 0xa4060837d0262 0x10c00c400d833a) (w 0x74084400f808e 0xc13683288033 0x65c0388010803b 0x6c007802b0092))) (q (q (w 0x3e01c8015007a 0x460b280330239 0xc7414d809502fd 0x72c15f80bd052a) (w 0xc040f88045038e 0x3c1ae81870022 0xa0c194837d0262 0xd2400e838d0006)) (q (w 0x3e0ce8371002e 0x8c00180190651 0x282008c0470086 0x1040f58035001a) (w 0xdf401f80310092 0x5fc18e811d0286 0x4400183290262 0x67400782850692)))) (q (q (q (w 0xec00c802e801b 0xca41be8131001a 0x67414283490006 0x4c194400d8506) (w 0x34179837d0006 0x3601b827a8007 0x600b80010691 0xde41cb82830019)) (q (w 0x4c40058396801b 0xe5400b834502ce 0xc010400b801a 0x60038001061a) (w 0xdc0004003800a 0x1e005801e800b 0xc003400b8502 0x3613d8000800f))) (q (q (w 0x2004c0090001 0x9e4000400f84fa 0x46002833c8003 0x460088009001d) (w 0x92009c0050019 0x141bd401584d2 0xd1c008818a8033 0x9a008c017002a)) (q (w 0xc1bc40138026 0x2a001c281000a 0x64001800f0012 0x10c0164003801a) (w 0x4a002c17902ee 0x2004c0110262 0x60048011000a 0x4400081670025))))))) (w 0xa1c00340018006 0x2 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2172703 : (runProg 5 (evenMask 217) (s2172703,get4 s2172703 0) p2172703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h60 h64 h91 h95 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u52 := (R u64 (R u60 (R u59 Z3057 59) 60) 64)
  have u28 := (R u64 (R u60 (R u59 Z3059 59) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172703 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z652,(R u64 (R u60 Z3275 60) 64),Z652,Z652⟩,⟨Z1182,(R Z3979 u63 63),Z1182,Z1182⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4148 u51 51),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z178,(R Z2485 u128 128),Z178,Z178⟩,⟨Z796,Z3439,Z796,Z796⟩,⟨(R u122 Z1332 122),(R Z4026 u43 43),(R u122 Z1332 122),(R u122 Z1332 122)⟩,(R u101 Z1901 101)⟩,⟨⟨Z440,Z2766,Z440,Z440⟩,⟨Z882,Z3756,Z882,Z882⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z4073,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,Z2055⟩,⟨⟨Z546,(R Z2907 u128 128),Z546,Z546⟩,⟨(R (R Z996 u28 28) u52 52),(R Z3937 u63 63),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1536,(R Z4122 u51 51),Z1536,Z1536⟩,Z2260⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2409,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z701,(R u64 (R u60 Z3282 60) 64),Z701,Z701⟩,⟨Z1210,(R Z3994 u51 51),Z1210,Z1210⟩,⟨Z1749,(R Z4153 u51 51),Z1749,Z1749⟩⟩,⟨⟨Z287,(R (R (R Z2565 u49 49) u52 52) u58 58),Z287,Z287⟩,⟨Z800,Z3534,Z800,Z800⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123),(R Z4033 u63 63),(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123)⟩,(R u101 Z1936 101)⟩,⟨⟨Z459,Z2788,Z459,Z459⟩,⟨Z911,Z3830,Z911,Z911⟩,⟨Z1507,(R Z4078 u63 63),Z1507,Z1507⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨Z584,(R u122 (R u121 Z2979 121) 122),Z584,Z584⟩,⟨Z1058,Z3945,Z1058,Z1058⟩,⟨Z1540,Z4133,Z1540,Z1540⟩,(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2418,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z736 71),Z3335,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1223,Z4004,Z1223,Z1223⟩,⟨Z1813,(R Z4160 u51 51),Z1813,Z1813⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2644 u113 113) u123 123),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z811,Z3568,Z811,Z811⟩,⟨(R u91 Z1421 91),Z4061,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 (R u71 Z1997 71) 101)⟩,⟨⟨Z488,Z2799,Z488,Z488⟩,⟨(R u91 Z948 91),Z3877,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1513,(R Z4094 u51 51),Z1513,Z1513⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z598,Z3158,Z598,Z598⟩,⟨Z1102,Z3956,Z1102,Z1102⟩,⟨Z1551,(R Z4139 u63 63),Z1551,Z1551⟩,Z2348⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2463,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z787,Z3388,Z787,Z787⟩,⟨Z1288,(R Z4012 u51 51),Z1288,Z1288⟩,⟨(R u101 Z1889 101),(R Z4167 u63 63),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z386,Z2680,Z386,Z386⟩,⟨Z864,Z3656,Z864,Z864⟩,⟨(R u91 Z1428 91),Z4069,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2048⟩,⟨⟨(R u91 Z529 91),Z2839,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z961 91),Z3926,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1528,(R Z4109 u51 51),Z1528,Z1528⟩,Z2253⟩,⟨⟨Z629,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z629,Z629⟩,⟨(R u71 Z1161 71),(R Z3972 u43 43),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z4143 u43 43),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z675,(R u64 (R u60 Z3276 60) 64),Z675,Z675⟩,⟨Z1183,Z3984,Z1183,Z1183⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4149,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z179,(R Z2486 u128 128),Z179,Z179⟩,⟨Z797,Z3458,Z797,Z797⟩,⟨(R Z1335 u89 89),Z4027,(R Z1335 u89 89),(R Z1335 u89 89)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨Z452,Z2771,Z452,Z452⟩,⟨Z891,Z3763,Z891,Z891⟩,⟨Z1500,(R Z4074 u51 51),Z1500,Z1500⟩,Z2057⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z2910 u128 128),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1025,(R Z3938 u63 63),Z1025,Z1025⟩,⟨Z1537,(R Z4130 u63 63),Z1537,Z1537⟩,Z2262⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2411,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z702,(R u64 (R u60 Z3283 60) 64),Z702,Z702⟩,⟨Z1217,Z3995,Z1217,Z1217⟩,⟨Z1763,Z4154,Z1763,Z1763⟩⟩,⟨⟨Z290,(R Z2590 u113 113),Z290,Z290⟩,⟨Z801,Z3550,Z801,Z801⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z4057 u43 43),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,(R u101 Z1939 101)⟩,⟨⟨Z470,Z2791,Z470,Z470⟩,⟨Z917,Z3868,Z917,Z917⟩,⟨Z1508,(R Z4088 u43 43),Z1508,Z1508⟩,(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨⟨Z593,(R u122 (R u121 Z2980 121) 122),Z593,Z593⟩,⟨(R Z1072 u69 69),(R Z3952 u43 43),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1541,(R Z4135 u51 51),Z1541,Z1541⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2420,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z742 71),Z3337,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1225,Z4007,Z1225,Z1225⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z4161 u51 51) u63 63),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z366 71),Z2674,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z840 65),Z3569,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1423 91),(R Z4064 u63 63),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 (R u71 Z1999 71) 101)⟩,⟨⟨Z491,Z2833,Z491,Z491⟩,⟨(R u91 Z952 91),Z3879,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1518,(R Z4102 u63 63),Z1518,Z1518⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z602,(R (R Z3183 u58 58) u61 61),Z602,Z602⟩,⟨Z1126,(R Z3959 u63 63),Z1126,Z1126⟩,⟨Z1606,(R Z4140 u43 43),Z1606,Z1606⟩,Z2356⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2465,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z790,Z3433,Z790,Z790⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z4013,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,(R u101 Z1891 101)⟩,⟨⟨(R u65 Z415 65),Z2683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z875,Z3712,Z875,Z875⟩,⟨Z1437,Z4070,Z1437,Z1437⟩,Z2051⟩,⟨⟨(R u91 Z535 91),Z2841,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z966,(R Z3929 u51 51),Z966,Z966⟩,⟨Z1529,Z4110,Z1529,Z1529⟩,Z2254⟩,⟨⟨Z631,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z631,Z631⟩,⟨(R u71 Z1165 71),Z3973,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4145 u43 43),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z678,(R u64 (R u60 Z3277 60) 64),Z678,Z678⟩,⟨Z1194,(R Z3991 u43 43),Z1194,Z1194⟩,⟨Z1712,Z4151,Z1712,Z1712⟩⟩,⟨⟨Z261,(R Z2487 u128 128),Z261,Z261⟩,⟨Z798,Z3509,Z798,Z798⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u95 95),(R Z4029 u51 51),(R (R u91 (R Z1388 u89 89) 91) u95 95),(R (R u91 (R Z1388 u89 89) 91) u95 95)⟩,(R u101 Z1932 101)⟩,⟨⟨Z453,Z2780,Z453,Z453⟩,⟨Z902,Z3780,Z902,Z902⟩,⟨Z1501,Z4075,Z1501,Z1501⟩,Z2117⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u122 (R u121 Z2977 121) 122),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1051,Z3939,Z1051,Z1051⟩,⟨Z1538,(R Z4131 u63 63),Z1538,Z1538⟩,Z2267⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2414,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z704,Z3319,Z704,Z704⟩,⟨Z1220,(R Z3998 u63 63),Z1220,Z1220⟩,⟨Z1765,(R Z4157 u63 63),Z1765,Z1765⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z2641 u113 113) u123 123),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z803,Z3564,Z803,Z803⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z4058,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,(R u101 Z1940 101)⟩,⟨⟨Z477,Z2793,Z477,Z477⟩,⟨(R u91 Z945 91),Z3875,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1511,Z4090,Z1511,Z1511⟩,(R Z2165 u105 105)⟩,⟨⟨Z594,(R u122 (R u121 Z2981 121) 122),Z594,Z594⟩,⟨Z1076,Z3953,Z1076,Z1076⟩,⟨Z1542,Z4136,Z1542,Z1542⟩,Z2341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2435,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z758,Z3339,Z758,Z758⟩,⟨Z1226,(R Z4009 u43 43),Z1226,Z1226⟩,⟨Z1865,Z4163,Z1865,Z1865⟩⟩,⟨⟨(R u71 Z368 71),Z2676,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z849 65),Z3570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1425 91),Z4066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 (R u71 Z2000 71) 101)⟩,⟨⟨Z493,Z2834,Z493,Z493⟩,⟨(R u91 Z954 91),Z3910,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1519,(R Z4106 u43 43),Z1519,Z1519⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z605,(R (R Z3208 u125 125) u128 128),Z605,Z605⟩,⟨Z1127,Z3961,Z1127,Z1127⟩,⟨Z1649,(R Z4141 u43 43),Z1649,Z1649⟩,Z2359⟩⟩,⟨⟨⟨Z141,(R Z2482 u128 128),Z141,Z141⟩,⟨Z794,Z3436,Z794,Z794⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z4016 u63 63),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,(R u101 Z1892 101)⟩,⟨⟨(R u65 Z418 65),Z2753,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z877,Z3713,Z877,Z877⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z4071 u43 43),(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,Z2052⟩,⟨⟨(R u91 Z538 91),Z2843,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z991 u28 28),(R Z3930 u51 51),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1534,(R Z4113 u63 63),Z1534,Z1534⟩,Z2256⟩,⟨⟨Z635,(R (R (R Z3262 u95 95) u123 123) u128 128),Z635,Z635⟩,⟨(R u71 Z1167 71),(R Z3975 u51 51),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z4146 u43 43) u63 63),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,Z2370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2381,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z697,(R u64 (R u60 Z3281 60) 64),Z697,Z697⟩,⟨Z1206,Z3992,Z1206,Z1206⟩,⟨Z1726,(R Z4152 u63 63),Z1726,Z1726⟩⟩,⟨⟨Z264,(R (R (R Z2563 u49 49) u52 52) u58 58),Z264,Z264⟩,⟨Z799,Z3512,Z799,Z799⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u95 95) u123 123),Z4030,(R (R (R u91 (R Z1389 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u95 95) u123 123)⟩,(R u101 Z1933 101)⟩,⟨⟨Z456,Z2781,Z456,Z456⟩,⟨Z904,Z3782,Z904,Z904⟩,⟨Z1505,Z4077,Z1505,Z1505⟩,(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u122 (R u121 Z2978 121) 122),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1054,Z3941,Z1054,Z1054⟩,⟨Z1539,(R Z4132 u43 43),Z1539,Z1539⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z710 7),Z3333,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1222,Z4002,Z1222,Z1222⟩,⟨Z1799,(R Z4158 u51 51),Z1799,Z1799⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2642 u113 113) u123 123),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z804,Z3566,Z804,Z804⟩,⟨(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),(R Z4060 u51 51),(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123)⟩,Z1957⟩,⟨⟨Z481,Z2794,Z481,Z481⟩,⟨Z947,Z3876,Z947,Z947⟩,⟨Z1512,(R Z4093 u51 51),Z1512,Z1512⟩,Z2201⟩,⟨⟨Z597,(R u122 (R u121 Z2982 121) 122),Z597,Z597⟩,⟨Z1098,(R Z3955 u51 51),Z1098,Z1098⟩,⟨Z1546,Z4138,Z1546,Z1546⟩,Z2342⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2462,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z771,Z3384,Z771,Z771⟩,⟨Z1228,Z4010,Z1228,Z1228⟩,⟨Z1869,(R Z4164 u63 63),Z1869,Z1869⟩⟩,⟨⟨(R u71 Z370 71),Z2679,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z859 u89 89) u113 113),Z3620,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u91 Z1426 91),Z4067,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2011⟩,⟨⟨(R u91 Z525 91),Z2837,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z958 91),(R Z3924 u43 43),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1527,Z4107,Z1527,Z1527⟩,Z2250⟩,⟨⟨Z628,(R (R (R Z3258 u123 123) u125 125) u128 128),Z628,Z628⟩,⟨(R u7 Z1135 7),Z3964,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z4142 u43 43) u51 51),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2366⟩⟩,⟨⟨⟨Z161,(R Z2484 u128 128),Z161,Z161⟩,⟨Z795,Z3437,Z795,Z795⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z4019,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,(R u101 Z1895 101)⟩,⟨⟨(R u65 Z424 65),Z2764,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z879,Z3715,Z879,Z879⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z4072,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,Z2054⟩,⟨⟨Z541,(R Z2906 u128 128),Z541,Z541⟩,⟨(R (R Z994 u28 28) u52 52),Z3932,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1535,Z4119,Z1535,Z1535⟩,Z2258⟩,⟨⟨(R Z647 u69 69),(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u71 Z1174 71),Z3976,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1658 u128 128),Z4147,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2371⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2172703 ok2172703)
