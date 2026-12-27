import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277119) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 17046683727) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853765) (lf 1908841)) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 117108257235077) (lf 102265050841116) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 5973401685) (lf 17114783927)) (node (node (lf 88521223397525) (lf 13893058618) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311917) (lf 140202699612319) (lf 14167666970339222224960))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 126458870415456) (lf 99517413499013) (lf 99517413499013)) (lf 1646665) (lf 132506789388489)) (node (node (lf 2214731785) (lf 12214255623) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488437388) (lf 132506252353681) (lf 9372022478413690945710)) (node (node (lf 84023517546408279781031942) (lf 100067101294636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 30239992635415) (lf 5973286937) (lf 17114816747)) (node (node (lf 4228112407) (lf 15033172032) (lf 4228112407) (lf 4228112407)) (lf 851282596235411612) (lf 1859683) (lf 3547567))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 1744981) (lf 1007735)) (node (node (lf 10330573015638421454856) (lf 100067638165556) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638576050203) (lf 6376087635) (lf 16980476092)) (node (node (lf 35736342749209) (lf 15301640259) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 59930430971973) (lf 3375385))) (node (node (node (lf 13490004101) (lf 3309933) (lf 13490004101) (lf 13490004101)) (lf 58827831894059) (lf 1794243) (lf 139104127639781)) (node (node (lf 29139004497941) (lf 10201071640) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 52232641470487) (lf 2056371)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150619963546) (lf 68725718556749) (lf 1040509)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 1859779) (lf 57731273252903) (lf 3457325)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 125358553464916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125907840311429) (lf 7584161895)) (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307602444) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 117110136348821) (lf 109961632350236) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 53332287348761) (lf 1144050110474928310)) (node (node (lf 103914654638229) (lf 125356808634426) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810909) (lf 1843297) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (lf 57729259986953) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 524295) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154468903) (lf 5839167571) (lf 132507192107241)) (node (node (lf 118209782161559) (lf 13087637548) (lf 118209782161559) (lf 118209782161559)) (lf 11437512780695877238806) (lf 123709622509769) (lf 16846119099)) (node (node (lf 10805829787) (lf 16912449600) (lf 10805829787) (lf 10805829787)) (lf 35738356244527) (lf 7181492323) (lf 3227913))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (lf 11879637129) (lf 8560262142083443769480) (lf 68726792478821)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 12544200349672429731908) (lf 1007699)) (node (node (lf 10805780631) (lf 109963242962996) (lf 10805780631) (lf 10805780631)) (lf 94905178124558541550600218) (lf 14967070875) (lf 140204578824415)) (node (node (lf 53330676293661) (lf 16107044931) (lf 53330676293661) (lf 53330676293661)) (lf 1144019320927797406) (lf 13134568224772871192612) (lf 3522841))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649251) (lf 1679437) (lf 132507057823949)) (node (node (lf 46732801155093) (lf 10201194520) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 103367511432038939215052822) (lf 1126035161941164210)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 1826911) (lf 1040449)) (node (node (lf 11476967587) (lf 14227767375) (lf 11476967587) (lf 11476967587)) (lf 55531042054213) (lf 108203214755541699262988326) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 139652204838996) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172895966150788) (lf 7047258185)) (node (node (lf 1302663) (lf 3277185) (lf 1302663) (lf 1302663)) (lf 103915728511117) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 30238247673875) (lf 117658213859356) (lf 30238247673875) (lf 30238247673875)) (lf 12685058227) (lf 53332287332425) (lf 8389615675)) (node (node (lf 846764701413228684) (lf 139650460008506) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100906021045) (lf 123710025179297) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 131956831289446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99135754527527676485877768) (lf 7449960491)) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 5839151123) (lf 132507192074417)) (node (node (lf 7895918115861830975622) (lf 116559775957036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819292311) (lf 123709622493337) (lf 8389500989)) (node (node (lf 10671579287) (lf 647235) (lf 10671579287) (lf 10671579287)) (lf 34638576148527) (lf 15369789603) (lf 3244303))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (lf 1908901) (lf 876623) (lf 68726792429645)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 119311307530437) (lf 679987)) (node (node (lf 14563877013) (lf 117659824472116) (lf 14563877013) (lf 14563877013)) (lf 105016045559963) (lf 53332555817045) (lf 140204310257855)) (node (node (lf 123705863954589) (lf 17046683715) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 130307497435301) (lf 3391773))) (node (node (node (lf 95117487743109) (lf 3391859) (lf 95117487743109) (lf 95117487743109)) (lf 1053937981860438178) (lf 15906513101) (lf 132507057627309)) (node (node (lf 83418980840616371454885892) (lf 125354526933016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282405043) (lf 9076798002144061571270) (lf 974935)) (node (node (lf 837756402579759250) (lf 126456051843126) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 105785658223678075989245982) (lf 1024097)) (node (node (lf 12013854883) (lf 15301640271) (lf 12013854883) (lf 12013854883)) (lf 55531042021381) (lf 135805726941383) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3457353) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 131955757547606) (lf 15369347237) (lf 15369347237)) (lf 127008023060679) (lf 15638257893)) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (lf 6936768500368374268044) (lf 132505178579089) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 131951865233436) (lf 47832447000599) (lf 47832447000599)) (lf 12148056213) (lf 48933972287513) (lf 17114833147)) (node (node (lf 4228128799) (lf 647232) (lf 4228128799) (lf 4228128799)) (lf 103915996946589) (lf 123709958062240) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 139654083887216) (lf 12282355879) (lf 12282355879)) (lf 128107132035271) (lf 15906726115)) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 14698602707) (lf 1085498367919587504)) (node (node (lf 13745439023113) (lf 126455380754476) (lf 13745439023113) (lf 13745439023113)) (lf 1499289) (lf 1008925627905540248) (lf 16980590828)) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 8634112179769926238370) (lf 3440913))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 32438747504683) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 29139004465171) (lf 94568200896536) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833297) (lf 972894631594852500) (lf 2023635)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 102816351084699) (lf 53332555767885) (lf 1148555360443547838)) (node (node (lf 123705863938193) (lf 116561655005256) (lf 123705863938193) (lf 123705863938193)) (lf 811075) (lf 1062975421309026468) (lf 3178789))) (node (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (lf 26941055131685) (lf 663631) (lf 139104127393965)) (node (node (lf 117108525670547) (lf 139648178307096) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 9076798002144061472918) (lf 7986798647)) (node (node (lf 1286173) (lf 12482773050) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 140202833862871) (lf 925793)) (node (node (lf 29140078338083) (lf 16107044943) (lf 29140078338083) (lf 29140078338083)) (lf 117111747322053) (lf 8781695141208057757862) (lf 3522871))))) (node (node (node (node (node (lf 286727) (lf 3375425) (lf 286727) (lf 286727)) (node (lf 55528357404677) (lf 17047347326) (lf 55528357404677) (lf 55528357404677)) (lf 125907571875973) (lf 62129454243941)) (node (node (lf 385055) (lf 3539321) (lf 385055) (lf 385055)) (lf 59927477723173) (lf 1695943) (lf 1957999)) (node (node (lf 117110136316053) (lf 10469507100) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 48934106603545) (lf 16577781975)) (node (node (lf 103914654638235) (lf 116560715481146) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311901) (lf 140202699579551) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 131956428636256) (lf 125906229502117) (lf 125906229502117)) (lf 44535120453701) (lf 16175145189)) (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (lf 1433647) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 87421443301523) (lf 102266124582956) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 123709622509781) (lf 17114816731)) (node (node (lf 6375596055) (lf 15301640256) (lf 6375596055) (lf 6375596055)) (lf 1135011022027194524) (lf 6913040483) (lf 3383707))) (node (node (node (lf 188423) (lf 3178845) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 9224444023324234498218)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 51132995625029) (lf 974947)) (node (node (lf 10330573015638421438472) (lf 102266661453876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 94902964506261946789871642) (lf 6376087579) (lf 2089087)) (node (node (lf 18143888220177) (lf 15302418532) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833775) (lf 13134568226422340206660) (lf 3408153))) (node (node (node (lf 13490069641) (lf 3162479) (lf 13490069641) (lf 13490069641)) (lf 102816082665643) (lf 1925315) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 103367511432038939215151174) (lf 1859795)) (node (node (lf 120407194837147) (lf 109963377180726) (lf 120407194837147) (lf 120407194837147)) (lf 9224218816401005428890) (lf 51132995575837) (lf 8523849793)) (node (node (lf 6644129827) (lf 131954818023496) (lf 6644129827) (lf 6644129827)) (lf 1613893) (lf 56631493189671) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 126458065109076) (lf 11611185315) (lf 11611185315)) (lf 125908377182341) (lf 62129454243913)) (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (lf 103915728511147) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 117110136283269) (lf 10469629980) (lf 117110136283269) (lf 117110136283269)) (lf 1387137825643986964) (lf 5973401673) (lf 860249)) (node (node (lf 6936696433977169445004) (lf 126456320278586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 53332690051105) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 131956697071716) (lf 56628540137507) (lf 56628540137507)) (lf 57729259970569) (lf 7449976939)) (node (node (lf 9731940489) (lf 1105984) (lf 9731940489) (lf 9731940489)) (lf 4228243495) (lf 6107603027) (lf 132507192107217)) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503480342) (lf 123709622509721) (lf 2072701)) (node (node (lf 10805829783) (lf 17046683712) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 6913024035) (lf 3178765))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (lf 1368201) (lf 8560262142083443753096) (lf 59930565189677)) (node (node (lf 12013756563) (lf 16107044871) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 12544200349672429731860) (lf 1007667)) (node (node (lf 88520954912905) (lf 12080242740) (lf 88520954912905) (lf 88520954912905)) (lf 94905178115550791936065562) (lf 14698569883) (lf 140204578824383)) (node (node (lf 35736342700049) (lf 16107724912) (lf 35736342700049) (lf 35736342700049)) (lf 4362592317) (lf 13134568226422339960868) (lf 3195163))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 129204361715875) (lf 6241755205) (lf 132507057823917)) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (lf 3691405331) (lf 119311441748167) (lf 2023543)) (node (node (lf 120407194820755) (lf 117659958689846) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 52232909938719) (lf 8523751521)) (node (node (lf 12013838499) (lf 14228774996) (lf 12013838499) (lf 12013838499)) (lf 46734143692805) (lf 131407277777095) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 123159664394326) (lf 125906229436579) (lf 125906229436579)) (lf 1630279) (lf 7584161865)) (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 130304812916909) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 123155772080156) (lf 47830433718291) (lf 47830433718291)) (lf 103915996995733) (lf 6510288981) (lf 8523833403)) (node (node (lf 846763051944411276) (lf 548928) (lf 846763051944411276) (lf 846763051944411276)) (lf 103916399599773) (lf 123709622460577) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 138553901154406) (lf 11745419427) (lf 11745419427)) (lf 114912455614661) (lf 7181459499)) (node (node (lf 14026940553) (lf 647175) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 14430150867) (lf 132507057856689)) (node (node (lf 7896026205551489900678) (lf 117659287601196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841239) (lf 119311307448473) (lf 8389369917)) (node (node (lf 12819095707) (lf 1597519) (lf 12819095707) (lf 12819095707)) (lf 34638576148511) (lf 15772475619) (lf 3260687))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 1908913) (lf 876635) (lf 68726792429613)) (node (node (lf 15944596496403) (lf 17046683655) (lf 15944596496403) (lf 15944596496403)) (lf 16174686383) (lf 119311307415701) (lf 13651140118577370775602)) (node (node (lf 14563942553) (lf 123157382692916) (lf 14563942553) (lf 14563942553)) (lf 103916399648923) (lf 53332555816989) (lf 140203773386943)) (node (node (lf 123705863954585) (lf 17047249022) (lf 123705863954585) (lf 123705863954585)) (lf 565315) (lf 1062977070778040516) (lf 3522845))) (node (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430763) (lf 15906480325) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 8191327264458147414166) (lf 974903)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 123710025195735) (lf 1024065)) (node (node (lf 15235113123) (lf 15302516836) (lf 15235113123) (lf 15235113123)) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3408183)))) (node (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056197) (lf 138552827412566) (lf 12148056197) (lf 12148056197)) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 927837191354318982) (lf 11543085063) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 132506252353737) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 138548935098396) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 5973385241) (lf 16980599019)) (node (node (lf 6375612447) (lf 1695808) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 123709957996704) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 139654889193596) (lf 15503581351) (lf 15503581351)) (lf 128107668906183) (lf 16846266603)) (node (node (lf 7674638256168252833928) (lf 14362001415) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 14430134419) (lf 1085498367919390896)) (node (node (lf 18143619768329) (lf 131952938975276) (lf 18143619768329) (lf 18143619768329)) (lf 1482905) (lf 1794139) (lf 139105000063164)) (node (node (lf 14966841503) (lf 14362894422) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 1876069) (lf 3277077))) (node (node (node (lf 9731907717) (lf 3359079) (lf 9731907717) (lf 9731907717)) (lf 58827026571307) (lf 1925325) (lf 132507057873125)) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (lf 16174686353) (lf 117112082825364) (lf 2023603)) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (lf 7010609527555859234970) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 123705863905425) (lf 117661166649416) (lf 123705863905425) (lf 123705863905425)) (lf 1614019) (lf 1062977070777794724) (lf 3309861))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416811) (lf 647239) (lf 9298240007368016167116)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 85835946946058649289785356) (lf 13087752250) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977629) (lf 123710025162911) (lf 925761)) (node (node (lf 55528357404707) (lf 16107823216) (lf 55528357404707) (lf 55528357404707)) (lf 125907840344261) (lf 9076843046387410583718) (lf 3359035))))) (node (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 117661971955796) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 7047274597)) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (lf 59926403915789) (lf 1827023) (lf 62129856929895)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 53332287348809) (lf 16577781943)) (node (node (lf 86322065875085) (lf 117660227125306) (lf 86322065875085) (lf 86322065875085)) (lf 33538661785629) (lf 8265145767599913156766) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (lf 48933166964805) (lf 15638241481)) (node (node (lf 5435957257) (lf 12482723847) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 8855378520966094717072) (lf 62129856946257)) (node (node (lf 118207768879251) (lf 11543248940) (lf 118207768879251) (lf 118207768879251)) (lf 11437512784544503578662) (lf 119311441764553) (lf 17114816699)) (node (node (lf 6375858207) (lf 15435874368) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 7181475939) (lf 3178761))) (node (node (node (lf 319495) (lf 3277149) (lf 319495) (lf 319495)) (lf 11879637157) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 46734814781461) (lf 974931)) (node (node (lf 88520954929301) (lf 12080119860) (lf 88520954929301) (lf 88520954929301)) (lf 94905178124558541550665770) (lf 14967070931) (lf 8523833439)) (node (node (lf 35736342732825) (lf 15435874371) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 13134568226422340206628) (lf 3424537))) (node (node (node (lf 13490135177) (lf 3211631) (lf 13490135177) (lf 13490135177)) (lf 102815948431523) (lf 1925339) (lf 139104127639725)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 103367511432038939215151126) (lf 1859763)) (node (node (lf 102814874558611) (lf 12214460470) (lf 102814874558611) (lf 102814874558611)) (lf 9224227823600260169882) (lf 68725718556701) (lf 1040497)) (node (node (lf 87650737709102135901454371) (lf 138551887888456) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734412161093) (lf 108203214782563847118798918) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 131955623329876) (lf 12148056227) (lf 12148056227)) (lf 7822338331541218279556) (lf 7047274569)) (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 6641530511650192507012) (lf 13892812828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 48934106505241) (lf 206716105719896)) (node (node (lf 720662262378037388) (lf 131953878499386) (lf 720662262378037388) (lf 720662262378037388)) (lf 103916399665325) (lf 106389051217826615441096736) (lf 3260675))) (node (node (node (lf 78582687194285503361908741) (lf 3375445) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 56628540203047) (lf 138553766936676) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877828) (lf 7449960547)) (node (node (lf 10805715085) (lf 1597575) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 5704933395) (lf 132507192107185)) (node (node (lf 118209782210711) (lf 11543371820) (lf 118209782210711) (lf 118209782210711)) (lf 12819292339) (lf 119311441666201) (lf 8389615725)) (node (node (lf 12819112095) (lf 13422362691) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 15504023779) (lf 3162383))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 1908903) (lf 647245) (lf 68726792478765)) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (lf 62125695672337) (lf 12544182333624451366932) (lf 811091)) (node (node (lf 10805780629) (lf 13893009460) (lf 10805780629) (lf 10805780629)) (lf 105016045559987) (lf 16846119067) (lf 140204578693311)) (node (node (lf 53330676293657) (lf 16912449603) (lf 53330676293657) (lf 53330676293657)) (lf 4362592289) (lf 130307497681093) (lf 3244315))) (node (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 7315497029) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 122610110881991) (lf 1040503)) (node (node (lf 120409073901723) (lf 123157516910646) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 8523620417)) (node (node (lf 15235063971) (lf 14362001487) (lf 15235063971) (lf 15235063971)) (lf 55530236715013) (lf 131407277777063) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 125358687682646) (lf 12148121765) (lf 12148121765)) (lf 56630687899719) (lf 132506789404901)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 130304812884133) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 12685058213) (lf 53332287332377) (lf 8255266875)) (node (node (lf 846764701413179532) (lf 1597504) (lf 846764701413179532) (lf 846764701413179532)) (lf 139100906021037) (lf 123709958062288) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 139653412798566) (lf 12282290339) (lf 12282290339)) (lf 119310502125765) (lf 109412288176133265261609002)) (node (node (lf 11879587985) (lf 1105999) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 14698586323) (lf 132507057660081)) (node (node (lf 7896026205551422750854) (lf 123156845821996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653868811560468630) (lf 123709622395033) (lf 68726792364093)) (node (node (lf 14966579355) (lf 14227767363) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 15504007331) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3391845) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881714614408) (lf 12175328519692063703106) (lf 59930162339885)) (node (node (lf 29138736029715) (lf 17046757502) (lf 29138736029715) (lf 29138736029715)) (lf 11879686289) (lf 118761551708356) (lf 2056439)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911276699) (lf 68725718605909) (lf 1148555360443678942)) (node (node (lf 88521223381137) (lf 13422420040) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 1062977070778040484) (lf 3490079))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 13758931085) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 9076798002144061571222) (lf 8523800631)) (node (node (lf 981886983952629915) (lf 138550679928886) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 140202833862875) (lf 8389533761)) (node (node (lf 8338730055520019054755) (lf 15435874383) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 3473719)))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 139652339056726) (lf 15369412773) (lf 15369412773)) (lf 8486430125394151096454) (lf 16175145191)) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 123709085524113) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 139648446742556) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 6510288969) (lf 16980599003)) (node (node (lf 2080595991) (lf 14227767360) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 1013431976446263456) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 15503646887) (lf 119311039013061) (lf 15906726059)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 14698569875) (lf 1085498367650955440)) (node (node (lf 10330573015638421454868) (lf 138550008840236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12215287960) (lf 6376104027) (lf 16980590780)) (node (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 57731139264581) (lf 3211543))) (node (node (node (lf 110510650499205) (lf 3457383) (lf 110510650499205) (lf 110510650499205)) (lf 32438613270563) (lf 1794255) (lf 139104396091627)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 118761551593620) (lf 2056419)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029098) (lf 53332555767837) (lf 1148553160883421374)) (node (node (lf 725166411895472272) (lf 123158724870216) (lf 725166411895472272) (lf 725166411895472272)) (lf 1630403) (lf 1892455) (lf 3211559))) (node (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (lf 59926403964965) (lf 778319) (lf 8855504637150434525356)) (node (node (lf 86321931657349) (lf 98966515908636) (lf 86321931657349) (lf 86321931657349)) (lf 12282388627) (lf 1777753) (lf 17114783975)) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 140202833862815) (lf 794689)) (node (node (lf 55528894275619) (lf 16912449615) (lf 55528894275619) (lf 55528894275619)) (lf 112713432342661) (lf 9076870068535266164902) (lf 3391803))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 123159530176596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 117111747289221) (lf 57731273498697)) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (lf 90673421238059478307651596) (lf 1958095) (lf 61030076833839)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136125476) (lf 6510288983) (lf 16577650871)) (node (node (lf 103914386186389) (lf 123157785346106) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810925) (lf 9371950412022486253726) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 40136939708425) (lf 16175145161)) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 1728595) (lf 7584194641)) (node (node (lf 118208171548823) (lf 11543273516) (lf 118208171548823) (lf 118208171548823)) (lf 11437512784544503578646) (lf 119311441764505) (lf 16846250171)) (node (node (lf 86441664369572614550798358) (lf 16107044928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244535) (lf 6778806307) (lf 3211529))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (lf 1450151) (lf 8560262138234951729288) (lf 62129722712109)) (node (node (lf 14161191059) (lf 15435874311) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 51132995510293) (lf 974899)) (node (node (lf 10268893333) (lf 13087703092) (lf 10268893333) (lf 10268893333)) (lf 94905178124558541550665754) (lf 16846151899) (lf 69826438225983)) (node (node (lf 53328528777241) (lf 15436636262) (lf 53328528777241) (lf 53328528777241)) (lf 860289795624386718) (lf 13134550210374361710628) (lf 3490073))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 129205167038635) (lf 1053962173398220994) (lf 139104396091621)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 103367511405016791359471638) (lf 1728691)) (node (node (lf 120407060603027) (lf 13893025846) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 105181121531399715726917660) (lf 1040481)) (node (node (lf 11208532131) (lf 139651399532616) (lf 11208532131) (lf 11208532131)) (lf 55530505183301) (lf 108203214782563847118798886) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 138552693194836) (lf 15369281699) (lf 15369281699)) (lf 8412634141899923931268) (lf 7584161893)) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 103915728511141) (lf 101553901350691461298487312) (lf 132507192090799)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 5973401625) (lf 2056315)) (node (node (lf 846764701413228692) (lf 138550948364346) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399665309) (lf 123710025179345) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 139653278580836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 99135754527523827993837576) (lf 8255299691)) (node (node (lf 14026940557) (lf 13422362631) (lf 14026940557) (lf 14026940557)) (lf 7449600047) (lf 6107619411) (lf 132507192074449)) (node (node (lf 6715326495144419672198) (lf 13892943916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819292327) (lf 123709622493385) (lf 8389615709)) (node (node (lf 14966595743) (lf 13423370312) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 15772459235) (lf 3211535))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (lf 1450149) (lf 745551) (lf 62129722662957)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702701) (lf 12544200349672429617172) (lf 811059)) (node (node (lf 10268876937) (lf 116560312827956) (lf 10268876937) (lf 10268876937)) (lf 105016045559979) (lf 1126021967331868826) (lf 140204310388927)) (node (node (lf 88521357631641) (lf 16913031292) (lf 88521357631641) (lf 88521357631641)) (lf 4362575905) (lf 130307766132933) (lf 3277083))) (node (node (node (lf 86321394720901) (lf 3359091) (lf 86321394720901) (lf 86321394720901)) (lf 837765199746654370) (lf 14027432133) (lf 139104396091565)) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (lf 3959840787) (lf 122610110881943) (lf 974951)) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 105785658228184424664121374) (lf 1024113)) (node (node (lf 11476983971) (lf 15033172047) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 131407143526599) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 126458199326806) (lf 11611185285) (lf 11611185285)) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 1695903) (lf 10469212167) (lf 1695903) (lf 1695903)) (lf 130303739076749) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 5973385289) (lf 8255135803)) (node (node (lf 1302559) (lf 13422362688) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 1013431976446263456) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 138554572243056) (lf 15503515811) (lf 15503515811)) (lf 119311039013063) (lf 16040960235)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 14295916691) (lf 1085498367919587536)) (node (node (lf 1253401) (lf 125355869110316) (lf 1253401) (lf 1253401)) (lf 1499317) (lf 977398781112287384) (lf 14020088513050138345532)) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608856825886) (lf 15772442787) (lf 3326223))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1400875) (lf 1679555) (lf 68726792233005)) (node (node (lf 46730922074131) (lf 85772107743256) (lf 46730922074131) (lf 46730922074131)) (lf 16174686381) (lf 118761551708308) (lf 2023651)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 51133398294557) (lf 1148555360443678910)) (node (node (lf 123705863938201) (lf 13893173320) (lf 123705863938201) (lf 123705863938201)) (lf 680003) (lf 1044961022799544484) (lf 3457315))) (node (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 1062963875027648652) (lf 130307497500845)) (node (node (lf 99516339626131) (lf 138548666662936) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064438813) (lf 123710025195679) (lf 8389402689)) (node (node (lf 1351717) (lf 15436734566) (lf 1351717) (lf 1351717)) (lf 97926681115943859833552900) (lf 9076870068535266394278) (lf 3506487)))) (node (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 125359358771296) (lf 15369281669) (lf 15369281669)) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 1140957193) (lf 12080701492) (lf 1140957193) (lf 1140957193)) (lf 8707709974640019669132) (lf 132505178546321) (lf 9372026984762365821102)) (node (node (lf 84023517438318590189256710) (lf 98967589650476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 6510288921) (lf 16980598971)) (node (node (lf 4228112411) (lf 14362001472) (lf 4228112411) (lf 4228112411)) (lf 139100905906333) (lf 123709555343520) (lf 3522821))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 114912455598217) (lf 16040943843)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 8043744303020015894674) (lf 1085497268139327664)) (node (node (lf 10330573011789929414664) (lf 139649520484396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1531963) (lf 6241869851) (lf 139105000063164)) (node (node (lf 18144022470681) (lf 15033983072) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866543) (lf 59930162520101) (lf 3227927))) (node (node (node (lf 10268778629) (lf 3441003) (lf 10268778629) (lf 10268778629)) (lf 58827831877675) (lf 1925327) (lf 132507057873069)) (node (node (lf 15944596496389) (lf 102264782405656) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 1761367) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 12214337590) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029082) (lf 53332555702301) (lf 9408965512754617893054)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 57731273482311) (lf 3309863))) (node (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055082509) (lf 909391) (lf 9298240007368015970476)) (node (node (lf 117108525703317) (lf 100066027552796) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 48934106603593) (lf 17114783959)) (node (node (lf 85837127663781805736230924) (lf 12482895930) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221912093) (lf 140202699612375) (lf 7584096321)) (node (node (lf 29140078338053) (lf 16913129596) (lf 29140078338053) (lf 29140078338053)) (lf 125908377215173) (lf 9076870067985174806694) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f4486889912061dcc48d87190eaa1d6434a85990b2a06b452e4b978ef6240a40ec0b5056e026a3c2c785103a1152261c6d30986170a5cac2e106d20c1a5c9c5a30b892e461938325023608b41158a8a971f107c30f841a971b06cc0b84b478e821cf432e866d168d2e2e20c8b130dc617ea315c62b0c5a170a5c4c4a909c92e1e21780a508592e16074851906121b442664b838e260d125c0ca85060d2dfe34a82d30d7920c6446887d10612df637a83b5064d0eee1dc809b02c20eec1af43b984c60ee25bdc3ff0ba52de620c84fa96ef16c42ea481f903e11525bac4190e0617ea1dcc3b906b92dce1b5898e96e31df45124b6f877e0f0404d4b6d9346199c4d34b6b8eca269a5b4c5790dfe1d625b3c3b513552d9636f84f496c709941b14b6181fe2d7e25984d696bb1c7c3928a3a96b71df44b64b598efa261a5abc76912392cde1af8363035a2cda5aac2cf01352d4e1cb873c96a314cc07f8154969f0e745854b4d8dc6135a5a5c4910b3d2d2638d8b478e3a119a5a2c1d71687126c29a859e96830de41b48922967f1dec48c4b3d9532133259dc1d70b3d2ce61bc837d12792cde15d809a966b12cc37f84f6966716b42e9421184220c72598c6750ba91f4644587d0965f199c2ea4b2d8c8a1ce2595c2d70cde1afa594c5950b3e06bc0ee4b2788e61ce2570c66f05ae2b82592c66715b92c8e51b8a390e3219d439c4b218d221d5a58fc66f15b92c761ca873c96371dec4664b198ef6278a58bc3a707a12c5639283649627106438184f6962321fc5418af8961f1df43bd8a22961b1df44a94b0b8e321cf2584c6d506bd2c1e4d28b0595f2268a581c3ff0bad2c063bc89a095ff1d9c4d54afd95420c2a57dc2df06152be62d186050b8d2bde00d83db07ba111a57aca850b8d2bce42b886d10652bc615a81ad01351f4e3d087d28fc321b43f04a5994b22152577c88b10a92bb62898ad515b52bae337873a95d312d426b4ae78cde1d02561c6e30b622b0c26c4ae58a022b8e25484cc95c3126c35f4adf8dfe13d256ec7190e712b6e2ae8513099d2b6623986be8f97221c3e54ad781f62b0256acacb0e192b4e56584ce95a3249416b89a6959f19d439d4acd899a2b2e5388878936f26dc00d4ac989361122563c8b913d6026a562c49b0b3d2b0e07a801a958312dc067497b92f6229c00d4abf8676251255ec1b502e52aee1938ab9827a2ade3f8888f0f812ad604484550f5e221c40f44d18dc613442eb485190a62142559c4b309ed1fe63d087f895631c7c3744aaf90fa21ea556c5ad0c3217da555ca9310ed2aa60d880c9025d2a9e25984f4954b06cc2a74aa38a1e276a550c7a10fdd2a7e25984f0953b1aac2cd4a9b8fce222c3e14a9992fa1fb254ac0f5096e135a356c9970d5a1dcc4f24a7f83b6026a53ec86f0da529ee04480590f5a22143d24a6f82120c723dbc07305411e5604487950f6d29b6100830694a707bc1214a518fde1c343d0888293af19ac11185d492fb1e7441a496385c20c22444c88b11112526250859a90b72a3c43b46ad94a61a444f0868d0d2a29bc53f86d90db61bac37f870112c61ab453e89488d5b1a0c39c86450cce277c356866f12561aa44ed88b113ae26bc4cb885b013625f423389ad8cda1ce24bec5a313b61cf41c8897d074e0b9c2a789ad035227645368a5090b7168c53d887710f222043d187970f3a216c42a87c70bce171411481f704aa0cec02888e70a1e046409f814101a2071418e839d121129fe52986950eb229fc39c873d0d560e4454a833712c52a5e25e86e8952b265c18f83c7035a166c3be89dc9527223c42d4a9190062a3e44787f0951b21ec43e88069517001c0448787110e1eba53fc75914fe2522544c007150f1e2c3c44a7f94de294c34889e114fe258c53ec2df0e721cf4322866714fa0d9c4ef83070b461714542c7eb150721b442b4a8186ce1cea53fca530d2227843778a6f0d2a22c44eb83bd078a265c4be809b05c20da453d88790f2e1f9c183873914fb19bc333892b0402277a53dc70d09fa1df44ee84a10b2929e625c84fa94ef0b7c18448098f42202253ac10f064d29be529869114de2782539c3bd074129c6445882e94a71d5437e89e114b627945298a6f8c0a277c535c6670e712986046808f078d26b629d89d5135a22bc39e854f06ce0e440ab8a6b12f9294e3aa870112c6296c4f28a6112561bf44f086ff13b61d6c1d286eb0db2275c4d789d5135a22bc52986450cce197433689df08ce168c29d873d0a9e0d9c0ab835112fa0b9c53589d914da1c3427e850f09aa135c4738101081d29b643b88790f461e5c3f88855064e17142e1811904020f8c47389490206136a535c2e70b461404386887710f21e8c3cb87f10ff621541928327068e17142e1822b02361c5410183ef14d3001c22a878910ea2082533c79714cb21e438647e98f321fa2531c4a105b61af23c9c0070f2a1e4a530ca530cde297e52d89e494bb128404d4a5b8ee6265a52cc88b10f1294e529899694af21e452ac88b0fcd294e3b9873913c9294638684fd0b32291a527c2d70d712936390872308cd292e0ec81d10135118e231801a949313943688326948f291c283851d13b5291e509850b13b92916283851f11d9290e5028507140d29061ff84d4947f28f45148609145528f630786051461) (ReplayFast.packedGroup 6 0x300e28a81cd02792fd62ae882297d7171c36684cc904714444114b3b87d22b8a411c3e9099d207610c85d48f3b1c644d5879d0e32274c50188231692207427e85130a36289c47c84911675207638c89d314062d245f8879d0e32274c501882312ba2fac50e8b4917ea1f9c3cb8879103a180430f870d17ef1bbc51a481d940623543bd877d1472289c249852916961adc35f81d110392eb636e86d50dde1bcc51a8bad12ed2f7636e8bdc97eb1c7c38c8991172a300c0fb86dd040228bc5eec6250ba91e7638c89d31406208c4ae871f13220b845a4870f13ce1e7451a8c010c1a21dc43c87a30f2e1fec3f38bdd13560da45ca830903ee034414f893f17ee2fba5eec71913a6280c5a4867317ba168c517479d8e32279c28b882312ba2fac50e879d17ea26aa602c1f706152fd638c89d314062d2446a8be10e1a1dec3be86011472289c33684950d6e1afc34982db1496026c2bd859a97c31c7c38c899106d2274c50182e116921c3c36e887710f21e8c3cb87fb0fce2e5418481f701a22fd414f893f040228bc41ac6190ba90a7e1cf829e8f3b1c644f3871f13221b0c36286f312ee26ac3ce860117ba1864602479d8a2e1c644e98a0316921c7c4c886dd17c2184451786730baa174c0fb83e3172a1fb43ce8339106a23e4603c0e909992f8628b87190e3e26445ee8be1180b28bc1f48bfb0402300e49f839f0e812fee57a8b9497c31c645f58a1d13a6280c5a4871f13221b742ea85d303ee0f8c2378b950fda1e7441a84cd0ef603a451c88f90d6e1a4c5f04bdd8e3e1c644c882e113a6280c5a486450ce619e45f48a2f127e0fa41008b810b85208e38c895d0e3e264417089d314062d2436e891d06e603b418487e70fda1e5c3ce8879106a2fec51a882313ce145c5ee870d0d8a13341f183e9145e19cc30c85d297bb1c644e98a0316921c7c36e86010c2228bc3398bdd0baa08641d048238e3e1c644c8837301da0b845f58a1d06121f943d187f10dbe300c47c852d1626208c087812912ee0c9c1d389aa98071c7c38c899106e603b41708beb143a0c243f6879d106a1f9c3cb87c30c3e146c20c871913a6280c5a4871b0dba1b542fd85f505821a7c33684930d7e300c22084450a52014451381c70285300e50188d507c62b6c513852916962f3c2ca4bfb8e32257438f8991123a0dcc07682e106121f9c3cb887913a6280c5a486dd0dde30044f38c0311f2146c38686010c12181451c8a2f0cda2fea601c71912ba2fac50e871f132224741b980ed05c20c243f3879710f230044f387ed0f3a20d44e98a03169214b40328bfd144e1de456d8a3907c6124c313844a98031bbc28b8bff8c1a1c325feca0311aa12445f689ab03a61dec51c866d0c4e2eca5fdc3fb0ba50a7e03d8193053e055c12b834a97d7140437884df0e3e1c644c882e113a6280c5a48be917d603b4074891d11f226ac5fa8741073e24fc5fd8bef140623544e986dd0daa2fdc3f3879710f21c34300877d144e2fb424a89e708361afc308860d145e28d42ea82450bf52fde36e8bf697f7075c5fcc77d144d2fde18381f7040228bc31185d497eb1c645f9c9d314062d245f8c66d17df1dec51c4beb8e321c7c4c889d314062d245f485010de20b845f5866d0ce619e451c8a2f127e183c1008a5106192fae38c871f13220b844e98a0316922fa45f54bed8a6a2d2a5f5c4a90a021bc438786dd06121f943f387ed0f461e5c3ce886f10f220d4369870d15ca16f430083e30ba628ba5f4c36706e224fc33c8740974f1c644e98a0316921b7c5d348238dde1bcc51a897702522c4a3c7c4550f1e208a5f3c07b05411f1e42987c697cb1b7439c4be38806175a5f0ca0311aa1df45138a7f0a56167a5efc39504ce0a7a5dac5ad0c322ed253fc1d314fd2f76339874097b716b438184190c2e17ea5ecc6f30a3a1c325ebca5706112f5652b830697a703a41874839911e20e25e8c387060d20063d9886710012f3e0d780b501352e7e36f8b9e979b101426a4bc9896a136a5e1c5ad07fe185c2eb4b9f89aa1c6c38e840508cd297610f840b0bad293644c8907121a29743008b9f12262f0c48486131232183448b8611122a16b45e48495149a2ea25e5c71d0e71293634886fd149a17d43aa857908352f2652e8bc31212183448b8611122a16b43098919173e244c300890d120e22644818769123a1a4437e86b70bea19a420d8a4d178f15e43aa4bc5824e13d25e1cba5175229745cf89130c02243444c87191786245430786051232245c24d8b7f0d221bf453187570eaa06ec04d4bc38e321ce43338b9897831a345dfc65d0d6d2ef634585b30be92eee2b984b909e12ee62ba8754976f12d426a4bb5841e17525d9c1db0d7e2ec6169809a975f196c2d785d2975b106411e85fa9757040426c4ba18dba1d5a5cbc3e315c9297652e8ba096431c645904a5d94ba1bc448886ef122e1bb448e86eb172e15e448c86910eaa1c645d24a5d94ba2ea648e876912052e6e31386be94bb1c3427e890d120e297448885070a1614044898909121e2ea45cd859509362e625d4c6df149a2e9e1fc84d497371c3452e89110a0e244c5cc8575121a241c5cd8ba592362e8e3b9890297371ce432e8b9a94bb29745d0c913173f1df44814b9d893e026a5cdc66d08cd297637f857914ba2e665cb891894bb)) (q (ReplayFast.packedGroup 6 0x9940fa4c2580e607540ca4c1f910a1e0c00347a990ea1ea2565cacb0991307637e86910be9305e21684e31072205260ac6d5135930462548c0986122a642654bfd86fa26aa5f9c0e117a1209e413845497d318dc35e4be185e60e3418e4bd182862a6c1844bb385c20da41844ba785be0ca25cfc3a706ed2d2636c84d4952303841b983088497092c19a4a678966149426b487d81d2050a43dc4a909fe0fa42668af30b85215e2d485ab14d121561d382e707a22a441bb48318d92132a3f3c2df17a11f2608a811115151f161ba89628f3708742eb479987d230223cbc30b0d4f1b4426545ed8e6e20c4265437782321bec193429f882a17a20e4c87d0f89054638c8a0313a6130c5088b490e3e264436f86dd183a289c0a88a2f0ce610145cf85d30bb21d0426d84fd0a4618040fb8367063628744ae86f105c22f520a8c719183a289c5d988f91406274c2618a1116921c7c4c8870f0dbe05444ae8be906ee17b426b84fd0a5e148c4f38a1d03921bc4533829e8bdb1c6446a84c3142203442f68ba71406274c36f8bb306ee1d045a48c1d144e21bc0c4815109aa101c08680c10daa1c742378595035e161c27b841d08260f8c4f3895d0e3e26445f482e111f214840e483090fce1fac3cb879b102e21e442b842d0e1a1b0c2e185c70d4e080451c893f0c3a2caa2f6c71902a2257438f899113a6280c5a48be905c2307451384c3142213f4297852313ce28740e486f118450dde38c871f1322274c5018b4902a225745f482e1183a289c2618a110dbe19b433c8473147224fc26a820109fa148c50e860f0de22f520a8c7191406274c2618a1116921c7c4c886df02a20d9c3a0867908e624fc26d8377021224720a8c719183a289c5d98a030e36274c2618a111692235438f86e10dbe1b7460a8a390cda12543a0839d0736054426a84d710de2ca420380fb0636023c05a801b04e61afc35d81f50bda1a820a8c7190986284460e8a2713a6280c5a48c15147219b43a089ab073624fc1ce891d092a054438f89910dbe13f4297852313ce28740e486f10e1a21e443d87970f322154403831709b60f8c60883370d7e25dc1628b168f431e843e447af8f5e02225eeca9b02852f662d185e497671c644d5871917e62f6438c8a0313a6130c5088b4911aa1c7436f86d50ef61df451c8a27092a14c45ee859509ae05140e98bb30b0e187420e84f697b31c642618a110a662e9a5eacbd50e19072638c84c31422274c5018b490c22305c2028a2e82a31c644e98a03169205442398741039225741ce833b135624740e288f883931c644e98a031692130c5088151080a28bc1fc89e70c2211cc3a083670e3e264438786df17fa135c27e81c911f20a7c3cb88790e1a1bc450e852313560734513429f85c21f9c3fe8309060e03840fb8201053d072638c8a0313a6130c5088b4902a2101451783f913ce1844239874107c606f419c8bdd135625dc51381c917b2247443c8be1073e1e5c51a893f10aa080457c4bfd880a28bc1fc89e70c2211cc3a0846f037a134c60f859f0fce289c3cb8bfd10f223e45ec8c21867225da0a8c7191406274c2618a1116921c7c4c886df09aa136c0a884fd01a223e45fe8a270a5e148c4f38a1d0de2305c610895d05c22fa4611ca5106113086084891d038a26aa60fc0d106ce0c5c4b1895c982f1c644e98a0316921b7430086130c2228e4517866d0ba52ff60e689aa90df1b7c43741518dbe13540a884da97bb1b7c298886f8b3e11bc26a479d836a05da261c71913a6280c5a4879d0986279c5ee8a2f10de146c19d88f897bb19cc10e8bdc97db19e45f347f190b61c323d1c7f10c0a1e8c43b870c975b0ac4139486f8e3226ac26189e70f3a274c5018b490e3e26445d686010c1e28e43368493182e24fc1b58c19183a289c3a086bf073a0b1416d891d17da0f4440387990f8a2ff447c8b2901c614a409e8a1d023221ba60ec71918371df44d54bad8e32274c5018b49182a28e43368bad0e8130661d3886e975b1c6426189e70c4e2eb4386887b0f32201c4d5871f1322305c49f836b13a6280c5a484930cda1e741ce891d0d7e0b143be8a2717da2c5c4374bad8de22eb450e4bed837a07145f688f8982f1c6426189e70c4e274c5018b4909262caa60ac71918271dec4d54c0f88e21d02605c6f109521c3456584ca89871c644e98a031692130c51786730f3a302c4d54c0d8c2a1752605c6dd043a17543118bee89871844261478998161e5c43c870d0d861b142e38af30999130e28b83e90f3a1c644e98a03169211a44e888d31402130c0fb8c0d10f21e5c42a87890b962474322839d0e81303628b8c1290df0cdc4bb44c38a2e0fa43ce871913a6280c5a484690e3e26444e888d314021c3c3708337067625dc47c82e70de61c3443b88790f461e5c43784c3063a0e741cd891d127e038c60744c390aa20bc3ce870f01a20c5c26684cf0d9a30342614c0f90ee21e43d1879710de20bc42a8789099a133c10181fb0d8a1b3436884ab095a303c2614c13866e1c343c5c6f312ed1e2642a882f1816171c07580db0d9a16942d3800709921e242ab878b1043208422a4c118c020cdc19d861d12ee23e451a81c50b462be458b82810b85303e3258a68981b19143a04c0b905e21545f54c098b46170a2c5c58b02790a7e49f829f1239) (ReplayFast.packedGroup 6 0x32e60218041027d205e5778816996f21642e34cb58ce61984651c94d194532ce31b869c996307340e28912995f259c00c800f002e219a656c8390f8132ae1f485c690231d5416187588b171e4440883d48a2b046425485150fca1fb441c87c712fa222c2c584ca9927003c6494ca9836606ec2a74ca7925e24ec3368c99801e3262652c017107d328e00c8017001e217a64ec019002e003c43148998e7a1c743a086790cca266c64e80191131328638a8344992b260464a4c9f81d20c2264acc95193b1cf43a0871b0e3a19e40074c9b832a064407b81769933005c00c881e992f1b8c278406780ce0a2264ac73d0e821c6c38e86791927006400b897a9923006400b884c916f006445b4c8f8fee1f542734c858c8a171262ac5d70baa11cc20646f58dea0c925c7c6fd0d2e17d209ac1b1019204d258ac39300e60a62584c6df09ad053e0a78254954726f44f788bf1515294e250859e948b128435f47b787261eda4e9c6970b66190a33dc40b007a19ec150412384ca048c00c49cf90da143c42e49cb948a284c28788ee938f0b7c472830914aa1fca4e1c7290a9d26fe4df8aa311cd26fe285852111d926ee27984f50e06105a4dbc5af0dd126ce17c83bd162926be18082ff08c1265617182e51511258623984da81770be41de872506b9016e02d80ba928f1b6c584492985fe0d8a483c6e709b5239616f832691730b7c19245f98bf21b5c2fe416f82de118245bc017110d22d637382ff115b0f6c26d4209983e2a243ec88210ca2082244cc01710c50eee1c983ba91171bec642401b919a006a439c8c110e521c6468887090db225443648679146219a431c8ab10c5217e44f885e910f22e44db485d917a2172429c8c910a5213644c884c907f231441f482591aa209240fc89d103d206e458881a910b1c7462a487589062e3a233c8b708cd206645a881887bb013c1ee441f809a294a20ec483083d106e241841a882f120c20e43d588f60f5420b4467915a119a00cc01908cd003e0078466802f005c233401b9396006a439c9bf003521c64e7801a90db239400d486792c2006a431c9950035217e4a3801a90bb26ec00d4853938e006a426c907003520fe4e1801a904b274c00d481f9252006a40dc9af003520664d9801a88c3118400d43dd87ba006a1efc3df0035115e22b801a87b70f6c00d43e187c2006a22ac84d08a902264268088800f21340034813909a204a3c6c8670f191efe43a87be902321d4408480b910e207a3c3c8870f0d1e7e442879e8ffb2214431402d901600b23f1c80b0fc51eb644587ac8faf222c3fe41a790a6069a3eac853107d1ee6429881a83cb21b40f247b590da21723d8c86d10311b4e43986d28f5b21c4369463590be18d222ac82508a907963eb81e4834f1f540d340a98f7202a2044c7b501111e7e3d680888f231ec4044402d8f3e00b2003c791000d1e363c6800697231bdc5c847c980861f221ddc2f90775215e1ec8856981714046054b4787b62d1a561c3e1158529ee0208a7a990b140c642487d8a3621f25c5c7031715315625a854e97bf19945ef4b938c0a2e4a5c7c3dd171d0ee617c83b896fb0b9c5be422f808a08ba118c04504611a2623f868887eb0f4c1fa457188fa15c22b6c47d0ad915be23e856e87ef0f4c1fb43f387a60fca02cc04100b1015e0208056882f011c20b448f88f2123a090c0430241047e021811e8ebf0ef43af4bcf890a2f3a206c3db0819129624084a4894712042514131809604c209ac04b026904be025812e8267012c0994a538572294a34ec4870d39090e02682429487315452144bf87be12fa207c3db081d1a7e243869e8b730f842dc4587890a161a2c2c4850b09107e1ee841e88370f7420d46a1890e1a8220ec3dd083930b615e8c2c9553012c5544c8d893a026a645c5a30bcd32262bc8598990f1c0c20c85f4990b12a408c84e48f671ecc044475f8e021c943af47878f0e001a447c87f1506172a3ffc80b0ffd1fee44787fa9907091c19a4af1816a2bc25aac2d516a932062d881f498ff1b742fb4c7d8d9e17123c1c00704121e0c44287d898f715e463cc49b0a52165253ec88f14f931de16c82d1013531d6132835c82471c9c1ae40cf824612f40674a8785aa026a417c15f000e2a1c3e647ef8e1a1a9e44188791016222c3f7882f0d4e0c22639c04b009a2354380833498e31a5435d48a79302229a637c2f918d70e4c6354c6d85f231ae393826706b931a6346875698cf19ac2ed4c658c221c32631c8791801318636d835c98bf13142644c5d8ee2268262dc66b0432176a62cc6970ead13e624284810b3913ce27986d909f1315e114832490031c0c20c84f8876f0edc40080888f67219c3d943618d222e8460e435b86c21b841ad478b8dda1e2a62ac5130a02284a629c6f10de625aa628c6710d7510461ed8410989f186c626c6910d79312e03180ba98931a3432f86ba96cb1bfc2bc852916ca1d6253ac3a514e9131636684c50b8d311e3b089aa988b12a42654bf78dda2fda621c6f312e131061e183c5013530fe41c88768ebb1dbc4d3475b8eba1b543ad4c3d8c4630ee32d8c398b5e175261bc4a909cd30d631085d298671b1c3628c08986316b460e48a7914e026a617c9791356257c3928701077a1d62616c64104e130ae10f85d49853082c1328298984f))) (q (q (ReplayFast.packedGroup 6 0x8f43828d4c9c0703a41f484cc887713ec21d84f49c0318942e94d4d8c3235326ffc5fb0837013c20d4dfd89aa135c01d80c107c1180e100864f0c052fd60718bf49bf716d411b85f69bf312ec09584fa9957181c2d18caa9bef0e4c0b28192853f181c2d1829e9beb0f9c1f68a689be71c941de87569be31a1412f86349bdf0d9c4a28903061a08041cf892480df01bc0c54ded841a086c1ef4d039a06139a6ebc1f9151103260648dd69bd716f453e4b2f843a2cba6f4c4451bcf11cc2084de587e229ea6f1c419088d378626b84d501f60f6a6efc6950ead180e2d186030b8937760f882f710c5376e281899e9bb303f403c818c9baf06c40984dd581fe14cc26e4261904209843c84dd38a46135a6e8c5750e461d623bfc2fb07b91dde3bb877f146d373e07680e111d537361c4837b135132462d6821f041e0f742fd490d921a324269bc4b30a4634da2fec7030c3e10642fe4dcb8e3e1ca44f54dc985760afc0fa4cf18e461bfc6784a7988c221741ee804b0dfe29e26e3c467002e00641ef83dd10ba15e437f84fb09e214ac097430380320c0a6e2c4bd0186153a6e1c017001e04326e0c2df0de62f52181c017001e119c1818842958b14bc5624dbf899a1b342e14db98d8e1b3c6dc870c9b6336c44bc4da9965a2e4a67fc6f305be0e146d445a58b4a33fa6dec1510e7136ee60f880d07e536e652c85c49b6f08f412a4db182f20c146d84db589ae135406883e315ea0c3a6d8c7730ed236c44c783a11b3136ce6c9898e9b4b36943bd898c9b631dcc3bd8769131e263458f8990854f0a9c15285e69b5f187460e4b218dfa2c826d6c3070d9e171a6d2c70d0ee61bbc378898f131636944c24dab83fa2a226d4c20117a9369e30a8b3293af18544eb4da58e061da43be899102a2261c3488bc69b471a2c2d98c869b431a2c2d985f69b3f104c6b44d9d85ae2f9a40ec5ad0cd620726cdc3670e792e766278d97173936660a8873c9ab719746ad4c318c2a30c26cbc6910dfa1d540dd87569b2b058c2a74bd78e1a0b7c0708bd69b271dcc4bc4d918c4e1af26c7cb931b1b29643864d8b893616526c4c0630889361e43b8c009b0b222453884c90d921cda6c1c2df060d36060f083069aff1e840a04d7d882a13a26bdc8470add35e61f184d48feb1be408c850d082a35e427386d10d9a0ca43fa85e89af31be4420883d0ff21ed419486cf0bd135de2bc84f109e61b7c25d812f036e1d626bac6d109cd35ce37c8119082a30da6b8c0d701ce1e1a6b7c0ff09b9205e2e188170859305e1f48c1697bb2f7418749958f5e1e443c3899501aa0c226b6cc7d060d35ae06884d697431bf43488ba10bfd1eae27b84f103720304097406d8f3e1eac0364d698952138a40ac42d0bca2a4c40a4d67896613526b2c6cd0bc9358e2d986e89ac32a4c2f24d5f8d7e1adc15b86a087eb0fd43c9880e992b32544914d5d90b22a841874d5b8e361cea6acc0e9138d355e2e18af309913556100830e9aa706bc2c34d5189ca32b409e4d4f838e04f25a3c6670e762d1c36e85d29a9b16b42fd4d4b8dce135a6a4c15114d5351e3118b2e9a8b0df41b7894285732a6418441ef857207ba59ec0e5167a050c3e18a5514e20c2c0158c069a8708141854b3d8046009459e4d419a7e21c463ac2ff18e934fe180816506bd34661bb8d19111507be0f7827097630b6c5d84b8594aa29c45c24b3d967a0c2a69ec1ab025d34ee24d844a9a7303fc26b47f58f6a1fd269bc4d51a6b135c699c03b081d32362cc859f0afa3232698c5750b3134be25784b114d134b613681f49a570bec17e83da9a5320842b587909517045c0898a8a9a4f0ba417587869a4b046428787f10655314616c849918a1348e1ff8d1d0bad34862bc8a9e9a3f1c9c1de870118d1347637184d89a37170c36684c89a331f543fb4d1791fe04144334d15825612ec5894ae38a062b8a689c39901ee0c72622c503188918b63168a7c87670ecc1d887909a2312f417b86e89a0f341c4d24d0f93ba106450949d78b5a275a686c4ad0999342e08280f7110d342617685a70f590bbe17784ad0f59341e24d8c4e9a0b16942e14ce585ce04546724d038d9a17a2680c68d0e421d5267fc8210b4e2a22679c57919e5218638285b5047e17da32cc36f06ea251222ac65908aa218267ec4ab0991232e46589c9156933ee29089d899f30f5c1e984c899ef16b430b85d499eb27c44e088c3156933ce294859899e312e43744cef8e021d62676c05502852de63818b7899d71a445194ce98b36339e24d89e499cb0ecc19349eb93fe0064007801710e122de4f588b693e733744f94ce3993a19b44d34ce1892a166a66fc66f0cf2329266ec6670ce632964fd8019001e005c00d49f3945627cc3368019001e32924aac9590cce255266dc6f11711336624d859a99af24643338914913322644924cd585c2327a669c6f3128133462358566908b0e74481484387be0f84374446b899611ac26645678f1e21142b3456d8a7a1e7c3d98843109615b42548ae5099611ac2b34ccf8f0e1f72666c3d707a6133229ec4ab0a7a132a665c0e91765332626683f10f0d331e087813c998b12ac2a884ca986b0fec61a4cc387f6185c2e94cc18b42171265fc2c30d3d32f638d86610e7d22de00788b699770e7439e4c9d93363272648c00f1921) (ReplayFast.packedGroup 6 0x106c5d88b9c980b1bc437786eb18a6285c50d823d18093a5e74b8a2b0c22278a74cc3bd05f20cd274bc6130c1e277a60dc23d0efe3532602c71906f60da44888985077a0be46028c1a9d2b3a1c2eb4c1b872e0d7a602c0c90669300e376812b9836289a030c0e90d8e1bac087812b1806210c3e1806114aa301412a4e9389761ba23bfc2fd0efd3a4625c854e9d1f14bc5a5486f8a4621ba2cec5290b393a3620c845c9d17003c00b801910b927de25985230dd227dc6b34e89802e003c00c88729d0f102c2028e8588ce3a0e00b801907b53a0600b8019001e214a73fc67315b939f62d886e88cef101433b85da9cf71a445e34e79893639ca73bc7190af212cc2918dd315be35dc39e8599018206240864e7581820432739c6910c361ada738c61b183939be20084dc9cd31c947344e6d8032206a735c37d06d224a44c78b5d1cd30be43744bf395422fca567c39f159d338e4d3865d19c5399e33684930d6d3996025804f09ed160e62087590eae160c731c695013538be36286c7145a283c71789e489f3292c27c455b93522674074855b1865398654c85189a571b143638a071a56281c28c8a1e9cbf16b410c85d69cbb288437c896c9cb71c643aa4e038d2217da28cc5191c0537d6027857916d237d462049ff8d8e27fa72cc72113d5395e38c8d59873e1cf2091c4b31ab1025e04b81229b87025c6e14dc7812e371a181c09706052e7604b8b9c968f025c5a34bb1812e2ec2007c097001d005e04b80168033025c00c4af1812e2bc2620c09718812dbe04b8b6e98ef025c63b4a7f812e29fa59bc097166d0eee04b83ba8137025c04d4a4b812e292a6f1ca3306fa26921fec06107fa378a494c92912e939564af86f91349394e4ba86fb1435394659c89a9070e2492727c107080e1372726cdcd12360df44814bfd97fa28ea717c5191c5e327a601c0e9180538be54c8e029aef135401d84d69a67135426b8b271a65151e2a386e89ab3149452049c38972270a695ca99193d2fce1b3830693ff07145f949fb8c36126c22049f789ae00ec695499b87fe13724c0c51b0e19025e04b877b1335259e1f18444929b00f4207492f870a29da447c0d501ca1e4a3edc1191ab11eee00387db040d1e3620a84e281e31e343dd80f0813308746a340979336026404b89fe8ebf0e5c3a040978ed2025c6de46f5842a2f82243c24d0669121617386f4890738bc18744818a2e0fa4447870c88bf043c27d445d8dfe35da04bc9fb012e117466f80991c49025e04b89fb049a120424382470d79025e497809713fe02663b9899a812f27ec24189f708ba117c4f9875f0132025c4b340999302266c1b5848313ee191404c8337129a0b8450183068133080419b894c812f266c04c8097090a121c18f83c71c9938f60e288548ebf38b432283670722266c4a682010ebe259c6c18a039c7a1faa3afc485090e1d7c5014e4d8eb6280e3b48a029b931b8c27d44838c3a120a614c20f041619f2613c37905be2e06301820117012d8e38f8b5296ab068409e432b8eca28d2191c32b0d8e0c8a54dca9b02792c56254811909cd2a1e60f87a492530df44af4297846e309a091c265002600345b18393052e048c1ad807b02c2004c5aa8c28887310e42fb841c852f004c14b8b1515e20ad449481b3150d24a61c9819087930b7c1bb429784ca004c0068b6307260bfc03d807300322dbc2db89290e4e06cc1dd83c91b920b0c14b8642962b0994009800d16c60e4c17f820b18522c5403d80190b6e24a46e481b301351bd61da86f49c971cf439c867507412d8e1c981690e5226bc5b14e4989861cf2723c77112e9391620589069c871af423886b89c83105c27d4e3f955e1c3271eca831725313630a8c4c9c77184471cc3e90a2e36fa57ecafd110538de346875a90d302244344e358dba1d62634c72118d11e5e538879692531c9c4944e3384c60a62718c72902d20d7a717c3670e8138b638f873c9c5719746574e298cd2196c4f54e278af214ac2cc4ab7956e0c9a613c2ff0b6a082c6134e258ce2197c4f54e2382d2064a710c7270c7a0d924e1c1691385387e37185d28cf7101c33d4dd38966374a696c5b71a59382e026804f0bf1120e24184870bf115b623e856c9beb013c7054def908a37ba33dc0370cf534a61e98df494931bec5244d258df63492545c0431515323623e8d2889f313e46464d658dee35926fec6e31bf9207630a881c9b770f4c6dd4d4187263502697c3d71a5d232e4fc88ca82470bfc0914c918c3232426b9c4ff1ae536763388d9c86c31bf41b04a9185c22a4245ac30111691e663038798978f1bfc5e34c0d8b5a3032696c2ff1a59344e17b8d12998716b46614c358cd230d266dc50119b5329e66f8ca69c1f14c47074df98e0e37e26d1c61b1b45369e3338da69a1704246854cdf8cca337a66ec66119b9274e39089d2971f16cc5c74c99925e3262649c9811925372e3938dca90eb013c43a441d809e107220bc04f082d3846501800f1c2138761bb87f90da5386e36b8c549c33099c1b14e1786d20e9c4e34d4f858e2ad2284c1190a12353a70ac3ed040a171a709c6d909ad38465018019002e2092707c6d91a71383623784a49c17105c24e85949c130e7c332874080e301c401e828d08ed182e30584151acb20e45498d6509cd381e36b85d49c0b)) (q (ReplayFast.packedGroup 6 0x1d6a28cc0f310c506461b38e48817f15cc708406180c21b143638191017e3a7c5fb86ef134a21d451487751416327c3f6897d0a32278429485790b2a126c621c77b14611dd605f806117ee3a7c2bc86eb0a462a7c20b8d8b017e01845fb8e9f0dde0c1409b8e77146626943ba8a3090eb02fc37789a510ea30ce3b98a3290eb02fc37786f312e2018437688749807198439c487597ee3a7c2bc86eb0e32396c5b483c310ea27fe3308adc90eb352434e40bf817e3a92360c5291d190ff63b9897484c31a4436040bf8322018436286c70dd608f405f82610de20ff443a899d133e26a464f85790fda325c4be89970a32268c6018aac90eb08f443a89fe90c31dcc43049ff8dd601844ff8579192e2ab43b98e2e9837146c67d46c18c3a1b0243ac7730d2221863bd8a368bff17fc43a85f687fb1bc413080bf032201841fe899f135215e429184b315be2184601c6910eb92186378899f047a1bac430861d0eb90ff637589ff07fa1dcc03085790a4612cc56f810f0d8e27942908c0306121fb43e3813d037a1662601c4b30a4635aa430c523096639942fb88611bf927fe37889298ee6286a3dfc6910bf11b0663f8bc684c302fc376812193561dcc51d40bf847a064403086c50d8e1bac4948719180631b462185790eaa1a4464b8d2b0a36327c3f6897d180e0f8c05f89970a3204844d140bf8d8a146c3638c9f0fda25f460383e30dd6018411e8579192e1c643aa86910d2e0f0c1de83a5063e0c1439c873d017e29cc0908b1b1601048611e86190b5a175c10f8c9118363a4a05fc0e90a361b1c64f87ed12fa3334362846b0f8e32e452a88790fd2201c3f287fb18661bc4360839f0cea293474b81c513fe155c6d2813d07a2028c3bd8345068e067405f812113f21efc1304d2b933a32fe3bd8a0c992f14a430f8419192e17ea621c6f10e56310a636c6f100c21cac09b83051cee310e4cf8e9b180b1dec50c4c038de2018438c8b2116d22f7e50c877b133d2c061cf8a4b0cfa11c42cd49f78d2e16cc2ff49298dda054437686f1143a08f40c880610d8a1b1c375892913ee284428d8c9f0fda25f460383e30e722f7c4f38519145e18642d68d490cc232fc2fb49f78dda1bc450e88d500c21bac29184b313ee359c6bb8ea10b6a0f6c68a8d3292531bb43788a1d1356235411e819100c20c1436286c70dd62c044948a110a36327c3f6897d180e0f8c39c8bdf13ce146451786190b5a19cc33085d71c2232442b984b90a9e059c7254bdf8a52187c20c85fd08822eec31b84911c2124a64fb86e512520cd2580c6ed0de2287446a823d00c21b1c37582f9066a043c4948a1101d2146c64f87ed0f8e04f40e28b53123924a629184b30dd216d46fe4191832224a43778c4292531bb40c88bf71d3e0184375831f1cd61bbc4d2836917be262a0c8c19116021bcc4944b018dda06443c5836700c204dc18286f3160239dc72489688323018437681370dd60c7c0c88bfd1cd62c0432c8bdf877a2da232cc30517be19641be897897bf3ad44d44b018de2267c1be8c0483230c7c1b380610dda04dc18286eb0e5606447358c051cee2da41de8e491d611ede755837b06d224020c8c72b06ce23544d5837b06f20da448e893f13222d7414b83bb03b20b54039819102d20594412821700b62f7c24b8e108ab71de44b940618de61bc43778b0118061bb4375806113422884509896d047a156c587861d0d2217f42fb89dd0b5a34aa2adc96d13420d9c735837b06fa0de41b48913144a24d44c383bd05f234fc14b835f18da31cc43981690776085c3db800e80c31bbc03080b38efa2692030c0b30a3e2c04030877d0ab50186757823d01661bc460186c70dd63ab46f18c9f0efa1fb44cf897d1d6e265c30f84190bfa01842fd87530096372275bc6c50a3e301c1f185191346369c75340619d5e3ab46018c410d8a147c6f186c70166327c3f6897d180e0f8c378877d133e1c6411e86eb0c3e10642fe80630bf6111434887530dc61b942da80b900c213ea757c6f31d5d378e5808bed8efa2672059c6f30dde300c37686eb06ce39ac05989a512e2378c1bd837906d2245c49c898b012e0ef417c8c6d1a7e31cc1af8853077605a410b82d517da003a735c3050dba1b7c38c87251cd63ada059c0b31d653ade4d4865912f13ad61b4898e9d671df4754c771135102ce3798eaf1d5a300c1de80b300220024009886306d225ea059cc03047a04dc3958c050dda0c143758ea90c3a1a446a48da101653ac64ce836913053abe3be895e9d5b300c5908ea89d5725e41b989029d531df4753406180c23a9e3bc89a6980b1bc4602899e8f6f0b5433c87b69d4b0c1409b833c9d4719842ec4e9f8dde1bc450b4e0b8e32366a580cb0118ba1dcc58047498e4226da1fec23d0966149468a84190c3e17f473284f10bf62e3c2bf87490dca16d442183fd001d10d626b843509b52c0637986f10dde300c18286eb1d3e26944cf895f135212cc11e87191d422c044d3861d0d22368470580b390c202ca580ce9f16013a8630c85ad14ba306c3744e9f8dde2c3c74f877d14413a7e3798b5b18063a6c30e86911c160c14375823d10c236842fb86dd0b5a2dc4059c5830eaa0b6c2bf86bd0d72390c059866f001e3a7611382549d3718743488e0b0de2314c50d823d0e322c842fc8d970786) (ReplayFast.packedGroup 6 0x1b8c2da8f329e97126c7638b289cc312a47308cca9dcb3b947a54f4f8e3a29aa796c6df0e361c747964f4d85ce0dda573c39b15cd3d2e558830107b93d262598d329e8f13ec554854e9e8b19a42ed4f4385e60e3c537479f8f3e20a42474f418cd2174a79fc10b01f621ca6bac119151e20e46ba4f3d81c2271a79dc10703293ce63e0813c9e6f19c435f4f3581f2041c4394d759aea0dda799cd771bc139be26b84d51aee03e41ed4ac387fe18945818ac31a4504060808e6e9e63102c08084dc9e5f00f41ed4f2d9d0e1352795ced103193ca608580fb10d93c9e306860513bd3c3e10d8f0e808f011c02285e89e4b0194791c53515913b5632885c29d871c1411e8334956f2adc78d40cd819a3b0a70ec00f0032210a6f8c0ed06f629da598c61916612e461cb839511f501ae03588fe805b037c01648238a22208a240c6110901007e020801e8c8f191c6f8427d8c0e09f25c4ced51721027e37d8e1c805b0fb4016401f813e007a2d2c6f717110f661ec85a49d431c1475045838e02160a5e2c6ff1789182e37b860a9be31c546f849c780c2271a5eac06117a9344e1c98d1285730b9415c42618dfe09823edc6fb0fb538f61b68e3c9c2f018470b44398872106a777c5ad1ddd3c3637b8f0c8b17011c2c54ec780c63b1a14fc6f7053d1c9e1c987269cd31c047344e5f8c32397a472c06111c922e603088b89b8f1bfc6e34e998e023a6262cc6fd18b127de37e89f6847f1c1411f4e258cde3892714c6671c513b4623a8ed0966316b45984ec987223b22790c0dd1e3f0b94184412d809604b404d4f1d9a4e0c9a78dc1c501c604f2036c6c900d93c6638f8f1787221cf22dcc6390b713c1e32287989cdb07047834b3b85be327a27fc4ff167532663398c989c33005c0078e6c86332d8c47e406b9242228c1cc82f3012e01ac70c83190e5205a40c781d9166d3c561108be09c3323fc1c78921012e01ac110831910ce37dc03d87269a2f321c4f24cd1923603dc6684d1382ca063a65bc07b00e62cdc39487279c321c9c00b406b91fe344c68b8be0805b01ac1018053005a32da13ec3e90b461f5c577827d06893c4e20e8ac884fb1e6413e85c69e230e8439e4be58c46199c5f285d29e1f08344384ac98c4e2b22786c4a909fe1e32785c66717ca351a4b3c9670b8534ee2548501099500be017803b1a753c2610a820d0436207a783c1cb0f5d2dde1098b7699a3334448d4f05866e25d2781c03708193c0633586be99a30414438406d99a220c200fc01f00d9325639e871f19293bfe15585e69dfb19e464e4efb8ce61cfa77cc4ad14f93bde25584ad02bd1f463e8806902f51e5e52a87969deb08f455649b58f4e01621ebc3d707a626d460388e29da71b7c39487271da52b0e0808ac28573037415c8d0c9de72bd46c1412b9d7604aa751c23707b916be2d78ea29d771d9c75d4ef18c2218aa777c6190bad2cbe30e8b2e9a6b34d46b34b2f8b5a2cba776c4a709e13bae3028bd89dd307841184ee780ca05526a1c0ef1a85343606e8d0c9d9f0e5c7674e33859e38ca727c09707261b9c36f84b5096e0f7c1ae8e4f04ce003a76fc35d1dbe0d8a772c5b51dc70bfc5584ee1927a0dbc4914a87950e015a76fc1b302e53b7609384f2952f0c0454b4edb8cba22da70cc30102ca386400b4ed984420c7276bc0ed14ed3b56021804506453b4e74384da9da300dc207451981fa1462767c169031d3b2e33a8c96962330041f48b108f631ec443f4b8997123b2a766c06507fe18942234c2b985610342e94ecb89d210544ec4ec78c4e3b1a764c395123d3b1e24f84489d8b095c0fa4ec38a9612fa757c1611d5d3b061ff8621088111b62368dba9d7f372c59b4ebd8ed6006a75dc76913413ae63c387dd045d3ade106821b10c53ad661f84e8915b0f7c4564eb1873e2b9a64bc71f192d3abe0e7818a9d5b265c20d86111a9a268a755c769144d3a6e1cf8d989027204c3ef458b88f6162a717c043008e30dc45d4c6d81fe31b262fc3dd09f52ce659c895b0702247a5a0cb4112860dac48f482387d22bbc5388c5f104535166a2865912b537d607980fd10e131b607980fd110d2a6654c830e847f16d411f4b5f82122d7a2adc0fb0216210a030c6eb00c21bbc379855b1d3e2fdc47989711bea31b45104df58ab61bbc059455b8de601843758df50ab638bc62988dd11462f1474d8972978b14ac2bc86910c3a39ec1308a630eb61b7c15f8bc501353a6e3798e2f1d1b1dec4af4e738e3234ca717c3390dd637d42ad8e2f047a098403088f500c2392e3bd88e09c8f0cb46784e2f8de2018419c88ec8ab71bcc717896d0ab6391a717c55b00c20ce47174e2b885e2e1c02b455b9bea1bcc3758e4b18a625b42ad88a30e321a4430e8d971762390c6e38e2b0d71392e03083391c9539ae4cf877d1425392e477877d11c138be477877111ed35ae00780191ad52dc63b98b709bfb1c8439180189beb1bb403088f906721e2a5d5c40b1755378e24f8c4e98b31c8462c4dc98e4a34fa527c61d149d371e391857f0ea9369611d809a966308645984b618a4e2d826b5c01710d933ee0078017003220fa64bc3950e7531fe0078dc698db04a4295857909e613d436f8df481731adc05c86b890eb30c43338da7083610cc73947758e463a1a11fc23f0bf51b1e1d286830ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c00b8c930402214c170860517a906d638087570eb20be474c8c73036a15247c4835e836b3a64123870105f2121c3ab868d0eb23dcc1268f830b0a3a240da8c0f1f1326cc1ca81ee9f0729147314f7385f21a34380866d0f291e6e281824b05da0e944b68973164225c43cd8c151f1a3d3c56e896f0c8a19bc30289211cc3080471bcdb917a91e6e12583a50ed2130c3ab8dd10f35163e222858f088d345e28d83cb1a2e1da412584c305da0e9471b896b0e0239ac3bd875714321a347cb4e3780c22cec52a8e6b0ef621e450c870d1642180450b8c010c0a276c50a849b1cfe3d3c5e08e8a9a2f1df41d287690496130c5b486ff161e1d643ab857f0d1a26b47444be78e1a35243028a1e849b0cd412682470d7d12661af816106ba098c04d8e311c4a31dc24c807117cd092e17680e900c21dcc1d2851b04961b8436a87230e423cdc4f583a7199625d43f68a55079a21845b887c710f2125409e870d021e180419a823d048e28cc35f86050cd228b2125c7730a36234417680e900c20c141d2824b05ba1b6c68b82f91a8a3e2464f84df079a21845b887ed14aa1d5c5e88e63094225f443c869100a22b94386841d07c61804215844513c9092e3b9851b11a20bb40748061060a0e9468b87011c6e246c7c481c50efa137c2548a2510c21d643ab8dd11cc612842b486910d1a354420e89eb021e0cd4125824d048e38bc35f83a303de19a4239835d145a11144c78e6113c938de3b98d17074a04dc7c4877b1ee537a65b48b709a2f1dcc4ba82ed153604647c44a9b8796146c0748b3b079a2a6a02dc49705aa016a602c0e30aba302a5adc987074e25b2452c57f1d210bb61e582ec8c83180430286111a2e28ca18cc3a712e90bb660282ed0c822c3460282ed0c820c644a087010ed2130c1d28dd10eae1dec4ac868d1f2a328a18ccc0505da19041d386fb0232250c18c86fd0fa2255a427c0a314f51f463b484c30a062d8c47e8f1b0f8e2204386877b0c0a255439c4319980a0bb432083a5074e250c08c87690986140c3ac8569111621043d08f1b0631190619b86410ed2130c78b8b5b074e2d62320c77b0fa10af632082bd0d391f467c186d90ed215b42c484c30a060e946f483a707560eb408c8e370a7615d42a7873d02ae0e441cd884f120225fc45289230ade07140718f1b10961f0c3e887b29c6f0e9c3b484c31f0e0e9c3b4856d074a305478c884f192615a471b4de989be1bf420e86d9098204dc45189731efe30547c68f4f0aea153c39c875b0d561aa434a859b0b2a06a429b81710136018c0058de89f1b25cc6578f858cba2b727c1c7690ada130c1d287590eae37442b48f17109e1dec3cd484f8a060e9c08c888b120221043d08f1a8f3725cc3468f95195d1e562338f908adb0e7472442ed980a1dcc3cd895a83c729c43d787950ada35c442782ed0ade1c5c2a187ad03c60d2a3cdc3370f353dce5b88d2d946e1c0446884df0982398c04681d909421d5c6e8868d1f0627aa3cdcb710ef61dcc51b897502321bc42818f850dae1bf45198d2d1236038c78d87c30f8e29c44408ae30e1a0f8c30086050f3628b2696c77312ea3e1437e83a7131e0bcc79b81190de2140c25483a5071e37241ae841f1e1e0f341c782f31c6205e4468831d01a233446a88d2d003215a47b94f858ee60e9c4c782f31e6e046428184df074a13043ac8569111621043d08f1b12360e3c0f98ed91a81301628d8f85074e0e947c68f8f12d630143b4870109861d5c3468e6b1f2f37447458f958cda2b727c7cf8d1f0a3e3c1d2876909862da45864f938956132a7c7c3a5074e0cdc7c74f91802e38727c7c76909862da45ad4f8d8ee6286c7c4877b0ee61c8c39089eb0dba0e9451b8b710af23dd43ad891b0d222d94519810f0dde3c6c3e3888118021c344f28605186a28b27c5c5d714593e263be877314360e945b48a249f0f3c5c4c64f85874a1dcc7c28f3716b21dcc586877d1e2e28927c2cf3716d2286c4a889851eff0e445854f378e321c944c74e2f89320b6479b4cb988fa3dc2656c50309be38bc6568cb89cd30be47614b55834a3dfa31fc6410c7e26cc0668e68833306645aa4f8380ea3db67b68a529f0338c40074f7f833206846a844bf93da12fa7bec0e91676140c7bdc11915353de62548f77823235427bac5790eb63dcc348804b16c93dce24a875b0b361a545254e41949625225b2c5790daa1b7c5b28e409ee311ec6b489ec9edf189c29b4e638eb21d5c2be8e629edb14dc625cbb118952af62a48abc9db3041476c48bb842a0c72421c105108512fe4dc88bb156907ce3928e311a7e1d5c1ae84bf185a07cc37441ef8c8207ba7b5c049009a09527b4c91d1226246448b8e7b12213d9e1ec85c69ebf263448089431d622f4c49181f704023c2c4c44de581463d746f24df7841a0c7265bc2f3002203dc6fb8cb71a253afe39a84ce80f7064c0c7807b00e63afa393cdf700f61c9a770c3831ebd2dce770838116e53c0e23a8f029ecb08bc2f34f6381de3d860ff830e9e8b0fec7a24f5f86f6256a67ec55519f93d763cc828119553d6e008800910d935866b088768f930c94193822d04561f227accbdd027a0f4408b80a3058e29ea7abc3ff0c4a08742eb8d230dae1b742d8855a9eab038453b4f538dbe1c6c38e8e859aee13541fc8e849ea3) (ReplayFast.packedGroup 6 0x117472d47a381ce061447e801f12821dec3d1494388e212923d1cb6312860b9c56e889f12b225547ca865d194615d422e8e5b1b8e1bac37e895112ae140c3d1837688bb1a543558a4b0b35039e073845d10af1df4489484f9d12197451147f399ba27cc32e8a2a8faf1bec6ba47bb835a0f1a22ecb4f0309039e19b8769030a15b459f8769030a15b447f86f3149a21e45778a711106202443b8a931216225c48285890986007c09b86a30fae24447b486ff0af22f1c6808683109e24542d186050fe617942f380d701ce104c116822b08ba35c42948e6d12120f446558f5d0f75213e73f8f4f12191fce47f86f30f96168c30289090bca14a4209845c8faf1da42b68a4d10ee2a3c00f83771e320b9c48047cb8c222cb471c4185830a1dcc48d87cb16e1079642b85e70c6207923e5c95b0f9621840748061026e1f5c64f87e50fda295441c897d10f2146c386860111a21fcc4f2849b16fe292c2ce8a1b09522b8c1f1859b0ad215f4271809b082636223f9c701180218445198a2d0d223bd23ebc6a305c23cdc4c783bd1a5a213c50d47cb92b6018400f897516761f6c3f28a5514362a3c43c88b90452146c38688610c0223441308a331802279424d859d16fe292a2cec49b0af216723a5c5691e19190602a80530f910fd60b28cb684fb068c2b742598e4a1d543ac86951535086e7838a14832f0bcc45e80971db2217407b8d131b920efc5254185830a0cdc0cb41e39ae233220e0c6010c0a33ac53141b58cd2188435b41978ee6246c1c78399127a27f44678975139a263c430877d16e20b9c379851b1236007c3b481b5143612a408c83771a321fcc3fb8a8f0fae29c43ea887709ce1c345aa809f0e2a1c5c03680d7032e07040e5856f03c6211c12c87cb02be0d0a0cbc01f1236146c4fe88cf12ea27344c78b7110c206d450d82e71a3215a41bb87f70faa046425486f309ce104c54788770e1a18041b087c70fe61f5c3be876910aa050416482c70852078c4f2819709362dfc1e341b592ea263c17386f311a221f442785790dba1c3c39187210e9627ac1fa8ce11c5231e45258a2d13ca0afc320827c80eb116403a4185866e061203ac0751935061600f8769026e06d426f84a90a061dcc46889fd139a246c4ba8e5302322dc43be8861030a263c1738d1906ee15a43f987f7151e29c43e387d510ee30dc38684130c020d845aa809f0e2a1c5c03680d1043606f45258af102820b0c2148ce70d79086e530860104361b9417a82f7183a21c40ca8a33006e00d43028f8a8437338418e8215043601fc0ca4b558c02104c2d085df183a28ca1b0c8d10eb60d8434a8a33149635cc674418589be394c48d88d1095213045ae8185077e2dbc5258949167b15a43a984e5107221dc386860114c50616179891b11a20d7c1ae8d3f02c23c3c18e8cd103020614134809b09423db254dce4116dd24a63138a6291a7336429b8598836b06d419f801f0ee6234448d89751436146c37982e716e221842bc884f10fa1c3c39187210e9627ac670849507ea31e45258af10d7a19c433489e5057e180449e8a2d04fb1c3443c827d04c228ca43ec84f0af21bfc468875505861a341e38a4b0366338474889ea909f1bfc5b48dd11eea39621facce1092a2bc435d41b5836a1c946c98f36836b36cc0da83bf0ee62dc443088d11236286c5b785791c810ea63b9891a836b37a4494401f87960fd428187690ee606d451d83a517e2257400f8179038a3df43bd897716f228e442786450cde199c49f83a1145e0be41008bd30fda1fac3e38a831e362e4c54d401f836a1da41fa84a90a061bc45f8895d01d22d544e8877314762804469891d109e19145bc8397073e264449f83a919960b843f687eb14aa1f1c4be87e110f20f3443e813d180e11ac3868b3d022610ac00f4bf1836a1da43b98a3b16f20e4460c899096f31da43b981b51c9228ea599c77b1d6228e254dca350f37043c76143f58efa06d43b483f512ba03a40308a1d144e1e6c427c769036a1dcc12e8a3a87eb0cdc1fa479b8a361da43b981b514762fc43bd8a39017f197405f863f8c8a199c5178c7913ce184456a858f8c221c3452c8e3887eb1da40da8a1d17f206d43b48977074e26443b98a3b16c624742618f1712ba0dec16f8c9f14aa21e43c5851b1536043c3bd8a390e1a097432e866d0cce384451785730972184430289e716f228d2144c76904bb130c39c401f86d20c1413b83a102f2007c42782870512097410083f485db19e456e424d964e19cc599424b8c6e1ce211cc66d121906d61e683cb1a2e140c25487690496130c17680e900c20e947be877d0ef61e6c38087590eae15a46a8810f036a2c3c11c898d19960b843f287ed14aa2f4441c897d10f201446b48ae30e1a104c21383e30c02163c4f1423989be13047348e99047218fc34e41b581d212a403085030ed2130c38087590ad2354408784df164206d41268575130e28846a48ccb143e29543028a64849b1da426184df01d212a403085030e021d642b48d51021e06d4590841d0eae1a346398c0f130e28847448ccb0cda1f94126883909263c344ee4c738a0603a403082dd05f60bf464f8bd10fca1fb4028883912fa1ce46b48ae30d5619b4354842707c6003c222881a981f2c843808c73066a121c7318235048e29143368ca713e6)) (q (ReplayFast.packedGroup 6 0x2c429b844507c62b9441b8aa119962596782895a9283027437889cd13fa233c2ba8b3d13d6389408b86291a9e24f243dc6450cd211cc51685a30c0a21ec4f286271b11229625084c1026e291435d87531ede1652243c8d1176109c60738773146e234411a84a10b06286c378851b0e02038c0e283370eb2256c2b48ccb05c21f943f68a5517a220e44be887900a23c34571870d13ca0f8c3008444846b1c046208e628177286c4688a370e02347c1de82f9066e37443ab87591cc627ac34a85691aa2043c74c8487046a38bc13883a30175160e073877311a21c040bc857916d239ec2c18d01078a0ef4452864113d522963b98a330dde146c07188570c8a19a463d8a2d13ca168c30283e90b862bcc2c748578ee6128451985790a36038c63d894913ca105c0568c0108ee220c43c83e30f4229c478d84cd021e129c27d481b95ba19bc3e0c33714e5190625c8e7b0af231ec2a784171bf205c221dc4fb0876105a1ebc2c707a1058e3bd80e7003e1da428d83d718a61174261816312e62c3450c895902322adc1738f8682c71da40738c5308ba130c4d6864102c625ac40d897116421bf43488d970eaa0f1c2ba82bb0f8232ba40dc9650ed2130c4d6851b01ce038c0e2801f0f4632bc7a78add12de19bc30289210d831c34441887910121e845388aef07a23c6c0a18ae3058e045c6f2416381ce0714629845d0ed2130c4d6851b01c6058c59086fd0d22365c72d83c70aea0aec36087c18cba274a0b1c51b01ce007c0b182e71316261408c8f1b0f821f1c54787d711020c8c2f0870c82c71da426189ad0a36039c07181c5003e2adc08a811913da26e450b816313b6126c3df8e8b1e9e2b7450a86450cde1814499870d10ee220c43c8a8f10121e845388aef064a0f440a18dbf054a37923dfc68d0cba2f0435d8601058a1c3454683d08c831da407381c518a61174261851b01c6007c320896512d612a43df8f4f0e7a2b744b7839507221914490894104022f4c24087ed0fd21f1c4be8807099a1f461f88f588f7f26b47c647a38cba1ce2320c769098626b428d80e701c6071432086fd0d22396c2ba87a30d831b042548e8a8f472c8432e873b069e274a320c7690986190416f8f1712a2255c08c87d08d8315a42ba8f771d1519063b484c3135a146c07380e3038a007c55b811913da26e450b816313b6126c3198e8b1e9e1cf450a839507221814499856712a118ce3138bc088bb1dcc629851b003e286c430897502323c6c3e087c7151e1f5c440832308261c3411486010bc21efc51943d78a361da409b83d7098606dc22e87a315b9092e125869c88bb25cc5b485790dfe396c16184df0782092c34e86c108ba31fc39e863307220b7c4ac46338e7a39fc176839114563a5c49d89590acf08045ea41b796d215e437f8e5b0586340473d89ad0a7e1eec1e3859d036e105c27d86e709721e5229fc9ad0dfe15e46808b6909be0f0463f845d8972153c1a8873c87af0f5c1fec773146d0f5e07383d707fa1bfc2bc8d010a36038c0e2801f0de61dcc468898f05ce2adc087845d0dbe1c8c27d84f513d614a40c2841688bb263c17389cd13fa2da45e38e7b0d2a28cc3dd81630b3a27921ebc3fd01ce1dcc1a3c7251cf628cc5e3868307ae0d1c36786f30a363004306887711062a4c3d085e706423c6a1ebc9cd13fa038c0e2801f02c60d1e63d89e482c71bcc28d8c0110ee220c54787a102c5061624a86910c3a390c3ad8af10b35058e320814281cf058c42b877b02c6146c07380e900c21da40c2872b098204dc5b18b5919960b843f287ed14aa20e44be887907ae0d1c65c877d0e1a288c0368a131a9212a45728deb143d0d1e09b84c102c6146c073818516c62d6466587ed12fa0f5c3f287fb05c22b743b484c301d21cac00f877d13de288c0368f950cba0d1c74481571149058e3bd816301ce1da40c284c3149a220c5508bd319961cf456e89011722080466b41638ef606143b48b6302c6039c00f89430fca1fb452a897d10f21fec5b1858901d201843958a7908ba27244fc898d14320b8428d8d3b095211ac0368a7d068a0d1c319853f0acd01b638a871700d9117656e8701098204dc7ca8b010a062b8c1f1881b0aea396c34886a90d56117420e85950092111429b481b8cba19143f98019001e005c233870d0b1e0f741f08605103639c44294b0195ba19747ca8701117a3a2c7cb8c410aea07644a44a7995ba392438084c309be2da42bc83c31cb618dc59d8a79119a2c0253ccadd0c6e3e5422e80110012004c53c846696772b7438085791cb618dc2618b690786352466e869d0b5a391a4a1c30519963d7a0b1c77b01ce1da40c2801f1676250c58783050ed2130c00f81630efa39ac3ed896c82c71bfc5b18add1f2a19741818dc7097215fc2a786950eb2058c1e34b3b91fe2cec52b8a4c92870c1426184c1026e39245b18add0f462c347ca865d12861b645a785750a9e060c4694b4f995e1f6c7454b0d92e61f6c50c494395ba2d8c7ca865d12860c0c0e885751ba20f1c34a8e5a8f471bfc5b485790f4606b472d8a9b85860f1a4a1cadd16c63e5432e83030aea2a7472d47a38dfe2da42bc8cf314c2396c2cd86ab1285039e07387a31619255625c857f1e8d1e8e07388fd030a1e8c38089550ef625624aacadd113e3e5432e8ca30aea) (ReplayFast.packedGroup 6 0x2182035c06b070225d20cbca1b070224ca096c2f300620d9c2608137025a065c29b86270392025c10a8be107ea0b5c7b58842839304b4179836703e609c45b781c904b1065e018812d05e605e41b384c104fe09dc04b8337042a065c5f083f505ae01ac62980d110860094024804d0ad209543aa86af0b2909fe1b381f3077e09c45258a5316dd09c600880090026234412ec381103d04b61b385791386096468080110012004c468846707023c246ce881e817f337c653865d127502ee25c857f09e901b6030851b0c220fa43868b8510f100c605d876900da24740e2825d12ee1dec51c812d12ba01843be8a2701d21dcc51d84c30a362354500801f14d628bc11f89e70936189c595893f04022f4c3f687e914aa1f1c4be880710f21c343028a35006228743e88ae280db02ec3b4877b147204b44ae80610efa289c07487731476130c28d89d1140205e45b18eb114d602fc4c8893f128628bc50e82e10fda2a8410084a912fa2f54603806d0b7a1b4a12ec769017604b44ae80610efa289c3b98a3b0ef628e4074851b003e1f6c50e80bf898626b405f8738825b0cdc05d87690ee628ec26187390ed21e2c4bb877d144e15b448e80e30ef628e426189ad0a361974708873d072226440968a1d0ae618fa11fc6110e1a21e45388aef0f9500c630d849b0a52106468a89fb089208fc01883da84972c6c62041cb8b36166424e853683931d4c4944025995a0464254851b003e13946a88d19108220ec41c81cb05d60ba43d08a7110ee04fc5728ccd0e1a00943c3842b1369067604d8b6f1bbd0616555870c82f725d43eb8a1a82c71da46a4412d803e0b9c08c8ab681cf127c5cd40bb8ef602ec5b8851b161e04b4402877d14aa039c0bd8b21077a261c665833712a5039e05d851b01ce04b440381c91e361df44608aaf161e1da45b884c302c625b43488d970de604643868a130c02371c5d886b91c86213a096c0e70176146c587876916e2130c07181c5003e0f44162877d137a27bc460812d0e0205ec5908691078631043aa8b9d013a15a44ee8a6b15ba287c337866d109e0fa430889351b8e1e241638a13040607ec25486f115163542096c0e7038a1df405d851b161e1da45b884c301c604b44b686fd0d221bcc3aa856915ba19b44278dc71ef2284a0bdcb710ed205ec403877d155e28843778be682f7039c5b880e3038a007c1e8877d13de288437781850c8a19bc3338935143e0b1c302870d110621e43d087d314e22bbc78d8143172636fc13f8de5033a05ea0c2c76904ba2dc20b1c0bb16e2146c3b4812d100e2abc3be8e5d14421c343028a1f1a92288a096c76901ce02ec5b884c30a36071400f83d10efa2c3c72e8a2112da1ce44f780e3038a19143378667126a287c16386050e1a220c43c87a114e22bbc78d81431b7e04546f240bb8ef604b40b187010176092c15382ef077a26340c28a190de212a43b484c301ce146c07181c502f21cf456e83310eaa18dc138839b052a0a4c4ac8ccb05c22f4452a805110f21c343008db684e332941e2870101ce05e409b867d14e616b417886e9097a04c413843318de215a42ba8d5119be043c13842ef9ba2316465242a782c602ec096824b030a286437884a90ed2130c28d870101ce038c0e281790e7a0bb4138810f1aa215a4198875884e31f0411e8ec31d320bc41d0424b830a28643b484c301ce092c39c876909861c0413887590eaa0f0c65942718de212a446687690986146c38080e3038a007c2b485751aa2329466f87f3022e18a431b893b147a1d5c605870d1882155c2b18883013a232c40483d6849728c437889f90a36039c07181c5003e39fc1768a2b147e1b0449d41858ed2130c38080e702f215e45b48755078a0ef40c286970496329425c854f02e20bf46fc85ef19e1092e3b484c316d21cf417687c0830b1da42618b6907861c042bc824b0ea904b63b480bb0986058c38080e702f226b409686910eaa15d43d18270825b039c0bc816301761da4261812d135a146c38081c5003e130409b8e9f030a12843df82711ba2206c39e42718e021e5417882f916162c7c1d04185825a08d404881dd11a626b42ba87a308cd04b64d687010af22da4680812d0f2a005c00c800f0dce0ccc62f412d96d20ef41e286408177039c3b98163146e234405d86dd0dc21c3c39187211e6e27ac0968a1b04e228cc153874d03090a9e34886f10952146c07181c50eb615a43cd8d5084e31dcc50d8495139a27f446784c1026e09c45168c3513ca14dc600887710721d2c2ca42718de212a428d80e3038a007c2d186050e1a21dc4418879152620243d08a711a120bbc1e88f1b0286078c05182a7022e1eba096c7730e461c844f588d10af206143b987230e4227ac468851b0e0228cc377812d10ae19147148a2d18f618144f2870d14b21e62096c57918822d943ad8695025902ee073877311a228dc28d816301c6160c50d86f1046a023425084870176378c62689e5145a184456a84fe8177039c0e281630e02146c3b98a370b06286c37888d1046a023424384a109520c7c07181791466107405d898f04e2229443d8c0b0c021af43a9896a90f7038c28d87731436128400f81c50de2023424388a510f612a42ab856312d61d4c4a086bd07a2180471f880692d7128450d84c1026e1d5446985950d52))) (q (q (ReplayFast.packedGroup 6 0x2af41b2876516de26aa146c94513460d9c03080d111c204340c4830f14aa21e40e48997051a143c4cf851107c62dd4583428d8e1a183c56289a68393148463240c781a2030c1b3845d128a07dc1878a5510f200e443180f511c203e4063806103920a3411383a10e3e0a3c4cb85210e1a184c53589a6851f0a3c4d38779134214bc520428f87fe2f92146c1c908ba251406880c306ce07dc1878a5510f21fac54180f511c2031c060806104320a541ca89a312f20b841e78997051a26843b3851f13561c34302860f134a269c3488a4e851b268c29784d507c62c1c30f8b13133e143c386860f15c2269a0e4c45d128a0344061836703ee0c3c52a887901f203d4470806113520e8c3b88219051e26844d1876f134e072462340c388ba25142ac89a3051a269c01c80d103ee131c4d580c3124a089c0f381ed1b32394418787eb1506160a320c6010c0a16044d240c3898e26ac32088e108ba25142ac89a3051a269c03080d103ee0b5c061830f14aa21e40e489a10ee226a40a88aea839309844cf850f0e1a181468381c8898f0a34263464188ba25142ac89a3051a269c01c80d103ee03d407f88631206079c10581ed124a0e1418787eb1506160c4d584c7898e15422c1c7430b06269431fc61d0b01160e5c986450ca626a40a8873a8b031bf47014559851a11744a2803901a207dc2ac8219041e249443180c701ea03e44708903070a0c3c52a8879134e01842c189a1098e26a46238261133e143c38681c90b0229022c1c9a70ee22d1c4d445818a5e31722acc28d0c46269a2a8c76113510a363b787651b3226a2061c45d128a00e410588630186031407c8e4d0f6e1c7c1b1828d0e7d150622c84650cf914462918d6689f311642328680898f1d04243c73d0e3a338a22ec0fb1d6d10ae285870c88531dbc4d443f5820e03e443143d781f62f821e7c6110a422f521e6c6231e010f2e61f870c8393265c20d860d0c22269461889a281bb01841f485110c221c343c4887901ba03bc57781c910450eee60e8382865f0f0c19781f50c7a09ca1d5c4db0e921dd4374438390a6181441f4381896a0a92098c1ab02610ba63908d62854b1c8c2a741c183b604aa0c8c6f1082a18342f441858a161bbc0c2829e82f711fc434868881e32dc41b081370ee624f419e877310c2098450d850f12ea046437988cf139a007c09b830503221c3443b888302f62a3c3d0837f079e0f2c0a0813d06ee008417582e901e105ee3b9886104c2286c28789750232234443b8a8f107205ec0de81c5079a246c1bb8a4905ce15a44c789491e860e3c5b7838082f7220c3d0880910ee2a3c50d850f12ea046437988cf139a050409e8021038205ec1bb832307a23c7417482a505921e9c3ee8231082a01620e0c02100a21bcc46889fd074a0e9c1d583ad07063cdc48d80d3038210842978a7b1592027420e86fd1cc5070650d8119119e27344fe89e5083601543c887af1512349c194822904562e84519419184c223441eb852f093606441dd8a2d03822ca21ddc21d07750f5e4f2841b0c1a18445198c3114590eee297849b178610747604383874a0e9c4c7838f1e860e066e48f0e86df0b9c5cf42618a4615e42598adf0dfe399411a82a718f616540d58417094236941304361803e0d1e3b98a0e866719a435f42fd8dca0bf452e8460866306343ce8598807f0e4c03b803f0cf6099c14c42ef8cc630e216cc57f11090a9e2918c888323189c24d852f03210a4e313821907fe319a13fce871e8109c620e8f4a84db1c64380839705f20ef477d8cbd1c6234fc70e425d8402360a12cc1e10f05090e5478c56846b148c69041f389ce13a42a0856e83c73dec53b419196fe13e2018c2051b55007e3b4801f0062078c4ae819117f9078e3b4801f0062078c4c8836f032228ea0f1c01f0ed200c40f1891d070628ec1b38b5d0e79078e00f87690ee615b451d41cb8b02365203ac1e3136900961bf837911f9007e3b4801f0986366c018401f8062007c39287230e4235145b98773131e27ac018836d12360d9c10a8d9d10c1007e018801f004a01d44c7836d123501d61c1836f12010096018801f1c9a1dcc012833712b500965b8877b003e1dcc4ba891b0a3628dc0128f1b0f8e220422e8c7b1cf627946008a32804b007c3b98a37123604641a38a1a803f00c41b380251a8a2dcc00f877311a22dc44308235011a076416c84a100ea31244f585750b3507262ac8551098e3d9a00fc01f16e1016e386885b06ed007e01280311a8a2dcc3b9898f12ea0b9c379851b06ce007c10a877b10c20f3c02d82d7143604641bb8d190fee2a3c2b487c70faa21dc09e8141186e1c340688051082610a4300831d13ca0d8412a86e505ea39c415f824280b721f451b402596e200c4012837d11a239441b381c905f20ef41dc8c6f077638c46a08a4b001e01cc02d41c99d4a00920cbc77311a1060611b81f4804b0094096c77312b500960128b7080d7064c056818e804b04b40128179012e08545f0877319a1009601881790e0201ac179836704e2009418e818102ca34fc0c9818f015a2dba0c0cf0f07023c22012c0310dfe065c13886eb05e605e41b384c1026e034408280f7004a07242b486ff03020efc5b78a4b0395060637e86ff128e0d743ad818104da09a4469869c83930974668412d825a) (ReplayFast.packedGroup 6 0x28d4261856d122e180c51881b7135a107450b850109522b7432e8e810a7615d43d9870d10ee21e45478a7115de0c9c192811b1046278411f848107d203ac0f084c91a0a158c53448238a6a362a3d9c6111e4a27822c5c9a50ee6162c519432b934a1dcc519832b1452162e3b4877b1a9228c2195c9a5066e25c43b98a33074e0b9c3d9810311e6162c43b8a8f06ee285c291832a8b1728cc19b8971134a1bcc2c547b3934a0cdc4b8877314661bcc1d382e71ba6285c19d88f306ee2a3c43b858b83921da401789e083e70bdc56b419b8f66162c42581f28333126c2978ec0822b045444187a110ee20e4547813d0332066c5244805822a06fc09e46d78dae38d23ffc4db12c2103a3fcc76914691f4632283e30b951e7628085170ed2285c4f0859d1469144603b8f3a865712cc4648f3305ea144451485b11e5a1ba453586ff065514466e9810311e6144425988c90b761e7444187d1005e1d443a1832b865628c23e8c5bb13c239cc5fb81c88f3b374c08188f301a2144425988c90f421e743a88d33082e278469b86d510de148427b81bd198d1e762598a310f3a39cc195479d94621d94017475198f215cc0c086c18e361e8a301c77b134917ae32d8669001d160e377860d082a1b0228cc3f91ba90ba637e82e881ab035478f44758cb2394404b85190726025c0ca818f00ee0594431443f8b5a20d221cc4b909e22eec2bf812a882315243ce430b806e11d420840a1823203a416f8061105a20dc547883915421e841e48329186e0c2c09f813d03320aac01180a114f6022420a87df1dd10cc603082e10e2629f2092c4bb024a13da197c4b1095e34bc6948ed4834305a40c9807b00ee26ba08fc329064a068408f42ed828a030469e418188020fe4741414b82323cf2017c151005e052c21c852f09ae1b6426e83f90dce1efc39c86370eae1d542be873d0c7a2ba41768401096e2d340c08391065e0f1c04982bf115a08340fa432f8a5e137420084d7096e1b9c5a68315065e006c3bd8862830314bc5a684d70db212dc26e83ff08020fe437387bf0e7218dc22187570c7a1cf429784dd07fe0d9c57482ed0c8a10041f184d7096e1b643738b4d0bd60cc44ac80bf0302080442c8aa1060e117416f898d1be625ca198c52f15d213741ff85eb06ce0bb43228dd30ef60cc44cf8775128a22ac40d850f11c2075c53f83bf07410cc61b3852f09ba0fe420084d7096e167c24e843f00fe160c5b783310741160e0258013113e22740aa8583103517ae3f9877b1345110e3008a3f171e3a8c2fb41818b96170c0fb82010b46207c0c08938887300bc3fc428d8cc219cc13841eb86f235520a5c151005e1ffc3e887f90a5e1ce439e82ed03d603fc54a83a1051a09c45938b4b09222d246b381db0296110c225804f083a17ac5b78756851b19840a686370c7a18e4713859f0b32127455e89b3051a1d445b788a31156233444e804d118a227c21c8c2713ee2322146c6370eae1b6c710426d8c06092e542845c83d714bc39c82ed0496249467188e1128a39dc4cf88ab0e7a0d9c39c8645067a143c40d89a307fe07ac136828c849714bc39c82ed0e7a0cf4380824b14e62012176c2ed0cca09c23bac7751249206e3078e60900b1ce429787590eae15f431b8271164e2d2c24881dd011e02c4659844b0bd6110a125c7010a5e06242cf8e8f093a09c431b824b0ead1ffe29784b5148235dc2328459005e054439c873d0cfa0e6c1ca8e9b0ff215d469888851b8a04340e981708ff3304c51c47db94ae2eca3e5c1191c2d00be29781510e7226b432e8271005e2ba2138c4670032003c00b83db07be1352017c0d10a5e054439e849b0b3e26b439c865d0f960d9c33786450b2a06bc53584b50aea135446a8a2f127e0f8c13889770fa2257410082df061a1fac54185c90b96168c3008a3517621af43498a7f005d1f460a883170e7909c60a8873d062e14bc0a887390cde126c2ca8a6b0ae61cf42cf89ad0cba1f2c2978627067200bc13847bf95d21efc26b47cb8312135c57486e70f7f1b643ca47b786ce0c1c18782e101c225e41cb890289d713ac20d479b8ad235f23bac6651df913b6276841a8e970f8c5e446eb99aa25e2363c45d08261f9441c8d688d83046441c87d71aca1b1c27446af95ea0c32108c2f5042119ee1c789028cc70bd44314641893e1af22f9c70309661ba417a8f328b0713f426b84dd096612dc20089ce805f126c017810d158a2ca47a58015016a02c453185f31d39156617387ff0ff20c941a282291d89131e3918bb888bb0b841008371060d0a562ba8e5a851f3aec0a8428d851a268439c85bb0ef22db2146c73d0b760c1439c8b6d0cc219cc33a8c9d07422f240c388850aea07b63b289aa83d70ffc2978739148213743308673096a370a0f4c9d318b207a41a782bb04dd079e7968a6a8187094406140c78a3e1c32061c45d128a031c10789a303da082c0f380c306ce018406881f703d60c3c52a8879051e03fc47087670a3e0a344d5428f8b12251403083a3074204ac1468507133e12cc37f8ee2851b1c343bc8641134d07ae22e8945018e083c0f581ed03d2082c0f380c306ce00e406881f71aba268400a828d01fe0e8c1d0871f0a6203fc4d187390c8a2e4c4d2828f1a661b642598dfe851f00540a688ab1686167c2cc89a7093a)) (q (ReplayFast.packedGroup 6 0x251e6d780b2887f10fc05945f38be602ca174c2e9016507a60f480b28c7f18fc05945818b0202ca4a1c5dd196510ee2ee843a849b093405949419dca02ca49ccf51016524a65de80b2922f3b0c05948f39bf602ca2dcc5dd0b71235670280b291a72cc405948d19dde02ca466cb2f0165232e75680b29193177474f48c7955a02ca462cde30165230652780b2917b316405948b19cf202ca455cea1016521d643a80b2914f2f1405948a58bba3952451ce5f016517fe2ff80b2900320040594297852e02ca2fec5fd0165227e6a680b2913b3244059489593ae02ca43ec5dd1abd207640e80b290f72e740594869990e02ca42ccda30165208e6d080b29027303405947a3964202ca3afcda701651d466cb80b28e1330c405947059a1e02ca381ccc301651bf667b80b28d432e3c059469d989e02ca34dcc1d01651a5e5da80b28d272f0c0594691971602ca345cbdb0165187e58980b284830904059423b847602ca11bc2370165106620c80b28c3b1a4c059461b8d3602ca30cc6970165185e34580b28bdf17bc05945b58b6a02ca11ec23d0165185637e80b28bf71c0c05945f98c3a02ca2fbc619016517d630f80b28be31c1405945b38c2e02ca2d6c61b0165107e2ee841e8a7f177434e44c38bf202ca233c5f7016510762fd80b2882f17d4059435b8bba28fa195c6910165024e2f880b2812316cc059408b8b5a02ca027c5dd083901362ee86a08097177420b40498c2a02ca009c5dd0e11002600484c280230b7c53682011405002645580090e361dec3d188cc80130cac00487511199002638c804d06b60c7c04980910026002400888630efa2304024889f161626b41c8846702e20f1c2ba8dd10db2153a024c0090022004c4318b25118a012458f881e809300240088013009a21341bd877d11821d0c1ad86f301260244045804f0096080412e8a5510f214fc44a80491162184438684fd0a16145c45e8b35158d012602780491e4514fe004801100260134426837b06b60b7c3be88c101260244045801f079e2b1c01788b0809b004c0048011009a14fa1c1c0e904022bea0cbc65b0d6d01362618197009a204c1ad831f01260244009800900221d0443183c70ed21dec41288cd10d2356c336857508cd065e02688591c5a2342026c013001200440268397032e218a026c4c306b6004c004801112f60b9c409875f01a21bcc18f80930122013c026839d10c60f1c44f87690ef60e9c5d9882502a223343f28a5516d235245d08a8f10f222f41c183770e1a22542808c6c90270d6c04980910116004c004801103ae3d6c431801f0ed21dec3b98813158e2334468889d1b322d8c0178d4906ce0e744bd88b1118a227c17388228ebf0244045800900221d7c22d846510b22344704807f032a06341cb817690b31dcc455475f8ebe22ac409c77b0ee6233475888d08ebf0d6c18f80930122013c0268049002600240258011113a1d7c4bd8863078e1da43bd877306d6209446688d10e322da46a48ba1197623141c1889f0402370427e8155139d131e37e8691098d1d7e455877b0ee623344688ecf0ebe19b423345558aaa3e4a3d9c029085d1e7637f895487ab0f54409823086b7228c1ad870106550d6e009801100120d6c44388a310c6007c19c88948ea31dec455435b80260024008835b0a7f21cc3be88aa86b7130c1ad833f0026002400888630ed21dec4128151005e233456e873d1a9226b432e840f08ce2f242ba8dd1096a0a940c38b8c8987065c455435b914602440458093114e012c0268e9906572354009801100120a563b48862816702cc4d241b78e4a1d5c3ac81b7185a0d741ad8301157906de00a82ff157a0d7a059cc33052a02cc49c83950ed22c2c51a40b3836e310c14a80b314421c7c39c84c30a6223244d68a6b0cba3a0425a84d51a6601943a88f12836f310c0598a21036e255c1bc8a0b0ed228d414a871f0f3a1ecc48b885912e214fc19548598672130a3d9c87d0ebd0cae0db8957083a02cc51084c300c23b5c52a88790e1a35243d94295898602cc51081b710b209dc14a832b10f6282c3b48a350ef628c458583a110fb191426180b3144206dc4ab80610cce2d1451489e10402120243dc6d51c1e3c4214ac29506551fe63b48150852b310c26180b31442232432e866d1d021fe42ba82950d2a1aac53f859a90b3310c3b48a35163e24e23d9c7b314511e7626180b3144223243ce850114fe285c2b6c695178d130e42c8a0b134a130c2b68a3290df0b0c3504869953a1d6a42cc8f3003e269242bc51b01d201840e4806d07d221e45388ebf0b1d15b647981b712ae310c42b8883154215b44c58b631c5a1c7c48b839514d6038449c81eb1451215e621876910ad15b60db895711e62a445ca891703ee3ac4785856c90af02cc51081b712ae23cc030802f1a9227840e48a2890a72b941f185d6909729b4100864f18f90fde1fb802900560c32421c5331d9920860188820908309dc19f839519290dd61708375060d20fe3b38d98906b18446dc83ce905b0b84411c201079d180e259852709ad162e170834a8adb24e41008a28836f06dc2618f191465130e3b989a4836f26943b98a33036e19144d2832b8ed22b7451a41b7934a0cdc4b8898b0ee628cc37983a705ce27d44e288c7016628841958a0b003e23cc2c58a290ed2) (ReplayFast.packedGroup 6 0x231623d847f0bc922fe04b89bb13a1208608386df1b96101c26d445590421152444c015001a043243dc10b1e290b5630a8758859f0b54167809a800300044d0406b80d622340c748738e560cdc07840018ee600022f6c88914e20e2c2b285ec909f16d411b863e908718945f148078b8616842d1894690070ffc03289c51086083c10f804f134a12cc07a84d88fe333c474347d58b620f8230fc3870ca600422c0c04901161602268c725051d0b661ff8d2309a2136a147c61506561d5a13dc08b0dd1069e20c812483372b34386415986561d52000c28f12a60cec4d0877b134223bc00f8a07144a0a3c4a98a230002056450f821d0132199c311884f0dc6176c1ff853913850566477828f12a60cdc4b68001142604644e586f31446268451288bf13de1da4513871914520e441cd839d130e2d6c49a891319620dbc71e87f10fee0b2416386050c221f54195861503361d540ac8569034d04462fc84c28003268451280010e323aaa000c9a10ed20a3c4a9833712da28945188391130e0b9c1cd893513422d6c1b388ef118a2854658801f140e0b6479f84b30de6288c45f89ef144e282c37f8a21143e1ba42d0861f07a20b24163880310ee21e45478aef19ca0c9404482290fbe201c088801d0002080c439827b046104461938111137a27bc55187c903f6321443d48078c0a184419585fd13b9200e25981c90e1a2774302852510b22ba4742461f89661bcc4018807151e2abc19381c90e1a043c4ee86050a4a187a518c9a10ed228a65148a24942b0a3c4a989a1144a0c4450a4a299616289a462c28f12a62684512839d10990b664d088ef003e281c1478953144a0bd410682d9073a29ba16cca25051e254c47782d91e32261a16cc9a1003e281c19f876905b2289a427c5b101310b665128719002a288c37f87390cda213c16c857f11891fc637988ef1426272c3f8836e84f70b9c37986050e1a21dc4418879151e1fec4048aef064e0f445c9810f04f607cc0ab834294432684477801f140e0a3c4a984fd1385285e71b85cb09fa35e2462cb8d0eb1190e38d80910c2e190a242c48516fa08c40888cce851f0a3c4d044358e0237ca147c28f144a2c3c4628434942b2c2c75548c5918a24d41bc86a302561d0c5058a1f0b4608043028add0c8a19b44278e37096a13f46da4a0b964a289a462c66f142910d65128b0f051e10d43378eab10f71c643824435886a2852382c615017110d635186450cce19b44278a1f086a3aac49a82010e3a0de4182832b0f461d445858dc713660e844b888c513ba291c3088e36886b24d43338a1f040219b4351884f096a19141bc8b63130e2e543f58a830e0a3cd44e88bc909fa0f8c3b48e370b92289c30885a113ba10d44a34705846e16d431f8eaa851f28944d0828f1416288450b887b14862c3c3228a0700c21da4513866f0cce24d450f87050402261c71b84810c0a27743d1875112e226cc462487b8c8a281c3b48a27003e23bc51483090fd62a0c43d8935161e1a8c333866d109e287c6e3820117260caa50bca2513420a3c1bd83791226285c49a4a2985be0ce44b64a0b944a282c51040b9865617e405c4a21934228563b48add144d282e50380ed12262684512828f1416287c50a8b53130d285e6ac8a24942b1c1449a887b8cde2c3a382c645140e01843b48a270402117424087e50fd6277441c8a83172617d430a8b0f0cda0cac3d187510eaa26cc2b4887b057e130c32e8e891b8e104c3828a431ad1282e3338b0e81731d5c3aa86b9017206ec4b882b512f60f1a241c8831542120a501c3851aa927ee68680ef07b127de081860293eb20e45498d0293c3005413280971dbd068625985fb0dd1002600481a08be700242f94181801206024ebc0091e5d12660048498833b00240ce42fd80120bf203dc00900f5274e0048f5693a3002473749cf8012312a49cc009127127160048ac29387002479949bb8012393a456c0091159229e00488a68ab700242ad49b9801237b24dac0091bc121ee004887a936700245d8416f801205ba4d7c009135d22d600488b487b700241ed43e180120f82230c00908c126960048af687bf00241ef44578012115a4c5c009137526160048af092f70024620497180122dba4b5c00918ed255e0048bce9293002453f488d80122cda04dc0090135219e07685650a02304242fc50b17fd217611b84c2909b1da46cc482d86e220b2412c52509e1118e004846108ae118c1dd886d109a219a1ddc77310e21da442f8137104a217419f83ba90cf1df4439485f8012007c456888690bb002422b846108c6324c42e810d0ee63c64438485d8012118c22b846119262d8c3b98870909b14c413843bb801225ec38c83df08ae118423183bb10c6007c4438de1115a13f40688d0b109a071442e8e1d06261cf242ec7010dfe219c42e836f02322ae21ddc00910be018409b873707c20f74431801f110e22344a4897b1766295443c87690ef61c34412801b0c022c941dd49498012218c00f8887026e25240bc810d115925265b1884c911b002406888ac893f189c24f8d8890df17e42f8823d083920c607087e9871229da39bc00910da0f6c1ef84fd0a361354443430d8aca03b41c484c7061a1fb43f4897d111a17b64188736898f1b2c36885ec8167131c05945dd8bba21ba15ec5dd0579))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e401c45858eca23d207ac71b0e3a3a1c0a886df1e5a136c29880f51d7900e601c876502a100e638d871d1d0e1b7c26d86dd0b7627cc2ec85d30072188c1078919194a03e422b454d805e1bbc280870d11021ee443b8a9310722a3c20a8c37023a151c5c480210f65151e3678321032115162a285468a97152c2a686e88adb20e454786f30a3612a408c8a7d09ce178c194444f91b2007c492402f805e113c4fe44e390ee260225fc52909e111fe4ab859488fb126c22042e989660ba404587f084931af412484c288f7126c2978573083221640c0844088a326cc34e444f8ee62662226c21d1875058e54982348257126c2ca4123896634d2059c4950b29026610e8692810f16cc0458b7a810b106441240818b3202dc2ca402f933224d404c802f0af212fa017c93512da27e40918099016600bc4a585990b2a02dc24d804b09e606ac04084b316be135c08181dc810324d44b689f90246165424d89d501661bbc4cc8451089e11340438085010227a428b847f02c633d2091c999126a026429585230ad9026649a89ed0256266405986f708fa11ec09189e9003e12a428088e909c620f43da877b13f202644ea84d9893614d42ca44bf8ed22802091c123097d09861308594897f16543b4877b140205444fc8add04c3126c33386ab1a661b643aa4123816613f429789d50c1a048a095c9bb0aea15f405989ed04c2275425f8585025621dc26c412b8dee11f423d812a8b0b02cc017894b0a1e0cec47444d981661bdc38644bf81661804304860513f21fcc4d9847989361afa130c0b30c1a27b42858123824608d643b885e813302cc30686f7005e252c228844f089a021c0428081118a08d42d0809919e9048e37b847d10722a4c091878c81671144227844d010e021404080b313aa268450087190c2a25b44fc832b0eaa098428e850b0af212fa130c9a1140225b44fc87190c2a0cac3aa899904c21df42bc426181662754130894b134228044b689f90e32185419587550ea2200c474847b08f227b443a86f113e218442ce89e90206233425386cd09b20f8c596881689b32f2426c85850a61233605989d513da2684500896d13f21bc443a89f10c2211f423d83cb09c5167623e847b08f21672401c99910061dec4fc480381662754130894b1332007c4f481371342280430a87190656233405c87550cda197440184b50afe15d429c8d32816702cc4cc45b58b6a08dc34d490b8892111c237800e916715e43aa47c98b2e1cf20f2c61d0d79001600281e48df31be43e445838a1a160a06ec26101b90a9e37b82a69163011475c48678712219a40dc64f103509fe22c827e914f14bc742478d8dee1e3242fc6f710bd06163038184892702344e741a78a5a069a0dac493036909761bc825c8b2f14bc7a945898c46316a080c533020114e62c485388947162425145858b121612000c5970001166e2cd80008b33166400045958b2a00022cfc59f0001076e0ed800083a3074400041d383a600022b9c573000116462c880008a47148c000452b8a560002294c529000114d629a80008b27164c0004497892e0002250c4a10001127624e80008937126c000457b8af600022bec57d000115de2bb80008aeb15d400045798af2000224ac49500011246248800083af075c00041d983b20002298c531000114be2978000816724d400087690ef628044fc88b10166197433688029033185c5df48158ce61c0a401c019002e003c40c469b8bf6106420e426193321dec49a8001084200bc4fc85f9134228041958a631332098420d869b09861b7411d87510135098645382610adb15b447447b18f6210b22cec4a9182d11fe23f847b08f2168c30383e9102908d62d18607118904ae41c8a9309c6048e36688c4805f00bc0008123046a04ac4fc4235805e1de400041238ee227f2017c02f0b4627c44b689f9046a048c4a941e78a66200a091c02f0b4627c40918a0112da27e411a81e70d9e16744c388e88b3b11f40308c9f0a361f9463d88391ee115b600f89e8846b00bc0918a0112da27e40f385ab0d9a1b3c4d88081116611f423d847900c2012c4ea860d054e27b437f823513d2300428b888311022f5455087b90612327c7908431004e2a1a153c8ef187e217a0f3c1e7125a0a9c485837b13310a9e75889fd06fa26620f3c38706e20e144fe897f16c6242a091c123122604ae01785a313e21b3c2d081e71a8e188c44181f717e62d1a091c76513f100be4b689f900c2048c4f88605118a2a4c43b89990ee61df43b4870d13fa00045008151054e15b44f4802f135a275469b812a8adb007c28088e913da15b44a442a794020a9c4ea802f0b3a27a428089ec937b0e145364123824627e44b6c77b13310a9e600885f13d20a9c4f6412b90be27b2091c06103ce21dc54988c50c1a2754091874312da261c095496d91d226644b6812a92271d844fe412383ce21dc41c80611402244c4c388e9024627a428d8c7b1971244e489800083cf079c00089358efa26620f3c93511d201844c389d51802217c4f489ed0a620984500876103ce27f24c3c6230a6a019424d8449009e261c4ddca0113431da44cc498789362dfc4a4859c926b01840cc89d5126a00044cc896d803e254e09189e8926b1d9c489c77114022c944fe41998a422ffa091c1990246013a477c50b0f19) (ReplayFast.packedGroup 6 0x2bc05584448f7f01845d347a38936075c29a859e8f17183c4254751812626aa353c0e1071201842b2851b0d4e2602090c12112b9024e0498bee8d4b1894581468f8016005407d89c309b614bc2074121866e1e2c3478977067626ac35289911e320482352c8f914221dcc51d81510e721cf418b83110efa05443bd8a3914d619b432e8a2f0f7e14bc29189e7143a072442d836e8d1f0cec47c801f135518ae20a85a307d221dc43c888110722a4c57787b91e1a30dc14f85e50f322e1c21681a3055a18ac352817a88fb189c24d844a8383195432581c0884b145c30883e90b8638e42e58d050d9a169c01380db09921e4c2ab8563104d0da62fc823d10450d865388aef0992133c25584ad01d613140e0c1fb122500ae5388aef1a3500a60158029061d024e3b98a3b01263524517409386c21dcc51d877d0126284400f88f906d2279c29a81c086d31df43b98a3b06c2024c50880610c220fa4386888310f22a845778369127e19bc5998741123a0e540768bb31b610da610083791b590706508849b0c4e0194595844b127e0f8c100859f03a607040eb89b30136247435e80ed0c3a18143c4409382a20c1439e873906ce1914336866f0cba24fc7088201096a38dc30086050c22279c24d852f0b2a167c5748d7709aa15dc068818907c626cc18783a10d7a1fac30e8a830136172476385a1012625021b0c773147605443be84fd06d228bc1b08201127e0b5c337847913ce145c2858a111e9228721b4c7731a9228ea1b0c70b09fa1dcc51d877d06c2284400f85170a0223e44f38a1d0936189c0328b2b0896112449f83e308320de42d18ef318410d860a887390e7a1914336865d06ce384425a8ae9142e03446ae434786d232fc3be834706c2254a1b4c1cd129e260c1b482e100c232fc3be87730ed2283c34789310ea21a0c6a48a090c0a168c22e82010fca2f545fd8a9309fa0f8c2f28413084a2764313847c8ea31e8c3b48a110ee6283c38c877d197e1d443aa85750afa25b449ac9b30d751e8e34789310ed228443b98a0f0e3232fc4c181cd129e0da438089691a921ce4504864500211d4634789310ed228443b98a0f0efa32fc4c181cd129e0da424d89d90c1a1e8c38086ff0ea11e8e24d89d90942284438c81cd129e1d543ab857912f61d466a48a0512d2282428587478402370237ec60d10be10546b0468f997e1dcc507866f0ed22b74508466583b2026a0e6c1cd1a5507a601c86610e7607a437e41cd839a24e2237c5d308de1ada0e6c9ad133a057450881cd0cca1a3c3f88a0e8d1f0c7c39580f08b4b15d40ac41cd926a2fb469581cd141e1d1c1b0c5f90e321e8c0ac87510aea1d4c4d9868e839b26743be87470e860cec475836102a2073469585a513b2282430286ef093611e439e896d072215d42ca897f130614a43868a0510ee2a3c1b78939866e25a20e6c7470e860cec47585a513b2282430286ef1a56199449882c5136626741b08151127207343be849b0afa1cf41c8898313621c34441880907a22c5c1d28cef12d126c627e850f000228144c288ca839b06f40e6849b0afa166a49cc36b06fe24e44c1474782ba28422d2c99d066e16945028421009634ac33289bb11d61d1c4d849bb8b4a28143b48a110842012c3be852b0af213cc0a485989363283c3b48a1102a21bfc56e895512d91d1e395876301e228422d2c337141225a44d88a11135a105428584210c0a1bbc08c81c910ee20e43eb8d650e8e16924d8c96910be21dc2c189ad867623aa4d0c20307da171a0aec7691339056e0ad815d122526662bc84f08ccb199449a8a0e8cf30cac460466587361d0449a8a0f0cf2199445b871d07361cf24cac5290b29261e4b586ba92ff13f42878c1b0a3e281424d85730b2925b63368eda92a71da450847e784021f9a4a5c49b08911a3e24a84a1013622dc347865d0d712526250800092732d8c48749358ee6267223cc62708f1232e37f85790eb1209603182548ea715f43a989b30d791fe61c481e280d71ca40b4806a8fe300e4535470398763a522f9c4b5148111ee25985fb083220942d6847a832f185c0cb41598c2a0562042c5fb096602122f1c9390be51676544879087f7174c2ea83e303ee2a6426742458e7200e63fc83fb007226742ce871b0e3a054414a8703132e145c38f89790bc607dc36a86dd043208742fb8925128a174c1b882e108de2f5430989a70d7e2d1c3b389b3048a0e8446581d10fe10fee3fc8039133a1c7c4bc871b0e3a054414a859d0bc607dc36e8219043a0fec4928945132e0dc417085170c1a2f5222ac08f009a1aea017c02f08a924b601789fa865f00bc19740a1805e0282002c02f0009244e0178a688f3f00bc3cf46f9805e1be21ecc02f07b123a60178994919b00bc69743b7805e0eda1d9c02f076523160178ab48f0b00bc3c2478f805e1e3a405c02f1015209e01788268f5f00bc3d74089805e02223c8c02f0f210826017820890eb00bc53d483d81d22bf44c048038a2e1c323f8c57b0b351ed624a859e87f70fec70047b38eca24ea2cec71d0e3616740a845e38dba05443b48d4716d503d60a8871d0e360a5201cc71b0e3a3a1c36f86dd0bc6174c2eb8a5d0ce6199c614821d002e136c07a80388bc71c6c38e8e8702a21b7412885d90b3b19cc14ac0170032003c14a4039821a)) (q (ReplayFast.packedGroup 6 0x43c7738e9684d328ac574873909ba2d3426b864507c62c9c36c84b70b962e4c6528e970c321004221414b82e6006c0688367030e28ac3b48a3910c205443be8305123203b40708a0d11ea2ba4301873909ba135c50c80bf19be2c9c36c82010742329431b84350eae25cc1d2897105be076c0a58bd50b3e127474b417380361df40b9891901da0384506853111e905ce1b38187145621841cf83971276263410082e107a9006e0c38a2b10c21df40308305003605cc24b8a5510f21c3474b82a3030e0c1400d817300c22184515849714aa21e43868e970c021df43b48a3902a209a42b4857d0af215d450c8ca5088e283439c8b2708e2112c26e859f00ca018c275c18903b9125e5d981eb131a0e5449d444780c21f943f68a55107225f443c8d6909fe2b94386841313c60f8c3008491088109a63be886100361da451c859504d232942388adc88571d543ac83fb92f625c416187ba84d31df4430801b0b32061c3b48a3908b209a4506801f11ea0fec33e8adc87f70c140c3801b02e621843b9877d0ed201841ca8811131a1f6c386426988b2054422341738efa21843b48a3902a213f41fd81730b3216541348ca508562834223cdbd15d2221433e8dc5031206a41ca817088571da451c886102a21df400f850111ea28640e988cb1b8e0b0c04d426988e21ce20b9c3fb09fa15f42bc85750136286465285010a1e142c50688f513c62a5408087390a32229c22b8cdf02e61b9c1d0897104d20d921fdc4fd010215e42ba8a19194a143c24b88f503b6167a00dc76910c20544232801b19be1ce21c0c1db093a000200dc367030e28ac3b48a3910c205443be8061060a24ec10081eb0fca1fac5478a931506006c48c83a107020e94539897112e60b7c4e3832507aa043c11483fb17aa18041ad80910c2a186423343fb80c21c2c0a58a190dfe15e43aa84f30d0618642098bd8829725cc0a5850b11ea278c0ed849d0b3d0e065158da91179006e0c38a2b127607ac52a88790fd62a0c3f28839151e08041b38769147221840a8877d00c20e5c4c682e107aa006c46588bd14320d6c1c0870c87ab061c3be84fd17aa3a5c151c5350a5e200200dc2e10efa218422d81870ed228e40a8806107f6286422385990b3e15a42be801b093a278c74b842a80370e94170806112f6129404d897308420a8c3e589c7064a23d4087806502aa2d4407980fd141a006c2808d6903be2f542f083d4888f0e940ec81d712f623d41bb897287f71bfc2bc859901021d540d6869901350e06280850f141a23d46b787d10e71061e3b4886102a2061c66e8738848701841fd86010fdd061e4308769147205443b9877d060a15d4591873d15ba090c1d08187011e07642a6859b14c2127438087551286022c46a8e470835061e2ba8459030e283400f88f503ae166c2cc85350949061e2ba8381030e060c5e4859b07fe3832121c8610ed205443be873d06ce28e42ba8459072e24641218a0d096a22141a88759119615343808a19011e25cc19f88f501c2071428781e2867f14c44bb84a50b29090e430876902a21df451c8add0aea007c47a824312e20b543ac88cb0e02013c4b9833f09d6180430685d113c6019429a84468487007c47a88610ed205443be873d072e246451c857500c2023c04085350a56278c20d854d074a0ef41a889730a9e0b7c19f8df10dc61b64300860d0fca090c20e454d8ed228e43be857508ca218416a853f0eb513ae19f860110c21da40a8877d0e7a28e42ba801f11ea0b7c3798397123237c407687e50fda2954547897d10f215341d2897106a20c94040854f045214d437186d909d6278c600841c8a9b232c36b885314310cfe430876902a21df439e8a390aea007c47a86f3067e26341cb89191be2295443c870d09fa14040408a1912e2232a19fc8610ed205443be873d147215d4348837904ee0c14379833f0742075c2cc84fd0e1a220c5508a7701a20e9c19f89c9063e1da43be8a3913ba283400f8df111ea24640eb8add138a19cc2ba859b0b3214d429589e3094a286404e808d13ce18342a649dd8ed228e43be8305063e39fc4ff8ca515d214c419e49d585920b1c3c846918d2224ec3b4877d10c2054451c89d511ea27745068df11ab224624f3c769147221840a8861505aa2a6c3aa49dd8a622c744c68739176627140688ae893ab272c72b891885ab1da40a882d51471273e25b840107bd272e1bd8f54900323d400f8a0c8d371a6c4008229021e1efa348c9cb1432295443c87e5151e24ec37987690efa1dcc430815114721bfc2bc88cb0eaa0e9416188e51172043c1148a390af22c8c348870d09fa02042cc81ad01351a46300835b1d2e14a434849cb94aa21e43f28a8f12761bcc3be87690ee621840a88a3913962834280801f0e1a23d45918e970a6a007c47a86f30e1a24ec40880bf1b79204651c81510aea2c8c2cc808106b6074c30a88110135272e49d8e57163a1ce44c680bf06de15d444288f50a6226442cc81d302e127163f9825d017d26ee2cd8599093614da2c3c5870b3526c62988598935b14bc24d859e932314c454a498389361ada33dc67b12f125fe04585f714ba217423049778a662902421c21f1085254e2fb89a2928326e418e4939872225e2425ca37073a2562413c2010ca620d2206c4950819208e17b8e928157) (ReplayFast.packedGroup 6 0xd9c21081790a4220b44d187f1134e184c3868bd510ee220c44081f703f207fc54787fb10722a843dc830901aa03444478787101e1f740bb899f08360fdc0cf848b082a23544af811905562df44d5419f85c2114c12f87150b160d140cf882e87ef268c1f183f70b5e2f242348c9c891710b4217848b02722334273448d873a25141cb897906ce1414470882d091a268a282c2e116c2267c282848d134618442b3448d8fe23a9a227c70710a50dce10085ca84b31cf421086e10dbe1c7c01c8979134618441b98945021209643a043739346024c1b8845d0fd62a0c4d1809304021d0419fc645142d0cbe0e4887914e21484074858e86371b34197409381262492174c49b0af216520bbc4b30a46135a0a5c52f0be50456317862c817f0eb419340938d421df404940bb801605da049c7ff0ef61c6449d8b25126e2b7405f865d0aea024c49880bb04c214bc495409382b218143a1809312421bcc44d844f030e24cc02785010e1a18ac1a4892a818f18146c68af88177024c490814b11b21bcc05d89370392220c55080c71246045464a425989b625844a6831c818f024c490814b11b21bcc05d89370392220c43b8a8f0842031c48f82e91266024c49086f30d220962174c09312420dbc49242598966156c29184d70246270c699847305ea1b7438781510e820ed41b3831b0ab1031e04989210296236437989370392220c5508877151e031c49f8d9915ba0d9c4928a770ef61df41b780d1138a24cc2918ae8818f1da449240bb818e02ec04989210296236421086f304b224f43b8876f0ab624ec499841b02de1c2212ccb25100107c62d882ff0dd105be0cc858310ed02ee05d8e86825f12d421080130ed6148c2b988851552262a05dc0bb018f031c49f411586ce3b247aa8b90818f1d8449e87f10f6502ee25a840b07c6024c490814b11b2096439180c701a2134c08a816f0dd203144d7881f12460bd448f810d039604bc05d89330f9624920b7c4b5012624840a588d904b21084379808b0b62012c40f87ab1b8a24cc2b48119082a3ad40cc41158126248437989271136185437f860d1266046420a87f5045608b40f888771106220408a88390f421ee4273813f170e12c4029859c818f102c0a588d915d2031c0b7861503e2266443b41f181262484379819882df024c490814b11b22ba429189330e4612d42ba854f0842106c37981f1103e05bc065892307560b9c174808b151e21dc0cc41f1812624840a588d90de616c41d582dd03e20ba454788770332227a174c09312420ddc1d28758818f1c8c25a840b07c6024c490814b11b2096421086f30a7215fc37f854f12aa104c02582e90196207c0f885811276184c24687b1018d052e492870b08421a8c36b87f1126e0cfc1b38b0b127e1d9c29885ff02950cfe19f891f02061b5c21085bb06e61a463be892486e71a8c348433f8dae1a8c210833f0836096404989210de61fc449b86110e1a220c43c8aa115de29dc0688373127e1d9c348c531161217fc40843738d462b7432280bf17920f8c403433f867e180c068810301fe247c47d837312761fc436b43738126248412c86f30c261c344418aa114ee0d9c1c4895d12790cfe29384210246108412c89370c220cfc49e85270ee21dbc1b9849512750dce3b8876112ee165219fc5270966024c49086f31a72180c6b3812311f603440818473123e1c344418aa114ee0d9c1b987d10e7d096621084fd0a16148428e893311b212cc12c893d1a72180c6b38103067e048c69984730e3e0e843a0433f9ace12cc3f88039080a1ce4348857301020cfa4ccc0931242148c29889330b062362155ca8f05be04641bb85830f7e0aac11849778af224fa175c2eb1df1257601c873c929700e413d49438bf21af245ec4a10b35214e17d8e7c8fb7018426d84d501a213f461145b98452322c11e455b8a46359a049c5b90fb6249412c893d0e3e1da43be80930ef61ce438083bd0ab5204605f8738845f17942f482ad045d2006385892488db035445882e31b010b961838dad1ada0b8c172802908d91ffe3b4893e893b061424e86fc8b7316e44988339089d09663b98924832309640c845b98fb60c1449286d70ed21df4049877b02a21cf439c870112760e8405f85750eaa221435581830b35156e3ac8575017d003617887010dd21cf439c800d0ab616e42e684da801b00342d883170ffd1f6e19b891e8fa31c7c49147838a5e270c4e784dc8b6b17d42da46a58b621a92385c77b12751b5e49286a18ee624f234cc9d709b5115e07c810708ad1a463308c988bff1c7425a8d328bc7075c4d8402f8c92194401745e19aee39d426b41b18362153a2d5c5230bc5152e2a5854e8693189c1a4454d8ce6198400b453d8aea166a28cc46b0a7a202c6bd434980ca14d44a5434386861b2c1a444ff8ed22572279c77b0035127615688b08323064414f85ab0f05125e1718782888f1da44cb4443812218dc0d085fe87f7148c25986ff13310b6631282d887ab106c35042a383b6074c04d4269896e0f7a0c3c6ff0a56232c3aa808107f616620b9c2770741052e05f87408037006c3b48d9910c1006e0c38a2b0ed228e443081510efa0d9c00d80d102e6052c1cf83971276263410082e108ba1f943f58839150609a4506801f11ea075c2cc85690af228642808cdb17aa))) (q (q (ReplayFast.packedGroup 6 0x19b432e8d6b0aea091c470853d0e3219bc35180b911ba1c043aa87590d2a04bc3e042478cda19746b585750e321a8c35587550e02237405c88e082b7125449a40b98ed223e447a80b90efa056a05cc77d0cce23c433780930cba19b46b5864506ce1da447c87190de6224c471857502b21814008824711b621e41ce8a7115de235c21288e70172126c0de853c8173199c478866f012619743368d6b0c8a0d9c470876911f21c643be857502b6056400888db073a0e4446b80b911bd056e32e866d1ad623ac25a866711e219bc049864506ce1c64379857502b2098444285a3002214bc15e88db11ce1bf41ce83910d1e1a0c5c6875a817323841b582e7074e1da447c86f31126238c3be80b90aea18142d1824710ee220c43c8a8f0ff62024577832507a22e4c2e1822b040609e41f7834506861c540ad42478e1a300427e812b11cd02e6470876911f20a3c30a832b0bf202e40ac8d010dba1c8c6b5863f048e390a05cc5f90c2a1d343a985790aea02e4238849b07aa35aa246c44b0a52013a237c66908dd114e628809288a315e40ac42238446024a218c2250b662f8a208c65d0cda0a52206cae701250fd625984b704d2106c44e86a487db19ac04943e787622a3c3fd88b905520d0a11ac58304690f66157895a87a7036c0e043cb8dde3baa153c49b054d061e2bc818684b71a1c12d8634876b185438c827a821b12a408c83770a06323a062c0c502190e8600c800f002e0f721b0c01f11e10b2e476801f1409086610c8092858f16a432342af8ee62512153c2a300010a7e17383b517050a366b386ff0af22a7c140c4330b29068e6338092830b035c2b083d882f725ec3ac4163992e024a08ac2b50ead029e585891c81132a446d8405791021ee444187a100aa10c40538140808f142c37780470406031a023c50b0dde031c0b184150a1618440238b870f72220442f4047853e105430886ef0b46179415681fb0a161df43868879008e2bbc32785c2808f105428585a30dde184443b8879110220e45498aef0f72011c2f285c3085a3bc432a88cd051a1e7a020c77d0b46184416582c702f6080c0fd828110be21e457785c30b461844377885f10ee2a4c023829f11021ee441c8a8f082a142c1e983e701120104218879f030a123c0d281a31e3a20aa020c6110b46142c42f887710722a4c1e9829f0112105437785e5151e010402b8185054e04542a384e6854f1b4425884e115120c9c1d68790830b105428586ef11de13a42588a89023a1e4202bc04107ce0f4c20a850b0dde18444668057191a0a9a02bc0410f522a2402b81130796139a0bdc2c70596105428585a30dde18441d083d307ce0fb41b087690e1a061437e887710f22204022883915de1ee45c984310c960fd4344817b00ae2194206856b055d103620a878d09d212bc08b88c487eb192c1f383d30f4e1ea41578c8d095e1e321d0c50b0dde031a1b0c2c70596142c3be85a30dde18441f3848f10521ff43b4870d0dfa21e43448aef0c962e4a07ac0f50e710c4e2d188771526011c3b4862a8623148c54f42bd91d6148c47642af8c961954405422f8c222682044c6ef082a17941568047045e22c43ef84b101120a3627381a311dd092e1578efe848b19543258a710c220fa467c836083db12ac2ab84c882df00e4567412f83a2199208fc49b0819030e3de811e8077030c26d4013848a16ec330867316da327400987790295004e3308673193a12d42dd8b6d06ce265c309803b0026251416f87da802719843398c9d096a00ec26a828d02de265c2608675039616ec5b6866700720e4408180fb02160c4c43185b10bae1ba400985fb19e204ba009c8e1132e184c18f85bb133e14e40f6801312a507b630a85750fea0a941148b8d19020af43ad403b8cc219cc64e816f01a216ec5b689970cea00ec2e6831703d904be18f812f135507b625a84c103960d9c4a283a105be0c244d7876508a6092c558416f8cc219cc64e84b5098219d40e589030b762db401c84db15d2102c2e785cd02de07b41fa83a1062217ec0d088230cc50c4620d8767062218544d543f5916a2ac430a8afe83db13f44cb86130de60d9c2918531083623840f68bd7128907b6188861503d90c463748ddd083905be57484b5132e1bcc18f87790a4614c44cf88e1067a0c44374816f00250a3606185d109b5092e4d586ff133d072e049819f133a10444cb81cb0b2e14bc39c824b1346052c146424b8396165c39c86450a5e0e744a2839712f20fd457484dd19c60f8c125848c87eb0e744a282010396165c39c8645072e25e4170836702f203440c480ff1bde26b447087eb134e2a0c40d860f0a1e285c259899e83970e744a283670ef21d9c4d389ab1a922b744d186450402072c07f83f511c2147c71b8605109d072e3b389ab02a21de456e8ce3096a072c1ce8945134e35244d1820100c22f2457483e3087a13f406384508823067c2088996891b183c1b94469841e1a92208c99d107e1f220cfc19f1339096607f85e303ae14c44c884111e5635ba0cfc09304b20e5c1ce8979128a12340cf88e101fe14c45748b0908d2122e671873888d3238429880ff09ba2c245748b61133e114c22e89a318063a1a229c06114aa21e428586130e190fde308864f06e5067e0498259091a0e744a28061072e25e417089931152) (ReplayFast.packedGroup 6 0x23f40128a4d10f22bbc4418aa1172a0c1c18789010d9e03443b9891b0e3e00c448a878b12321ce448a8007121e1914336865d0b921d2c486403191fa29344418aa1172a2404012877312361c7c18382dd0062001c487827b04d2102c3af8b3e8513240c5d1891b167e11ac33c8b5684630fb440940f192062cfc0788902814f240c5cc80a701e3213c5ab40a79732029c2068ba4814f240c003890f01f60cec19b88d711fe029c0788a4d10ee2a3c003890f072224041b789110efa05da053c3370676235c05380f1923603c43b1891c82171a8414b80fb820603ec08583bb1e51069e2fa80650b6a069c4d24007800e2e92041c4950d21001e48180070de900c630a8ba8800f29344418aa10512240c00f88d7067623f416f8007122a191c1bc830703ee10fc3bd8cd6800f240c00f800711ae0cec47e8a4d11062a8438f828904ba1da448e8b9908d61c12003c0a7000e23f4422801f0676235a003c0a705120c14003891502e6191a003c0a712020b841b38289120a225c481801f11ae293443b88831542350c5ca8f2103fa00c400387cd0fbe020c19c88fe81071fec54782e100c20e9c192823101060f9c154815f0e2e0d12053c9030ed2029a144c9030efa240c59f82890c8a240c526887915de1da448e8ba31236007c46b86a30cba19b466b890d0f3215d426c890885132e8c48d828912051bd647f801f0672235a365c2c30545044e2cf859b0ae614da069c11301a604f2090c75102410cce24a83328c4b0664312468595422bbc17244d585ae11e21b4c5f106d1047626a8d77081e116424a80b31aa6167a05fc11d017d0c36329830c8c97177c23586be888323dc00f8a0e80bb1124220805d1bcd158e38c854188d61ce21dac8e7003e27621a7c14d0b3d096e3aa87590d2a25c409788bc849b03843fc41e98032150202dc6f300b500a63b2877b13561de43b789a913fe1c6439c8673193a15d439e8397120609344cf81e904b62674076802884b71c64009888512be0d4467741e98ef61dbc4d4876513561c6439e860903d218541a68758849b15d425c88cb06a20a92014c77b120601843b789a90eca26ac4ff87190e7219cc64e853b07fa191439e8367132622a42548c0b0a02066c2b1870d07c621dc4418aaf15262a84790830f00520c2453b81f703f21e1c48986cb0d9e23443ee825b0d0a3d920f4c77b0ede26a4325876513561c643bc86010c26182412689970c2a022c1da81e9108632742ba84bd08c238b43ac8237041e0d3c64044ad80c2072447040db895a036c26546d7871a25e2352c95f12d2007c46e436186c22822110c90709b6084610882210639150600b800f05770eec4364221844209a215ac2bb056a0a621b0c361134501ae035868684ef11cc26a41cb84ee15020cfc277039505be13b819e812705bc04946a18dea024a0f4c27703d11a464c380928d0f1c9c04946798cf2024a340c87b012519fe4f08092859f0b3c049467d9146024a33bcc6b01250a5e14b80928ceb21040494671912a024a337c8c1012514462888092836f09dc0db44f984ee13e2004c00901250f361e6809281e309dc07843d787ae024a108c211012519ae45d809289331264049403f807e024a332ce330125198e58e809285df0bbc04945898b12024a149c293012501ee03d80928cbf3ac404941ef84ee07ba325cecb0125191e46980928c7f09dc5a0463584ee2ce2317c2771ca118b633b80928c4b20740494097812e024a2f9ce250125178e63a809280e301c404945df92d6024a2e7c277175916de612809287730ee404945b39656024a039c07301250a46148809285170a2c04942d185a2024a133c267012516be13b867e8b5309dc340458b84ee19f203bc077012509961328092873f0e7c049407d84ee01f203fc27700fd09be13b826e84e709dc139429d853a024a113c277044d0a6e14d809285430a84049456d8cbe024a29fc671012511ae337809287fb19d40494395872a024a1c6c38d0125085e10b80928417082c04942218442024a16bc2d70125085610a809287270e4c04943998732024a1d1c27707450ec637f88b285ab1c7c1ae429f87fa0b5414f8a39134e006c7bf8958853f1da44d3410d85ce0ec419282a9053e0d143c086c90e2a2244235878e813f12a428086f3021a15b404f88770bbe1c321b6c2c30a7d0d6e0308a91062b295c4c042d5934e1df44d385a9134e006c4ac858b123226341b6833b066e0c5c18a88f512e6007c0e286f3141a0ff40bb876914722864287836f0232215416a87f7151e0b143e3887702821c3402886011d2e0d6c12a82370f050ff61fe89a685ab2b744b9813719ba15d40a58885096a278c55485af143208d416a81b313cd16be2918ade8b17269c2c585a98ee6213451b458b803625642c588f510960e6443987691471162e19d826b934e006c4ac42338b6e08cc13581f48a4f149c2c5426384c6024a2c5c4b31ace2a546bb83da83cf18940f342998532024a2c2c33912bd160e45f80928b0326a438c848a8ad70e9c5b34567920615663d189968aaf15d40954547839a253a282c51b0a4213f44cf89ab132e0a344ce439b8736024a270c8e1095f1df41b5448f8ae6166215ec2bd0b090f56309880286d70af472588f4857b02e447c82798ed22382123ca7118c502e638c873d15ba)) (q (ReplayFast.packedGroup 6 0x46e006871904c2306c1b586ad0a16145c0c38a04822b011c37786450172014e3028052817319b4333800d1f0a1c6467d857504c204ac2ca85990102054c50489df091202360468971022a10aa029c6ef1b1d011e3368f850e3205642ba8019001e005c1f083dd128d00367c287190d4600342bc857514d62b74336846b19c6006400780171d1607a41f083dd0a6a14c470c896d008e251a006c4fd0e3205640068489092a128424d808d00a614c429586ad1192054c4b8815b022a02e43aa4115874a1c6453581591f0a1b643a78add16160454322846b06ce10540bd896f118627044c489a305ce183420a80470a760a940ab885f10ee220454787fb0f720c9c1928343085a046c115825f07d60f94489417b8b46181c1f48816808f011c67d41538eb602e63558adc811b1c040bd40538e32003453584950b263e1439586a3011a1a0c1d887550eb626ec36c80530a9e07a42c0408d8e32003453581590936012c24a8f85011a268c64e8997114a168c37e879d133d023638c8159001a126c02584951f0a07a43ce800d092a3e140f4871914d6164c4dd8739110a12d4355875b00a706cc19e873d197608ba006c4fd1f0a1c6400688cb0eb21d6c36c869500a6023404d859b054606a460a854f03d102362cd808d09fa1c6400688cb0eb21d6c02986950e021b647c281bd025e0a8c5358c151616001c05c81e906ce007c1528153067a08be1c8868f02e1054e0e6894f140a1a946e781e280a71a5434186d90e32056402788c91f0a2c944d1899f0b36305456e85a30c0a327432286a9054a06a438686fd013621e44cb80b115de259a006c71902b21cac3518153011e0a642cd81bd03b604bc029899d0ac61604117800c80a7001c05c871902b22c944d186050b461bbc4c9809d074a13f426080e3069a0ef4352870d10ee220c5478a930f4204f40a18119022a267c34185290bce265c19080530df10d3600380b90e32056459289a30c0a29841a3c97906b60b2e19b89448533054c14c801f05960daa14cc15305320b2e0ed859a85332b740a9808f0e3205647c286450cce19b423581e90a7a04bc003837f001a0ef411781cd129e25a40088360845f1cf41a88884801b1c64530815b0e7a14bc25a800d02e5054e7c2871912e2054c0ad873d0e7214c42b1859b0cda06b40ee8183033e22140f44153845e007c1b581530b3508be4bd8971074a1c640ac84fd1f0a264c454897912be0b9c59289a30b4618142cd842b130a1b6437f874f182a1aec585899f193a11ac02d853b054a0dac0c18535000e08bc4cb419d876a265a023c3e9008d056e1a3899c822b1c641d8811513b6056c0ce41158982126c31987190762045414c812a822b126c38c83b10aea3a2c08a82998a6a086e165899e82b715d42be871907623e14745866d02b5067638c83b102b2300443c8aef0e3229ac10d8adc822b19b435d87b5182a04544ab418b8ee623da03cc0e90a0612a42638c0880df01bc18082ff0dc201e45a9887080f30bfc180806f0ee6218a037cb6301fa067403c806f03161544090406f80f2067407e86e10db61da4037812083171b8436d806f80de1d6203cc0fd033a0a640378b6303161b6c3be886118d215d400780791bb20d4c0ca42cf8c46175a14cc18b03ab1da4090418b83160bfc17982f9128a2d8c4d48771135218bc4af86e702f20a64167899d03aa15d43b08120859f14c44e841d5932e130428b82a90ede268c14f85eb0c46075214cc421042f159c3ae41d58dca174c2048c2a80df25c41a6835500dd062e1c9807701fa06740c583591d5e073e1678217053106765b181d503ae073c3b889a90dc21b6c3b68777033a04822dec06119a5160e10b866482130424003452d882a27d21e9c1fb151108be28086f10e1a21e45778a7107d2109411f822f07a6171a122c2450849136624d869c899b1694090444b8d9a16f4266430d84020c32077c20102421da44d380ef01da0e1426c852d09fa144c280849b133e16143138065034e0b7c22586050b460f8c357455994ae280a296c76901da0e1426c806100ca280c3f68a5512fa21e438686050ece069c29a847d172e267a26cc9970a2e10e6154858481df04843b489a7000e03bc28985170ab103be090876701dd069e29680650c4e21642fd8419034e10e448540ef800e1da44d383e700c204dc3d189970c2203bc38643f58b42168c43740ef87d218444548993040221e44408a7115de1ee46868cab06e62fac2e3864501de16842d387410f0e0d9c3d382a91c56257c209886e87cf1da42a843a981da280a1b7c1d7000d0d1632c803d1c9903fe07f8006856b08ac474403d812e0e4c2c189d104d2041c03b851109ba04bc01e82b4807f041c01f433f867e1ce2146c37905190aa63088746852f0e1476b41a78bf6069a146c385033e001a144c8d50bee08f404585f1115629741fa427b8126001a11cc8f714363d344c740a78c0a183c195829e8063189c320402585ea39f2003c90316ae240c3be8031122a00942d186ef1206001c48787730ef6246c48c871915ba03c405389110aea0984298852f11ae242411a86fd11fe1a0c380875481e30fec291828d0095029e56e865d047100c648187730ef61da448d8d4912310096481877b014e23f4144890301e20094100891503ee10fc66b83a8804b) (ReplayFast.packedGroup 6 0x13d2036c0330ae61c7425c854f00ce003409086ed0fe2047432f8169021a148c294806d030e056c1b3863f0e8225144cb8645065d043601985730e3a12e42a7859903061cf2036c5290242061c086815d0ed201b44cb411d826e00cc2b9871d0972153c033800d0fe21ce439e864508d60d9c0b9816d026214a408e41318b3202040ee411d824213f40c3810d040220d4223410d89fe2512033c00d024200cc3f88067021a15cc38e84b90a9e32ec00386ed08b204c424784fd0a4614a40c381cd0ed2038c08e4131826e001c39e86ed035208bc0ee8187039a02043b4851b01c614a408ec23f132d0436033813700661c7465d80070e7a003409086ed021a07343b4851b01c624e44cf811d0ad226ec0de833703821a9208ec10d0066003409081cd0ed2267c38e873d1272094c03340c98262032425e854e8237126c35e410d80ce00cc38e873d001a1fc4086852f062e2ba2086c121030e04843b48137137e24e44cf89970c22046c081406786d60c1400681210ed22afa026c0330e3a013439c86b50b3615dc4d9404d80661c7439e80b5001a0484019871d009a32ec39c80070d6a019c15e81dd035206bc2a78595110a12e427e81cd0ed2038c49c8245133d040e19b895e80cf0b4c151404d930a003409087f10d46013415181d705a20ac415b82b302e6019c29880b9830e1da44a280ef1339019e1b380330e3a003409080b906ca152403340b98fe21b9436d80b905f2191435981870ed2119c4a2801112bd0136019871d009a26cc0d780678b2a1ad439c404d86ce00cc38e8591009a26cc4c281a90356153c37386d9190501362c884fd001a048415e80330fe206f43b489a3128a257c16b89b3055206a40e88997110a001c2948dcf03c6267a019c00d024201342088067098203d439c8741092a1b7436f871f021a098405a826f0206097c0a2811d016a1d0422d80b903ba06a401984db1582101c1ed82d702e6173c106807d846e07d2019c4d308ee0a44019807c828b165458481af09d5040e130810d001a048420880670e721c7c3a081450fe214c412c82a316120b44081817284df0434130800d0242104405c804d130a26cc0d5891684c3043400681210822019c39c871f0dba03d460a8495028a1fc4026859f0b3614c429184ed057a21bc13085f90d6d098609086b1083a08a43b489a3132e25e44cf895f0c2215ac692410d801a048420880f5092a0134086425f83560bb40bb8132823715ac173805a821b17e435f4067801a04843f8818702360a5403381cd0ed2043419d836a821b1d041ce839112f20d9c12f899707d2184400380e3001a048428d88a91326103402686ed0e561a8c19b895f03921e240cd887710f2080c0fd84ab151e1fec538810d0909097e3a0839d000e038c1c88979092a01342d686b70d7e18740d98529133e003428d8495048a166c2b48253866e257c2b582e71a31091609086ed037a0cdc4af81c1823215ac1738aba8367125423f87b480cf0034090815d001a048408d8295092a1fc40c3804d0d461da44a2806709fa146c28b87b50b2a0dac4cb81af01de16b432540678fe200340908769128a046c3a08367052a305424a8187009a1a8c2fc85b30d7e06cc10080ef058a26cc30882bd132e03a43db87ed0fd625f43f08067180e2b8c4cf84190a5215ec776406787c6170403384768237013438d873b0bf2046a0a4c51714e22bbc122411b8fe20034090804d023605743b48187132e184430b86430d461ae4158828b02920e4413788f310ba17ec20d404d8fe201320abc8a91326168c3028b050b86080c0e0404d8d82013424d800d02420a54336862710f9052609081870ed206cc4a241458b2e1ce2026c00d02420524026811d8cbe1da40cf404d8096003409086c1052a305433687410292057439c86df02ae051438f849502e60b5c35d804d011e025408e41458a4605dc55987b5031205142f04157801a048436082950cda05240ae87390dbe125443e8741073a094c35d804d011e025408e89f70a460a6208ec00d023a14c40ee85868293003409086c1052a19b43a08f27009613043b48187132e097c4a2839d0292137c19d853705310526336800d02421ce436f874112721c4c422839d081a22a44c980b9182a1254376899f02920a64130859b0af613bc4d986bb009a1774160833512be0b9c0ab4261801a1ce436f8741073a21f42c8843b0356098214cc4950cda00343da8595035e09864d9845503b905264cf852b0f6a052427b425f801a1a8c0d9865f000e1d041b3839502a625e41ad858506d506ce09086ed01de080408a82bc830f1da44d1417b94a202220abc5a318022c4443b8879040629f41758a7115de12ac0e0842482a703b453b8a571801046e24d85ad103104564c080e9090502e63708738811b14c4138404784021bc42878e37003336e441e828c801b2b740068f850e3219b402386ef0236006464e857504c204ac2ca8599010226744cb8489011a054a00cc0470dde046c05c860508d619b43338645001a3e1408a82010e1a21e4577815702f6006400780171c32118c3cc888682f71c642ba85ff0a8e1e6435641579f0a155c00c800f002e07a41ee8348823719b40068f85023604ac2bc85750032003c00b8e8b07be140445388b6823719b47c2811b0af215d4745850b1c31)))) (q (q (q (ReplayFast.packedGroup 6 0x6c004801f02de01843be814d13ca188c04b8a5510f20664045818300ce073472c40978ee601ec0038769060a0e8c0908a911396263c0db897480f71dec0ae801a80d7025c1c9820d0a2201ac4564071807e03947b0406d8aea048201ec009003e05bc290851f0066053427940098ee61dec00d877d001a002427e85210a1e279403d81d4801301dc3bd801b0efa00340368007003e05bc3b980610012295443c81c90e1a1da44f286010242126c4d68b7f025d002600480770ef6006c3be800d0ee6018422e898f007a0724386876913ca1804302812116ba056201ec03f001201dc53686cf03d603443bd801b0efa003400f816f04021dcc030887915de00f450d852309ba0f8c2e380c70c2211ec4f2403d90f22bbc01f800900ee29b4367877b00361df4006877308ba263c12e8975119e080400f80610ed204841de84d1086a181434186fd05c9002603b877d0ee60754038806d000e007c0b78137014e263c1c980970012083434388710a2204bc1df803c814f1dcc0ea807100da001c00f816f007e01841708861014e27941e781c9040a07f44418aa101aa02c403385f30cf102c646789cd0f0e1f7403089e5039221dc2d1804b07f6286c155849c814f14bc24d812b135a15f42ba812f0bbe17cc63840718e3201c203bc7730ef61df4516800d145501b603680770ef60574515407780ee01b60e280e1003e05bc01f80610ee61dec3be87690036048400680b103d6295443c81c913ca14bc03d850f03c61c3405a8975014e01b44d940b18efa1dec00d800d0ed204843b981c501c200fc03080b105ae02d443b888315262a843d08a77011204f44ba810f0e0237cc74c8683014e16e205ac1c90e1a279430284d8816313f4290850f006601ee3b98a1b05d2218203bc773145901c639c846b09e5002604b800901f2041c230406f82de007c257403f83aa382c1bd800706fa0de41b38659012e00fc6fa806f00e201ec04b816502c221c404d807704c6073a038c0971bea16da01fc37906f6001c32c809706fa0d9c220820d00d621c403b8511032606a410880b1016e02d40e78097041a01ac438882100ee388c133835906ae27ac0f28071007d084604b8441041a01ac4388077032614440d48583013501ae180806a841b041c07c887083cb126433b8f8083af125456c41b78e020ef40db417f81c6071c0bf41cd88b609fa022cf631e42375c1834043808601143df88a083830e9c192419f883e0a720cacdd713a9056e006815a83130e4c0034159851e126c3a98158830f0e3c00341838e12114420d416f8ee6283c0b6c15b02bb1df4006415b8ef60a7a0a6c14b0a5e0ffc24d86211d822ebc1d0827f0dc62f3201ec097072600f43928dc905761444097859104c631843ac41458af20482098c0e101d205bc003412989ae352c108411d896a14c426b410d8dc20c72078c195000d031630e82bf098503063f98e29146d024e00689e4811b1ce43398661011900ce52f851f183600344f18137137e13f40198123012600e42598d7702ee031439b80c1131615cc2a68738818b00e400689e3026e16c406280f10eca0482049c51b01261dec0cf40338a3e11644cb8a5b13ca00cc58c40f591061a1443c40ef8482119a062c5ab096605dc6bb80c5034103260558308817316542488271116d02ae0688176813b007c0f4845702b501d622089a880db15f41e2875a80cf1c8c2d2405d8ae62652026c31517a500d62bb8aa4805b29f42e2802d09620f4a006c00d02421da4019871d00ba1cf41b3845901ea11ac25a80350fe2019c02689a3128a257c10082df060e1fac541833f0c22265c24d89ad02620a8c19e405d8fe2003409080670d46061c3b48945133a0174077810c80bb00d4033833c806b00340908769021a01b44cf80b9133a019c4a2800d024200cc3f8818700ba013435180ef057a14dc08e849b0c8a011c30081310c0a1af42f8823d00ea15dc2c8809b0926209418580ab006a17bc3bf854480eb003409080330fe202e40c38067128a267435180ef057a01b44cf811d0c8a011c302804d00ba14dc24d81310c0210840748201095222a44c984fd0dda1c744dd81bd019204bc003838507522f743f287ed1542014441c87c712fa034c571844b07c60fc4198844512f2104c17c8d69122e1d140d686d301360b8c04e80748173017403680330fe20034090806708b203d4298852f0c8a11ac15e80b9134625144cf8129132d02e600681d480bb01b401987f1001a0484033804d0dda1c7422c80b9026e017425a80f50e7a17fc5db8ae91aee1914235849b135a0f8c2ca81890aee22240ee822701621da44d18945133e08042878047018e180411e825480bb0174086c46b0239017605c813700da019c006812100661fc408e8645021a126c2ca859f0ad215dc0a2800703ba0574322810d030e1bb43b4851b128a267c1d480470fca180441c8d9f00b9051600681210fe2061c05c806d00ce0134086849b0b3e04bc3b4899f0262011c4a241318c0218140f2410d830e04344a78a0513b204a63088046821b061c3768769128a0cbc4cb40b980660dac033800d0fe21a8c086849b0b3e047423580b9029a2ba205cc0b9024104765e58032821b04843f8871d0d4617fc0c38769128a2674077854080db00cc2b984b90e0e01b41b581290a56) (ReplayFast.packedGroup 6 0x1c3442d832885d70e942748d650ad20baa1c3c3a504dd0c661d283af063105860e7824902c1098e0e7825304c505860c4816106bd0c2e3b48761061626a21c0c00d06fb1d9414f437b867225d21a6c52b04b63b7218cc1cf071a0d32178c1450622098420986830796089a0b6c76f053d05760a2826e825b0c644c740fb825a0bcc3b980fb131e1dec3be800d131903ee00f806b026e04b417a82f7057603ec48384011c8a1b9c6bb82f105ba05b400f806b0ee61df403b852312ea279450d83a70c22016a096c12d0ef609aa096c15d001204b21bcc99f0012254211cc239131e0e9c4d4436d882e0c9420d435d844e099a131c26306b90d9625d884307bd0d8e3bd89a886c300244d44359868a05a21abc52304ed0d56147873c86a71b9c25b8940869b0d34350435185ea37da094c109053204a21a6c5e301f50d1676880f08687061c18e418f82ca063a0a4c6110a2e0524532433d8ed226a20b7c01f02dd0cd60ea824504cd0cc61d0814503c613c42958314865f1b0c36280610a8e0fa46ab432b8de212a4565870c864b05140f18120862305140f1831084cb0754132432185ce016a0d8c1b9099a08340d8431583d23272189c1d5024106e610686dd03d607940d8c3a1082d05ae2198437176d033e0dc81b0802f005c0b580ce86171d9c0064307933e143c08c86f3132e106c0e48877151e1f5c191841504520c061138110800b12cc29181e3028a00144c540298e1a183c01489a285fb1dbc3b089a7044e16b44c142fb89fa14042cc8145133d0bb607f860285b701b416d40f981f2041c43142658422099a0b4c0ff09b9031e0c48265018e05a41b14277896609dc09142eb8d060982066c6e9019a0d7a174c21104dd0b961b3889885c7041407b886285b704841b6826e85a310646ed841308322c544cf40fd8ad20514786899e81e703f40798862859f166404082c983a2026a0d6c1d90b35027e1d28241049206b44af897900020b9c3888529013e267a160c6270936026c4d982c100c6075c24642c19366189c0eb849e857b26cc6c842b58ada1a42159c5f9082d0ac6118826685571a0c11385a303050a9e118809a854b126c4d686270b2a06bc03689b317d206020eec38709fa14bc2988997104e23820bcc2270d6d05ce0bc8172831b05e40ee417582f205d20b8c17902e1001e0c68006831f063c00342998732001a148c39f000d07460e8800683b30764003407380e6001a07ec0fd000d041e0838006820b0414003428f872e001a145c39d000d03ce079800681f303e400340f781ee001a0b4c169000d05860b0800682cf059c003416582ca001a13fc7430d3d04863aa812084df1d6409042678eae0482130c75b0241096e2be812084b318640904253877e0482124c3c1024109161e1812084830f14090423f8afe048211ac61b024108c634a8120845f1a34090422786560482108c3bd0241083630a812083d71c8c09041e58e4204820f1c6ff024107563808120839f1c9409040058a4a2a9a001c003000907066668518836f145c11f411580c204520d4c6f70625066637b862a832f143c28241958c76110a0c9c5170b1d016e287805a832318bc1a24041859201020c1c6f70df905fe2fc824882b3148441a40a18a06028209dc4751c9904e62ae817e825f0b9c0e0408d8072023205fc6fb017d045e29a82a681cf12dc34740e58dde066206ac2fb05f903263948a9680630b6c01840c785fe19fa060c08b086102de29a8380816b01240cb40b18c461132055c2d70799029e16d80e6813b00fc6c1409784d226d203dc5bb018101c63108f4480671484019406b82de2672033c3e308fa269a02ac0231351011e307864f06d61dec01ec945008e267a011c00d053d006e09780068013007c0b78061001216ec3b9877b003601ec011877d029a279401e855b143601543b481210306066411a8877110625d441c8aa10e02019c26d86e3094e12d447780c10ad2176412d81f7172a263a033c03d004601ec3bd801b0ee6007c0b78009007e0344106830f0b6207dc16740558ef6006c00f816f00121df40a6803d0ab6106c03d877313ca00fc0ea86df1e6e1c24170860d0fb500f6011801f02de1dcc004813707c6101401e86dd0dc21b7c36a8dcb0ed204843a487231bfa02741d5403d8ef6006c00f816f00121df40a6803d0306075201ec07b0ee61dec00d801f02de00243be814d13ca008c01e803f00c20664306888311022a843dc80671436105402a842e80cf12cc29180ab13a229dc227897480ab01ec3b9877b0036007c0b780090efa05344f2805500ce01840cc8883154201c401f80d5101221dc549860d139a233c035813b0272045c1878309032a07e436783d1049623a2035c06700f61dcc3bd801b003e05bc004877d029a2794030819911062a84038887710722a3c30689cd119e00f401f852d1aca139c15686d108da0ddc1d682b480cf1df401f806100121dcc3bd801b00f6025c4418aa101aa21dc5498023139a233c00f816f0b7605344f28067131e0b845ca8bb3019207dc50d823101ca0642033c01f02de04dc1c9806b03b20842011c77300f62734467877b003600f400485bb007e018400380e1038a019c04b888315421e8406a830f0612050c0118496812f007c0b7877d029a18944f240678ee601ec3b481210ef6)) (q (ReplayFast.packedGroup 6 0x5a2063c95f00e6009c03b89970c22031c28580d719fe2afa06bc99700ee0dbc1ac836706760aa44a240c7818e267a067c99f000a043c0a281e3128a0b7c4de87e5151e2a4c47283a505e209bc14f81510851031e0398005028e05da059c14503c6073c19283a304dd02b610685f9044e24a47218c9c80e70ce403940898a02137c03b88a9132e106c308876f0e1a269c0cc82ab047a0442039c95f00d600bc0138077132622a403989a9001a0a7c327860f011202b44cb8abf070a08041d48cff00221f943f585010bea2a3c541899f19820e3a056c3d510f229c457784248113003414f8371004d01ce0178027132622a403b872b00e615940a489970ede14d403289a70c4e126c04a847d057a26cc0eb822f0b5211e2039c21700ee194c017848104022afa013c027135202cc4a2806100ee003414f860f02a201cc1038739019e1dd40368885011223840cb817a811314c44c8839080e7009c4d480b3128a018403b800d053e183c03580ad11c2146c3868883154201cc0448395113102b62c28027135201cc056899f03c614ac1d840ad804e26a4059894500c201dc006829f0c1e1404386888315420b9476b407385222262013c0d700e6009c03b833b11c21dbc4d38ad10102030c19b895f018e02b44cb40c78842106c4cf82ab0de2143c386887710722a3c08c80eb05ce0ddc063832881d7108410a89790dae073c34083d710c6178c1d2830681af01cc10a802700ee04a408482990a62148c2978337063a088408688e1133e265c4af82dd0db61644308838700b501ce0138077128a018403980d711c21dbc4d38ad10102030c4cf850f0e1a220c55080891062073c4af81d504ca0844158826f045e0aac113825b00da3274160899681af009c298876f134e035c1ce899681af01dc454894500e61dbc4d38ad10186009c29884210246267c20d858500c2142c386887915de220c550838905be37040fe82050fd2034406b86490e5a16fc18d87ac81af0aac26b84dd169a1b641f185c30b460aca061c6010c0a1844113811b132d01ce013894500c201dc45480c311c21dbc4d38305132e00cc30881c910ee220c43c8a8f10722a845778123133e106c15580d712be075403983f5048225e470a826705c21c441ba87c50dbe1eb40fe80d109b60c6c1f186491a09035e03082df06ee0ca408c80c7874a08a4130879b022101ce0e780c703120ee410882f902c20d7c04d816500e60764431810701e1030e01380bb02d900be3798584804f035c4a2806b005e159403b876f134e2b4401389970c4e126c26a833b0d7a15b429f88e1044e3274071860500da302c2ca8529133d009e2b2861107d2145c01388e101c62b4c15c40278c22159428b83e90656264c45481370b0a1bcc386887710f22a3c5388aef004e132426781ed01b6192432886d101d61314104880b03c2030a06bc06b005e159403b838901da1dbc4d38ad101ae265c24d862709aa1af42b6853f0462089c64e860500da1a9c08b88e081af018430885170fdd00be03b876f134e2b4401781ad00d6085414c833b11c2146c4c988a90c220fa415a82b910ee21e454787fb14e2009c67e86450c9219443c7829b05421f3c12b807304c625e438881030a361bcc1738ce506963bdc0af80d70335098e1798262857326043798102856b01ac19d88e1132622a439886110a36009c43c89810e660cba013c3e90c2229c4577802b19fa1584013402f95a2269c0358945005e238442b81ad932e189c24d84d50d7a15b429f8231193a01b40d682c90b3500be03089a70e56264c454836f0ace04ec17d861107d21c3415c888310f22a845388aef19fa36b401783e914e233f457780270ac236120f4c1eb03ca07a2056c52f093602b42ca4241848a090404d84a1056a01b41cb43c18a5e2ba40c084dc866318c434442a3801a08c415582a3135a2792041c3b50a5605140f183250dbe07ac27a85f30662049c04143bf8d220ef62f9806d0b290e6e248858a835f090404d40cf82a2198a059c39b113102b64d6849b035e063403680ad056a08bc18a81810a7e11da040c145000a12cc29180b3076a0c540f580cf0b3202040c643b583ca08bc19242b5856a114c18a4397862609840f581e504821a4429f8314812b02541cb43b182a2051419285990d9609ba15dc36b11ed041608282ba86f336e441e4305935a126c29781d103b2165404d806d04620ad4348853f1939056618288e1132e00cc256815900a621dc32c820d044e2a3c0e7826704ca0c941d2895f07920de21c9c06101d2146c0268981107a21e46dc87350f2d0dc60a883ab128a0dbc17d807710360dc41c98978875f05441d5c28b0e79081e0a882910e7902ee298816901fe0dbc4d687b50b320d64768840f04b601b40c480bb000d009e28b83e90c2238ec2e585c31a0a009c2d3892d0f0a1f641034265839e0992131c29904c6058404d43a783d613321d1c2c30492026a158c1cf04a60ac21cfc25b0b350e7626a806507330a9423e439784b6045a000c43300010d6629880ff06b10e4e0a88354869f11cc238834f09b901de03b89a2872316640e98170818f0bfc063438f8a52051434d434581d20d12026c06100990e3620c8310868b0284622426385e6098a110c1090252088429783448247148c0a280b302450ca6379850f0232) (ReplayFast.packedGroup 6 0x7c03b803d0a5e218424d83bd09a900f609b80fb0012256c01e81c50de627940e48877151e21840408a1b00c608e201fc49b044e0af412d8594800f0004003818a80571dcc1bd40078676001c023837a800f000418f801f00ee00ac1ec877b04ba0b7c14f87e5151e2a4c3b9805b007e286c28582a3000e279201fc6f3000a29d4178402b803e14c40008077008e256c042877b053e00ac01f83110106012c113403f93ca184446789cd0ef60a7c16f803f0de60c7c50d841b0a160aac3868dc110ee220c0fe8205151e1fec550830901a203643c9886b0112263c096812f04520c042d1822d03061a241988ca08113073c04482530492026c25083be8113384c13340858002007c05d886080ff133410682270bf224a4721879480c7143408c810b06321a8420a80d10fae3ce201ec299021219aa00fc01f001a0a7c3bd8000803f000401e801f00d6000403b807f028a14ac023806313ca04ac43040638672145c031407f80ee0004023833914361404031c33b00b725d41ec86350ef60aa43a3829f13ca181403340478ee60002003c49b000d009e1138942803f0004035801f005a01dc00080270ee614ac0a2877b053e00ac04180470462089c04d804b0699011e0ed8948804f009c01ec06b003e00b63b982ba804f01ac19c8c530ee6286c280877b053e009c015c2d70a6a126c1de8478804f2794308870d0a020aac0d4866f074e17ca000c02b0002009c02384c1005a05440068739039600f40a28523064a025413b403d80ee003414f860f0c8a00f2016c047005a00044d4805b010205b202dc02b000223844cf850f0596009c01689a9071601dc329804700560004470820103ba209c3b78e3700a6265c4d3860101860da424d817905a606cc2d44047805a00ac0ea800111c2009c03b806b008e26a40a8800d053e183c02d814504de08441a3405b80ee009c000802b005a01ac02389a9001a0a7c307864f007b238419b803c808f238428d830d059500b6016800111c2009c03b804702a2003439c835507560a7c3228979128a183c416826d007a0e344cb4047935200b40158047028a148c167824504c208c40b6404780ee009c016802b000223844cf850f0852269c16589a90ca608040ac805300fd00b600088e1004e01dc035851b005a0544006829f0756193c307894500c208041bc402d8852269c4d4802b0002238403b802d028a011c4cb849b1329011e0358857059500b60358429134e26a40158001004e267c3788089093600b44d982bd08f208bc1188227058216a2016c1d104b626ea015c04700560004013807700c605440068739039600b4297805b028a0c44140855a80b714bc006829f0c1e054439c86450e7a13044af86f311c200f44cf8f191272143c173870d00b60ca443b83a5045220e40428261012b18dc05c408591c2257c4cf81190a1e14bc379856904b613940998175094e07cc45389c31d6e18f431c82f503e900b603b8063001a0a7c307815100561ce4322873d008e257c379800111c2009c4c988a9132e00cc1ab81c9007a267c43b8879155e24e408c8aef05ce016c1d2802d0ad2098413786830c160832016c2e71072046427284e90d921b3401685c30766109c2118069059a070c0544063808e00ac000895f11c201dc4d4876f134e0204050852f093626b42ca825b031a018c1cc80a6808f00ac000802700ee02540a8800d0e720d541d5829f12f22514023826d028a148c0428276812b00ac000895f11c2009c03b8429134e02544a2810902ee028429789ad15d2135c26e8d4b03a2076425b89b90802060404d8233012d02864cf81190a1e1bcc4cb841b03920aac43b8a8f1072028413083a50fae0c8c20a8229022102862b4825b00da13a44d98415015902564d486530402187c0ac807f844e26b424d81d1057900ae4af86f300022384013807700d600ac006829f0c1e26044418aa1070625140578094805701dc013800111c2257c379806b0056265c28d89a90ca601fc07185ed0ede20ec43c89a71302189c24d8605041a0bf4168822709f224a40bf844508e6327203fc077004e0004470895f0de601ac01589970a3622a404a807f128a267c10082df068a03a43f3872f095202841c987e5089629f2057c07700022384071860f12be1bcc4c0887914e2009c28d88830f42201443b8839001a05440158997015e267c08c84a9111604f42b481c1037a18a439c839b0b3502be0a881e3028a14a4192826f05863c643dd8598812b0ebc03b8027000223844af86f300d600ac4cb89a900fe267c3b789a7093602544dd81d103b20a9c15e40958de615a412d888b136620e406184e280ff0514294876f0256269a015c8a907d2072443c8aef005626a40a8800d00fe0a7c1fb894480ff06dc07183aa8057072443c8aef14e20fa4308851b0ca633f424081930056170c101818480030ce400040738c1e0a7a000c0c700ee00043078605053e019e24d8227000f025415e400180ee2afc0138073018e000426f800712be0b7c4de87eb15060e1410080650a62019c4d48151001a1ce44c8833f053e04041a7858b10c61b9c36c8b81046e0652033c6530ede019c1b9400780ca14c41b780ff02d204040aa83f9026a001c03f80af0b3d0006063895f00e6009c03b899f028a0c44000833b019d0006298836f0002))) (q (q (ReplayFast.packedGroup 6 0x210c000413983ce000209ac815000104ce2fb8000825f231c000412b91aa0002094c43f0001022e045800082471a5c000411b913e000208bc99b00010456345800082232344000410d8bd60002085ced3000102ae0558000820f06d4000410585de000206ac0d5000104062c4800081eb0a4c00040f193a60002075cc3b0001039e798800081bf2ddc00040dd98aa000206dcbab00010366743800081af386c00040cf9c3e0002063ce070001031644e8000803300645b640c38fe2000205dccb5000102e60d18000815f26dc00040ad94ba0002054c65b0001029e3308000814b083c00040a3843e0002050c225000102661098000812f1884000409588060002049c669000102463398000811f173400040898ba20002041c40b000102062e9800080ff175400040778bb60002039c5b1000101a61f6800080b7188c0004059843a0002029c3ff0001004602d801112b60cec47b401180b60abc19d827911c20164000808b0bee297410e80530bae0bdc008405984f2016202dc13700b6256c4d480fb00d20cf4029c001011617dc10e80530bae1a4c20d840503d20682034c001135219c4430406383d601b425a854a80b70f643b0805b0ee2000404c813700a6001420d405b826e01660008223041a022c2fb8a5d0cfa18b4177831503d612d4688802507b50126000820d011601240e68227125206c2029c001041a022c2fb821d087e175c20b8405044e09642d740198b76000600c800080a312942cd40238046256a020c76500a900c644681650775009e04989e28003009c000402f86de04ea000c0010ec200043b48054804f1d9400040198ece0002001c20d01220964233400180021de400080810006265c03b8019010600c40208945005e3aa414f82270bf208340a8805b024206ec4d980271c86128c04783371e320f1a017c08100021dc44d4802f010201dc04180190006265c01880010c221dc44d4815111c2014403580530a7217fc24540538082251437788e100a62bbc43c81c880a7054403986110b46170c1f184b3062e136a028c5a317ea0fa441b88330fa62a0c65585c3050a0a0c09c404191c203842ac84ac806300040408771135200040408003132e147403b861101060544039833b06ce25141008dc10b09000e00087790005004617a83da80070204000801111c2000c754829f044e0834313815100b600c409083a5037615a44d9809b057a1ae41228253057e0314671895f12f217f40b582e7133e3464035400381020004754808100ee020c00c88a90842004447080010a3e01044a28337010201dc04180191152108400888e10002147c020894502a2000c035807312720d9c4af8051133e0c5c53340518dde01dc28f86050e1a21dc5478ce510f22bbc44187a115260b9c2d181c7132622a408c83210a120ca406981410496037c1158875183e01a405180a5101a01442a9855f07e6055a028c88110a221e457788830fc61f4c0e3851f115201dc0be858d0a860d040ab82870caa36ea001c08100ee020c00c84210022238400080e30aba22a428f8041128a1bbc30281c713260cdc3868c0515da257c43b888310f2220443f83ef07e22a4c3d08a7110a2050c40280db0996331436880510f0e202c0fd822b000501463d3884700b215c4052858c80831bbc3028201070a1c3402680f480230cec04080011d520a7c00c808302a20044106822700b600c409081bb0136094c0b9873c802301dc0418081128a00641c28011005f19146de40118022161200cc07f010200641d7894480330004017808111c2147c03f808300ee01841008051134e010432780191035014647082010a3e0544351805100d60d5439c89790c8a338c4168053096a265c2fc822700b600c465482bd013605ac062405191c2080428f88a902a203744cb805112be018c113805b00620cd40d740638c0a014c322811480a3238410088a901ba265c074851f02a20e0c04a8515041a089c028899f02422164031402f867602040008ea70002020403f802f05da267c28389450106130414680ff00ee0544351873919c619745e480890872265a017c08100023a9c0358077010602044a2807f000216142898201005e22a40a880dd132e189c04a820d044e016c0d380310242267c2b481bb0136094c06286c712f1025610081510c0a014c6e086451501022607f853315d20602042c28f1c59020e03f8083053e11ac6de40838ef2000203fc07f01031df4000407f9d520002039c4870e75018e11f831480b708341ae4051844e16b4733404781ee0412020c07300ed00fe0f1815c807b07ac25a8ae91b8a05c42a7401f841a079412c8266800b148c0a2800504be1662003c1c111150006000815b0002001c004801f008e259200fc001000e04dc03b801f0de6011c01e805b06fe071443080811436143c08c80410a5e189c24d803f0c0a013c3868449110601446bf40419436046428786f310c203ec09b89e508360724155887711062a3c41c88090472073c02083d1074a099c130879b04190106162804100fd016e00f8001000e0024023895b02121dec14f805b13ca14bc1e086270936137411782a50d6d016e03b8001003e001c09b80fb008e00244ad810902ee1dec14f8a1b0de607241558877151e08e40c3831d1e1e093c1288e4301cd00f60008007008e) (ReplayFast.packedGroup 6 0x144006806b11c2251431780e9007606746008877110620e455080fd14ee3354617403b80a2126c03086bf02ea1af40548315046201b402e801b13750096001801f134e23840288025135200fc0a6804b0066265c188899f00a6257c01d838b0596000c0728883154203845488309008225e201dc00300a223844d3803f029a00cc4cb804b0622267c029895f01ca22043dc805103aa23844d3814d0066016c01d809301520c540f584b501aa057437480f9011e136a01dc003029a265c0258311133e1054306803b07c610b424486bf00c30b4c4d9801b073d00ee067803b00ed014e00180e510ee20e420a860d0dde22a4030805280e71dc406189a8807f0094754401f8006007c4d3806911c2040401f83e300d6146c071807300aa13542b2819d048e133a039c0e300d21dc456d89a9106e10340b18aa1128a2a444bc403f8006269c16b816b00b601a402880f500fe012c4cb85a1004a26a43b883110d7200fc4cf40258186269a00fc18113521dc44d3806900a2016c0b5810105ae01cc26a8105003e3c0c35c8025053a08c40c4827480e7269c034805100b605ac08080f5020a007c03f808301b203e436e86e3000206340b3806d0a9d01be01c873880cf0a2c01c8109063a1cfc1a9808909b500160ac80f900090146185837c8063042407d80670216061c028809901420764018406782120d0a031c00308ca0b6a030c00310721834377841506420464175405382321fd43eb84e900ae08b40d283b680a30bcc08480b506a20d4c34c831c809b01446b440499436003450c40418d9e099401fc683030500d60e18cec803f01cc105807e800f12a400340198a5e042408b400582b2014c0a384db014609a2001c01f066e007c19c800500ce007c2f8806f09c201ac4a2851b01d2018401a8003033a030c14f861306b625e417c8157094e066c1f18675070a01340fb811080070014033806f128a00d40358039003e17c404585f5026a059400c823d007e000c0af8c9d02e601b4174403f800a019c0378945006a0594045872b00d600640204035803e019c01c803501860a7c031823d026604ac001841b0ef200fc05c832d010e0e8201ac067003e17c404585f5026a0604031803500ea08f4095813b000601241d0827302ae12f41ef80c503e901d62fa80390be2001404582f904220a3c06682d510d207bc08a406380ce1cac3b3804080a309f461b404982761dfa01ac5f1011608d4077401f8102019c00f800d0072022c0b280590092044404880a700ea08340318f1904e600d403e83db0182003c036826f14c21eec028407d807234440b0403580b2022c17a807c805300e41d5401f8102019c03a80b9041a003401c808b00c600a400f83c714c21eec12d812104b20c0c01a859b0b3212f4252813b087a11840528110805302140b28005001a0a7c03585bd005202ec056888315420a5c74640ad801a0a7c03583d50ef6265a014c00d053e16f474680ad010a0594002800d053e01ac05d829714aa21e406485010ef600a2064c00d17bd02ee3bd8944817300e40488738803f083401c826f003e01b418140ad8b6a02b203ac0810702019e04083e700ea019a023c04705c501d604083e700ea05b205ac0f7031d01d604582270bf202ec24d8107016a06c2033c0b90266001405d806700e902ee05d808b044e05540dc40bb841a022c113836c817321844d440ad841a022c0a28419030a12fa043c5fb0972055a040c1951d650066076855d0a260e143bc80190285018e106823500c5012602c8128807b0f8c03b402581723c0c1504005809200140458081041a021c298808d002201b401281d3007a0dba043c00506760124061877904d502060248767010e02b420d80050a62039c0068991011604cc05d80c90252048c4eb8080817704cc002853108ca2ba42308151046e029405d40ad800a01244c88531015a00e404585fb096606844fb82ed0a4e0bfc0b9873f019215cc2a784f5024e05c2064c091014e0a5205dc27f056e053a056c16500930f9c7598049053e0d8c1f38eb302fd018e11d812e809317e40244025896a03240ad80db08c100460368598800b00140128010809305340244025807205e2002c18b002200e40ca836b010e1cf4002841b004a0024009402580721ce4106808b026602b4012811b017608dc036806308c2032c44240258072022c09980ad00b204a408880a701b212d46888024832b1de40c9c0c3053d00460c988f706c200420c5c18b0ece0e02043c087029614bc09a80a704e1004e009895e83271dc43b0817e80b7016c14f417f8266064c0b68049811605fc113804903620ed420d4193829a05b20c6c26903d62ba4230853902ce08fc2a7418b802209e4004855082b71ca40ad4025804a0f6a008c011066e0f62000c7d5000106161b28000830309ec000407180e200020bfc1cd000105f65e68000811b0234000414d829a000203dc07b000105ee61e800082f30a24000417586660002012c025000105ae10c800082d30ff400041658c8e0002060c0c1000105862a6800082bf2574000415d90a600020adc1f100010566234800082af252c0004087810e0002009c013000100e601c800082ab11bc000414b829600020a8c97f000105263818000816b02d400040b1816200020a3c2d90001050e12180008277)) (q (ReplayFast.packedGroup 6 0x182435186ef00160014280870d0eca220c39c8aa10172029c14b8c9d007e257a002c003001a00144a28009070a006c0038001133e16140a989970eca057c0a28173016e02ca005c005001a000c01c88a913261824377836f001614043868877110620e4550876502be02e439c808506ce029c4bc8c9d05c214ec00880450a6a21240128996801700144cf852b0eca078c1d840098052001e214800183260084004877d0002002c31a83d9000600343b480bd053e1bbc02d802b00961dcc011800f139a25d40138a1b05be183428b8c01082a2f5443b8883110207dc0fc81ff10722a843dc8c1f0f0e1e944238007009a0f8c29d807b00ed002e004877d0002002c009829e801f001429581e30249002600289a9128a3aa400783390012000c006800500b62514000801500160a7c4af87610056265c306851702a630046e0836f01e621dc0fb883901ae03740bd80fd0dba1b94090859b0462128424a80170135004e004801f0201003e0028dcd005d000614f80c3000a0ce400983d900021df400680030ed218bc14f805b001e077c052802b00461dcc4e68975004e0b7c30685171802054c6e088771106220401681ff151e20e455087b91436011479084a9082a02fc3c68849183e15bc3d2853b000e01ec01e400f8006003402d87690c5e0a7c377800f00461dcc01389cd12ea21c430685171802054c16f801d0146370443b8883110207e441c8aa10f7201147908849183e1e940168a1b082a001c02683e30a76043403b402d800a0dbc29581450b31008e001800d008622bc5478d86801f001429a806500462692000c01307b218bc4d480090ee2004c14f805b001e000443180a50ec20374015c0050006126c29a83490b2a0514027400f800a000c006895f05be22a44c986ef01461d840758023132e145c600815310ee220c1b78839154203f4022859b0b32212424a852b001e267c29d8025882a0132011c00500be14d404a847c8027004c010c3390009004e14f80c300120a7c034805b05ae04047598013003f047c0554013800a000c0b5805f006e067c12a400d80d6002600c801301020034135877b0011004e004877b07b20014001808104d60534025801f01fe002477080d10026009c19c897514ee1da452a831110f2217c50d401f803e0014040811d0119007e004877b000a002400f81f707b200ac001808104d605340258009013a295443c8013004e217c3b483110091004e3b98009800a002401c833900261cf2004c005000604e40258009128a02044d4802101a203fc19c895f0fd21d8452a831110f2217c4cf4021928a26a4010876f003f09ac02d801e804300142c28003000a020429881f7032226a409c804b001218346e087610a160c444cf401f800a020408e853102f6052406c8d1c80371de4135877d00e5006619d8004801300140018139132d001e003842f1c5607fc010830e800f04dc002c007003e0012003c005000e00b4003800501f6006c00484fd0066143c0a58019143600e405c8739014e0c5200cc00500a2078c259831102fa0e840f480ae8013000c0028019003603ec003800900a201040258311066e000c0e2877b053e009c024800d0c1a039420a88cf139a25d443b888302321fd43eb87a1028204f402b822b045a0eb406980210b390066001800501f6001c0048109003200c403381770036279450d860d066e263c4ba812d0641007e0b7877d005900260028773000e001415d80090ef6008a00dc7730009001e3be800580361a8c028801f0ede26a401c80b9000a018c64e80a70e710016001801b0dde1824470803b00d626045578025000a146c07188790ede26a401a801f00a2057c49c82c714e2220c3d08877107207540f1895f04362014003403b803e006c01d8428808314bc07840358006001400f801b0c121a8c37788e100a2251407080250ede26a401c80b9007601ac4c0888315421ce449780a7006a257a01fc1d500c500ee02880b90072006c351815f00de004c053803583aa018c18a4025805200944d44029807205a439c40258ede006a002c01b000a00a421440058006006c30486ef11c22514002806b1302220c550876f1352057c04283670dd5001600186090dde13040028033132e1c344418aa1004a10a4042828d0262258c4bc4025830210a200fc7790037000c4d386ef11c222a44c98051003e0094035851b007e015400d80e30aca00ec0ce804b0c1a30046058877110621e410d8a930f4229c42f681e3028a00d426785550996195c32684a70d9a202c27d810f027e04f421381bf0bca17a415687ae8077126c1c588e100d6038c028851b007602c402c8071062a07ac03680410c8a17b402e859b0f86086c0de813d0232040a020c0030936025c23c80c71366027c137403b8936025c035856511c2251401d86bf02ea1914054831500f2017410d403b8006251424d805111c201ac28d89b304b6027c2ca859b0a5206f40d5821b049a219c4af82dd03aa320a00dc003134e014401f802500d6007c470805b008202c401d819d0096300443b883901fa011c049831503d6006c189832512be35cc10d401b80a208c4355801b0225011e001806b180221dc54780590dde014403f80c701be168436e86e30dca09bc0238121074a0cdc18e868312be19ec0c182e7064e117c10d40418006) (ReplayFast.packedGroup 0 0xc80010ef6000c006801b0012001c01c89450002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h96 h110 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4130,Z882,Z882⟩,Z1753,Z2647⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,(R u101 (R u71 Z1988 71) 101),Z2804⟩,⟨⟨Z481,Z3964,Z481,Z481⟩,(R u121 Z1280 121),(R u60 Z2226 60),(R u121 Z3038 121)⟩,⟨⟨Z679,Z4055,Z679,Z679⟩,Z1515,Z2424,(R u64 Z3288 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z4148,Z907,Z907⟩,Z1818,Z2685⟩,⟨⟨(R u7 Z339 7),Z3905,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1128,Z2057,Z2858⟩,⟨⟨Z519,Z4000,Z519,Z519⟩,Z1355,(R u60 Z2243 60),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),(R Z4072 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1547 u96 96),Z2488,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,Z1865,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z415 65),Z3926,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),Z2117,(R u57 Z2919 57)⟩,⟨⟨(R Z571 u28 28),Z4017,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1461,(R u37 Z2287 37),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z764,Z4091,Z764,Z764⟩,Z1595,Z2553,Z3432⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3816,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1038,(R u101 Z1898 101),Z2784⟩,⟨⟨Z452,(R Z3945 u96 96),Z452,Z452⟩,(R u57 Z1242 57),Z2183,(R u121 Z2941 121)⟩,⟨⟨Z628,Z4037,Z628,Z628⟩,Z1497,Z2346,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u1 Z814 1),Z4109,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 (R u65 Z1704 65) 101),Z2604,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z4134,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1757,(R u60 Z2652 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3874,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1102,Z2011,Z2830⟩,⟨⟨Z485,Z3968,Z485,Z485⟩,(R (R Z1311 u28 28) u58 58),Z2230,(R Z3050 u124 124)⟩,⟨⟨Z690,Z4059,Z690,Z690⟩,Z1519,Z2435,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z4153,Z917,Z917⟩,Z1828,Z2700⟩,⟨⟨Z360,(R Z3909 u96 96),Z360,Z360⟩,(R u7 Z1141 7),(R u57 Z2067 57),Z2886⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,(R Z1365 u28 28),Z2254,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z733 71),(R Z4077 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1555,(R u57 Z2499 57),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1002 84),Z1869,Z2758⟩,⟨⟨(R u65 Z424 65),Z3930,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R Z2138 u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u92 Z578 92),Z4022,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1471,(R u101 Z2317 101),Z3251⟩,⟨⟨Z774,Z4095,Z774,Z774⟩,(R Z1604 u96 96),(R Z2566 u58 58),Z3439⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,Z1060,Z1905,Z2791⟩,⟨⟨Z456,Z3949,Z456,Z456⟩,(R u57 Z1250 57),Z2195,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z635,Z4041,Z635,Z635⟩,Z1501,Z2382,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u65 Z843 65),Z4114,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1726,Z2618,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4139,Z895,Z895⟩,Z1763,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z327 71),Z3890,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1116,Z2048,Z2837⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,(R u92 Z1315 92),Z2234,(R u57 Z3112 57)⟩,⟨⟨(R Z702 u110 110),Z4064,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1533,Z2468,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4158,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1843,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z365 71),Z3916,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),(R u57 Z2080 57),Z2892⟩,⟨⟨Z541,Z4008,Z541,Z541⟩,(R u92 Z1373 92),Z2262,(R u64 Z3173 64)⟩,⟨⟨(R u71 Z742 71),Z4081,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1564,(R u121 Z2523 121),Z3385⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,(R u92 (R u84 Z1011 84) 92),(R u37 Z1880 37),Z2770⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,Z1212,Z2145,(R u57 Z2928 57)⟩,⟨⟨(R u92 Z588 92),Z4026,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1476,Z2330,Z3256⟩,⟨⟨Z788,Z4101,Z788,Z788⟩,(R Z1627 u28 28),Z2586,Z3452⟩⟩,⟨⟨⟨Z285,Z3835,Z285,Z285⟩,(R Z1072 u69 69),(R u101 Z1934 101),Z2795⟩,⟨⟨Z465,Z3954,Z465,Z465⟩,(R u121 Z1265 121),Z2217,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z646 u69 69),Z4045,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1505,Z2408,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u65 Z851 65),Z4120,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1732,Z2637,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4143,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1799,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z332 71),Z3898,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1123,Z2053,Z2847⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,(R u92 Z1328 92),Z2238,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),(R Z4068 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1543,(R (R Z2484 u110 110) u128 128),Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z4164,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1850,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z370 71),Z3922,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R Z2907 u128 128)⟩,⟨⟨Z548,Z4012,Z548,Z548⟩,(R u92 (R u84 Z1428 84) 92),(R Z2274 u124 124),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4087,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1590,Z2537,Z3394⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1025,(R u101 Z1891 101),Z2776⟩,⟨⟨Z446,Z3941,Z446,Z446⟩,Z1224,(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z602,Z4030,Z602,Z602⟩,Z1490,Z2340,(R Z3260 u128 128)⟩,⟨⟨Z799,Z4105,Z799,Z799⟩,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3488⟩⟩,⟨⟨⟨Z291,Z3859,Z291,Z291⟩,Z1077,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R u121 Z1274 121),Z2221,(R u57 Z3014 57)⟩,⟨⟨Z652,(R Z4050 u96 96),Z652,Z652⟩,Z1511,Z2414,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z869,Z4124,Z869,Z869⟩,Z1749,Z2643,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,Z4131,Z883,Z883⟩,Z1754,Z2648⟩,⟨⟨(R u7 Z314 7),Z3864,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1094,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z482,(R Z3965 u96 96),Z482,Z482⟩,Z1282,Z2227,(R u121 Z3039 121)⟩,⟨⟨Z681,Z4056,Z681,Z681⟩,Z1516,Z2427,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z4149,Z908,Z908⟩,Z1819,(R u84 Z2686 84)⟩,⟨⟨(R u7 Z340 7),Z3906,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1129,Z2059,Z2859⟩,⟨⟨Z520,Z4001,Z520,Z520⟩,(R Z1362 u28 28),Z2250,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),(R Z4073 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1552 u96 96),(R u57 Z2490 57),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z969,Z1866,Z2748⟩,⟨⟨(R u65 Z418 65),Z3927,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),Z2122,(R u57 Z2920 57)⟩,⟨⟨(R Z572 u28 28),Z4018,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1468,(R u37 Z2291 37),Z3211⟩,⟨⟨Z769,Z4092,Z769,Z769⟩,Z1597,(R Z2562 u58 58),Z3433⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3818,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1051,(R u101 Z1899 101),Z2786⟩,⟨⟨Z453,Z3946,Z453,Z453⟩,(R u57 Z1244 57),Z2191,(R u121 Z2942 121)⟩,⟨⟨Z629,Z4038,Z629,Z629⟩,Z1498,Z2347,(R u64 Z3268 64)⟩,⟨⟨(R u1 Z830 1),Z4110,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1712,Z2610,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z4135,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1758,Z2653⟩,⟨⟨(R u71 Z319 71),Z3875,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1104,Z2023,Z2833⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2231 60),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z699,Z4060,Z699,Z699⟩,Z1520,Z2439,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4154,Z932,Z932⟩,Z1834,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z361 71),(R Z3910 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z2888⟩,⟨⟨Z535,Z4005,Z535,Z535⟩,(R Z1366 u28 28),Z2256,Z3158⟩,⟨⟨(R u71 Z736 71),(R Z4078 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1558,(R u57 Z2503 57),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u84 Z1004 84) 92),Z1870,Z2760⟩,⟨⟨(R u65 Z430 65),Z3931,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1197,(R Z2140 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z583,Z4023,Z583,Z583⟩,Z1472,(R u101 Z2320 101),Z3252⟩,⟨⟨Z775,Z4096,Z775,Z775⟩,(R u64 Z1610 64),(R Z2567 u58 58),Z3443⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,Z1062,(R u37 Z1910 37),Z2792⟩,⟨⟨Z458,Z3951,Z458,Z458⟩,(R u57 Z1251 57),Z2198,Z2999⟩,⟨⟨Z638,Z4042,Z638,Z638⟩,Z1502,Z2395,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z845 65),Z4115,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1727,Z2626,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4140,Z899,Z899⟩,Z1765,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z328 71),Z3895,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1117,Z2049,Z2839⟩,⟨⟨Z497,Z3973,Z497,Z497⟩,Z1320,(R u60 Z2235 60),(R u57 Z3118 57)⟩,⟨⟨(R Z703 u110 110),(R Z4065 u96 96),(R Z703 u110 110),(R Z703 u110 110)⟩,Z1534,Z2479,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z4160,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1845,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z367 71),Z3917,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),(R u121 Z2093 121),Z2898⟩,⟨⟨Z544,Z4009,Z544,Z544⟩,Z1379,Z2264,(R u64 Z3174 64)⟩,⟨⟨(R u71 Z745 71),Z4083,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1565,(R u121 Z2525 121),Z3386⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,(R u92 (R u84 Z1014 84) 92),(R u37 Z1885 37),Z2771⟩,⟨⟨Z441,Z3937,Z441,Z441⟩,(R u84 Z1215 84),Z2158,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u92 Z591 92),Z4027,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1479,Z2333,Z3257⟩,⟨⟨Z791,Z4102,Z791,Z791⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3458⟩⟩,⟨⟨⟨Z287,Z3841,Z287,Z287⟩,(R Z1073 u69 69),(R u101 Z1937 101),Z2796⟩,⟨⟨Z467,Z3955,Z467,Z467⟩,(R u121 Z1268 121),Z2218,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z647 u69 69),Z4046,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1506,Z2409,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u65 Z856 65),Z4121,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1734,Z2639,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z904 84),Z4145,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1813,Z2679⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3901,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1124,Z2054,Z2850⟩,⟨⟨Z509,Z3978,Z509,Z509⟩,Z1331,(R u60 Z2239 60),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),(R Z4069 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1544,(R (R Z2485 u110 110) u128 128),Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z4167,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1852,(R u101 Z2734 101)⟩,⟨⟨Z386,Z3923,Z386,Z386⟩,(R u71 Z1169 71),(R u121 Z2106 121),(R Z2909 u128 128)⟩,⟨⟨Z551,Z4013,Z551,Z551⟩,(R u92 (R u84 Z1434 84) 92),Z2276,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4088,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1591,Z2541,Z3417⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3784,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1027,(R u101 Z1892 101),Z2780⟩,⟨⟨Z447,Z3942,Z447,Z447⟩,(R u84 Z1227 84),(R (R Z2168 u110 110) u122 122),(R u121 Z2938 121)⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,Z1494,Z2341,(R Z3261 u128 128)⟩,⟨⟨Z802,Z4106,Z802,Z802⟩,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3495⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,Z1080,(R u37 (R u7 Z1971 7) 37),Z2800⟩,⟨⟨Z476,Z3961,Z476,Z476⟩,(R u121 Z1276 121),Z2222,(R u57 Z3015 57)⟩,⟨⟨Z673,Z4052,Z673,Z673⟩,Z1512,Z2415,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z871,Z4125,Z871,Z871⟩,Z1750,Z2644,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4132,Z884,Z884⟩,Z1755,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1095,(R u101 (R u71 Z1999 71) 101),Z2807⟩,⟨⟨Z483,Z3966,Z483,Z483⟩,Z1288,Z2228,(R u121 Z3040 121)⟩,⟨⟨Z683,Z4057,Z683,Z683⟩,Z1517,Z2430,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z4151,Z910,Z910⟩,Z1820,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z341 7),Z3907,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),Z2060,Z2862⟩,⟨⟨Z523,(R Z4002 u96 96),Z523,Z523⟩,(R Z1363 u28 28),Z2251,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),(R Z4074 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1553,(R u57 Z2493 57),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3746,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z997 84),Z1867,Z2753⟩,⟨⟨(R u65 Z421 65),Z3928,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1182,Z2126,(R u57 Z2921 57)⟩,⟨⟨Z573,(R Z4019 u96 96),Z573,Z573⟩,Z1469,(R u101 Z2313 101),(R u64 Z3214 64)⟩,⟨⟨Z770,Z4093,Z770,Z770⟩,Z1598,(R Z2563 u58 58),Z3434⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3820,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1054,(R u101 Z1901 101),Z2788⟩,⟨⟨Z454,Z3947,Z454,Z454⟩,(R u57 Z1245 57),Z2193,(R u121 Z2943 121)⟩,⟨⟨Z631,Z4039,Z631,Z631⟩,Z1499,Z2348,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z833,Z4112,Z833,Z833⟩,Z1723,Z2615,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z4136,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1760,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,Z2028,Z2834⟩,⟨⟨Z487,Z3970,Z487,Z487⟩,(R Z1313 u58 58),Z2232,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨(R Z700 u110 110),Z4061,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1531,Z2457,Z3323⟩⟩,⟨⟨⟨Z61,Z3707,Z61,Z61⟩,⟨Z935,Z4156,Z935,Z935⟩,Z1839,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z362 71),Z3914,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2889⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,(R u92 Z1368 92),Z2258,(R u64 Z3160 64)⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1559,(R u121 Z2516 121),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u84 Z1005 84) 92),(R u37 Z1873 37),Z2762⟩,⟨⟨(R u65 Z431 65),Z3932,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1198,(R Z2141 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u92 Z584 92),Z4024,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1474,(R u101 Z2322 101),Z3253⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,(R u64 Z1616 64),Z2573,Z3445⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3830,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R u37 Z1911 37),Z2793⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,(R u57 Z1253 57),Z2201,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z641,Z4043,Z641,Z641⟩,Z1503,Z2404,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z847 65),Z4116,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1728,Z2627,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z4141,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1773,Z2674⟩,⟨⟨(R u71 Z330 71),Z3896,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1120,Z2051,Z2841⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,(R u92 Z1325 92),Z2236,(R u57 Z3123 57)⟩,⟨⟨(R Z704 u110 110),(R Z4066 u96 96),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1535,(R (R Z2482 u110 110) u128 128),Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z4161,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1846,Z2722⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u121 Z2096 121),Z2901⟩,⟨⟨Z545,Z4010,Z545,Z545⟩,Z1393,Z2267,Z3178⟩,⟨⟨(R u71 Z746 71),Z4085,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1566,(R u121 Z2529 121),Z3388⟩⟩,⟨⟨⟨Z159,Z3776,Z159,Z159⟩,(R u84 Z1019 84),(R u37 (R Z1888 u5 5) 37),Z2772⟩,⟨⟨Z443,Z3938,Z443,Z443⟩,(R u84 Z1220 84),(R (R Z2164 u110 110) u122 122),(R u121 Z2935 121)⟩,⟨⟨Z594,Z4028,Z594,Z594⟩,Z1485,Z2335,(R Z3258 u128 128)⟩,⟨⟨Z795,Z4103,Z795,Z795⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3465⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,(R Z1075 u69 69),(R u101 Z1938 101),Z2797⟩,⟨⟨Z470,Z3956,Z470,Z470⟩,(R u121 Z1270 121),Z2219,(R u57 Z3012 57)⟩,⟨⟨(R Z649 u69 69),Z4048,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1507,Z2411,(R u64 Z3279 64)⟩,⟨⟨Z859,Z4122,Z859,Z859⟩,Z1735,Z2641,Z3577⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u84 Z905 84),Z4146,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1814,(R u84 Z2680 84)⟩,⟨⟨Z334,Z3902,Z334,Z334⟩,Z1125,Z2055,Z2855⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,(R Z1339 u122 122),(R u60 Z2240 60),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),(R Z4070 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1545,(R Z2486 u128 128),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z952 84),Z1855,(R u101 Z2736 101)⟩,⟨⟨Z387,Z3924,Z387,Z387⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R Z2910 u128 128)⟩,⟨⟨(R Z569 u28 28),Z4015,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R u92 Z1443 92) u96 96) u124 124),(R u37 Z2278 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z758,Z4089,Z758,Z758⟩,Z1592,Z2544,Z3424⟩⟩,⟨⟨⟨Z180,Z3789,Z180,Z180⟩,Z1028,(R u101 Z1895 101),Z2781⟩,⟨⟨Z450,Z3943,Z450,Z450⟩,Z1235,(R (R Z2169 u110 110) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,Z1495,Z2342,(R Z3262 u128 128)⟩,⟨⟨(R Z805 u96 96),Z4107,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3500⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1083,(R u37 (R u7 Z1973 7) 37),Z2802⟩,⟨⟨Z477,Z3962,Z477,Z477⟩,(R u121 Z1277 121),Z2223,(R u121 Z3036 121)⟩,⟨⟨Z676,Z4053,Z676,Z676⟩,Z1513,Z2418,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z873,Z4128,Z873,Z873⟩,Z1751,Z2645,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z885 u20 20),Z4133,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1756,Z2650⟩,⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1100,(R u101 (R u71 Z2000 71) 101),Z2819⟩,⟨⟨Z484,Z3967,Z484,Z484⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2229 60),(R u121 Z3041 121)⟩,⟨⟨Z684,Z4058,Z684,Z684⟩,Z1518,Z2434,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,Z4152,Z915,Z915⟩,Z1822,(R u84 Z2692 84)⟩,⟨⟨(R u7 Z343 7),Z3908,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),Z2064,(R u64 Z2873 64)⟩,⟨⟨Z526,Z4003,Z526,Z526⟩,(R Z1364 u28 28),Z2253,(R u121 Z3149 121)⟩,⟨⟨Z728,(R Z4075 u96 96),Z728,Z728⟩,Z1554,(R u57 Z2497 57),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u84 Z1001 84) 92),Z1868,Z2757⟩,⟨⟨(R u65 Z422 65),Z3929,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1184,Z2135,(R u57 Z2922 57)⟩,⟨⟨(R u92 Z575 92),Z4021,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1470,(R u101 Z2316 101),Z3231⟩,⟨⟨Z771,Z4094,Z771,Z771⟩,(R Z1600 u96 96),(R Z2565 u58 58),Z3437⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z2790⟩,⟨⟨Z455,Z3948,Z455,Z455⟩,(R u57 Z1248 57),Z2194,(R u121 Z2944 121)⟩,⟨⟨Z632,Z4040,Z632,Z632⟩,Z1500,Z2353,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u65 Z840 65),Z4113,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1724,Z2616,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z4138,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1761,(R u60 Z2658 60)⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1113,Z2035,Z2836⟩,⟨⟨Z493,Z3971,Z493,Z493⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2233 60),Z3105⟩,⟨⟨(R Z701 u110 110),Z4063,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1532,Z2466,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4157,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1842,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z364 71),Z3915,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1149 7),(R u57 Z2076 57),Z2891⟩,⟨⟨Z540,Z4007,Z540,Z540⟩,(R u92 Z1372 92),Z2260,(R u64 Z3161 64)⟩,⟨⟨(R u71 Z740 71),Z4080,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1560,(R u121 Z2519 121),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u84 Z1007 84) 92),(R u37 Z1879 37),Z2766⟩,⟨⟨Z436,Z3935,Z436,Z436⟩,(R u84 Z1209 84),(R Z2143 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u92 Z586 92),Z4025,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1475,(R Z2325 u110 110),Z3255⟩,⟨⟨Z785,Z4100,Z785,Z785⟩,(R u64 Z1622 64),Z2579,Z3446⟩⟩,⟨⟨⟨Z284,Z3833,Z284,Z284⟩,(R Z1070 u69 69),(R u101 Z1932 101),Z2794⟩,⟨⟨Z460,Z3953,Z460,Z460⟩,(R u57 Z1254 57),Z2203,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z644,Z4044,Z644,Z644⟩,Z1504,Z2406,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u65 Z849 65),Z4118,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1729,Z2632,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4142,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1788,Z2676⟩,⟨⟨(R u71 Z331 71),Z3897,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1121,Z2052,Z2843⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,(R u92 Z1326 92),(R u60 Z2237 60),(R u57 Z3124 57)⟩,⟨⟨Z705,(R Z4067 u96 96),Z705,Z705⟩,Z1536,(R Z2483 u110 110),Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z4163,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1849,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R u121 Z2100 121),(R Z2906 u128 128)⟩,⟨⟨Z546,Z4011,Z546,Z546⟩,(R u92 (R u84 Z1422 84) 92),(R Z2273 u124 124),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z748 71),Z4086,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1577,(R u121 Z2532 121),Z3390⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3780,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1023,(R u101 Z1890 101),Z2773⟩,⟨⟨Z444,Z3939,Z444,Z444⟩,(R u84 Z1221 84),(R (R Z2166 u110 110) u122 122),(R u121 Z2936 121)⟩,⟨⟨Z599,Z4029,Z599,Z599⟩,Z1487,Z2336,(R Z3259 u128 128)⟩,⟨⟨Z797,Z4104,Z797,Z797⟩,(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3483⟩⟩,⟨⟨⟨Z290,Z3858,Z290,Z290⟩,Z1076,(R Z1957 u110 110),Z2798⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,(R u121 Z1271 121),Z2220,(R u57 Z3013 57)⟩,⟨⟨(R Z651 u69 69),Z4049,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1508,Z2412,(R u64 Z3280 64)⟩,⟨⟨Z864,Z4123,Z864,Z864⟩,Z1737,Z2642,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4147,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1817,(R u84 Z2683 84)⟩,⟨⟨(R u7 Z335 7),Z3904,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1127,Z2056,Z2856⟩,⟨⟨Z515,Z3999,Z515,Z515⟩,Z1341,(R u60 Z2242 60),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z719 7),(R Z4071 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1546,(R (R Z2487 u110 110) u128 128),Z3338⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,Z958,Z1857,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z398 1),Z3925,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2112,(R Z2911 u128 128)⟩,⟨⟨(R Z570 u28 28),Z4016,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1447,(R u37 Z2285 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z759,Z4090,Z759,Z759⟩,Z1594,Z2548,Z3425⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3805,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1032,(R u101 Z1896 101),Z2783⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,(R u57 Z1239 57),Z2170,(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),(R Z4035 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1496,Z2344,Z3263⟩,⟨⟨Z811,Z4108,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),Z2597,Z3505⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1088,(R u37 (R u7 Z1974 7) 37),Z2803⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,(R u121 Z1279 121),Z2225,(R u121 Z3037 121)⟩,⟨⟨Z678,Z4054,Z678,Z678⟩,Z1514,Z2420,(R u64 Z3284 64)⟩,⟨⟨Z881,Z4129,Z881,Z881⟩,Z1752,Z2646,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
