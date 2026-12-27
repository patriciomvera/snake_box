import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2435538 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015642742935) (lf 123710025179345) (lf 3441003)) (node (lf 1187857) (lf 1597507) (lf 68726792478821) (lf 116558433779736)) (node (lf 32437539397651) (lf 15906480269) (lf 2072805) (lf 13087752250)) (node (lf 12282355879) (lf 5973385241) (lf 3358995) (lf 126459138850916))) (node (node (lf 11074084997) (lf 12416622745) (lf 13134550210374361710628) (lf 3506553)) (node (lf 15944596496389) (lf 125907571875973) (lf 139104127639781) (lf 117658213859356)) (node (lf 85837127663781805736280084) (lf 132506252353737) (lf 729145) (lf 14362894422)) (node (lf 1400875) (lf 6376104027) (lf 3359035) (lf 1400875))) (node (node (lf 40133315338245) (lf 12685107373) (lf 1071984270166769830) (lf 11543085063)) (node (lf 7822230218758660702340) (lf 99135754527527676485861384) (lf 61030076833839) (lf 123156845821996)) (node (lf 12819095703) (lf 12544200348022960848916) (lf 8523735135) (lf 131954818023496)) (node (lf 90673421238059478307602444) (lf 68725718556701) (lf 3375445) (lf 90673421238059478307602444))) (node (node (lf 95117487743109) (lf 12819325087) (lf 132506789404873) (lf 15301640199)) (node (lf 118209782210711) (lf 1925327) (lf 132507192107217) (lf 15302295652)) (node (lf 11611185315) (lf 118761685827734) (lf 3252619) (lf 123159530176596)) (node (lf 16040583343) (lf 105785658228184424664121374) (lf 3318163) (lf 16040583343)))) (node (node (node (lf 1597573) (lf 101167352037526) (lf 123709958095056) (lf 3309935)) (node (lf 14026940557) (lf 811075) (lf 62129722662989) (lf 126454038577176)) (node (lf 120407060603027) (lf 909391) (lf 1876149) (lf 117660227125306)) (node (lf 127005875364007) (lf 123709622509781) (lf 3440925) (lf 131956831289446))) (node (node (lf 13221601413) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3375485)) (node (lf 86321931657363) (lf 1630279) (lf 132507057823917) (lf 131951865233436)) (node (lf 121506572230797) (lf 8855446076609906966672) (lf 8389615675) (lf 15436636262)) (node (lf 58827831877675) (lf 14832853147) (lf 3547567) (lf 58827831877675))) (node (node (lf 84122371432581) (lf 12685058205) (lf 62129454243941) (lf 12214919222)) (node (lf 30238247673875) (lf 7969930299079227113608) (lf 132507192090799) (lf 138550008840236)) (node (lf 53328528777241) (lf 121510330671253) (lf 17114710206) (lf 14228774996)) (node (lf 846771849111306380) (lf 139103322218715) (lf 3490133) (lf 846771849111306380))) (node (node (lf 918820095555379332) (lf 17114325175) (lf 15638241481) (lf 16107044871)) (node (lf 1253401) (lf 1053962173398220994) (lf 132507124990160) (lf 17047126142)) (node (lf 11611185285) (lf 5973401685) (lf 3416479) (lf 138552693194836)) (node (lf 3959840803) (lf 123710025195679) (lf 3391845) (lf 3959840803)))) (node (node (node (lf 1597587) (lf 12416639157) (lf 7181475939) (lf 3424627)) (node (lf 10134659219) (lf 55530505183301) (lf 68726792429645) (lf 94568469331996)) (node (lf 981871590655615122) (lf 1958095) (lf 974951) (lf 131953878499386)) (node (lf 15637880997) (lf 119311441666201) (lf 3522851) (lf 139654083887216))) (node (node (lf 188423) (lf 104466222637210) (lf 108203214782563847118798918) (lf 3473789)) (node (lf 86321931657349) (lf 127008023060679) (lf 139104127590605) (lf 100067101294636)) (node (lf 121508719730829) (lf 6107619411) (lf 2072701) (lf 16913031292)) (node (lf 1053937981860438178) (lf 53332555817045) (lf 3408201) (lf 1053937981860438178))) (node (node (lf 10268844169) (lf 16980091037) (lf 62129454243913) (lf 13422878792)) (node (lf 87421443301523) (lf 647245) (lf 140203773485287) (lf 1474627)) (node (lf 11208532131) (lf 103367511432038939215151126) (lf 8523849841) (lf 15435874383)) (node (lf 1062952877763625100) (lf 139103322218709) (lf 3424599) (lf 1062952877763625100))) (node (node (lf 647199) (lf 140200551833759) (lf 7449976939) (lf 17046683655)) (node (lf 828746454143238280) (lf 100344827939109294114897932) (lf 974931) (lf 13893025846)) (node (lf 15369281669) (lf 5973401673) (lf 3547567) (lf 131955757547606)) (node (lf 12685058197) (lf 140202699612375) (lf 3539301) (lf 12685058197)))) (node (node (node (lf 4630585349) (lf 12416639129) (lf 1876069) (lf 3408249)) (node (lf 1220629) (lf 55531042086981) (lf 110016382146554406048989228) (lf 13087506460)) (node (lf 15944730714125) (lf 53331750363153) (lf 8523800631) (lf 1597519)) (node (lf 127554490237064) (lf 123709622395033) (lf 3522861) (lf 127554490237064))) (node (node (lf 1237127) (lf 68723570860077) (lf 131407277777063) (lf 3441023)) (node (lf 117108257235077) (lf 1646665) (lf 9298226494919463764140) (lf 109962706092076)) (node (lf 6375596055) (lf 46734814781461) (lf 16980484317) (lf 117661166649416)) (node (lf 59926403915789) (lf 68725987057749) (lf 3260747) (lf 59926403915789))) (node (node (lf 7379382255801213173892) (lf 69823216705591) (lf 7047258185) (lf 14228185172)) (node (lf 118208171548823) (lf 1695949) (lf 1974385) (lf 1695924)) (node (lf 1351717) (lf 122610110881943) (lf 1024097) (lf 16913129596)) (node (lf 11745452199) (lf 139103322218653) (lf 3359067) (lf 11745452199))) (node (node (lf 1433745) (lf 12752224440) (lf 15906726059) (lf 12080840728)) (node (lf 972878684850667656) (lf 15906480325) (lf 811091) (lf 126456051843126)) (node (lf 56628540203047) (lf 6510288981) (lf 3211535) (lf 126458870415456)) (node (lf 93696104730989123407855654) (lf 53332690051105) (lf 3457383) (lf 93696104730989123407855654))))) (node (node (node (node (lf 1106053) (lf 855785096552431766) (lf 123709890961617) (lf 3309933)) (node (lf 3288473609) (lf 565315) (lf 59930565189677) (lf 117657945423896)) (node (lf 50031738724379) (lf 663631) (lf 2072789) (lf 109963645616186)) (node (lf 15503581351) (lf 6510288969) (lf 3375385) (lf 131956697071716))) (node (node (lf 13221568645) (lf 1515673) (lf 13134568224772871192612) (lf 3539321)) (node (lf 46731190542357) (lf 125908377182341) (lf 139104127639725) (lf 123155772080156)) (node (lf 85837127663780156267462668) (lf 123709085524113) (lf 1693418338057388088) (lf 15033983072)) (node (lf 32438747504683) (lf 6241869907) (lf 3391803) (lf 32438747504683))) (node (node (lf 40133852209157) (lf 12685107357) (lf 127558852591782) (lf 11543830572)) (node (lf 7822230220957683957892) (lf 119311039013063) (lf 110621361578709332567638062) (lf 125355869110316)) (node (lf 14966841503) (lf 12544200349672429617172) (lf 115457101795695841518534718) (lf 138551887888456)) (node (lf 103915460010125) (lf 68725718491165) (lf 3391829) (lf 103915460010125))) (node (node (lf 95118293082253) (lf 17114325179) (lf 16175145191) (lf 15301927012)) (node (lf 6715326495144419672198) (lf 1794243) (lf 132507057856721) (lf 15436513382)) (node (lf 12148056227) (lf 122060220711062) (lf 3285391) (lf 125358553464916)) (node (lf 3959873587) (lf 105785658223678075989245982) (lf 3490145) (lf 3959873587)))) (node (node (node (lf 1204359) (lf 855785096552431766) (lf 123709958062288) (lf 3482023)) (node (lf 14026940553) (lf 1614019) (lf 62129722662957) (lf 131951596797976)) (node (lf 120409073885339) (lf 1712335) (lf 1745077) (lf 123157785346106)) (node (lf 8486322024707295297670) (lf 119311441764505) (lf 3522845) (lf 138553901154406))) (node (node (lf 11074183301) (lf 94905178124558541550600218) (lf 1892455) (lf 3391869)) (node (lf 99516071190675) (lf 56630687899719) (lf 139104396091597) (lf 138548935098396)) (node (lf 103914386137229) (lf 5839167571) (lf 8523833403) (lf 16107044931)) (node (lf 10994736874783114616866) (lf 14967070875) (lf 3227975) (lf 10994736874783114616866))) (node (node (lf 9731907717) (lf 16980091061) (lf 7047274597) (lf 12483354682)) (node (lf 30238650343447) (lf 8560226109437932765320) (lf 140203907735783) (lf 139649520484396)) (node (lf 10625756950164884619280) (lf 990910679573102740) (lf 17114579134) (lf 14362001487)) (node (lf 1062952877763674276) (lf 123709890977949) (lf 3539285) (lf 1062952877763674276))) (node (node (lf 918828891648401540) (lf 17114325167) (lf 16175145161) (lf 16107233392)) (node (lf 84628054252200188107210772) (lf 1679437) (lf 132507124957392) (lf 102266795671606)) (node (lf 15369347237) (lf 48934106603545) (lf 3490053) (lf 139652204838996)) (node (lf 3959840787) (lf 140202833862871) (lf 3424613) (lf 3959840787)))) (node (node (node (lf 1597603) (lf 12416639157) (lf 6778806307) (lf 3506547)) (node (lf 10403094675) (lf 55531042054213) (lf 68726792429613) (lf 12080873500)) (node (lf 981886983952629915) (lf 1712209) (lf 974935) (lf 138550948364346)) (node (lf 15637880969) (lf 123709622493385) (lf 3227941) (lf 139654889193596))) (node (node (lf 319495) (lf 103366643761306) (lf 108203214782563847118798886) (lf 3359103)) (node (lf 99516339658901) (lf 7896134315035445444742) (lf 139104127393965) (lf 102266124582956)) (node (lf 990895282651873428) (lf 5839151123) (lf 8389615725) (lf 17047249022)) (node (lf 1053944579064422562) (lf 68725718605909) (lf 3490121) (lf 1053944579064422562))) (node (node (lf 110511187435657) (lf 9298010295745849426076) (lf 7047274569) (lf 1105999)) (node (lf 100615582834835) (lf 745551) (lf 140203773452463) (lf 1597620)) (node (lf 11476967587) (lf 103367511405016791359471638) (lf 1040497) (lf 16107044943)) (node (lf 4228243495) (lf 123709890928797) (lf 3473751) (lf 4228243495))) (node (node (lf 647215) (lf 9371806279240076607646) (lf 7449960547) (lf 17046757502)) (node (lf 972861642219094152) (lf 14832771277) (lf 1007715) (lf 116560447045686)) (node (lf 8412526040113556504708) (lf 48934106505241) (lf 3178761) (lf 138552827412566)) (node (lf 846777897163456660) (lf 140202699612319) (lf 3359079) (lf 846777897163456660)))) (node (node (node (lf 2483200005) (lf 12416639129) (lf 59930430972003) (lf 3424633)) (node (lf 15944596496403) (lf 55531042021381) (lf 132507057873125) (lf 109961632350236)) (node (lf 51129237069845) (lf 132506252353741) (lf 7986798679) (lf 14227767363)) (node (lf 1044936279761125512) (lf 1008925627905638600) (lf 3359031) (lf 1044936279761125512))) (node (node (lf 1368199) (lf 68723570860061) (lf 131407143297191) (lf 3506559)) (node (lf 117110136316053) (lf 99135754527527676485877828) (lf 9298240007367613317292) (lf 13892943916)) (node (lf 10671579287) (lf 12544200349672429731908) (lf 16980484285) (lf 123158724870216)) (node (lf 59927477723149) (lf 53332555767837) (lf 3293515) (lf 59927477723149))) (node (node (lf 24740957921293) (lf 69823216672815) (lf 7584161865) (lf 14362001415)) (node (lf 118209782161559) (lf 1679555) (lf 62129856946257) (lf 14228553812)) (node (lf 55528357404707) (lf 122609976533143) (lf 925793) (lf 17046683727)) (node (lf 12819226795) (lf 139103053652125) (lf 3277149) (lf 12819226795))) (node (node (lf 1302663) (lf 1556668) (lf 130857723322538) (lf 102264782405656)) (node (lf 972878684850651272) (lf 13758931085) (lf 811059) (lf 131953610063926)) (node (lf 10846928735012479320070) (lf 53332287332377) (lf 3244303) (lf 131956428636256)) (node (lf 93696104730989123407855638) (lf 106389051217826615441096736) (lf 3506535) (lf 93696104730989123407855638))))) (node (node (node (node (lf 1204357) (lf 104465954168998) (lf 1013431976714764496) (lf 3244399)) (node (lf 5435957257) (lf 581699) (lf 68726792478765) (lf 123155503644696)) (node (lf 120407194837147) (lf 647239) (lf 2072757) (lf 13893058618)) (node (lf 15503646887) (lf 6510288921) (lf 3408153) (lf 138553766936676))) (node (node (lf 10000375941) (lf 94902964506261946789871642) (lf 13134568226422339960868) (lf 3187075)) (node (lf 46730922074117) (lf 7822338331541218279556) (lf 139104396091621) (lf 125354795368476)) (node (lf 85837127663781805736230924) (lf 132505178546321) (lf 8389615723) (lf 15301640259)) (node (lf 58827026571307) (lf 104576584825608357357961242) (lf 3440955) (lf 58827026571307))) (node (node (lf 40133852274697) (lf 16980091067) (lf 130857387475110) (lf 1474567)) (node (lf 7822230220957885309060) (lf 128107132035269) (lf 132507192090855) (lf 126455380754476)) (node (lf 18144022470681) (lf 121510599237829) (lf 140203773386943) (lf 139651399532616)) (node (lf 130304812884133) (lf 105180088500219139439820828) (lf 3424597) (lf 130304812884133))) (node (node (lf 112711552868493) (lf 12819292335) (lf 15638257865) (lf 15435874311)) (node (lf 7896026205551489900678) (lf 1925315) (lf 1085498367919587536) (lf 16107602032)) (node (lf 15369281699) (lf 1777753) (lf 3326211) (lf 126458065109076)) (node (lf 3691405347) (lf 123710025195735) (lf 3514795) (lf 3691405347)))) (node (node (node (lf 1335431) (lf 1515577) (lf 123709823844560) (lf 3359091)) (node (lf 114358941221000) (lf 1630403) (lf 68727060930637) (lf 138548666662936)) (node (lf 120409073868947) (lf 1695943) (lf 138553767657652) (lf 125356808634426)) (node (lf 11208532105) (lf 123709622509769) (lf 3178785) (lf 139653412798566))) (node (node (lf 13221798021) (lf 94905178115550791936065562) (lf 57731273252903) (lf 3416479)) (node (lf 117108257235091) (lf 98530627489893313900199942) (lf 139104396091565) (lf 139648446742556)) (node (lf 121506572181645) (lf 6107603027) (lf 8255266875) (lf 16107724912)) (node (lf 129204361732267) (lf 122060556427418) (lf 3260743) (lf 129204361732267))) (node (node (lf 10268778629) (lf 12684992669) (lf 57731273498697) (lf 1105987)) (node (lf 47832447000599) (lf 8560262142083443769480) (lf 132507192058031) (lf 12215287862)) (node (lf 2617548835) (lf 1761367) (lf 140203706269886) (lf 15301640271)) (node (lf 1062944631225090188) (lf 139103053766813) (lf 3359063) (lf 1062944631225090188))) (node (node (lf 918828892453707908) (lf 17114325151) (lf 1080992019110461640) (lf 16912449543)) (node (lf 84628054252196339615170568) (lf 6241755205) (lf 132506990739664) (lf 13087719478)) (node (lf 12148056197) (lf 6510288983) (lf 3514795) (lf 125358687682646)) (node (lf 103915996881045) (lf 123710025162911) (lf 3457381) (lf 103915996881045)))) (node (node (node (lf 873787397950718084) (lf 101717107974297) (lf 7181492323) (lf 3252619)) (node (lf 10403111059) (lf 46734143692805) (lf 59930162339885) (lf 100066027552796)) (node (lf 981886983952621714) (lf 53331750395977) (lf 974903) (lf 139650460008506)) (node (lf 101166211170440) (lf 123709622493337) (lf 3227943) (lf 101166211170440))) (node (node (lf 581639) (lf 1548349) (lf 108203214755541699262988326) (lf 3383707)) (node (lf 117108525703317) (lf 8486430125394151096454) (lf 9298240007368016167084) (lf 11543273516)) (node (lf 990895282651873420) (lf 1744981) (lf 68727732019293) (lf 13422420040)) (node (lf 1417261) (lf 51133398294557) (lf 3195211) (lf 1417261))) (node (node (lf 13490069641) (lf 1564735) (lf 7584161893) (lf 1695879)) (node (lf 118207768879251) (lf 876623) (lf 9372026984762365821102) (lf 13423247432)) (node (lf 11476983971) (lf 103367511432038939215052822) (lf 1040481) (lf 16107823216)) (node (lf 7449468967) (lf 139103322218701) (lf 3490135) (lf 7449468967))) (node (node (lf 9961593105864873607174) (lf 12819341497) (lf 109412288176133265261609002) (lf 85772107743256)) (node (lf 972878684850667668) (lf 15906513101) (lf 1007699) (lf 123157516910646)) (node (lf 1368103) (lf 5973401625) (lf 3211529) (lf 139652339056726)) (node (lf 1499191) (lf 9371950412022486253726) (lf 3408231) (lf 1499191)))) (node (node (node (lf 78582687194285503361908741) (lf 1515701) (lf 13134568226422340206660) (lf 3449251)) (node (lf 46730922074131) (lf 125907840344261) (lf 139104396091627) (lf 13892812828)) (node (lf 51129237020685) (lf 123709085556881) (lf 7986798647) (lf 14228676692)) (node (lf 127555698213000) (lf 977398781112287384) (lf 3408183) (lf 127555698213000))) (node (node (lf 1630343) (lf 68723570745373) (lf 130857454854342) (lf 10201653272)) (node (lf 117110136283269) (lf 99135754527523827993837576) (lf 1957999) (lf 116559775957036)) (node (lf 12819095707) (lf 12544200349672429731860) (lf 139104060407996) (lf 125357748158536)) (node (lf 90673421238059478307651596) (lf 68725718556749) (lf 3342667) (lf 90673421238059478307651596))) (node (node (lf 24740957888517) (lf 12819325111) (lf 132506789404901) (lf 14362402902)) (node (lf 100615985488019) (lf 1794253) (lf 7584211025) (lf 14362771542)) (node (lf 55528357404677) (lf 122060287959238) (lf 3195139) (lf 17047347326)) (node (lf 12819226791) (lf 9298154428528259072156) (lf 3211615) (lf 12819226791))) (node (node (lf 1433759) (lf 1556664) (lf 1941613) (lf 13087473688)) (node (lf 1269787) (lf 15906611405) (lf 679987) (lf 138550679928886)) (node (lf 12282290339) (lf 5973385289) (lf 3293455) (lf 138553498501216)) (node (lf 93696104703966975552176150) (lf 123710025212121) (lf 3539303) (lf 93696104703966975552176150))))) (node (node (node (node (lf 1335429) (lf 104465954168982) (lf 123709958095064) (lf 3285391)) (node (lf 5436219409) (lf 680003) (lf 68727060930661) (lf 125354526933016)) (node (lf 102814874558611) (lf 778319) (lf 1876181) (lf 116560715481146)) (node (lf 127005875298467) (lf 5973286937) (lf 3522841) (lf 139653278580836))) (node (node (lf 11074117765) (lf 94905178124558541550665770) (lf 15906676901) (lf 3219847)) (node (lf 46731190509573) (lf 8412670172895966150788) (lf 132507057823949) (lf 126454307012636)) (node (lf 86322065875085) (lf 132506252353681) (lf 8389615707) (lf 15302418532)) (node (lf 32438613270563) (lf 14967087323) (lf 3522875) (lf 32438613270563))) (node (node (lf 9740205138888510980100) (lf 12685058221) (lf 1908841) (lf 1474695)) (node (lf 1237015) (lf 8560262142083443769540) (lf 140203907735787) (lf 131952938975276)) (node (lf 18143888220177) (lf 14832836821) (lf 17114710238) (lf 14227767375)) (node (lf 130304812884109) (lf 123709890978005) (lf 3473749) (lf 130304812884109))) (node (node (lf 95118293049477) (lf 12819292319) (lf 16175145189) (lf 15436144742)) (node (lf 7896026205551422750854) (lf 1925339) (lf 132507124990184) (lf 16912908412)) (node (lf 12148121765) (lf 48934106603593) (lf 3350935) (lf 131955623329876)) (node (lf 3691405331) (lf 140202833862875) (lf 3375461) (lf 3691405331)))) (node (node (node (lf 1335443) (lf 3825655833) (lf 6913040483) (lf 3391859)) (node (lf 82814444134824463330082835) (lf 1613893) (lf 68727060930605) (lf 139648178307096)) (node (lf 837756402579759250) (lf 1827023) (lf 1040503) (lf 126456320278586)) (node (lf 15637733541) (lf 123709622509721) (lf 3391779) (lf 138554572243056))) (node (node (lf 73735) (lf 104466222637226) (lf 56631493189671) (lf 3441021)) (node (lf 117110136283283) (lf 98531217785703672605851654) (lf 132507057627309) (lf 12081004588)) (node (lf 121508719730837) (lf 5704933395) (lf 8255135803) (lf 16912449603)) (node (lf 129204227498147) (lf 1810525) (lf 3375433) (lf 129204227498147))) (node (node (lf 13490004101) (lf 16980091053) (lf 7584161895) (lf 1597575)) (node (lf 47832446984211) (lf 8560262142083443753096) (lf 140203907735727) (lf 12483723322)) (node (lf 87650737709102135901454371) (lf 103367511432038939215151174) (lf 1040509) (lf 15302516836)) (node (lf 1062952877763674252) (lf 123709890928845) (lf 3408215) (lf 1062952877763674252))) (node (node (lf 647185) (lf 140200551833775) (lf 1925227) (lf 16912539772)) (node (lf 84628054252200188107194376) (lf 7315497029) (lf 974947) (lf 109963377180726)) (node (lf 15369412773) (lf 53332287348761) (lf 3522821) (lf 126458199326806)) (node (lf 12685058213) (lf 140202833862815) (lf 3506533) (lf 12685058213)))) (node (node (node (lf 2483101701) (lf 1515703) (lf 6913024035) (lf 3375481)) (node (lf 84672462880915) (lf 55530236715013) (lf 68726792233005) (lf 102265050841116)) (node (lf 1286173) (lf 44535388905489) (lf 8523800663) (lf 13423370312)) (node (lf 127555698213028) (lf 119311307448473) (lf 3195179) (lf 127555698213028))) (node (node (lf 1122439) (lf 33539064438813) (lf 108203214782563847118569510) (lf 3408255)) (node (lf 99516071190661) (lf 8486466157489704943750) (lf 8855504637150434525356) (lf 13087637548)) (node (lf 990895282651824268) (lf 51132995625029) (lf 14020088513050138345532) (lf 116561655005256)) (node (lf 59926403964965) (lf 68725718605853) (lf 3244363) (lf 59926403964965))) (node (node (lf 13490135177) (lf 34638576148511) (lf 62129454227529) (lf 14227767303)) (node (lf 100615985504407) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 1474639)) (node (lf 93469629776035) (lf 122610110881991) (lf 1024113) (lf 16912449615)) (node (lf 7449600047) (lf 123709890863261) (lf 3539287) (lf 7449600047))) (node (node (lf 1302673) (lf 12752224440) (lf 16040960235) (lf 94568200896536)) (node (lf 7969822186296669536392) (lf 14832738501) (lf 1007667) (lf 125356540198966)) (node (lf 56628540137507) (lf 53332287332425) (lf 3162383) (lf 125359358771296)) (node (lf 31339772698647) (lf 1843297) (lf 3424615) (lf 31339772698647)))) (node (node (node (lf 9463472261) (lf 12416622745) (lf 13134568226422340206628) (lf 3473785)) (node (lf 46731190509587) (lf 117111478853765) (lf 132507057873069) (lf 116558702215196)) (node (lf 85837127537679366701088780) (lf 132505178579089) (lf 7986667575) (lf 14362001475)) (node (lf 127555698196616) (lf 1794139) (lf 3522871) (lf 127555698196616))) (node (node (lf 1122313) (lf 12685107381) (lf 130857454854310) (lf 10470088732)) (node (lf 7822230220957885309074) (lf 99135754527527676485877768) (lf 62129856897071) (lf 117659287601196)) (node (lf 14966579355) (lf 12544182333624451366932) (lf 2089087) (lf 126457259802696)) (node (lf 90673421238057828838834188) (lf 51132995575837) (lf 3440973) (lf 90673421238057828838834188))) (node (node (lf 42334217805837) (lf 12819325103) (lf 15638257893) (lf 15033491552)) (node (lf 118209782145171) (lf 1925325) (lf 132507192107241) (lf 15033860192)) (node (lf 1315075282931302404) (lf 122060287959190) (lf 3227907) (lf 117661971955796)) (node (lf 16040452263) (lf 1826911) (lf 3277151) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 1540280) (lf 68727060930667) (lf 109961363914776)) (node (lf 32437673631771) (lf 14832738445) (lf 13651140118577370775602) (lf 139650191573046)) (node (lf 15503515811) (lf 48933972287513) (lf 3326223) (lf 139653010145376)) (node (lf 93696104730988573316399126) (lf 123710025212113) (lf 3359083) (lf 93696104730988573316399126))))))
set_option maxRecDepth 524288 in
private def p2435538 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x161e27b84fb0a6e161c20f481d86560d9c149833f0fea107240dc4f50679206606580c90ac1203e0ba82088c1b0a4c306480789fa0cf23ffc537101a0cf2318c0cd0a3e07ea2f6c2ab0869161e31885ec8ae315c42c345798af201d209fc40f0861045609f81148fc7035404b47cd830a08123dbc5130656170e29187cd067915a62e185690c32148c27784f108421fd419f45e981be08222edc5150dfd16de2db82d68b87170c2f485da8c1b103c20e456d881e0cac28d833f0ada170431a860c8f53036c1b043f987f203aa3d0c29308ae10921bbc3bb06ed176e21084f9067d0dde1bb85da8d3b0a4c3f245db85260d0a2e6c0db040d1726288837d0b73114c291456382fa08121e8c5db05ae158c2dc43a981b608221b6c45f032d0b0e31a85cc82230ea4088429d8c7e1a6434e836d088e0f44351829d0d36116c35484530d4e116435282c30d5a153c40d42c3899610f415982a187d6151a14ec3d10d460db4223869d0d3218fc14e838d05861aac2ab854f0d521ab419085c9089e1a9c15b844b0d4a203c3f184ed094e0ba43d0807f00aa023416582a100d91e861f3826d0a9517261e886a306da0b0c35585570d520c842a786ad088e131c275443b84da1522161c36d07a21a8c14e838d088e1a7434c863f0876206416182b70f6e201c35484550b9110ee1b683d10d461e8435685530d52172419086990d3a1ea4223844b0d4e1ffc27584ed099a12ac17484090d3a18fc1f4807f00aa02340368029004e0b2c21d81988f430db41e886a3088e1a7431f85010d4a115422586a90d4e0c84227c80f09961e842a48547028601fa14ec36d103a0a741b683d10d460c84223869d0d3218fc27584ed08ee209435382b708961a9425382e907ca102a14ec36d07a21a8c223869d0d32206441186a7089e112c35486a506420b1c14e82e909da1294355854f0d5a0f9c205482390320db41e886a3088e208c19084eb104b1a7434c84cb0d5a153c35587a90819208e1b6881d8d521154352855710371404355481986da0f44351844710360c84354844f10321a9a40dc36d088e206c353844f08961aa4352849b09d9206e1b6844710331edc21e4807893a13923dbc4c509a21aa42a986ac8f4b035c03f43d18ab61aa4403836d07a2155435643d187a2132c353844b0b93140435243d18a92111c34e863f04d609b403f84e709d6129419286a508b21a6a1b6c36d0a1e144428a86ad0d4e1a541e886a30ab61aa4134860687a30db428986a10a221a9c28786ad0b920fac35484cb0a8d0db6291836d0d5a15542a9854f0d461aa435583d10d360c841b2869d0d3210343d4849d06b711ac27640f3804a00a4079835b05910f461be881886db148c1b287a50d420db41b883690d461a6c34f87b7080e0f4435585570d520c8420547b78a461e94350836d0d460da434f83710d360dd433a83650f6e207435447b787de1a7434c8321081a0f3c3db84c709d21a7431f849f103601fc1358821844609f240dc69d0d3218fc02984eb011a118403682b700520b223d2c7a50d460de42ac881a903f0c9403f47a586ca1a7431f83eb0f4a1aa42ab86ab0a8e152c0f0826d00fe102c203832307a2207a3d2c3650d3a18fc2a3854b099e09b43d2807e8b93154c35685130a2a1a8434a83eb0b91207e34f837d0d35207628985230aae0da440dc6ab1033140c34f4817881e107a239c2b708ca0aca238c47108e6107240ac32b06a1204e15e8085057520462958226901f133c275480d8c5e171630e85c48a33146412c81fa901707740ce45b58b6a0b5a404c3eb0a951fde12f87f6900f1564355480586420e64206480384d609b403f4151833a05440cf480182d6067a3ffc4ad09d91ff60b3819e8c0f132c2a445ad8c0e16b23fdc61f0f5a1fe2318c60b0c611fe6207844b08411fde130807e8feb17b430585c68fe7156c372458b8ae2162a3cec79d0bd11fc631685e88fdf156437347db86f21f6c3ef47ed833e06740a881728fd7098c11847e9847a08dc38947e786d21f96195833e8fc712a43f0c32109d91f7e1dd837906851f7617c84ec8fb71f3429147d982ce1f5e10e81948fab186429147d3872e02b407b45978c4e165a3e8c22303291f3e19f87cd8f5618623e5c1670d851c7638e80148bd718742f547c98e02192c00a47c78a0a142c3b447c580ea0b5c2bc86270b69178e2f285e28bef18742fb459f8ae2167a319c6350c6518e62fb861d0c71186e30e861a8f8717cc30b47c18276025407145d18c3a17423dfc13d07591ef61eb83cb05d11ce61ba87388f4709a43d147bb8c1a13fa3dcc21f04f915fe1b4832b07820cf22b9c075008e15dc31285728acf01d42b3857e82ab05540c547a3844609b403f80510f451726134854a8adb0cac27f41cf8ada17220a9c1d1039e054c0d947b7878e0f3c174462b8c5a18aa3dac59b0c2d1ece10e82788be718d42f9459b8c6a166a3d8c16f08ce067c04584ec8f5f0494090805d020203fc2b0c00100ea157431385788abf00042b0855e8f5b182c2f647ab8c5a170a3d4c3c907aa0ba23d3c00105ae157c30a85b68f4b0c9c20547a3833a067c0a8818a8f430c9c27545658002159c2b2479f8c561e7631686188f3715643a1479988c606140ce47978e061c34383879585260cea172c2e5002912fe0bc84bf0865) (q (ReplayFast.packedGroup 6 0x22ee27c8430818b17cc21840bf817e001406248b9883a1fd419d48b7829203aa3d2c58f0c5d041e08382308313086442c8205040e06243d248b586620ccc3d348b390b209f20f2c1e503ce0002429c31f10a522c620e84f9067522be123827e849b1a4c12686ae8fcb0dac3f2486b86d621aa456c77f0e8a1dd4190838d081922ae0f484130b0122a6208841c8e73078c06587388c07131c2a344998b6e104c2af42d789320b5c3014857865a0cea395c6690e561f121e8c3870e6d0f161e883c4907709a410347a38492091c34847a1850e0a0c19d47598e9a1c9433087c4808b0114077474f842209fa3a4c5090f091ce612b81fa8d6f1d6400980090022183a30ec7490c3912c635b84a5894a12c43aa80130012004400a46b78f061d3c255801300121ada399c51310291cc619084088e5b145436642ef85de0d0a394c33d05da0cfa1d2c32d02060ed41d083a48e4f0a1c141833e87430cb41d0833c8e47093c13f47218126030238ec32d07620cf230ec0090c3900c6080822c805f00c401780ec8e331fc42d846f18be21082341c6d90d051806378801300120044300437b86f6028c1dd833c8e2f0a4c21046ed881e10d232cc0090cb11b4e12784ad0a79023e19780c9011d19ce00486728d6f00442ea4699865e0cf2341c013002200242ff467d89161e82339c011002616d232cc01300221f2230ec0130c391956318855d04aa194e1ef854a8ac3068c2b04295852a0d0a09dc4d10879025609d809501cd193e19384ec8c9b182c1ba85e48c87190c39c867e8c870dc41c386828c7f014c192808c8c6b02b43f146258c4a08c2316c04b0119189e20887ba8c4b0434171461d802217e230ac26b0f45184e3828856803f0e4400f455d8a3e157200ac66b0029184632f86128c1f19bc308460b8c7a183a300c6490c1517fe32386008bf3196438e45e58cba17fa2f0c6670bf1176631f85e48bab198c2f045bf8ce617622dac6430ba911ce32885be861b0c3423942e98caa0ba215bc6530b690a3601e828c8503193414041558076055215ac30d056d0ace18682b2855f0c3415a4285860a0a12156c30505590a1614282ae855b0a1415642e98c9e0ba2009c01305d1002600482e88023004417440158e5a0052309c7230029184639880148c1f19f400a460b8dda0052300c6d3002917fe39080148bf31ca400a45e58d3200522f0c7270029176639980148bab1adc00a45bf8e2e00522dac71900290b8e1718014851b0a3400a42818502005216dc2db00290a2e145801485af178416b40758bc201d22cac6150b29164e30a85928b5718542d545a98c4e16d2000c627000115de3128576829f16a40a7401d8b5200722ccc5a90b31163e30e858e8b0318b42c0457b8c5a15ea2d1c62d0b4515ae2f2856a8b7717942ea45b38bca16ca2c8c60b0bf115f631a857c874b18d41d2408f8c6a023a27fc61309fd163e30884fe8b03183c27f44758c0211d22bec5ff08e90e962ec83a485e316fc17842d78b760b5a0a7c591029d15ee2c7814e811f160404740758afa01d22bbc57700e915be2bd8074803b15bc00e456b8ad600723d7c2370f5d206610d883a8f7b21143de40f38062206200fc01f01e51ede1b487b68ae700bc2b9455d86d6157225fc51d097d20ce23588308e031c1438048178896205a239c28d08e514660f185189003119c400417b806605ea261c30909850f8e18383e287c30c1c1f04047805e011a157c035055d0ab601a82ac8653118c41942a585160a9202cc03700b10766185832881cf00e407340e38072038a072c03901c905560ec8154831700ec0c544d5862213521fac30f07e90ade14682b685670a3415944d78622135a15ac28d05691f0601c87c0914f103c219455d865603341a840018aba0002452c04b0329228e0d781ca914312f4219489f85260aea30fc61f0f5a10922d3c5a90b4d168631a85a08f7718d43dd489d809a03e244dc051109203ec17f8899804a01b2070c0e1040d225e120827a912b085c13f4893899e1522448c2f305fa13a2447c4a90851223622c85229117153c365488980a203c23cfc79f0a6d221e23384ec910b119c35448838996139a440c37d06f21cea437c4a910dd21fe03c807704e521f6268854890af192c42b87088bb7143c2ed486386f20e043424853895e13a23dec85310c50a9e14582a68e031c043de869690f7118426584ea87bb045c1ee487980aa023243bc22304fd215e1c6885690eb031c0fe40d181a203d2439c141012d0ce627c8339084121c606a835e90df05ac214486d8352089a435c32b067921a6063881490cf119c214486583020812431c4eb09da0bf423b82e890c300ac061485f8aae153c3c8485d85ee0bcc163485b80ae03ea42cc26704ca01fa42bc3eb08160c8c423485587d60d72429c28b051a0b1a428c269106909c6134827c84df09bc138807e909f036c07c484d8aae1dc2425c2c30c2d2126028808c908f200c2a5484586220c2c275484384c609f2420c32b06a5123e249848f0f05134e0c184d3087d20fe2ab877a907b09a4410483b840a060403f80d7040d20e61c6840a906f111c2764835842e09f2419c183099a10fa418c055033920be02b819c905b031c1a9482b819203b2414c4cb0879209e10e81f28b7b16f416b482588ce1e1a411c24903e5) (ReplayFast.packedGroup 6 0xa41524923895213b2477c16d02c600520e9c1d30865218e1c288630d0123a605580b70b7d0afe2d982be8b030aac226840f0b0223a42fa88ee924301340cf413f889604fa27fc1cf09fd247e05b8014861f171c279830e923b1b0c14986b88ff7172414987fa902b20541aa82ab0e6d246e23583250599246606d80f4922f058c0b68610922b013405880f0887f00dc21f491389561a0a221c18508c6110a488c0a90162183a487c0a90162179228bc5170dd124362ac868c8c170024009860a92170c9443d4909809a03ea472c3f10a8d182e008860a81b303d407d80d900a201fa3fbc0090022004c2ea426f8436239413787f6920f095425e83df0a99012602480fa887f014c03f43d187020f42186c445061a10fa482c4d10889240e12888949203085c10248ff91fe1e0c22c874091ff116c22a873c91db15643c948eb8012004400985e490b30fac1c4835c89cb132c23084e4853f0a7c1a54845802611ca16cc7770c1a1de206ec2d901b9038616c80e090670b64419443b85b210ea404c2d91011062616c818880130b64004401185b20042009c2d90025206616c885884df0b64137480385b2200a3fbc2d91031185616c87f686db0b6430a407f85b201fa0f3c1e706d90c3e3d6841c85b30b641874755841e18c216cc55305b10d3e155834e862302cc411430b81a6082216cc2d90eaa0c2c18884e88ebb059c41346d9849614f230fc37d0526187c29142e1818e0d8a16cc75d0eaa1b6417082d9108a12e2471c46702de1cc236cc5050db1211623388448ebb231436c430f86220c3c2a3875c8a2f145c36e4699813a1a62469c4eb05ea139a462c21d115d22ee149837d1195182624e853c80eb01d430448b7843a09fa45ac49311d522260c884e6845f11e411747338a0a1b32395c3eb071e101a257c4af093e1ada26ec2231111023e04e808e801f002c00744bb807600f422044b5896a0b7c25d445188a2137215ec51b05791c1614188ec874b14bc1d246bb8a3622ea06ec00b01b90a1e14388b488bf1d4c39541e788be234a047c1e7011d1836226860c894b0da4399424d8f460932250c4a1094919ce35d86728cb31c1432c430d807a0c3215ac03d05690abe01e82ae8c4b0f04471441f874e0fd21b7c40f06560aac1b38293086a231419f42bd86ce0aac195840f089a0a4c21085e70bde0b0c2d981cf06a60af419f80c7007e026407b425f819a0dbc45b41b180ee014407380f8821b103c226841e801f0434007800505ce1894119825f036122ee16185f311760d4a47dc18511f523f6149833e91f7117c22142b3807a0aca070c85901c201fa47cc25107b614f2224c48b0891012e025819e91ef083c36648f581460dda479c17f087d1bb622686ec8afb06a42be48f181be0d8a38bc44d081e1c5a2f6c44d081e17b218cc319058123be0fb843491db0a4414b87a691d70a4c38c457b83c6103c28e8177034e056c21a857b0be923a61a985bb09fd1f663ec864691cf0cac1e080a30ffd20a62dd85ee8e3314dc31785c50bd622c21abc82909960acc1ab854689bb0a4c207860d0bce1c642f984dd0861239601c803b041100860cb80210339238e29487fe91c3061410448df82e2067a46ec16302da16fa17cc2f9054d224e13588928893103c224841e81bb216406e807e91b711dc26b40dd81ba081a46cc057033d235e02a819e91ab008c153486b878221aa469c17102ca0a3422148d18e2a08ec35648cf846e08a2466c2e30bca0a3401c83629147127c45148cb867e22ce27c841c908f05d40ca449988221262105c0d704151f4e06987d28717036c1c583609067085c0c288331165207e149837d0ad12026303826b0875201e10d80d701f1113e22787128f2f0a4c3f34731843a065a381c4c5087d10ee43d843b103d192e134827888bb1174414443b899610ea227c54f0e2a155c38885590e16113c325827d0c9f0874367464b88fa1c1432588030c9e1b3c233821d0e1a22bc465444f889e1c1c28586ce8e03133c23584ea8dd7205c3ce85228c2711ac3de444f8f2e153c38a85570e22156438587050c96184c1f783e707d6113c190887b09d613b415a84c7099e196403f82f90cab0154165444f87d61c2419583690a260fbc1ef87050c961c0c32a844f09d61c3c2a282ab04fa0d3c10682c30cf7185c2e446558e0a192c1938803112601fa309c7970a9e1c542ab87110ab21c2c382864b0c26195419388468cab0cd42a787150aae1c442ac870b0e0a192c22784eb0e1e0abc263840908160ebc38086cf0caa095413486eb0c2a1444381837d066a19ec1ce80a3041e0d8c2e480c70c2e18642cd87ab100e07ea32ac7b910120e72309c7970a9e1c542ab87110ab21c2c19084eb098e1cc420583af0c261c041b283990d9e0cac33d80a310d61ffc2e084f70b360b0c32a821d04f9195613486eb041e19523cbc5570e221e5c23587028f2f155c38888cd0cf6088c13f86cf04921a5c1e0837d0572111c19a846708c61c34387860d0bde17ac0e7862f119e1e5a466c6cf043a2332467c4f50a6d23362a787150aae1c44223846708c61c34387860d0fe218642e4820f04e21baa465c4930d6523262ee83e0918f13f41a94719883a1c6415d48c58b22171a461c4cb0889230607d809101cd22fe195834e917b0aec21885f30b5d))) (q (q (ReplayFast.packedGroup 6 0xc00585150eca19bc2a785590aae16fc32f866b097600ec1d78039007a0ba41e782f305fa17e441b80370c8e1edc32e870f07d6193438285c2807b00ec3b2866f0aae19ac2ac865f001a000c005854f0b7e131c15084e907fe180a01cc03d013601ec39f800b007604441d784bb0eca19bc2ac865f001a000c2a785bf0bb20f1c1d385f9119a1c141b486470b6a1f24294823b006e1edc3ff847d0cc500de32380030016003439f85d9006e00e404c80a30df218f22dac23f0fd500f63b2866f0aae19ac00680030016153c2f085be807700dc01d800b001a000c25d803d0fb216d225dc6c50c8d00f632887650cde155c335800d0006002c2a785bf007a00ec46184ba8ca31d9433785570cd6156432f800d0006002c2a785bf0c9a2014328872b0dc512ee04d84bb0eca19bc2ab866b0076238c32346638eca19bc2ab866b0ab2197c22384530fc2194225dc7650cde155c335800d0006002c2a785bf0c92145433184bb0926148c3ce876e8dc70dc432e464d8eca19bc2ac865f001a000c005854f0b7e00f41b288550c991b1632480370072083437142a18006002c00687650cde11f42ab866b0ab2197c2a785bf0c9200f401d803700722414263849b01360a8433184bb0c8e1dbc10e86c50dc7083c31e86e301e207b413f476f8c8e00ec01b881702b21f5a362c6490a2a0034001800b0fe2186410e86c50a451d463dd861689770034001800b088e12ea2f0c03d0076230a25dc5e1099612ea33dc381041e0bec33d473f8e7e1d423b2c5050c8d1d4613f821d0c8d1cfe124864687670ecc498470f806e00e41c7821f01f11c1601e803906560d8c32e46f9843e03c2371c03b006e1f421fcc55d019a0fe2362c6c50c991926324803b0072085c10446c5806e00e41b280f8822b024c08a46a784461a26122827e8ccf078426b4665832602321e1c23504fd0d2602b83c2868b0d141a480fa887f015c1c880fa87870e44427409b81361b8a1dbc25110ed0d6e192807908d613ac46d835a828b013446f411b86561e52065c4930c3d026e10e809a811f040404740a181960514075409b84fe092c3c5878904fe092c3c5866701361a2408d8779076e1dbc1c7870507d602821dbc11b0ef2026c344827f047e1c3c125878b048e1b1412486a7046a199c1e1878d087e19941ca876507821cfc1b8852904fa1be42238467076d1be6333836c8ccb199c13f8249048e026c344811b0ef209f44598802887f0e6440280a107de09f413588030a8a10fc31f8891113203ea1e1c27f0496241a1dbc8b50f01046e13f824b12a1026e13f824b0f1615643bc809b10d502862058327100609f204dc9530df2083c28a827f047e1c3c125878b03c6091c36282490d4e08d43a886650142153c3c688390e7e026c24982af0e7e0e1c446854f0c321e343d5885912661d92050c27f048e1b14125878b092608fc387852904921a9c11a876f06ea239c4ab409b8142026c249852908b2223430b86190b421fc4315853707860edc08d8499045a24dc20e467d8fea19f24abc50b0ec91e262ab878892a7254c3c5895584961d3a4a9c2110a9e09c43c649518ab21e2a483c54f0f151c162a7878c8ac300fc160449186da09f217dc20f0a22114c15589068337015c232819a822b0eac08a402980520bec153447981aa0d82198c52b0452204407f81010ac10a1e1998331050e1c14248415788f2055a4a7c1db08f525361de833a929714a43dd4295814a0a52483c0cd058618c435d890706a91e963d2853692930c94275425f8146097a4a3c3850a4522361c3888c928b0b7417384b88feb1fd43cb492388ce248a4a1c3551096148a4a0c005004a039c26e40238046067a2f0c5e1127f112c2ea493d82de119c0cf44358a260aac22984349277084410247c386e214443e185ec80eb0c2403a84c29273129c27649378352069c38249358a0a1e4a3dac5230f6a1d52435c7810a121b8a244c4890e931d2437347c38f86148a258c0a310d50d6e192835a88a30aac22844a1894212c424e87828c63147c31843f387e6152a41cc32107d620e2499c4590a461e7445d4931865a0cf2497c3bb024124963c788c78a0a1b9232dc74b0cb51c7e18288bf0e95196e38f865b0f89215e1ef855c83d307a40d388108ffb0bec4924179844211ac0bc41f98766215a0bcc0570ff90316062861681e707e40fd817902ee03ca119c4790465125e24b84850b7918c6066859b0586231c318429f81720a7a145c02d0515012605c8048925b114c225873c806b05b44964033806a00cc21a449189221072494c2130f99238610988e08913140428286e086830a642448340803b028400e461f88b2187a17ac2f305ea14f22c0c51b0b01007614b801c902b146c40a4499851212621b7c51b06dd246e28d892890c7015448d45ed8a3617b2422c3f710c51d76123875c8623087c18844af895a12ba416c051032907960f281fa8ddb02dc055860e8d3b0cac34e85c105560b0c41686ec8de300440048844850712cc300404385060a2420e401d80ba0574021801d0de10606235892f0302065a497c46b11ae01fa459c327113610321a0c8b30681203e02880fa8ddb17cc40786ec88930564493844911dd24b60b1860e92570efc14c833a92530cac1b3834e86df11341b7492782ce058c0b685b4924b) (ReplayFast.packedGroup 6 0x1bc03982d105a601c43988747056e14441be86070eb2114c36b8309060a0c0c10e84d30ea6238c0ba893d086e00fc15f85fa8b730e3434287570b5e16e432f86de8b731c0c2a5875a8b5f0c8c02742b78d0a1d5c362873b0e621d1c16a82d305a201cc038806f056e0d941b4837906fa196c39a82b1056a0c843b082cd0fba235215bc6850df20c0c39d874d0efa1cd422c87310e8e0a4c18282bb0b5e0b0c38f87770b720c6c03d82b68e3f1cc43a383070e96144c38f42b787d6239430182b68efb1ddc34287650ead1dde18786850eae153c3ad807b09d51dbe1f584048ecb15641904761856a1cc43a382d505a60b44039807100de0da41bc87610cb50b1e158838d058d1d86158838d06420b1a39dc5090dad16e634285b885b3112c16c47318a161b5a385c3eb0dbd0b6620782d88e071a1423646f988da1d6a37ac3270cbd1b7e2a7875a8d8b155c3a944d38d0a134a360c3eb0c051a8e1ea853c8d3b0c8427646858a0a1b5a32ac3eb0a8d192e1cc840c8a3b08dc37c40f38a3a03ca1b9c51b0d390bee1b982fa86af146c1ab400d844600321a7c51b069d187e28d8654889b11343e1461188d61dba205c223101d0fde233886e853f0e5c14f439b87ee0e6a0ecc3f703b1013e205804e881310240274407880e013a202c405009d1036206804e87cb0f9402743cb8796013a1e4c3c9009d0f1e1e3804e87130e24027438f871e013a1c6c38d009d0e661cc804e8803100402744038806013a18ec31d009d0c9e193804e86470c8c02743218642013a1ffc3ff009d0fb61f6804e87df0fbc02743e987d2013a1f3c3e7009d0fae1f5804e86370c6c02743cf879e013a1ebc3d7009d0f561ea804e87a70f4c02743d987b2013a1fec3fd009d0e561ca804e87270e4c02742b78026004400482b68c0f0c241828303081e113414988bc8b7315643ab435786ae212c32a44d38aae1d5a236c54f0ead000e111800288870e1c2dc435786e20d3a16cc305061210c2120c24104fd0606028866e801b1b14006404f809e231436f40dd88d62362027c6df009e22da059c1750e61013e36f81f1009d01f631587ab047a0f04303404f88861b7c05986f504221c0c36085090eee124c1ab87610efa11b416c88170e76056423581810e62067c46b807d02fa013c06e861088db1b7c284877701661bd410887030d82124c1ab87610bd618bc269864b0ec9110e05986f50efa1b7c18785c30996061422187310566037c48b40b38d461b7c38185090eee1df419480b308b21cec21d876481671df435180b30d0a1b7c10785150e061b04284877709260d5c3b083810a46186431584d3104e056430f873b0a9e11b43bf44d38e0608d412484d28d4702cc34286df041e145438186c10a121ddc24983570ec20e0422585230c3208743f8862b102e05640f98823046a134e35183c10e150d5e28586de820f058c0bf830f0e6102ee1ae854d006e01ea059c6df016614243bb40b38e0620fc05986df06ae02dc05586110442015c235815081671c0c36084930dbe0d5c05d876101661a8c1e08099020e1cec4408293068620343c443578d821c0c269877709260d5a269c5090dbd0d5e36f810706ae1e24110870304fe092435183c109a50d5e36f878104420d5c40787958cbe09f23c6c1e312951dee32f882086af18bc2f586df04421e0438185570ef60d5c001846b0e761834269c50b0ec10d5e38185570ef60c3c25d865f09a60d5a3c5c23f04fd1e26110827f0e171c0c29b8529047e1c2a083c7810dbe1b043818235047208f438586a304c60c4408389168f031d943814215842a13743318206869308641a4477d907e1c0a3bcc89300fd1dbe111882e8ecb153c3bf473f878222d2395c7cf0a451c3e03d85468e0b0c3c15047038efa141436f43f38cbe0fcc03f443d861e127421e84e68df307a419846e3888e112c23246c589ae0144331466f8cc609f2335c21904fd199e10d84d68a33033428c448f891e14143c744b5836a12d20cdc85f0f1d000e001819a8517000c14541818006060206cc00301b10d5e001835681c3000c07044cb8006132a21dc003087511b6001846c8313000c0c442e380060b8a172c00305c90b6e00182da8cc7000c40c465f8006200a30ac0030c290db6001836c80ff000c03f465d8ab21e3a32ac3710b710cc611b83308ca30e04291464d88d60c9432a4649849622da323c3df0a8518f6267826b0a99181e40d8536892313dc27e87fe885710ac333435b88560d6a0cdc42b0921026e0cd809a8bc323cc04d45c391c2026a2dac9290135139647d809a8887110c04d44d78f9a026a16cc42b05b1134e485809a89a321f404d44cd89ca026a186c30d0135079e0f3809a86af0d5c04d44cb9066026a21dc43b01351316381809a8977181c04d446d9012026a22ec45d013506260c4809a88cb220c04d413b8276026a194c3290135118e269809a88c321ec04d41838306026a0bfc17f0135061e0c3809a85630ac404d4445899a026a21cc43901351106268809a887b131404d4185830a026a1b6c42b06d90c3e231809a85d3119404d42b588c2026a0aac42b02a9062e215818a855f111404d42a18882026a088c43d013501ee265809a807b10ac15a403b8856135a01cc42b08d900de21582ae801b1e6404d400b861e0cea001c649001a)) (q (ReplayFast.packedGroup 6 0x1a3c19a80d50d5a12c43ba8559058d02ce05282930e8a14143c980cb016611f424387910ab2159a059c5570f2202cc25e876509d5032e235885e814b24d42ac80a50c32035435680cb0b8a18bc2c285cf00461a3c10e80dd8782106419a86ff041e176c291888d10be112c3a282c70ace1dd413f847d050a08d4293853681ab087406a40cb814a1864011868f043a1bfc06580a30d5a0356124827e819714143c9841900461a3c19a833f06861f9427883b90eea083c291888d10be112c1638744814b008c34787ab0196029406a86ac814b1fc43d580230d1e087433882490a0a1e4c0fc80dd0132029404e81f30eba05643658493084613e44a6846c81bb1eac1a187e7075e0ee406e88ad0f2103763f887ab08aa121c46540cb8f56008c34786ff01aa1ab42ed820f0195035605180f68197087412485050f26035404c81f30eba056406586ca81ab11643f887ab1176124c45786ca80eb0aac20782930c2e186431082c30be61fc42d9891b108217b4218860d10260aec09c81d508e2136c03a40238a161dac28482210b221d1402b80d506ca0de42fd846b0b9a0c8406e802d0045037617c84ec81ab16443a280d50b8e1eb421f85fb082605e4365839100ae14243c382210b9a0a3c2d4842502b2037206ac5910e8a015c06a828f0b6e104c2e685fb90be24d22e6c46b06420b3a2dec32f093116de2c88745087f0e64209c50511d90e4611080570a121e1c225839102fe23a407d4391888e015c110819c81ab0354356824910ed03562c887450a161dac06a809901ef104c1a140d58a161dac06a87750656104c19d40d580ae08841c880f701aa10fa2d4c493126915ee24a84830af5104e1e0893480370df422c8293083a22ec21288a909f2104c00d809f067615941da83bf060d1646285876b06fa14243c38459044214143c9878b04fe22bc38a823504921b2c294873f0d591316187818509890ce63d587f106760d0c196832f014e0ce42bdc15b093115e63d587f11161147620e80a7013e11b2268c85f0f2510fe2848787087e115e285876a887f237428e87930eba1b2c2498827047e1c54294823506221ab410e83c10a6e18bc2f584d10f22115c21f874488af115c1be873e89a3237410e80dd0e8a1834083830f124216fa10ac0ab01a60852058c0b1015216fa062c4530c3e0aac06244638aa61d9a0fbc38d03ed10ee1d7840885f70f9c387410d8a12043209dc46500f6234c27584b9064e197c268410d8f8e14c408685a9118a0c3c2a7876b00f6119446984b90c0604ec231843b056615641f5428787da013a0fbc32107d6013a086c1f70d020a1c10e810d041e09c4379410d821a1cdc2d4857905f60c822bcc2870b52043439b846b03ee1a043b1844b0a2213b4275870108fa12f405989470a460d941ba875f07d616f42d783f30f7902ce225840f0a22185c30c85f30fe210cc40b815901650a1e3b585550b52043439b876b08d60c842b384eb08ee10ac14387b283ef0bec2d4810d0e6e0e64190840d009e0e9c309410d8b5207dc3af821d021a1f1c17d838f04fa15e402783270b2115e61f5857885f715643e3410d8f8e156446286bd0ec60bec3798681041e144444686190fe21f1c249810d02ba185c2cd81f70ebe087438d827f047e153c383876b03c60f8432f825501e702040794421880e0bcc02742fb842609c42db41f785721d8c207837103ee0bec3b58211107609a4063893b02ea10d42fd85bb0ca6205217dc1f70a9e25543b442878496153c3b441f78b6e1bcc1558371050e05d40fb861f0c2e186417d87f10af61a0214bc15d052e10822d3c0cf06a515ee1108763118a1af43e38493021a1ee40ac882d0b2107de0ba86f3069a1d8c22585a9118a1af4106820f03ee1a043e3827f092609242ac827d0cbe09b41938051109206544a0815900da205c18085e70b9a13a2143c76305560dc4225840f118a1af432b844d086a08342fe85f50b4e1fc43e3827f0f16124c11a8707021a14a40f1857b02ba09f42c0825510da0a1a15fc23f04c61eca0ffc25501f203ec06381ed108e07fa0a5c14b057d177e3b385530ed5040608081030931174e1f5835c8b9b12f435d45bd86ca21143b745b9848e1d3a2dbc76b0a9e1f1a2d6c38d080916a63b385570f8d164632f85798a9e1daa2bbc327009d15ce193866e8adf0c9c274456788d61a721f0c3eb0a950b361ba875e80a7036c10c80f900a6198c2e642c786420ad41c682b1058e1034166885d11a90a1605180cd0aba210405083e1050a16b42ef451d8496209a272c1af0946072a141c4a30505134e1e783c70c0101be037851c850f01bc143433180de0cc224bc06f092d126603787a681e701bc079446d80de1262217c06f0f890b5e03782d6878b01bc1e2430980de16a2183c06f0b790c160378566860701bc2bc42d980de15da16ac06f0b6d0b4e037856e85a301bc2b942bf80de1eba15bc37d0a4508ce18d840c824f13940c285e90565030610787b6801f049c01283010182003c119801080e70b0c2cd851507020cac06687bb06a610bc0fe407182de1f2a037c6850eae156415b86d705aa01bc03982d105a601c42888305060e1cc43a383030e960da445f85d30b220b643ac868508da1d6c10e816f057e1cd423488d70f290c0e34287570e1616e439a82bf85aa) (ReplayFast.packedGroup 6 0x340588165017200e441e82bb04fa0fd41d38663064e103205cc21b004a01e407d80d701a6009c19a80b102c6218410d80fb01722254331812f04ed02c60128079043603ec01580d701a6003401e802702b20a2c2f280b10baa0af423982c9064619ba058c0250056034c0b785fe80f300b410d80b1061601e2058c02d0436009c19a8025000e05840b281630162184441e839b04fa15cc331884903e601b41db850c816300940b2802d043606740068039073202b613e8269058d01e60168027001a1444012815900f217942ff832b124e05bc2ea893f081e02b42f38895046a08fc12582490f9200d42ec84930a520f042c387ba815b05bc2ea815908921c5c308847280f30d940168027001a14440128159043605b40b8802b0dba1b840d580c7031a1b540ce846b0fe605e2016c21b0296225401281ab03da02e412e82690cc600ac10d818f02fa00b43f680790162153c0c44079804a07b42808252805b009410d87230386212401685590ae6217a016c7930aaa154c2b9878e804f086c01381d9015a00b42fc80d301f220ec05c876b0aa61d9c2aa838f00f100b60138025043600b2056c1d9004a086c056802d805600b40d541d98436054205ac267041502b605a8395015a04ae2aa82f8816b086c06b802d85b60672013c02708d600b405a812b107a0b1a095c00d069200f41cb82c9064604aa06bc21b01f102d610d87d3072e11ac012828b058a02d416382690ac502d610d8345081900b610d800d004a009c1a4846b08d200b43b3855b067e0e6405a80d7058a00a4153884905ba0bdc13783f5080902d60068027069211ac01e839905920c8c13785de805b00f4016802b016a1d9c2ad8178816b0e5c14f820108160b2417981d8804f00940c7800d043602d4101820702e2009c01c883d0ed6155413e86630ae62122103c025031e003410d85f902c205941d48039107a1dac2aa854f04fa1da43318903064e108c42442038436034c2f4820310761dac2aa807908c502d60568207016a0a2417cc83d0b7d0a260128163107a1ba205ac2070a7e02b400680370716086c2aa83950402201c05a828905c60fd415d855300290aee13e85770cc50a26012800d043605840b2803904fa198c193821591361032103c025043605b4015883d040215543744201872a03ea056c0d3015a06ae10d80f0831b0aac42088290e2d052e100827c8257198c05c40798cc6009410d807901e200ac44a85731092070c095842280f3009410d818d00a2198c10140258296009403c81ab0aa61dc20d5c14b061a086c0c080f90aaa0e3a0a5c02500f20c3410d818101f220f43ba87910ab60e3a012c83d0046155410d883d112a0aec0be830d030203e4078807904fa198c1c78573121e212401281f30a9e01b4127877280f30c3410d818101e2026415d8175107a003403c833f033e0be41dc814b0e8a1e441b78824829706ac17c821b05760c340c080f100f20cfc103825d02fa0a2438887410296085448f428983560ee40c0821b112a003441e82bb061a03c403c833f040e198c1a6809902ea15cc4248025051207cc1b7806d049e0b662a78742851310d40d5c2f9112a086c15d830d030203c403c82070cc605f448a812b015221242b9801482970aec0ba83b9001a0c3410d818101e202641b782f9033e052c44286a4829714ac00682bb02ea086c186818101f20d9444a80f100f2081c0cf844707720cac1a785890b4a02641b782f90cc6020412a823501d2104c27d8289082e105421a88110452040c07f814b0346153c363824f0f1d052e334830305b2117c2cb858d077e052c0d5434f8556146c2e885f7069e150421b44358302086c41e830d01e201e4103819f0cc60d342b984670a9e21243c280250e46108e03681f385fe07ca209c36f086a17d43d5857f0dce140437043b98302086c18680f900f20e541c8c10d0db50cc60f4833085f3086c1868079067e0604006883d033e136401c850105f1060610d8180867f015c1cc80f880f3003441e821b00f209f4331835b058d0c3615d82db8402208203cc34d107a086c15d827d02fa198c100805109ba03e403c839a8313094448840b9843609f203cc0b9015a15542df400d830a0aec00681850436062403c830d0b6a08540b1816d075209a416d430d8cce09a400686e50aa61ba217cc55309a10b6e17284d506190b1e2ad85550f210aee10d818103290a961c485d2850b0c8c03f427786461032109c409080e0c841ce41f987260c8420641f385ba0c6c204814307e905e61cc885a819f0ccc067835081ef088c1878183032d03860998025026902f63538678815f02bc05e82da81bb0c6c15240d58a9e008e01186e88197094430440a58642192a011c0a50046092444a40238a0a1e4c01180a50426097411f827680471ab438a88d10ab214a405285570f2216e401140b38cc621940704023804602cc28487450d961e1c22c873f08ad02ce052821308d6132c190856709d611dc21588650075008e011868f0702115a052c45700461a3c1c080a50a121e1a052c0230d1e087419a86ff0832029414987450a0a1e4c2ed820f0166173c2c2861901aa156429186ad10be112c06e82c70c5e1dd42e284b081671bfc011868f014a0a4c10785db0a0a1e4c3a285570f22032c22580b30ca1032e3d584190046)))) (q (q (ReplayFast.packedGroup 6 0x14143c7821d0ece1d740bc80030a120a163a0837d059e1aa43c188ff0e7d090616a87108337066c120828485b7141432e4285918e1c4416b81e303ea1d9c16786a90f1e14a414284530e82005c3b880730d16088c02b833f0732024416d83ef01cd0b6e2d7877a80e7083c25880730b810a1637282cf0d521e3c388852904760b5c0f1821d050a09f2060c0a301810a1610e827f048e000c3b382cf0d52197c1748771050a1d041be873f05b50ba616786a90782145419585090f06123c20787a485b714243c142d78df621440cd42d5859e1aa411d892483371b94282819a859f0b3c12486e4859f09fc10e86e48593142c37242418ab224920e4c1c90005082e120800281f3082c33c409181f2024407d42c7843e0b164578002857b091411842bb8702140c3af876b002e0f4215bc63903190ab6191839c854f0f94203414b88b60ada05cc14b0171076e24e84c708f6180c2a481db07de15bc03f429f859e0e3401e42978a0a19e2145c85300050a262548002850b0e341f585ae84ef0f1c341413f8a2204fa137c5030db5069626081a508e9093e2d186370a8508ae009800900220a320b5c16b000508960a8818a84371b8422c86d4842b078c12c881084170e0436d8503070e1b541ba86dd070a02b400b86e8840f223c00142038e46000a100c49d122507de127800283db141434941e98dce02f436741d787120d720e9c483092a0c220e1c459052d06e61d8833a8357075c0e94181892a120c3d5845905261e8419c4171846e14ac46781e90201057e19683b50675048e149837d0686172c2e3858b0f5a1c5c306815d02b612540dc81010245037619080dc827723dc33c407587be1022001c0030d5d005e1c683eb07c216bc32f400383021af428286c9002e000c03a86b906ca0e041b486770d7e087c09d86cb07d616bc3ca413b83021af428286c900ea000c1b486bf06ca005c35c813b0d8e0c84206804f07ca184a09dc50502e1035611f87b28177101c20683ef050901d61bc800280e30c84027401786fa000e35785090d860874001809903561ac42ac854f0aae1b2c3638017057e1acc0f1852900ea028c33b807102f202ea03ac7a304fd01c636586c3000602640d586b10a2a190413f827d02f2093432f86b9123a0f04193840b0e320e3c23e86bf09da0cac187858100ea187a001c5590006070a00bc21d0785000e44580d50d7e0cac0018017041a09f413f8263046a093431286b2802f035435f833503561ac428a80710cee005c29187b70c2e0ebc16188570425005e33b8531088e04ec19084610896005a09dc6bf03561ac435c82b30cf604ea038c0d50a6206ac3588515044609f432f832701620e6435c82b300e2148c2e484470277117409d40d58d8206ac35881f701aa0834107827d0cee197c1c783270161035635c81ab0d62145403885230b92111c03d88e511a619ca038c6b9000606ac35885150c321eac49980178d86142435740038aae01c424086c30d8e005c33b846701aa000c44540d58d8e01c424086c308ce11f423280d480e3153c03840bb88b21ae2038c5590d9602ec038815f0a6a206a0afc6b50d9602ec03883b303b20b5c00b867702be07b435941f3843e1e2a0f6c2231085057e05d80170cee11f40f6815f0d5d07b60d586b103c61b1c28a8321099a112c20785230c2e07dc3dd832b0d7d057e20c86b9123a11642b4834302b20f04188869081771b1c00b867708fa06ac358820d0d5e0afc2b3827d0d66197c0f18529064e1ec427680b10d862474187838f0ada1afa038c7ab0c32170436380170cee06ac35885150a4614cc357821f04fe08fc35981e300e21eec19586bf071e0fac0fb804f0dea02ea038c41b0a121b0a00bc47d03561ac428a820f00e2005c1d987ab0c3219442a785590aae111c36581f30d8d01c623e846f08fe01c4147854f0d96156436381ab0d62083c28a815f0f561864328844703e5057e3f283430d7e0ebc0f640178a9e1b2c0e182010d6a0b5423e84d905ae005c1878464802f06ac3588515041e1b8c29186190f56106400b846b123a0d0c35783c1043a093413f4017881e06ac3588515041e148c31085b30c321fc431185710c2e17cc16185930b56139c27684bd062610cc218817704060a4c38b82c1002e057a101c1ab0d62083c35c82ad06420fe43db420183561ac4107847d0a2a12340ec86c70f561864328854f0ab2111c36581f383e61a7435c41f3888e1b1c0d586b1041e1454221846480e31204361847f0d8e11f4357807110cd07b61f584090c7a0c9c18d83f30ce507661de82ee8387155c36341ab906a1abc13486cb0a9e2554364418f861e13aa05cc18505d202e20c6c175114e06120c4c3210809060628586ae82e31544364416d80ba016c0b2c1e30661052e1ad866282570c9443c40d786d6124c47340d3842e061417484d70173085c4188662816b0f9c1e484088163014404680fb042a04b420640ad8a9e1b9a03cc729074200e618488c8805b040c07f842e804f089427b822a804b140c3b9400d8302086c01683a9004a01e406b80d300720034013802b0255009e03c821b01f50036016821b033a003423580ad0071003610d8025001a009c01c807901ae034c07d816302ca0cd40ac88610ab20edc3c28743057a1dca01cc079005a086c05a819d004a) (q (ReplayFast.packedGroup 6 0xb9c13e825502ca05b427684e9081212f40f0842b07be150c13984390c7608242dd886882db083413e80b50046007c1e485050d121b3c29580db071e1b7428183910656029436a85010dc20acc1b283270ae601fc36681e103ba078c2c082ae82cb0fa43df411d817a083429d827e817b007c1e48505016a036c1c78517014a03a428182c90a020e7c01180bd01c1036e43b801f0792140416485050a060294153840705ba103419383ab00d607b405a8517073e008c12280db01c31b4432286e107221b3c36e86d50a560da4195829308b2148c3958619014e027c3d587f111561594495801b09060c1a06dc01f079214042828503014a0a9c20383e9081a0c9c03f82b3016a008c106827d04ca07840ee86e107221b3c36e86d50d9a14ac1b4832b03c61604382406b84a204d4070806a81b31c343b685190ded032e195829306fa10942f885ef0b32073c3f3892b0676029c04f811d037e02ce0d381a90931021e1be87ab0fe20602020c15d0af500b61c780d8803f00b421e81db005a10f400f84470ace13b4280831b0fee1164378402d803e1364229844b0942159c020401f845211bc24e80cb03da0cc411a824503ee007c14b843d0a02140c2b383d1016a008c287850507221b4432286cf0daa1b84051852b081e048c00e83af077e0c9410b83730dba02cc193827d09d210242068255097a0f7c1ac8543056e082200fc229087a08a4065833103ee08d424e850305be02d40118339071e00b41908287009e13a4264807f0c7e007c036402d83da141401b80db04321b340748505005a1b52020c5010e7900b632286d108de14c40f4850103c6096437082930386179c2f885ef0bd616842cc821502da0d14016815d02ca05c418b8040805b078c12c821502da0d14149852b038200b40b28171010e01061df82f0805b0a4c053856b024601041df802c868b0a4c29581b7092a05c401680a7008215aa0e1c293081e078c295837d0a1e1c5c0e1860d02b606dc24a82150b4a17142c7815f0b79086628286da81b7086406d847901ea227406143398452003407485050d9a02d4011849d0a0a143c298833903d21b742b3852b03c60da419585010daa1b842c0840f067b1d4429143398a0a09ba198c5030a0a1b6c24e853d0a0a225405a802310ee0a5c47b8567075e140428780cb03da0cc405185230c321eac1a186e105261b5219bc4c9129d0cc61c08877052d032e1ec80ca8653168410a41a381460e92016c227119e068c01642298a0a08a405a80230d060bac1ea831b0d4623e428082c9046a09140f686e10d9e159c27684e90daa0c3c215803b03be103c410829701f2007448083258c8a1b4428788f70d9a148c12c81e30c2e168410a81a902e10c3628183d08453192410041db895608a205ac0b50a0a076c1f3820083b70ca420486f50a9502d619281db016a0c341ea8228861b0c3420484e90a8a2082186c503064a0ca42b3830c86530c9405a850503b60f543414325864e197c2a583ef0ef10c8e1e48682861b102420683eb07390bee22585110dd508a62828682839305a40e441f986ea124c28985230c3218ac29b83af03f1089624c836302ee21d2081c5290b4a18bc11382290a6e068c08180ff044906060c0801a83630bec011409180a202440d8430b881a107c02742a787920a9a15fc55b00290a761e981ec842311ac4a440bb87260c843808613017507b60f6869f0a161a4a01cc03906a507b60f686ab0aae0844354830f03da1aac14e86ad00f613ac25d865f0ab20c9a14ec1ed0a9e1aaa05bc0b7121104e62968626807304e401c421183da1aac2a781ed0d561ab42ac8693042209c610e82c4842307b43558693061a19d4138829d04221a5410e82bf04fe1a5c11a852903c60c2a108c69304d2084413e4271841a083c1388694861b07b435585570d521a4c0f9821f0d2e09c4294869503c60c3429085090d4a09f432f836d064e11ac058869b071e1a84188c32b0b010c3634981f30d2e087c138869503c607b4355852904720a74185c3090a121a92184c6190c561fc430b85110896103c249841d0f760cdc29b4305881a10241f2839c86070e3414342f9863624e217bc037065108961828496833b08940ce41af835e11ea179c515041e1ed20dac32f013e0cf2001c897000502c60da80b085070a0c00142ef89ca000a007c1b5001d0ba60da894485b7248c00142d787ee000a16ac4af00050b3e451800285931b4c00142b19002000a031c063000501860308002835b06b4001406d836a01b20d7c1af0005071e0e38002850b128c0014253836a12e2123c1b5096d019e033800280d706d4035415382a6000a0e6c1cd000501960328002848312cc0014173836a05ca0e5c1cb000507460e88002838b06d4129419b893e000a0bfc4ad000505e60e2800282d305a4001416182c2000a0b3c1670005035e1238002813b02744154015918e1e3c00a885f057e1b9200ac2c9002a1b9204dc38f080d005628482d7002a1a2c10782cf0d521d9c16d8241043a066c28a87110f06026c3a085050f1e14a42a7879104fe091c00180d70ee20ac41c685d281370b3c35480a30702223414986190f5624cc1a1847d075e0f0436c878e802b0b6c120821d03361d9c38885050f1e14a40bc80ab016e23bc00a817f0a12026c14282c482f3) (ReplayFast.packedGroup 6 0xbf400782e7015204ec0c380d1846209fa054c2fd05ce066c06884e3015203de00781e710ed02a610682fd001e21dc13e80a9072a0f740988849015a039e0f581e500fd02a6106804f0162050c05440d183360b9c10682fd001e21dc13e84eb064e100c30a81e7022e04bc07a8141015301fc05681e4805711ac19084ea800b00140268195005603ec078838f01cd00860ab819b05ce0444187804b041a0bf4007818f064e100c2f0827f04fa185401082e503ce04ec0b9811701ee02a4068807e80430834010818300fe050444e813b03cf061c11841b1861e008c1ff84ea82af0c3c17e81570222003c17e8253041a0b1405641798bd6171410d80db81b60e42088c427041a0c3c0cb818309d60ffc1938403064209f403f814102220d7c1594157836209a2069c4eb033e0c9c02c404b81a6083417e800f112a049c13e866304ce097405c8327009605f401b8179074e0ff4110815701be0d820bec30f030a065a0bcc895041a0034069827d0cc60c9c027800f04ba012c05c812705fa00dc0ab88f1073a0f1c14e80110a16045c0cd415782ae05f40bc404b85fa012c31684670262071c08b82e9030f142c1ee41798a9e183a0abc20d114a065c233854f0c1e1b9c162815704a5034e10680d3024f070413e40d3912a05e410682fd001e061c129826501a6061409381e684cb119c132827c830f225417e800f05ce061c1ee82310159061e2a78335001e014e3e386e6809319ac00781c10cc6099c193804f074e088448c812f07ba0e540e0866304ce097419380490226013c11080530f520ea431a8037030e0a32132c66304ca0c9c01d84ea856b070410c42a5847e22da150c54f0f0909a6115811083b70a9403d821503d6079403f82a100460ad40ed82b304d10ad6152807b042a07ac0f2807f056a10f41158268856b12ac18f84e880531934014812a804b0924012853c855f0c3c276422f849208bc29e42a7875e0eec124853c854b155400742a1856a252214fc38901c60d7a09ac06302690a5625e8214850f12f4109427384a21022136c46b064201fc136805501da0a7a136c46b01da1932135c19b09d109a6187811083db06e410a41c5897a01ec20780c4822f045c0e240c3822e030a036c11700d901a608b80688227045c089410f822e043a05fc117017d04d609a81ec84c70f640f6425b87ae07b2128c3cb03d9018e03181ec826304c40f6412d825a07b2033c06703d904be09781ec8487090c0f6424984a207b2118c24903d902a605481ec845f0f6c0f64129825207b2114c53f04e500ee29f803a844314fc1fa40238a8e008a10cc54b004508562a4802284271534011420987de008a0ffc441004507ae136802283cb09ac01141db87e2008a0e1c2630045070613480228373133c01141a9898e008a03dc07b0045069e2a28022824708dc09141038472040a0d2c27503fd01e6393807883130dd415d4181847a1cfa0b8c37d126505b61ba82f282c3058417740c58a3603120b4c36b11cd0596006894081d70eec07540b58a5a02d209bc415034901c61cc807082670cb40dc40b984d202e2092c511088502de11080b6819f147c06740538732014a090c3990b5d04761bf8294802f0e1c00b410b801e0052084c3e700450416090812500ba0402076c31b0fb903ae051814902490186030816903a1020e041831881c70fac011403185a610bc2af81a903d600c2070c29306ce15b205ec13703d902ee22281dd054102d6241857c8137198c19384ec80ef0e341f2804e805f08fc1174025879a07b200bc025002e008a012c30d05b1005e1c3838506ca00941f5801707a20a9401b802f080e0f1c1e786f0805f110432a4017870a005c012c37500ea009403b80e906ea190c1c28365005e0f9c0c4884c80ef01d41c283c7005f03a43218075070a0dd428187730176213200fc3e50135003e05e801f0792140c071802f001e091430a82310756084a007c00f005f140c01780bd01c60e7405a8077064e0c2a007c0e3005e140c05a8023017a0a5c00781ed0a1e007c1e48505059214041cf80eb0cc623dc07040eb81c6140c05a8023005e003c0f6850f003e0f2428282c90a020e7c13e820d01c1038e01780b50046143c05e8297003e0f2428285030a020f941d680e3062603b447b87c106c60aa407540ed81c6085c2b940eb84360f4429186210b661b6c370889f0da9038e017801f0792140c05e830481b71b8445d86d4805f007c1e48321005e0f942d6402f805e02f414b850501b623da017c503017a0a5c03a802f01b702d405c883480eb0e04166402f8a0a140c017858305861b6c3668321003e0f2428280bd052e1b7403a855c805f141428186db01b60c8415c801f0792141428180b5004602f414b800f03da01ac07186cd005e143c06680a101d6051c20483df0aba175c2e7859f0f561c9c3f38019008e0b442ba825b03c9038e28286dc81b7141428180bd052e003c0f6806b01da1b7406686cc80d7028c36d400f816a02f400f83c90a0a140c16482dd04a214f406d832108120eac0358133026a09ec007889510fd036e00f83c904a202f428182c905ba02d4182832700d609ec1d5810b020a0424331821304e6038c17b8362817b0edc0f680bd023a007c1e480b50046141410686890d9e14ac06d838f0dba140c1c8851706ca))) (q (q (ReplayFast.packedGroup 6 0x6a005c4930526002c45a4169835200e20b1c1a907fe09aa0abc2970d1905461878054829b070c0a2c24304f504c60e0821704f104b610b81268253001c0d981c881db07dc43b40d98792007a069c24910ed019e16781cb03a206b4096812900c6019c03f827b10e60b9201dc6e1091200ec09840af81a6103201dc54f00761a1c2ac80ae8163087c06840af843e1ee406882c7043e039c0f58327109202c41c7816500da0c0417f84e900e7069c204403b843a00ea038c40900e213a201dc1310ab200ec187854f00ab01ec275832700a500ee0a2855904fe08c411f80d7046a01cc015846b0ace02bc23b815102c601540cb81df04fa00ec07340738e1a078c107851503ea1cf400b892d006e049430b859b058601cc3b180ed0eda03640668755055609541aa86bb023b0f7c14340ed8a9e075a039c20f0e7a049430c862b0f56185c2cd8037002e1c340f185150a5214c4392866105420f040518073023a023c0d1853703b21db424280e3044902be38685290a620c84015846b0ace11dc23e80a905d21fdc07680af0ec60a840b481b90eda0c0c13640af872602bc1a541458dee153c09341318aae1e0a097c6cd0cf204ec06689428237095407381c303820c9c36786cd081210340f180e3034e0e5436e84eb0cf2111c0b640f5815a15540078553002903860e0821480a7039c02940dd8aae0052062c499020214bc46740a9808612d203bc0e30431014e03d82148093010c0078877001a088c13e8049110e119c193840309ce0514073861503c208a40a080f5025e141c06e842905ae05bc08b4049818a003c02185670e8601241be80528093012400787850bea03842d8859d0086159c3a18459001a1bf428a822304fa21dc37382c703e6142c05487130ed201dc0f18293062603de2b081a48093003c3c285f501c2010c2b382230091038600780430ace1d0c201838f09d20abc3b984bd055604fa062c00f0f0a010c2b38743075e1eac0628365072a0e3c3b4811b0ee5031600787850446010c2b380e10093012405480c481c3088c13e80e1028605041af40e1801a088c13e80430ace01dc1ff832700fe0784273830f006e0d7203bc27d0086013c27480e303c201fc11480b10415012613e800f01a60c6c03b80490df9034e021804f09d20e9c11081a680ef010c13e832700fe078427380e7001e1854389852b03c607743b982b304fe0ebc233870500ee031616386e680ef1e143a183710a261cbc33686e70a1608c43b4831100ed02a6111827d001e003437e88770086159c3a1814303d609840a0804f0e2603d444e831b03c614ac04c812f022e03dc28580ab05c61da41af810701c21dca03ec0430acd01de22c837d010e1f52038c54f0041010e010800f0a9e02a43734021808600bc03e83a700e209441e3800f022201ec1908021056a01dc027836507221b9c288847d075e1b743668679019a028c06084b108961704370859b05860a24420823d085a12440fe407d8086044423b8182808700ac017c043030e00ba021c0d3005e126c17e800f02221b9c02182770721010e03d81b9022212f401786d509360a2401082fd08fa1a0c2e486190c560df419a83af04a208f403e8537013201ac2798679018a1b74111802c805f010c01781110dc100be021802f0ec61cf4098837d004200e43b685130a46185c16181b112360f7c0114131925a06c2021c043125a04c2021c04301521b52021c02f00860d941b8837d0ebe038c02784e1064e039c1094043804211f41d780430a4618640a682930721053623e83af0af20e42021c4ef09e20e4414988b88073038c011402f853a0f1c01082fd08fa0ebc017819b05aa1fdc11580090026004437881d70502179422c851306e2148c30b861905861fc431580430a6e13cc27a85250a4e107401c813180f606c2021c23b0d060a9432c402f853a003c01082fd08fa0ebc1298477005e1e1439e823d036200dc0eb876d0c3e1864315853709ea14a41ab844f07be070c109402f801e0bf4129847708de0a74010847d075e053411e8043036200dc288892d03ae1b7401781710e1204c4294879e80870a7400782fd04a611bc23b814d0362144c1a6823d001e0bf41298021075e24b4021813102e2088c0ab827c8087103c237847d0c2e186416187f10c561074021853709ea14a4293844f007200bc36a40398a260dc4155829100720d5a0a6c02108fa003c26c866d0e5e1d0c0d88037081e14440eb877306e2113430f82ab018a0bec0a6861703aa130c0ae82c30c0a16542af817b0666169a0ebc0e303ad00be0e1802e831f070c10c41878152126c0c1c2fd0d0505ce0f1816c82e30b1c17e80f7001e142417441678d1a1e143a18523014618643d581708153142c17e800f043a03441ee82e7015104c632185228223087417e8477001e02a2025c111032d0086010820d001e0bf423b804b015304c4162404b804211dc26f804b041a003c09d827d015202b403d40a983c200ec0ce805101cd008602580210276003c17e80a9041a09f4373868304a2153c0abc877001e070c0738117064e071c4244021801e0bf40548021058e04c62848252822305bc129816681a70e9c011402181520084025820d05fa00ac007827d058a094c233816f11c6034c0ee8007031503ee1e384d3041e182a054c04b041a) (ReplayFast.packedGroup 6 0xc541784013837e046411640118aea177402383e3010a0fea005c14101e10026405819c800b156c001c0030a06000c0088127000a00ec13e800f002a09fc0fb848b048a0924125825501ce1cb400488f701c61b4432283910036060436a40058006140c008827d0006004414b800d04fe092412581eb03ca002c06c80e3071e21c401680390842030c3418007000a062c0ff400b8076000c008800f00160e4413f824b01ce07ac12a8297001a1cb435382490d9e0054101848b02e21b7436a814b0026005c0148023063a07fc34183ad021e025404984dc802f00ec1c8848b0c8a1b540bd85cf001a02441b286cd03c61b4402883df0802033c252808d018e059426e806d01320bac0bc867d103a16940ad815d08220312009c00d0122100c1fe80288023000c2818003002209d403b8245007609243278223052e085c10e800f041a01ac004800b0e5a01d429186170c321b3436e839105861eac0f18257019a0cac00984a48023004413d4013827201e2008c21d0006004c1118297042e003c01d82550386005c29e800901c600e420484770021002600480210d9d005e07380810386095410e80030a06088c14b8217001e0054106803b075e098c1e483d50c9e01ac01e80e30072002439680170a461ccc30b86190da2191434183910b3617cc3d587f108de07fc0d187390682103c25f842e807b0024010c6cd02e61b72009c00304460a5c10b821d041a003c01d81f70a06004c07180770386039c0f280210a7a101c204847d050a0d941c6808911fe04a401e806b0e5a148c30c87ab0fe2036a01ec1350e4202f2010c01300ee039c0f581c304aa038c0fb850304460a5c10b821d041a098c1e483d50c9e02fc089853900c2002439681890a461ccc30b81e30b3607ec063868306c6025c0b0828c802707dc13d81f70a06088c14b8217043a070c0f580e701ca00f432780bf00aa008411181f70a0608740e180e7007a02fc10b81eb01ca0f240898013050a018404b816105c9015607381eb038609540fb8109034e044c02a853d04820a14141800902e623aa02ac1f70a72025c0308013035e0b9201ec263022a008620382ad0811004e1ea832280230bd4123400b82de00ea001c12d0006002c13e4003801600ec00186fd0a2a09540e180e70e2609fc0f180090022004c06b802101c600f4346820f002e148c30b86190b361eac0fd80c701920a7c3b481a30302013e346876901461cbc336803b0e86059c020881e807b035c37e85150e5e19b401d8051071e04840d284070a161d0c2ce83af010e1da2010c0e704fe035c008823503d6002437e81c30e26078c12a85150ee605b40ab805102e202440cb87430ed20084014831d007a0c9c00a403d8ee61cbc336848b0296008c0ff86b7073e032c0ac81950872067a014c8490812059417f806c80431dcc3b4832b06ca035c0f5800901ce19b41ef81a7080206c42748015091605ec2e78351018e07c426e401380061b9a008c0d10dcd002e001821d0dcd002622a80550029000e096800904fa00ec2ab801500120044249821d041a000c0a8840f0a22015413d800b046a045c29186170c321fc431586d10d9e1b3420e852903c61e3429b830905da0e8c1e28215097a02d2008c00b00ee083410e80110426013c2b3832100421022008c1510a2200ec02a821d044609ec1ef801103061b5436e82ab025d00461048151007a0874106803b00fe0c9c0088013009e0e4c014404f80761b540e286dc802713a427581c70cc90046193810902a200f4106840d10c6010c0b184e909da064c046806511d60714378400b8446087407c400384fa035411180f9028a03541118003041a054402a82190cf21b3428885230c2e0b0c11e83df01c61b7406684a5025e0d441c882ab09ea07e436a40098076070c0e080e7023600240088493047a155c00a815100aa0c9c0388511081e013c20484bd03520d941d780a90ace113c29485370c5218bc2f985eb0c3610cc40b852302ea0564106819504fe014408b8013021a002c33f820f0ddd004e1e780fa8023002408d80e703d607040e18255007603740a88055064e1444027840906ca010c2b384ed006e0044162834700260e3c09d86cd0a46185c2cd86cf03c60b840fd40138336065c286401180860954106821d04ea193c0c885230a5208ec0e586170342168411381e30d99002608d80e7038600ec0578557002a01541938071009e102413981a906ca0ebc12d80a9053a002430e8659002600442b38529047222d423940af8236039c0f581e50386093403180af01ba0c9c0b484090086054a057c24d10ee018c06e8327025602bc204829d0739046e07381eb0386038c0d3818704fe046c0d681170aae0054193802b09d202bc0d8850b073906c64248165060201b20d6c0e7030e09fc0d3810901ae155c00a8327051609ac341419b81ba0e7419380ae832f0e54048411b81ce061c06881a70aae005419384e90042046c286418781c6069c07381eb043a088c2ab8015064e00ac27480af073a008408d411580c604d408a80bc830706e401540918446024202ac447089601520c0c38d0b5d005e1b285af002d05ee1b3829306561eac3f8879702be24ac28e417180ae0e64460833e82df115400a414b86fa1142005c3c1047a060427a800a8037052c30c87ab0fe2)) (q (ReplayFast.packedGroup 6 0xe2ab80048003000c0738327000213ac0178072800b004c00a801701ea144400186d501f219e4229800d004e04b409d86cd024a185c31186210c3615c42d98007000a003c36e82ab019a18c409786bb04aa0472007c01300061b5432286d1006e075c07180770db601ac0c782550782003c36781e302050016009812d0d9a000c36a8453000a004436e82ab019a05cc35d825505290046071807702d2039c341832704e5001e00b80070021003e0a38044800f004c007800d003e008c01284e7004e0a3c1898327058200fc00d8199042e05540ef818b039a001c034401780161fba008c24d001a00440018025002a003400e40118026000c126800f003e00940e880110396018c0aa80590331000e00580090dce000c06e85670642010c00c801708121a0c05681088027002c0048012803b003c00e4013815a1b9c009815101b9004e00980038ab2000a00ec01d0ffa0742006c00d0029000e00187488003221c000402785f20002012c16b0001008e16d80008043000c244401f85ae000200ec2070001006e15880008033126c0004017894e0002008c2a30001003e1448000801b119c000400b8a020002004c509000100160a686ce80071064000c003000a09c4004800102161b9a002c0050003154c00040058012005400287c700060014000821d0f16003c06887e90e26002c0748335001a0c3c00880170dfa135c0c284c50b8605f404d804b006a010c11980df0739005e01d874305261164051838101d20004287820f0ca215a40b38617036e0ca2008c21d0f160c840158567099609f408884450812050c114400d8006001410e80d10016028c1c0800f0f161c4c3f4872f0cda00ec207844b001a1bf40088743003a19bc01d82930896103c040832704fa095400c841d002e120c1ef843b02450066000803b0bce17bc2d081cf00de13f447e40178076112c20780010a56143c20e87f908fa1254241815b036e13a408084bd049e009a008c21d017209f2006c03b0896103c1c08335000214ac074800f0a1e083c0f182590ca205b430b87730c66023c3dd832d009e0c84015807d071a12f43238404801700143e38003000a055c000800f03e61c4c295821f0a1e00ec43b8049001a08c4052882100220c3c0838017056602ec1148141027a1bb4005804d012e183a00bc38f003e101c05b83ed0c1e044c05587e28023003c02480a50e860df422c81f30e26003437e81e3081e00443b9832b0b020cf2008c049014a003c3a1829306fa11640f98713001a1bf40f1882110ee0e3c00f840d0466101c18983270d6e0fb403f80110c1a11f419b40118bce17bc2cd85b301ed00262a78000800b000400186e5001e02b2001c5550003000c2ac800504e2000428186e680031b9c004801b0db600140fb8131000600ec009813b0e5a0eec422840f0896148c30b86230c3218842cd85f30ae21eac2f180330f4206d433c86cd00d6052406080ef11ea0dec05087db0e3a006427e8011002e000410a81771141006e00280ec80130024373401784aa03cc073401383b60afa004c003000a156c126801502fe0b24009814d0012054c03180e704f50026126827f00ce06a4444400580060afc002821d001201ec18784eb00a6022c13f81ef033d001600187ef0012076c0028014801300ec01080170012000c2ac80230dfa006c012871280470874093401b805224342ac872f0cda1f1c1078511070a112c29186170b361ce431085e30c321eac311858b0ae208dc1dd80a301d6008c1a1805d05f6056c00d4029843a0342012c1c301a90086282801780061fbc0048679002e23dc1068126802f00ec00180090cf2144422589470c2e17cc00b81c1042e038425e818d0409005e0018511001200ec00b86790896251c311858b029203e4366802108fa009436781c3048a0af4281853d01fa0e4403583af023e06ec49740258a22112c4a386210bc618643d586230ae2185c2cd86d10e7209bc011c149077623d412f80a30fbe068c077829b03a60042010c03b0006002400b86cd0a2219e422589470c42178c30c87f10f56188c2b8814901f21b44322881702b60574281839100d60eec47a825f036a1c7407780a10002004200dc2370c321eac311858b0c2e168430d8149077603ac05182990346041440d805b026e00c200bc24901f219e444a813b057e005c0a6801b0d9d005e28183910a22112c29186190f561b44322847d054e005c34c846b0daa1fec14981330081006e12485030722144422585230c321fc444a86cd0da219142078817083a18340ad815d051e0a6436a846b002e08041cf801b042a0844073401b8a22112c29186230ae2185c2f9840f097a138409f80b505521264165803f0139005e117802509ce06a4341401383ca07b2004c00d0076006c00b8009000602c40f9879b0ab219b439786fd0e26004c3e3401b8a0a005e00187ef0a6200ec00480e90006034c36a86450da207a400686cd04de004e0f1823707061444225840f07760a4c04380170bea16c400984950906048c04f80a700821264059871702ee053c2f840098006015c111800d057e11ac004827c802f0cb40af852f09fd004e14983bb081e183445c85e70be217bc2f584f5065a0cbc2d08599039e0ddc0538017016608b41138013023203fc0d5815b037a020c018401780be) (ReplayFast.packedGroup 0 0x48021002e000c07a8557001a088c00a800104f9000e001800b0dcd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2435538 : (runProg 6 (evenMask 217) (s2435538,get4 s2435538 0) p2435538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h26 h58 h60 h64 h80 h84 h88 h96 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2435538 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1384,Z2466,Z3805⟩,⟨Z334,Z1659,Z2758,Z3951⟩,⟨Z605,(R u101 Z1941 101),(R u122 (R u121 Z2977 121) 122),Z4052⟩,⟨(R u84 Z948 84),(R u60 Z2239 60),Z3401,Z4153⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1434 84),(R Z2565 u58 58),Z3863⟩,⟨Z451,Z1754,Z2784,Z3972⟩,⟨Z675,Z2054,(R u64 (R u60 Z3071 60) 64),Z4088⟩,⟨Z1023,(R u37 Z2278 37),Z3589,Z1023⟩⟩,⟨⟨Z154,(R u96 Z1528 96),(R Z2643 u113 113),Z3901⟩,⟨Z490,Z1844,Z2819,Z4010⟩,⟨(R u71 Z748 71),(R Z2142 u58 58),(R u64 Z3219 64),Z4110⟩,⟨Z1102,Z2348,Z3707,Z1102⟩⟩,⟨⟨Z285,(R u96 Z1582 96),Z2679,Z3927⟩,⟨Z538,(R u101 Z1896 101),Z2888,(R Z4028 u26 26)⟩,⟨(R u84 Z891 84),(R (R Z2220 u105 105) u123 123),Z3322,Z4133⟩,⟨(R u71 Z1175 71),Z2406,Z3756,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1391 u89 89) u123 123),(R (R Z2485 u80 80) u128 128),Z3824⟩,⟨(R u71 Z364 71),(R u37 (R u1 Z1678 1) 37),Z2765,Z3955⟩,⟨Z632,(R u37 (R u7 Z1974 7) 37),(R u122 (R u121 Z2981 121) 122),Z4057⟩,⟨Z961,Z2250,Z3454,Z4158⟩⟩,⟨⟨(R u65 Z68 65),Z1470,(R Z2590 u113 113),Z3873⟩,⟨Z467,Z1765,Z2792,Z3976⟩,⟨Z687,Z2061,(R u57 Z3112 57),Z4094⟩,⟨Z1032,(R u101 Z2311 101),Z3620,Z1032⟩⟩,⟨⟨Z178,(R u96 Z1538 96),Z2648,Z3906⟩,⟨Z496,Z1866,Z2836,Z4015⟩,⟨Z771,Z2161,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4115⟩,⟨(R Z1123 u88 88),Z2358,Z3713,(R Z1123 u88 88)⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1586 96),(R u84 Z2689 84),Z3931⟩,⟨Z546,(R u101 (R Z1904 u69 69) 101),(R (R Z2909 u88 88) u128 128),(R Z4033 u26 26)⟩,⟨(R u84 Z902 84),(R u60 Z2226 60),Z3331,Z4138⟩,⟨(R u57 Z1253 57),Z2412,Z3776,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1421 96),(R u57 Z2493 57),Z3837⟩,⟨(R u65 Z415 65),Z1724,Z2770,Z3961⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60),Z4061⟩,⟨(R u84 Z1011 84),Z2258,Z3486,Z4164⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1496 u89 89) u125 125),Z2615,Z3877⟩,⟨Z477,Z1799,Z2796,Z4000⟩,⟨Z698,(R u57 Z2076 57),Z3158,Z4100⟩,⟨(R Z1072 u69 69),Z2330,Z3653,(R Z1072 u69 69)⟩⟩,⟨⟨(R u84 Z184 84),(R u96 Z1542 96),Z2653,Z3916⟩,⟨Z520,(R u37 Z1873 37),Z2843,(R Z4020 u26 26)⟩,⟨(R u65 Z840 65),Z2193,(R u64 Z3266 64),Z4122⟩,⟨(R Z1128 u88 88),Z2367,Z3719,(R Z1128 u88 88)⟩⟩,⟨⟨(R u7 Z315 7),Z1598,(R u37 Z2703 37),Z3937⟩,⟨(R Z593 u80 80),Z1931,(R u57 Z2921 57),Z4040⟩,⟨(R u84 Z906 84),(R u60 Z2231 60),Z3339,Z4143⟩,⟨(R u122 Z1333 122),Z2420,Z3783,(R u122 Z1333 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1426 96),Z2541,Z3859⟩,⟨Z440,Z1729,Z2776,Z3967⟩,⟨Z657,Z2029,(R u57 Z3012 57),Z4083⟩,⟨(R (R u84 Z1019 84) u88 88),Z2267,Z3534,(R (R u84 Z1019 84) u88 88)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1509,Z2627,Z3883⟩,⟨Z481,Z1818,Z2804,Z4005⟩,⟨(R u7 Z723 7),Z2126,(R u122 Z3201 122),Z4106⟩,⟨Z1095,Z2341,Z3666,Z1095⟩⟩,⟨⟨Z189,Z1566,(R u60 Z2661 60),Z3922⟩,⟨Z526,(R u101 Z1889 101),Z2859,(R Z4024 u26 26)⟩,⟨Z864,Z2203,(R u64 (R u60 Z3276 60) 64),Z4129⟩,⟨(R u71 Z1167 71),Z2371,Z3733,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u101 Z2736 101),(R Z3942 u26 26)⟩,⟨(R Z597 u80 80),(R u101 Z1937 101),(R u57 Z2926 57),Z4045⟩,⟨Z935,(R u60 Z2235 60),Z3384,Z4148⟩,⟨Z1363,Z2439,Z3789,Z1363⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1388 u89 89),Z2472,Z3816⟩,⟨(R u7 Z340 7),(R u37 (R u1 Z1666 1) 37),Z2760,Z3952⟩,⟨Z609,(R u37 (R u7 Z1962 7) 37),(R u122 (R u121 Z2978 121) 122),Z4053⟩,⟨(R u84 Z950 84),(R u60 Z2240 60),Z3432,Z4154⟩⟩,⟨⟨(R u65 Z65 65),(R u96 (R u84 Z1437 84) 96),(R Z2566 u58 58),Z3864⟩,⟨Z453,Z1758,Z2788,Z3973⟩,⟨Z677,Z2055,(R u60 (R Z3076 u58 58) 60),Z4090⟩,⟨Z1025,(R u37 Z2281 37),Z3591,Z1025⟩⟩,⟨⟨Z156,(R u96 Z1529 96),(R (R Z2644 u113 113) u123 123),Z3902⟩,⟨Z491,Z1849,Z2830,Z4011⟩,⟨(R u71 Z751 71),(R Z2143 u58 58),Z3237,Z4112⟩,⟨Z1119,Z2349,Z3708,Z1119⟩⟩,⟨⟨Z287,(R u96 Z1583 96),(R u84 Z2680 84),Z3928⟩,⟨Z540,(R u101 Z1898 101),Z2897,(R Z4029 u26 26)⟩,⟨(R u84 Z892 84),(R (R Z2222 u105 105) u123 123),Z3324,Z4134⟩,⟨(R u57 Z1248 57),Z2408,Z3762,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1392 u123 123),(R (R Z2486 u80 80) u128 128),Z3830⟩,⟨(R u71 Z367 71),(R u101 (R u65 Z1692 65) 101),Z2766,Z3956⟩,⟨Z635,(R u101 (R u71 Z1988 71) 101),(R u122 (R u121 Z2982 121) 122),Z4058⟩,⟨Z969,Z2253,Z3458,Z4160⟩⟩,⟨⟨(R u65 Z69 65),Z1471,Z2594,Z3874⟩,⟨Z469,Z1773,Z2793,Z3978⟩,⟨Z695,(R u57 Z2067 57),(R u57 Z3118 57),Z4095⟩,⟨(R Z1046 u5 5),(R u101 Z2317 101),Z3645,(R Z1046 u5 5)⟩⟩,⟨⟨(R u84 Z179 84),(R u96 Z1539 96),(R u60 Z2649 60),Z3908⟩,⟨Z499,Z1867,Z2837,Z4016⟩,⟨(R Z783 u32 32),(R Z2165 u105 105),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4116⟩,⟨(R Z1124 u88 88),Z2359,Z3715,(R Z1124 u88 88)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1588 96),(R u84 Z2692 84),Z3932⟩,⟨Z569,Z1905,(R (R Z2910 u88 88) u128 128),Z4034⟩,⟨(R u84 Z903 84),Z2227,Z3336,Z4139⟩,⟨(R u57 Z1254 57),Z2414,Z3778,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1422 84),(R u57 Z2497 57),Z3840⟩,⟨(R u65 Z418 65),Z1726,Z2771,(R Z3962 u26 26)⟩,⟨(R Z649 u69 69),Z2011,(R u60 (R u57 Z3002 57) 60),Z4063⟩,⟨(R u84 Z1016 84),Z2260,Z3491,Z4167⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1498 u89 89) u125 125),Z2616,Z3880⟩,⟨Z478,Z1813,Z2799,Z4001⟩,⟨(R Z701 u80 80),(R u57 Z2080 57),(R u64 Z3160 64),Z4102⟩,⟨(R Z1075 u69 69),Z2335,Z3658,(R Z1075 u69 69)⟩⟩,⟨⟨Z185,Z1551,(R u60 Z2655 60),Z3919⟩,⟨Z522,(R u37 Z1879 37),Z2850,(R Z4021 u26 26)⟩,⟨(R u65 Z843 65),Z2194,(R u64 (R u60 Z3269 60) 64),Z4124⟩,⟨(R u7 Z1146 7),Z2368,Z3721,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z316 7),Z1605,(R u37 Z2712 37),Z3938⟩,⟨(R Z594 u80 80),(R u101 Z1933 101),(R u57 Z2923 57),Z4041⟩,⟨Z915,Z2232,Z3351,Z4145⟩,⟨(R Z1335 u89 89),Z2424,Z3784,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z1428 84),Z2542,Z3860⟩,⟨Z441,Z1732,Z2780,Z3968⟩,⟨Z659,Z2051,(R u57 Z3013 57),Z4085⟩,⟨(R u84 Z1020 84),(R Z2270 u124 124),Z3572,(R u84 Z1020 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1510,Z2639,Z3885⟩,⟨Z482,Z1839,Z2805,Z4007⟩,⟨(R u71 Z742 71),(R Z2138 u58 58),(R u122 Z3202 122),Z4107⟩,⟨Z1096,Z2342,Z3668,Z1096⟩⟩,⟨⟨Z261,Z1571,(R u60 Z2664 60),Z3923⟩,⟨Z529,(R u101 Z1890 101),Z2862,(R Z4025 u26 26)⟩,⟨Z871,Z2214,(R u64 (R u60 Z3281 60) 64),Z4130⟩,⟨(R u71 Z1169 71),Z2375,Z3746,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z327 71),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R Z2748 u113 113) u125 125),Z3944⟩,⟨(R Z598 u80 80),(R u101 Z1938 101),(R u57 Z2927 57),Z4046⟩,⟨(R Z938 u20 20),Z2236,Z3385,Z4149⟩,⟨Z1364,Z2457,Z3791,Z1364⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1389 u89 89) u123 123),(R Z2482 u128 128),Z3821⟩,⟨(R u7 Z341 7),(R u37 (R u1 Z1672 1) 37),Z2762,Z3953⟩,⟨Z629,(R u37 (R u7 Z1971 7) 37),(R u122 (R u121 Z2979 121) 122),Z4055⟩,⟨(R u84 Z952 84),(R u60 Z2242 60),Z3433,Z4156⟩⟩,⟨⟨(R u65 Z66 65),Z1468,(R Z2567 u58 58),Z3866⟩,⟨Z455,Z1760,Z2790,Z3974⟩,⟨Z678,Z2056,(R u57 Z3110 57),Z4091⟩,⟨Z1027,Z2299,Z3593,Z1027⟩⟩,⟨⟨Z159,(R u96 Z1530 96),(R (R Z2646 u113 113) u123 123),(R Z3903 u26 26)⟩,⟨Z492,Z1856,Z2833,Z4012⟩,⟨Z759,Z2154,Z3257,Z4113⟩,⟨Z1120,Z2351,Z3710,Z1120⟩⟩,⟨⟨Z289,(R u96 Z1584 96),(R u84 Z2683 84),Z3929⟩,⟨Z544,(R u101 Z1899 101),(R Z2906 u128 128),(R Z4030 u26 26)⟩,⟨(R u84 Z894 84),Z2223,Z3327,Z4135⟩,⟨(R u57 Z1250 57),Z2409,Z3763,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1394,(R (R Z2487 u80 80) u128 128),Z3833⟩,⟨(R (R Z386 u80 80) u88 88),(R u101 (R u65 Z1698 65) 101),Z2767,Z3958⟩,⟨Z644,(R u101 (R u71 Z1997 71) 101),(R (R u122 Z2998 122) u124 124),Z4059⟩,⟨(R u84 Z999 84),Z2254,Z3469,Z4161⟩⟩,⟨⟨(R u65 Z71 65),Z1472,Z2604,Z3875⟩,⟨Z470,Z1787,Z2794,Z3979⟩,⟨Z696,(R u57 Z2070 57),(R u57 Z3123 57),Z4096⟩,⟨Z1053,(R (R Z2325 u105 105) u125 125),Z3647,Z1053⟩⟩,⟨⟨(R u84 Z181 84),(R u96 Z1540 96),Z2650,Z3913⟩,⟨Z503,Z1869,Z2839,(R Z4017 u26 26)⟩,⟨(R u1 Z814 1),Z2170,(R (R Z3262 u123 123) u128 128),Z4120⟩,⟨(R Z1125 u88 88),Z2365,Z3716,(R Z1125 u88 88)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1589 96),(R Z2694 u124 124),Z3935⟩,⟨Z570,(R u37 Z1910 37),(R (R Z2911 u88 88) u128 128),Z4037⟩,⟨(R u84 Z904 84),(R u60 Z2229 60),Z3337,Z4141⟩,⟨Z1331,Z2415,Z3780,Z1331⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1423,(R u57 Z2499 57),Z3854⟩,⟨(R u65 Z424 65),Z1727,Z2772,Z3963⟩,⟨(R Z651 u69 69),Z2022,(R u60 (R u57 Z3003 57) 60),Z4064⟩,⟨(R (R u84 Z1017 84) u88 88),Z2262,Z3501,(R (R u84 Z1017 84) u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1500,Z2618,Z3881⟩,⟨Z479,Z1814,Z2801,Z4003⟩,⟨(R Z702 u80 80),Z2117,Z3166,Z4103⟩,⟨Z1076,Z2336,Z3663,Z1076⟩⟩,⟨⟨(R u84 Z186 84),Z1553,(R u60 Z2658 60),Z3920⟩,⟨Z523,(R u37 Z1880 37),Z2856,(R Z4022 u26 26)⟩,⟨(R u65 Z849 65),Z2195,(R u64 (R u60 Z3270 60) 64),Z4125⟩,⟨(R u7 Z1148 7),Z2369,Z3722,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1633 96),Z2722,Z3939⟩,⟨(R Z595 u80 80),(R u101 Z1934 101),(R u57 Z2924 57),Z4043⟩,⟨Z917,(R u60 Z2233 60),Z3352,Z4146⟩,⟨Z1341,Z2434,Z3786,Z1341⟩⟩⟩,⟨⟨⟨Z61,(R u96 (R u84 Z1431 84) 96),(R Z2562 u58 58),Z3861⟩,⟨Z444,Z1750,Z2781,Z3970⟩,⟨Z670,Z2052,(R u57 Z3014 57),Z4086⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z2273 u124 124),Z3574,(R (R u84 Z1021 84) u88 88)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1520,(R (R Z2641 u113 113) u123 123),Z3896⟩,⟨Z486,Z1842,Z2806,Z4008⟩,⟨(R u71 Z745 71),(R Z2140 u58 58),(R (R Z3208 u125 125) u128 128),Z4108⟩,⟨Z1100,Z2346,Z3670,Z1100⟩⟩,⟨⟨Z264,(R u96 Z1580 96),Z2674,Z3924⟩,⟨Z531,(R u101 Z1891 101),(R u64 Z2867 64),(R Z4026 u26 26)⟩,⟨Z883,(R (R Z2217 u105 105) u123 123),Z3319,Z4131⟩,⟨(R u71 Z1172 71),Z2380,Z3752,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z2753,Z3947⟩,⟨Z599,(R u101 Z1939 101),(R u57 Z2928 57),Z4048⟩,⟨(R u84 Z945 84),(R u60 Z2237 60),Z3388,Z4151⟩,⟨Z1365,Z2462,Z3792,Z1365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1390 u89 89) u123 123),(R (R Z2484 u80 80) u128 128),Z3823⟩,⟨(R u7 Z344 7),(R u37 (R u1 Z1677 1) 37),Z2764,Z3954⟩,⟨Z631,(R u37 (R u7 Z1973 7) 37),(R u122 (R u121 Z2980 121) 122),Z4056⟩,⟨Z958,(R u60 Z2243 60),Z3439,Z4157⟩⟩,⟨⟨(R u65 Z67 65),Z1469,(R u122 Z2585 122),Z3868⟩,⟨Z458,Z1763,Z2791,Z3975⟩,⟨Z683,Z2057,(R u57 Z3111 57),Z4092⟩,⟨Z1028,(R u101 Z2304 101),Z3596,Z1028⟩⟩,⟨⟨(R Z164 u20 20),(R u96 Z1537 96),Z2647,(R Z3904 u26 26)⟩,⟨Z493,Z1865,Z2834,Z4013⟩,⟨Z769,(R u122 Z2155 122),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4114⟩,⟨Z1122,Z2356,Z3712,Z1122⟩⟩,⟨⟨Z290,(R u96 Z1585 96),(R u84 Z2686 84),Z3930⟩,⟨Z545,(R u101 Z1901 101),(R (R Z2907 u88 88) u128 128),(R Z4032 u26 26)⟩,⟨(R u84 Z901 84),Z2225,Z3328,Z4136⟩,⟨(R u57 Z1251 57),Z2411,Z3775,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z1404 60),(R u57 Z2490 57),Z3835⟩,⟨Z410,Z1712,Z2768,Z3959⟩,⟨(R Z646 u69 69),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60),Z4060⟩,⟨(R u84 Z1000 84),Z2256,Z3479,Z4163⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1495 u89 89) u125 125),Z2610,Z3876⟩,⟨Z476,Z1788,Z2795,(R Z3999 u26 26)⟩,⟨Z697,(R u57 Z2074 57),(R u57 Z3124 57),Z4099⟩,⟨Z1056,Z2329,Z3652,Z1056⟩⟩,⟨⟨(R u84 Z183 84),(R u96 Z1541 96),(R u60 Z2652 60),Z3914⟩,⟨Z509,Z1870,Z2841,(R Z4018 u26 26)⟩,⟨Z833,Z2191,(R u64 (R u60 Z3265 60) 64),Z4121⟩,⟨(R Z1126 u88 88),Z2366,Z3718,(R Z1126 u88 88)⟩⟩,⟨⟨(R u7 Z306 7),Z1597,Z2700,Z3936⟩,⟨Z572,(R u37 Z1911 37),(R u57 Z2920 57),Z4038⟩,⟨(R u84 Z905 84),Z2230,Z3338,Z4142⟩,⟨(R u122 Z1332 122),Z2418,Z3782,(R u122 Z1332 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 (R u84 Z1425 84) 96),(R u57 Z2503 57),Z3858⟩,⟨(R (R Z436 u89 89) u105 105),Z1728,Z2773,Z3964⟩,⟨Z652,Z2024,(R u57 Z3011 57),Z4080⟩,⟨(R (R u84 Z1018 84) u88 88),Z2264,Z3519,(R (R u84 Z1018 84) u88 88)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1508,Z2619,Z3882⟩,⟨Z480,Z1817,Z2802,Z4004⟩,⟨(R Z704 u80 80),Z2122,(R Z3183 u58 58),Z4105⟩,⟨Z1083,Z2339,Z3665,Z1083⟩⟩,⟨⟨(R u84 Z187 84),Z1565,Z2659,Z3921⟩,⟨Z525,(R u37 (R Z1888 u5 5) 37),Z2858,(R Z4023 u26 26)⟩,⟨(R (R Z859 u89 89) u113 113),Z2201,(R u64 (R u60 Z3275 60) 64),Z4128⟩,⟨(R u7 Z1149 7),Z2370,Z3724,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u101 Z2729 101),Z3941⟩,⟨Z596,(R u101 Z1936 101),(R u57 Z2925 57),Z4044⟩,⟨Z932,Z2234,Z3382,Z4147⟩,⟨Z1349,Z2435,Z3787,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1432 96),(R Z2563 u58 58),Z3862⟩,⟨Z447,Z1753,Z2783,Z3971⟩,⟨Z674,Z2053,(R u57 Z3015 57),Z4087⟩,⟨(R (R u84 Z1022 84) u88 88),Z2276,Z3579,(R (R u84 Z1022 84) u88 88)⟩⟩,⟨⟨Z141,(R u96 Z1527 96),(R (R Z2642 u113 113) u123 123),Z3898⟩,⟨Z489,Z1843,Z2813,Z4009⟩,⟨(R u71 Z746 71),(R Z2141 u58 58),Z3211,Z4109⟩,⟨Z1101,Z2347,Z3674,Z1101⟩⟩,⟨⟨Z267,(R u96 Z1581 96),(R u84 Z2677 84),Z3926⟩,⟨Z535,(R u101 Z1892 101),Z2886,(R Z4027 u26 26)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z2219 u105 105) u123 123),Z3321,Z4132⟩,⟨(R u71 Z1174 71),Z2382,Z3754,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z2755,Z3948⟩,⟨Z602,(R u101 Z1940 101),(R (R u57 Z2929 57) u58 58),Z4049⟩,⟨(R u84 Z947 84),Z2238,Z3390,Z4152⟩,⟨Z1367,Z2463,Z3801,Z1367⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2435538 ok2435538)
