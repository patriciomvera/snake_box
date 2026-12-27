import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874371) (lf 155653) (lf 155653)) (lf 101167217918100) (lf 123710025212113) (lf 3408193)) (node (lf 46732801187861) (lf 69823350956091) (lf 68726792233005) (lf 3342711)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 17114833147) (lf 10201194520)) (node (lf 102266259734699) (lf 136904298930377) (lf 3211529) (lf 100067638165556))) (node (node (node (lf 1237127) (lf 131954818023496) (lf 1237127) (lf 1237127)) (lf 106115288719541) (lf 1876164) (lf 3539273)) (node (lf 100615985504407) (lf 140200686117023) (lf 62129856929839) (lf 3539325)) (node (lf 2886000675) (lf 6241787981) (lf 1139548160517701820) (lf 10469531676)) (node (lf 7449468967) (lf 68725987057755) (lf 3227927) (lf 102266795671606))) (node (node (node (lf 9887797121270329483268) (lf 131955623329876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 136902151184537) (lf 57731273269289) (lf 3490139)) (node (lf 32437539397651) (lf 9445602264933595545760) (lf 13577312605488510795824) (lf 1597447)) (node (lf 30239321546787) (lf 62128917192781) (lf 141304358904001) (lf 102265856147496)) (node (lf 62125695672361) (lf 123709890978005) (lf 3424547) (lf 13087752250))) (node (node (node (lf 11879456909) (lf 139653010145376) (lf 11879456909) (lf 11879456909)) (lf 139100906021021) (lf 1126030764565946538) (lf 3457381)) (node (lf 2080595991) (lf 125908377247941) (lf 991287) (lf 16107044871)) (node (lf 10920940892388331929636) (lf 121510599237829) (lf 3195139) (lf 100067101294636)) (node (lf 106114751733905) (lf 53332690034775) (lf 3457327) (lf 131954281152576)))) (node (node (node (node (lf 872488965) (lf 16643981379) (lf 872488965) (lf 872488965)) (lf 34638307581975) (lf 9445746397716005126304) (lf 3522881)) (node (lf 117110136316053) (lf 69823350956079) (lf 139104396091627) (lf 3449251)) (node (lf 53328528744465) (lf 119310502125705) (lf 17114816731) (lf 125354526933016)) (node (lf 59926403964965) (lf 1008925627771322520) (lf 3195149) (lf 13087703092))) (node (node (node (lf 22541666164741) (lf 14227767375) (lf 22541666164741) (lf 22541666164741)) (lf 106115288719529) (lf 7449944167) (lf 3260747)) (node (lf 18143619768341) (lf 140200551833759) (lf 140203907735787) (lf 10469212167)) (node (lf 55528088969251) (lf 7315628109) (lf 1153061709118554334) (lf 116558702215196)) (node (lf 16040468655) (lf 68725718605853) (lf 3408153) (lf 109963377180726))) (node (node (node (lf 385031) (lf 15033172054) (lf 385031) (lf 385031)) (lf 1531963) (lf 66527500738601) (lf 3211615)) (node (lf 1286173) (lf 581699) (lf 132507192107217) (lf 13422878792)) (node (lf 30239724199971) (lf 132506252353737) (lf 141304224751809) (lf 109962437656616)) (node (lf 62126769446953) (lf 139103053766813) (lf 3326247) (lf 123157785346106))) (node (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 139101174472877) (lf 62129722712109) (lf 3178861)) (node (lf 6375858207) (lf 1630279) (lf 843863) (lf 16912449543)) (node (lf 101166882300070) (lf 990910679573217428) (lf 3285391) (lf 13087637548)) (node (lf 12282405043) (lf 105785658228184424395685918) (lf 3424565) (lf 13422362691)))) (node (node (node (node (lf 4630618117) (lf 17046683715) (lf 4630618117) (lf 4630618117)) (lf 101717107957927) (lf 59930162274341) (lf 3227973)) (node (lf 17044108140563) (lf 69823216705591) (lf 132507057823917) (lf 3187075)) (node (lf 106113677910169) (lf 876635) (lf 25502392428) (lf 138548666662936)) (node (lf 11068532859376786292748) (lf 6241869851) (lf 3211535) (lf 12080300084))) (node (node (node (lf 40134926082057) (lf 15301640271) (lf 40134926082057) (lf 40134926082057)) (lf 136901614297241) (lf 15503769766) (lf 3211601)) (node (lf 1261021641035644936) (lf 1441187619047604256) (lf 140203773452463) (lf 11543085063)) (node (lf 24741763391493) (lf 663631) (lf 141304359002361) (lf 126454307012636)) (node (lf 16040452263) (lf 68725987057741) (lf 3522841) (lf 123157516910646))) (node (node (node (lf 1433735) (lf 16643981398) (lf 1433735) (lf 1433735)) (lf 172627285327898) (lf 62129453998121) (lf 3342687)) (node (lf 10477894764999764770828) (lf 1613893) (lf 1153054011731607728) (lf 14228185172)) (node (lf 819750800968704134) (lf 119860996235458) (lf 141303956250849) (lf 123156577386536)) (node (lf 132503030849709) (lf 139103322218653) (lf 3522857) (lf 13087801408))) (node (node (node (lf 46730922074131) (lf 139653412798566) (lf 46730922074131) (lf 46730922074131)) (lf 139100905971869) (lf 68727060930661) (lf 3342703)) (node (lf 12819095703) (lf 927851487757353094) (lf 2039929) (lf 85772107743256)) (node (lf 1400875) (lf 6376054855) (lf 3350935) (lf 11543429164)) (node (lf 169328347742228) (lf 1008928926708908190) (lf 3359031) (lf 14227767363)))) (node (node (node (node (lf 73735) (lf 13422477384) (lf 73735) (lf 73735)) (lf 855785096552530070) (lf 13134568226422339960868) (lf 3408201)) (node (lf 47830836387863) (lf 106115691372719) (lf 139104127590573) (lf 3416479)) (node (lf 106113677861009) (lf 1794243) (lf 141304224653501) (lf 98966515908636)) (node (lf 7449485359) (lf 14967070875) (lf 3326223) (lf 131953475846196))) (node (node (node (lf 24740957921293) (lf 14227783764) (lf 24740957921293) (lf 24740957921293)) (lf 101716973658265) (lf 57731273498697) (lf 3490133)) (node (lf 7969714099905612644488) (lf 175926222913568) (lf 62129722695729) (lf 12214255623)) (node (lf 29140078338053) (lf 1695943) (lf 141304358969585) (lf 139648446742556)) (node (lf 62125695688745) (lf 68725718556701) (lf 3522845) (lf 136351656640566))) (node (node (node (lf 1140957193) (lf 126458870415456) (lf 1140957193) (lf 1140957193)) (lf 139101174472891) (lf 1630363545496281130) (lf 3514795)) (node (lf 8117414157133615939724) (lf 55531042021381) (lf 16778936498) (lf 15033491552)) (node (lf 26940786647049) (lf 186922681532436) (lf 9482770506746634698944) (lf 136350717116456)) (node (lf 106114751766697) (lf 9298167940976811344028) (lf 3391789) (lf 12885606464))) (node (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 1564735) (lf 62129722466349) (lf 3482023)) (node (lf 35736342749209) (lf 57729796874309) (lf 17181909176) (lf 105563317338136)) (node (lf 58827831877675) (lf 136904298930389) (lf 3482023) (lf 131952938975276)) (node (lf 169328347742228) (lf 1585320401457348640) (lf 3309887) (lf 15033172035))))) (node (node (node (node (node (lf 286725) (lf 15436636262) (lf 286725) (lf 286725)) (lf 103366241173652) (lf 123710025212065) (lf 3440961)) (node (lf 46732801122309) (lf 35738356211759) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 35736342732817) (lf 12101532530700077006856) (lf 16980599003) (lf 116558433779736)) (node (lf 128654538801323) (lf 123709622395033) (lf 3227913) (lf 102266661453876))) (node (node (node (lf 1368199) (lf 136352864600136) (lf 1368199) (lf 1368199)) (lf 101717107974313) (lf 15839568068) (lf 3162443)) (node (lf 86871620378758) (lf 105015911309487) (lf 110621361578709332299202606) (lf 3383707)) (node (lf 1306066984232058915) (lf 5436448781) (lf 1153060608667254972) (lf 13087506460)) (node (lf 7449600047) (lf 53332555816989) (lf 3277079) (lf 105565330604086))) (node (node (node (lf 253969) (lf 136353669906516) (lf 253969) (lf 253969)) (lf 136901614182553) (lf 66528037642341) (lf 3178845)) (node (lf 50031738724379) (lf 9445602264933327044768) (lf 13577312605488242360368) (lf 1105987)) (node (lf 56627600613411) (lf 62128917192777) (lf 141304358772929) (lf 105564391079976)) (node (lf 35737416605713) (lf 139103322218715) (lf 3457315) (lf 109963645616186))) (node (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 106115557138605) (lf 1941613) (lf 3539301)) (node (lf 4228112411) (lf 954875284611965122) (lf 1040487) (lf 16107233392)) (node (lf 10920940888539839889416) (lf 121510599237781) (lf 3227907) (lf 102266124582956)) (node (lf 132504104607913) (lf 69825498701911) (lf 3178801) (lf 136352327729216)))) (node (node (node (node (lf 2483101701) (lf 16644595832) (lf 2483101701) (lf 2483101701)) (lf 4228309015) (lf 9445746396616225063072) (lf 3547567)) (node (lf 117110136348821) (lf 69823350956063) (lf 139104127639781) (lf 3473785)) (node (lf 53330676293657) (lf 936859236700815496) (lf 17114816699) (lf 126454038577176)) (node (lf 59926672416781) (lf 1117012018828214424) (lf 3244301) (lf 109963242962996))) (node (node (node (lf 40133852209157) (lf 14228774996) (lf 40133852209157) (lf 40133852209157)) (lf 136902151184567) (lf 15973802182) (lf 3293515)) (node (lf 18143619768329) (lf 7084410014100092207262) (lf 140203907735783) (lf 10470088732)) (node (lf 29140078338083) (lf 14832738501) (lf 1153061709118554302) (lf 10469687324)) (node (lf 11745452199) (lf 53332555767885) (lf 3424537) (lf 12214460470))) (node (node (node (lf 9961593105864873607174) (lf 15301640278) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638576050203) (lf 57731139051561) (lf 3244383)) (node (lf 51129237069845) (lf 1614019) (lf 141303419363505) (lf 1105999)) (node (lf 88859811120685952352403462) (lf 132505178546321) (lf 141304224686305) (lf 11274936360)) (node (lf 62126769446929) (lf 139103322218709) (lf 3408169) (lf 131953878499386))) (node (node (node (lf 1234000593027235859) (lf 139653278580836) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 139101174472861) (lf 68726792478821) (lf 3309933)) (node (lf 10805829783) (lf 56630687899719) (lf 843831) (lf 16912539772)) (node (lf 101166412513416) (lf 972894631594852500) (lf 3293443) (lf 109962706092076)) (node (lf 12550840499) (lf 105785658223678075989245982) (lf 3473717) (lf 13423370312)))) (node (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 105015777091751) (lf 1603340847951945796) (lf 3342661)) (node (lf 30238247673875) (lf 96114251527134608588390430) (lf 139104396091597) (lf 3219847)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 25502392412) (lf 139648178307096)) (node (lf 11068532859376786243596) (lf 1558297154291458074) (lf 3244303) (lf 123157382692916))) (node (node (node (lf 79791760533807327459983364) (lf 16107044943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106115288703145) (lf 130857387475110) (lf 3342673)) (node (lf 1261025489527685128) (lf 175926223028272) (lf 8855513644349823500462) (lf 11543830572)) (node (lf 55528357437477) (lf 647239) (lf 141304359002353) (lf 131951865233436)) (node (lf 1450033) (lf 53332555702301) (lf 3195163) (lf 125356540198966))) (node (node (node (lf 1433759) (lf 16912449622) (lf 1433759) (lf 1433759)) (lf 9224227824150620029098) (lf 66527500509225) (lf 3408225)) (node (lf 10478164982626875818004) (lf 55531042054213) (lf 2056403) (lf 704519)) (node (lf 1035923583082487942) (lf 1744981) (lf 141303956250817) (lf 125355600674856)) (node (lf 106114751783081) (lf 139103053717709) (lf 3195179) (lf 109964048269376))) (node (node (node (lf 29139004465171) (lf 136355548954736) (lf 29139004465171) (lf 29139004465171)) (lf 139100905906333) (lf 62129722662957) (lf 3408241)) (node (lf 14966841503) (lf 1035941177349128326) (lf 25233924200) (lf 92369177608216)) (node (lf 32438747504683) (lf 6376054807) (lf 3416479) (lf 123156845821996)) (node (lf 20669964324) (lf 1843297) (lf 3359035) (lf 14228676692)))) (node (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (lf 828762948696850582) (lf 15839568068) (lf 3424585)) (node (lf 47832447000599) (lf 106115691372703) (lf 8855504637150434525356) (lf 3441021)) (node (lf 123708011454609) (lf 1925315) (lf 1153060609606910172) (lf 100066027552796)) (node (lf 4228243499) (lf 14698569883) (lf 3358995) (lf 136351522422836))) (node (node (node (lf 24740957888517) (lf 123159530176596) (lf 24740957888517) (lf 24740957888517)) (lf 136901614280873) (lf 57731273498665) (lf 3539285)) (node (lf 7969822190145161560200) (lf 106115691421881) (lf 13577312605488510992464) (lf 12214919222)) (node (lf 55528894341157) (lf 1827023) (lf 141304358969569) (lf 94569274638376)) (node (lf 62126769446959) (lf 68725718491165) (lf 3178785) (lf 138550679928886))) (node (node (node (lf 2214731785) (lf 131956428636256) (lf 2214731785) (lf 2214731785)) (lf 103916399665325) (lf 16040960235) (lf 3539297)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 1040505) (lf 15301640199)) (node (lf 57727112224777) (lf 1531274456545656852) (lf 9482761497348356702400) (lf 138549740404776)) (node (lf 97318390276241) (lf 9298167940976811278492) (lf 3440941) (lf 123158187999296))) (node (node (node (lf 29138736029701) (lf 139654620758136) (lf 29138736029701) (lf 29138736029701)) (lf 35738356244535) (lf 68726792429645) (lf 3506545)) (node (lf 53328528793625) (lf 44535120437257) (lf 140754200232120) (lf 10201096216)) (node (lf 58827831861283) (lf 123709622493337) (lf 3514795) (lf 136350985551916)) (node (lf 103915996995733) (lf 1585320401457250336) (lf 3326271) (lf 15033983072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044931) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 103366442524820) (lf 9445746397716005191888) (lf 3473729)) (node (lf 99516339658901) (lf 35738356211743) (lf 110016824868412175078228012) (lf 3408249)) (node (lf 53330676293661) (lf 119310502125765) (lf 16980598971) (lf 10201251864)) (node (lf 1417261) (lf 136904298930329) (lf 3326217) (lf 105565196386356))) (node (node (node (lf 1630343) (lf 138551887888456) (lf 1630343) (lf 1630343)) (lf 101717107974297) (lf 15839568068) (lf 3195211)) (node (lf 100066162565254) (lf 140200551866551) (lf 110621361574202983892762670) (lf 10200743943)) (node (lf 24741763391523) (lf 6241755205) (lf 2089087) (lf 109961632350236)) (node (lf 91277957943850287122169894) (lf 68725718605909) (lf 3293463) (lf 12214362166))) (node (node (node (lf 385041) (lf 138552693194836) (lf 385041) (lf 385041)) (lf 7084382990303170461848) (lf 62129454227529) (lf 3277149)) (node (lf 10404368998033204142098) (lf 9445602263833815416992) (lf 13577312604388730732592) (lf 1597575)) (node (lf 30239724216359) (lf 101553310987325458780586000) (lf 141304224751857) (lf 11274838056)) (node (lf 62126769446957) (lf 139103053766869) (lf 3506467) (lf 13893058618))) (node (node (node (lf 11879587985) (lf 131956697071716) (lf 11879587985) (lf 11879587985)) (lf 106115557138589) (lf 62129722712165) (lf 3359083)) (node (lf 4228112407) (lf 1026932878649893058) (lf 1040471) (lf 16643981319)) (node (lf 10920940892388331929608) (lf 119311307415701) (lf 3252619) (lf 105564659515436)) (node (lf 132503030800529) (lf 53332690001951) (lf 3375413) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 16912449603) (lf 4630585349) (lf 4630585349)) (lf 1396149973036613654) (lf 1876069) (lf 3178821)) (node (lf 98966516727957) (lf 34638576148527) (lf 130307900350637) (lf 3506553)) (node (lf 53330676293649) (lf 745549) (lf 2072701) (lf 131951596797976)) (node (lf 11068262641749675245580) (lf 1794139) (lf 3326221) (lf 12080242740))) (node (node (node (lf 22541666230281) (lf 704591) (lf 22541666230281) (lf 22541666230281)) (lf 101717107875993) (lf 15973802150) (lf 3342667)) (node (lf 18143619751945) (lf 1581121) (lf 140203907735727) (lf 11274616839)) (node (lf 55528894275619) (lf 15906480325) (lf 1153061709118423230) (lf 123155772080156)) (node (lf 16040452267) (lf 68725987057749) (lf 3473689) (lf 116560447045686))) (node (node (node (lf 1187975) (lf 15435874390) (lf 1187975) (lf 1187975)) (lf 172627486793770) (lf 66528037642313) (lf 3277151)) (node (lf 51129237069837) (lf 1630403) (lf 1153054011731837136) (lf 1695879)) (node (lf 100617059377319) (lf 132506252353681) (lf 141304224686273) (lf 116559507521576)) (node (lf 91882494582086001678942224) (lf 123709890928797) (lf 3424553) (lf 138550948364346))) (node (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 103915996946589) (lf 59930565189677) (lf 3285391)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 712759) (lf 17046683655)) (node (lf 828759099802173576) (lf 990909030104334484) (lf 3318163) (lf 11543371820)) (node (lf 12550856883) (lf 140202833862875) (lf 3506485) (lf 1597519)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13422420040) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 105015777091735) (lf 1603340847951945764) (lf 3162439)) (node (lf 47830433718291) (lf 96114251522628260181950494) (lf 139104396091565) (lf 3375485)) (node (lf 106113677893785) (lf 1679555) (lf 208915598770268) (lf 92369446043676)) (node (lf 103915728511147) (lf 14967087323) (lf 3260687) (lf 125356405981236))) (node (node (node (lf 79791760605864921497911300) (lf 16912449615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106115288703129) (lf 62129454243941) (lf 3391829)) (node (lf 1261025489527668744) (lf 175926223028256) (lf 9372026984762365821102) (lf 12080021511)) (node (lf 29139809902597) (lf 778319) (lf 141304359002337) (lf 136349911810076)) (node (lf 35737416622125) (lf 68725987057693) (lf 3391773) (lf 126456051843126))) (node (node (node (lf 927837191354318982) (lf 17046683734) (lf 927837191354318982) (lf 927837191354318982)) (lf 9224227824150620029082) (lf 7315742763) (lf 3440993)) (node (lf 10478164982626875768844) (lf 46734143692805) (lf 2056371) (lf 1106006)) (node (lf 1384489) (lf 186923151433796) (lf 141303956119745) (lf 126455112319016)) (node (lf 132503030849705) (lf 121510330736797) (lf 3309867) (lf 12885549120))) (node (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 7084401006900703232156) (lf 68727060930637) (lf 3441009)) (node (lf 1318945) (lf 1646665) (lf 141303956054201) (lf 94568200896536)) (node (lf 32438613270563) (lf 5839052823) (lf 3449251) (lf 125355869110316)) (node (lf 20669964308) (lf 53332555735073) (lf 3440955) (lf 704579)))) (node (node (node (node (lf 319495) (lf 125357748158536) (lf 319495) (lf 319495)) (lf 855785096552431766) (lf 1933541) (lf 3457353)) (node (lf 84022336846697872777953286) (lf 140200686117047) (lf 9298226494919463764140) (lf 3473789)) (node (lf 7084274890716363292816) (lf 1053962173398220994) (lf 1153060609606910140) (lf 102265050841116)) (node (lf 7449468971) (lf 1810525) (lf 3162391) (lf 138550545711156))) (node (node (node (lf 42334217805837) (lf 125358553464916) (lf 42334217805837) (lf 42334217805837)) (lf 136901614280857) (lf 62129454243913) (lf 3359063)) (node (lf 1269787) (lf 141300197744817) (lf 13577312605488510992432) (lf 12483354682)) (node (lf 55528894275589) (lf 1958095) (lf 141304358969537) (lf 98967321215016)) (node (lf 35737416605737) (lf 105181121531399715726917660) (lf 3359011) (lf 139650191573046))) (node (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (lf 103916399665309) (lf 16846282987) (lf 3391845)) (node (lf 2214846487) (lf 97926681115943859833552900) (lf 991335) (lf 15301927012)) (node (lf 57727649128457) (lf 119311307530437) (lf 3162371) (lf 139649252048936)) (node (lf 106114751766673) (lf 9298167940976408625308) (lf 3457325) (lf 125357211287616))) (node (node (node (lf 46730922074117) (lf 139654889193596) (lf 46730922074117) (lf 46730922074117)) (lf 35738356244527) (lf 68726792429613) (lf 3252619)) (node (lf 53330676293663) (lf 12101532530700077023300) (lf 16711876792) (lf 13087473688)) (node (lf 10994736881380318609451) (lf 136903762026697) (lf 3547567) (lf 138550008840236)) (node (lf 103366442524850) (lf 1585320401323032608) (lf 3350935) (lf 15301640259))))) (node (node (node (node (node (lf 1589382) (lf 16107724912) (lf 1589382) (lf 1589382)) (lf 1499191) (lf 9445746397716005191840) (lf 3506497)) (node (lf 117108525703317) (lf 69823350956087) (lf 132507057873125) (lf 3424633)) (node (lf 35736342700049) (lf 119311039013063) (lf 17114816747) (lf 123155503644696)) (node (lf 26941055131661) (lf 136903761928345) (lf 3178765) (lf 12080144436))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (lf 136901614297269) (lf 1892455) (lf 3244363)) (node (lf 1253401) (lf 140200551833775) (lf 132507192090855) (lf 10201653272)) (node (lf 29139809902627) (lf 5167947789) (lf 8523604031) (lf 10469629980)) (node (lf 11879702695) (lf 51133398294557) (lf 3375385) (lf 13087719478))) (node (node (node (lf 253959) (lf 139652204838996) (lf 253959) (lf 253959)) (lf 9150449853405433495704) (lf 62129454227497) (lf 3162463)) (node (lf 119859250970779) (lf 565315) (lf 141303419363565) (lf 13422362631)) (node (lf 56628540153895) (lf 101553901283135817486237712) (lf 141304224751841) (lf 13087604776)) (node (lf 35737416572945) (lf 121510733455517) (lf 3227943) (lf 12482953274))) (node (node (node (lf 14027202705) (lf 136354743648356) (lf 14027202705) (lf 14027202705)) (lf 139101174472885) (lf 68727060930667) (lf 3457387)) (node (lf 6375596055) (lf 1026937276964839618) (lf 1040439) (lf 16644104312)) (node (lf 10920940892388331913224) (lf 990910679573217476) (lf 3260675) (lf 11543273516)) (node (lf 132504104607889) (lf 105785658228184424664121374) (lf 3391797) (lf 139650862661696)))) (node (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (lf 105015777091763) (lf 59930430971973) (lf 3195205)) (node (lf 1237015) (lf 34638576148511) (lf 139104396091621) (lf 3539321)) (node (lf 87046200935750735069642768) (lf 876621) (lf 208915598770268) (lf 136349643374616)) (node (lf 11068532859376786292772) (lf 6376104027) (lf 3162383) (lf 116560312827956))) (node (node (node (lf 40133852274697) (lf 15033172047) (lf 40133852274697) (lf 40133852274697)) (lf 136901614297257) (lf 130857387475110) (lf 3178833)) (node (lf 1261025489527685140) (lf 35738356162593) (lf 140203773485287) (lf 11275395112)) (node (lf 29140078370853) (lf 15906611405) (lf 1153061708313116862) (lf 125354795368476)) (node (lf 12819226791) (lf 53332555767837) (lf 3490073) (lf 12214517814))) (node (node (node (lf 1302663) (lf 16107044950) (lf 1302663) (lf 1302663)) (lf 172627486793754) (lf 66528037642281) (lf 3318163)) (node (lf 51129505521677) (lf 1728707) (lf 9445818464107209818288) (lf 14227767303)) (node (lf 127005875314855) (lf 14698586323) (lf 141304224555201) (lf 11274993704)) (node (lf 106114751783085) (lf 139103322218701) (lf 3457321) (lf 139650460008506))) (node (node (node (lf 29138736029715) (lf 138553901154406) (lf 29138736029715) (lf 29138736029715)) (lf 139100905971885) (lf 68726792478765) (lf 3309935)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 13798732086665336766518) (lf 17046757502)) (node (lf 101166882300040) (lf 990910679573102740) (lf 3326211) (lf 116559775957036)) (node (lf 1482805) (lf 140202833862815) (lf 3522869) (lf 1695939)))) (node (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (lf 855785096552530086) (lf 1603338648727093284) (lf 3342663)) (node (lf 30238650343447) (lf 140200686117051) (lf 139104127590605) (lf 3391869)) (node (lf 123705863938201) (lf 1794253) (lf 208915598770268) (lf 94568469331996)) (node (lf 4228259887) (lf 16846135515) (lf 3293455) (lf 126455917625396))) (node (node (node (lf 92919001391241) (lf 17046683727) (lf 92919001391241) (lf 92919001391241)) (lf 136902151184565) (lf 66527500755045) (lf 3424597)) (node (lf 119307280507017) (lf 1441187619047604256) (lf 1974385) (lf 12080701492)) (node (lf 55528894308389) (lf 909391) (lf 141304359002305) (lf 138548935098396)) (node (lf 35737416622121) (lf 68725718556749) (lf 3490077) (lf 131953610063926))) (node (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 9224227823600260169882) (lf 7449960491) (lf 3490145)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 1728691) (lf 15033171975)) (node (lf 57727112241161) (lf 186923151433748) (lf 9482770506747171700960) (lf 131952670539816)) (node (lf 132504104607919) (lf 139103053717661) (lf 3375405) (lf 116561118134336))) (node (node (node (lf 29139004497941) (lf 139654083887216) (lf 29139004497941) (lf 29139004497941)) (lf 9298023808194401632412) (lf 68727060930605) (lf 3457393)) (node (lf 35736342749213) (lf 57729796874311) (lf 17181909208) (lf 100065759117336)) (node (lf 58826892337187) (lf 1540282755446259734) (lf 3457285) (lf 126455380754476)) (node (lf 169328347742228) (lf 1585320401457348688) (lf 3277119) (lf 1597526)))) (node (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (lf 855784546461073558) (lf 15839568068) (lf 3490121)) (node (lf 84023517546408279781031942) (lf 140200686117039) (lf 1957999) (lf 3506557)) (node (lf 2617548835) (lf 5436448837) (lf 1153060609606779068) (lf 105563585773596)) (node (lf 4228243495) (lf 53332555817045) (lf 3211543) (lf 139650057355316))) (node (node (node (lf 9887797112474236461060) (lf 126458065109076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 136902151184553) (lf 62129454243881) (lf 3359067)) (node (lf 32437673631771) (lf 9445602264933595545776) (lf 111225344864161882050265136) (lf 12886007872)) (node (lf 1368103) (lf 1712209) (lf 141304358904033) (lf 100066832859176)) (node (lf 26941055115281) (lf 105181121517887267174711324) (lf 3391779) (lf 105565599039546))) (node (node (node (lf 5436088337) (lf 138553498501216) (lf 5436088337) (lf 5436088337)) (lf 139100906021045) (lf 16040943787) (lf 3424613)) (node (lf 4228128799) (lf 125908377215173) (lf 991319) (lf 15436144742)) (node (lf 10920688686960707141640) (lf 121510330785989) (lf 3187075) (lf 98967589650476)) (node (lf 132503030833297) (lf 1826911) (lf 3522861) (lf 126456722931776))) (node (node (lf 46732801155093) (lf 35738356244511) (lf 59930162339885) (lf 3309943)) (node (lf 35736342732825) (lf 12101532526851584983048) (lf 140754200232120) (lf 109961363914776)) (node (lf 10994736881380318601250) (lf 136903762026649) (lf 3178761) (lf 139649520484396)) (node (lf 846777897163571348) (lf 123710025212121) (lf 3375425) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fe1d183e107f1 0xece1a083b307f9 0x13f2440c2d306a9 0x98c0fe48838476) (w 0x163c34885e2910b 0x179a443c04b039a 0x222e34288898d32 0x223634b86990d09)) (q (w 0x15be00285710add 0x10722bac5750bd1 0x99c28e488f88c6 0x224e1e5851a9123) (w 0xc4c2b1867d0c4d 0x1b41014895800a 0x226634c8634912f 0xa9413a489b8c02))) (q (q (w 0x15f4304489d853a 0x227e31d82b10c13 0x17ac450c6790cc1 0x158a452c4151147) (w 0x16422b1c0050aca 0x1402585610d26 0x229e11384f88acb 0x1a1c454c6890c05)) (q (w 0x1a456c2b51157 0x17c23f5c6c90fd6 0x8ec27c45f18d46 0xde01b816e915f) (w 0x894458c0890401 0xd3420448b383d2 0x22de1bf84fa916b 0x1a6434b48b98462)))) (q (q (q (w 0x144c45ec6011177 0xad2460c2b5117f 0x42c46048c3917a 0x18e62bd8638918b) (w 0x7ca463c5750d35 0x124420e48c9826e 0x233644d83569197 0x13e2467c23709f1)) (q (w 0x4ec0f948d1847e 0x235609781f291a7 0x15c602585710b31 0x8e410245998c2e) (w 0x235e12e82028c2f 0x15fa46cc08b0405 0x12c01a858f0d22 0x23761dc851291b7))) (q (q (w 0x16a246fc6390bd9 0x238e2f388e18d32 0x12f22f7c57d0bdd 0x23962bc8677111e) (w 0xae2473c14f0861 0xf8c1fc48e981fe 0x1a1e344868691d7 0x7f2476c1e90431)) (q (w 0xdfc27e48ef83d2 0x23ce26b820091e3 0x22ec33948f586d2 0x23e622d842a91ef) (w 0x194a47dc6010571 0xfe447ec6970d32 0x195e32c865691ff 0x22f415c49018c0e))))) (q (q (q (q (w 0x24161eb851e9207 0x13da483c35d0841 0x3c4051490986f2 0x802485c2170436) (w 0x1892486c1e9044e 0x12c18985910d26 0x1676348859c921f 0x8e43ac49118c1a)) (q (w 0x14ec4214913847a 0xdba421c83b108e 0x22410249158112 0x246616f841a922f) (w 0x1a48dc5350fb5 0x197a3e0c7c10d7a 0x20ac02a465f8d12 0x152427f482b8da2))) (q (q (w 0x247e1c384fe923b 0x1d1e3a386af000d 0x1082490c4990839 0x1a4c2e942df85be) (w 0x248e44486008ba7 0x1a492c2b103e2 0x1a405c6e71016 0x1762403c6e3100e)) (q (w 0x1a4c2d945d98d32 0x249e1d7835a8b67 0x1f4635f87d1000d 0x1692494c8ab056d) (w 0xb2c210456d8ada 0x15cc33984c48b4b 0x1972495c4190cba 0x1da4003492d8d32)))) (q (q (q (w 0x74c02a46b38d66 0x177633c85dc83a7 0x1a7a2dcc57d0b71 0xa6410e47698cb2) (w 0x228c20b492f829a 0x1bf4003493183ee 0x19e434e46a78d4e 0x16962d280068dfb)) (q (w 0xae2499c47d0a21 0x1e2400348ab9156 0x8e611c88b08f13 0x125449ac5010a35) (w 0x24e6255852a926f 0x179e2f3857311f5 0x126437a48fb83f2 0x24f613781fc9277))) (q (q (w 0x24fe196832b0a35 0x16d24a0c48f0849 0x1b4400345b58d32 0x250e29884f68da3) (w 0x1524a2c8df06b1 0x1a4a3c29f0542 0x1adc3c446ab8d56 0x1aae39186aa8f13)) (q (w 0x147a368c7f30da1 0x1fec003472384d6 0x45e08b87f38db2 0x1a3fdc2a50431) (w 0x123c3f047a78f4e 0x1fbc00349498fba 0x15cc31a83588fdf 0x147a2b9c2b90c02)))))) (q (q (q (q (q (w 0x15ec2db494b8a62 0x16de31283128af7 0x18da312c4630835 0x253e34d894d8d12) (w 0x7ca4a8c45309e5 0x254e20b88a39146 0x1a6a4aac07f03e9 0x188c18949578d12)) (q (w 0x6a402a46238abe 0xd2c02a41a980ca 0x79c0eb80548697 0x79e280893883af) (w 0x13320eac1d500a9 0x10724acc4a90912 0xbc4215495b8916 0x99c28f495d8956))) (q (q (w 0x2236446851092bf 0xa542ca866d0bed 0xc41a249618096 0x157c2dd862f021e) (w 0x59c0cf804b0b1e 0x18f202fc05f02c2 0x1fc0fc455f8d46 0x258e44581f28c7b)) (q (w 0x42c4b2c9030a21 0x25a62a984f892cf 0xaca32ec65d0829 0x25ae13d8511117a) (w 0x25aa445c88b03e9 0xc024b6c1c508ee 0x25be22883018686 0x107a4b8c8a90b55)))) (q (q (q (w 0x19642d7441f8922 0x13cc057868d12e7 0x204c377800692eb 0xc4c2b486289027) (w 0x18a644584f28ad3 0x2182445c5011025 0x1fc1ac4977875e 0x258e4b184f292f3)) (q (w 0x25ee118838509f5 0x13da4bec0310169 0x4044be497f8702 0x260e13c82169303) (w 0x13da4c2c2d306b1 0x42c0574987870e 0xb4c22284189313 0x26361c384fc9317))) (q (q (w 0x18d24c7c54909f1 0x3fc15a463591c2 0x189e313831291c3 0x17324c8c34307f9) (w 0x151c43048a99152 0x265645589509327 0x59a2e6c6890b99 0xebc1ab48a99152)) (q (w 0x13ca4ccc079132f 0x266e08288ab9156 0xae24cec14f042d 0x21840e483af119a) (w 0x267e2a2854710ee 0x12c31786910b1d 0x268e2a384f69343 0x31a2bcc5790b9d))))) (q (q (q (q (w 0x42c43040c781de 0x173e0de899481df 0x7c60f888e30169 0x16440254995826e) (w 0x15f62be85b08b23 0x16aa2d8c68f016a 0x1da42d745ab8d12 0x198637e86608b5f)) (q (w 0xd9421046fd8a1e 0x7740e7805486cb 0x1da647b84c4839f 0x253c1ab49a58a22) (w 0x189228ac515134f 0xd0c181462585a2 0x25c04985649353 0x26ae1d68356812f))) (q (q (w 0x10524d6c25d03f9 0x99410249af8cc2 0xdac26b82029363 0x26ac4a785129367) (w 0x223644684f2929f 0x2d44dac8e303e9 0x197634c865c936f 0x26e605989710571)) (q (w 0x80a476c22711d9 0x26da4ddc1eb04b6 0x18b418949bd80fe 0x26fe1da85128c5b) (w 0x237e0fa88df06ad 0x270642a84ed0f79 0x24ba4e1c23b0409 0x83c295492f8452)))) (q (q (q (w 0x12ac215420f89aa 0x160e33e8582938b 0x12308c67d0c21 0x60a2aec6910aba) (w 0x255c28949c788be 0x27260fa89578bd2 0x106a35ec6bd00a9 0xc5c1ec49cb85a2)) (q (w 0x1a6c28943d987ba 0x255e4ab81f287bb 0x1a4e6c3430989 0x1a1427947f78fee) (w 0x1a5e34b8699139f 0x1a6c344863706a9 0xd524e8c5170c6f 0x1bda4e9c42505a2))) (q (q (w 0x20446f49d589c2 0x137c27087ae93af 0xa9c154805493b3 0x85c0a784b293b7) (w 0x14b419e84d508ba 0x7840e9445d8a5e 0x277626f87d883a7 0x8c166833912b9)) (q (w 0x2576255842d138a 0x277e01180250865 0x278609d812f0ea5 0xa6614d829900a9) (w 0x204a14dc49f0855 0x200c00349e389b6 0x1e9e35d87a69007 0x13424f2c2d10841))))))) (q (q (q (q (q (q (w 0xc6400349e78956 0xb9e16582e68633 0x1f243e783e30f8d 0x27ae09b877493d3) (w 0x144a4f6c4df0da9 0x19b42ca46978d2e 0x27be24f84c28b2b 0x16ea4e4c07f1391)) (q (w 0x16ee025858f0d22 0x204a4f8c13f0859 0x4dc4324297852e 0x1bcc09b870893e7) (w 0x1af63e286bc93eb 0x87a3e2c9a70a25 0x14b24d3c0210046 0x9421cbc397072a))) (q (q (w 0x74402a49f7818a 0x1a8c2f941d183be 0x1a2434d85108be7 0x237a2f4c5e908c6) (w 0x124fcc07f075a 0x165402545618ac2 0x1ffe3ff80068b2b 0xbc20d6c1ad138d)) (q (w 0xb3417942f1859a 0xcee19d83f085e7 0xb921f8c33d0969 0xb3c1a842e58596) (w 0x546011815086a3 0x54a259c33d0965 0x8405241538046 0x28e01080a2814b)))) (q (q (q (w 0x6a2171c2cb05c5 0x6c04f41a9867a 0xcf619a83e8813f 0xbb21a2c3310689) (w 0x7c17742ed803e 0xce00c8032803f 0xb7201ac0190069 0xcd41f342dd858e)) (q (w 0xf9e19a83ea85df 0xb6a1f4c3370949 0xcc41a342db858e 0x27600d809c868f) (w 0x128a0a5c01d0295 0x14cc4ac43eb866e 0x129611784f88947 0x25a25ac01911b5))) (q (q (w 0xcc402f40978036 0x236e298899e80bf 0x122b3c5670009 0x15dc00a40058ad6) (w 0x15ae2c9804a802b 0x12a2bbc58f0095 0x166c035404b8b2e 0x163e2df812280d7)) (q (w 0x48a2c9c5c30245 0x16f409145978b82 0x48e2e281228b37 0xc4a0d2c5e10349) (w 0x19041c943138c56 0xe4e31f83928b7b 0x11622dfc66708b1 0x1a0427744598cca))))) (q (q (q (q (w 0x13be33f84ee8b83 0x166a035c6a300d5 0x1a8c1c9459b8d46 0x116635184588727) (w 0x19da2e1c6790c39 0x19e400a45c58cf2 0x164e33c8592802b 0x16fa0d2c6790349)) (q (w 0x196430f45bf8cf2 0x16f632c85bc8bc3 0x186a2c7c6990b1d 0x1a242cb461b8d12) (w 0x177e30585de8b2f 0x18522e8c60b0ba1 0x1a44323460b8d22 0x15de34885768c2b))) (q (q (w 0x183a2c4c6930b11 0x1a4c2b0460f8d26 0x16de34985b68ac3 0x171a2d0c67d0b41) (w 0x19b42b345c78cfa 0x1632780048acf 0xc4a025c64f0095 0x17f42c243138c9e)) (q (w 0x16362fe858c8b0b 0x17ea2e4c5fd0b91 0xb2c00345fb8bfa 0xc5618a80068597) (w 0x1a167c2cf000d 0xb34003431b8636 0x17f63608006859b 0x1a30ec7ed000d)))) (q (q (q (w 0x1b1418e4007901e 0xbb616482ec863b 0xbb200fc2c9003d 0xccc00f42ed8666) (w 0x187e36687ee803f 0xbca178c33905e1 0x9416642f38672 0xce600b85fc859b)) (q (w 0xc722fec6cb0c39 0x1b743ff431d8d9a 0x18ae36f88028c3b 0x1a31fc6d50fed) (w 0x37c02f40078dd6 0x190630f805480bf 0x1cba323c2cb06d9 0x1d5a327c715026e))) (q (q (w 0x118232cc75308e2 0x15c43284461895e 0x6ec233890e895f 0x199e26983688ccb) (w 0x2472336c1730499 0x8dc4c74677846e 0x4940ba858e8cf3 0x19b404b858f8282)) (q (w 0x20543b587c30cfb 0xa4018802d0fd2 0x17cc2d580af016a 0xad42ff86010c06) (w 0xae44b880b48cff 0x1d8c3e181bd0062 0x1e407f867f04f6 0x1a0633680968cff)))))) (q (q (q (q (q (w 0x108420e832d05c5 0xcc4163809685c7 0x1e41d783fd06b6 0x139c46d84f6865b) (w 0x1f32344c0ff00f2 0x1a2440688350cfa 0x2bc30085ff0be6 0x16ac05a802d0052)) (q (w 0x1e40de82b90c06 0x250c3e7467d81fe 0x19f413d82870f9a 0x13b43b842879016) (w 0x1c4a143c2870cfb 0x1c3c27b853109ce 0x1d42143c2870e22 0x1a2606a83af1346))) (q (q (w 0xec34446918072 0x1a040ba824c8d13 0x16ac05786910d12 0x180430185f30b6a) (w 0x238403c80ff0bfe 0x1bcc3ad875904f6 0x1cec3a0874b0e8a 0x139c39c4287850e)) (q (w 0x1cd439b84f70a62 0x118c20a4287850e 0x1a460e284c48d13 0x1ec43de83af11d5) (w 0x1ebc27b85470a62 0x3fc15c86070cae 0x1cfc37b871b037a 0xa1c3b087b90f76)))) (q (q (q (w 0x166400f42878da2 0xa34340401f8666 0xb1c1fe8331065a 0xcb603c83af06b6) (w 0xcce28f84e71115 0x1f9a2ccc1330829 0x1a062a4853109ce 0x1f9429e84e710f9)) (q (w 0x21ea349c4f70d02 0x99c199853709ce 0x1a4c3f188790f36 0x1eec33b87a28d27) (w 0xa1c34987810f72 0x19de276872a850f 0x163c19646938cfe 0xb404d87c71092))) (q (q (w 0x195c05a80af0052 0x181c2f988990b56 0xae42ff86010c06 0x19dc0de807901fe) (w 0x2142196c6930702 0x1e42196c32d09da 0x14b22c7c7d9119e 0x13b42c7469387be)) (q (w 0x1a6627688528b1f 0x202c34c86810b1d 0x1c12196c6d1065a 0xa1c196858f89da) (w 0xe044cb87b0865b 0x16ac05a80310f52 0xae430086031132 0x1a8e03c81bd01fe))))) (q (q (q (q (w 0x1c6c35186790f45 0x1e043dc87bb0dee 0xcb614386d1065a 0x1dc42d5809b1311) (w 0x23841c086030ee6 0x1e43b1827b0cfe 0x19e43b2467f8e2e 0x1d7c37a87610cfe)) (q (w 0x1b44196877b0efa 0x13b43a74287850e 0xa1e143832d8e7e 0x218233fc03112dd) (w 0x1e44cb86a389ce 0x22642a385310d83 0x214c13d88e10c02 0x1f0435584ed09ee))) (q (q (w 0x1b16368880b0d4e 0x140436083810fd5 0x1b3603c897d0a3e 0x13b4366826f0f21) (w 0x180430188990b56 0x1aac13d80ff11c2 0x180444c86c08d9b 0x14c4355827b11c2)) (q (w 0x1a643e086cd0a8e 0x1b1440586a70da2 0xa1e10382868d83 0x2152362c1bd0565) (w 0xccc29884ed09ce 0x1b7e27687908d9b 0xa1e14386cd04e2 0x139c42346c18d82)))) (q (q (q (w 0x1dee20487f28ec7 0xa1c36082730d99 0x170e2e185ac850f 0x1a360c4731315) (w 0x42c3514287850e 0x7d44448601056a 0x14c43b1827b00fe 0x1a9c13983330a8e)) (q (w 0x13b4470872a8667 0x1a8e13d88890c02 0x1d8c366c53109f1 0xccc351876392aa) (w 0xab40f782450d4e 0x222446a4333840e 0x1a8e37a86c50c02 0x180427686c50ee1))) (q (q (w 0x1a8c3b1827b1112 0x7bc122827b0666 0x1a643e08207055a 0x14aa143c80b050e) (w 0xaee25584f90576 0xcce3e886790f11 0x19e62a485310fcd 0x93c066c0cd06ad)) (q (w 0x118c0e081930e56 0x17742f6863900fe 0x17cc09784ed0bd6 0x1cc2351c9550bca) (w 0xaee39987390576 0x17b431c807f132d 0x3340c9473192aa 0xb5400a40cd88c6)))))))) (q (q (q (q (q (q (q (w 0x20642b580310ac6 0xe043fa882d0da6 0x3340df81871092 0x93405f80c102ea) (w 0x64a00ac5dd049e 0x13da066c1bf0072 0x1a8c15d8731002a 0x13ac33e812f0cda)) (q (w 0x17ac2f9863909da 0x1fc4aa85e50bda 0x146c28f826b04d2 0x1f4427386d11116) (w 0x91427c40158d02 0x24c0354187840e 0x20b4369856480d7 0x33c05741bf8fea))) (q (q (w 0x1ac0df809b06ae 0x5d433b80390076 0x7040c9818f0496 0xe6231828d051e) (w 0x215442789391099 0x5d42cd40cf9116 0x13b427580ce837f 0x9ac33e812f0072)) (q (w 0x18e42ee818704d2 0x17942f685eb12e6 0x9e40f7807f12aa 0x19e4445851b0a3e) (w 0xccc00a86d10522 0x59a00ac2870d4e 0x2d201cc03108a2 0x202a067c02d0212)))) (q (q (q (w 0x105a00ac7c1002a 0x26a20c3c44b05a6 0x1a125c03108a2 0xb3c26c4015802a) (w 0xa1e24f84bc84d3 0x70423983431255 0xa3e11584f8851b 0xa46097893b0839)) (q (w 0xaee21581b102a1 0x10ac21881b107e1 0xcce27287ae8363 0x23ba1f8c5310f7a) (w 0x42c3f9466d844e 0x13f2340c547056e 0x13943c846a3844e 0x1caa398c5310f3e))) (q (q (w 0xb441ac84e500f2 0x1d8e28c82710836 0x1ce403c897706b5 0x9c420d82d10ec6) (w 0x180444c866d0a32 0x1cc429885470d02 0x222c37782688ec7 0x7a429887630502)) (q (w 0x4fc48547638e62 0x212c3e1c44702c2 0x21aa3e6c1e90daa 0x1f3427286ef0f86) (w 0x7a434086030b9a 0x72439882270a62 0x15e430282b88d03 0x4fc085844702c2))))) (q (q (q (q (w 0xa0410b886110d6 0x151c3b1868104f2 0x1cc40f482270a62 0x4cc3b846818392) (w 0x4cc3bf47639096 0x10743b184e510d6 0x1a04336893d0a32 0x1cc40f482270a62)) (q (w 0x10821f8c6a707e2 0x13943ec4519860a 0x19e633c85490d03 0x19e233dc6570cf5) (w 0x26621f8c01507e2 0x195c1fc47319132 0xae438e8607075e 0x42c4f4866d04e2))) (q (q (w 0x1efc3c187c90392 0x5435383f10f42 0x201c29885470a92 0x3fc39643f18a8a) (w 0x3c405147638216 0x1cba3c1c2170436 0x1e223d0c7170b32 0xfc400a87a7114e)) (q (w 0x1efe21d841487e3 0xacc15c828101dd 0x3be0fa88890c02 0x1f0e144828b0ad5) (w 0x3bc3e784e50f8d 0x14c42a3807f0392 0x248c15a40ef8cf2 0xa040fa810b0cf3)))) (q (q (q (w 0x21dc3e587e110b6 0x151c298854501de 0x7d2077c07f0a92 0xc9c01f47c78bce) (w 0x64c2c489790022 0x1f262c8812f0023 0x1f2e36388150ed6 0x1dc43b380950ac5)) (q (w 0x4bc09381350ad6 0x13140b3801d0662 0xc422881650162 0x1dca3e6c07f0f96) (w 0xe0436b882f0f92 0x12643e6c7cd09ee 0x9f4445851b08c6 0x171430082b30502))) (q (q (w 0x25cc31c85790bba 0x7d42f685eb1112 0x3fc3e081c900fe 0x1f1c08580f9020e) (w 0x1f3e0e480ef00fe 0x1ce422382870a55 0x9cc3e642878e5e 0x147c28d8463050e)) (q (w 0x9e4140827d1116 0x17742e286010566 0x22244b986390af2 0x1fc0fa85ed0bd6) (w 0x41c07f87c10392 0x1f3c3e3810b01f2 0xa1e0e480ef00fe 0x1f3600d80190161)))))) (q (q (q (q (q (w 0x20cc37087c90ef1 0x146c231848f0932 0xacc140827d1116 0x222431c85dd0c02) (w 0x1fc0fa85ed0bd6 0x3e408380ff0f82 0x1aca3e4c07f0f8e 0x1f263e481bd1242)) (q (w 0x1f3e13984950e65 0x2194431893910d5 0x27aa220c4410896 0x11040b347ed825e) (w 0x118c3f687cb0062 0x1dcc00885908883 0x11041c086d7105e 0x118c3e787ed09ee))) (q (q (w 0x9f4445851f0a36 0x180415982790502 0x222431c85790bba 0x1fc0fa85ed0bd6) (w 0x3e408380ff0f82 0x1f2403f87c70216 0x1254403401181de 0x148c13986aa8883)) (q (w 0x18f23e5c0ff0882 0x193c38e82810cf2 0x148c28d82731116 0x266442d45238882) (w 0x13dc24a88210702 0xad4140888b0a36 0x25cc31c860112fa 0x1fc0fa85ed1112)))) (q (q (q (w 0x1f243e585230f82 0x18f6344851a8a47 0x26f4272815d1116 0xe043b987710216) (w 0x13dc45081870ed6 0x1fb43ba81f50bd6 0x1f2400881bd0a46 0x19e2008c0ef00fe)) (q (w 0x42291c1f50502 0x18e44bc4011850e 0x1f42143c9550bda 0x13e43d3871d8456) (w 0x1f4c14787a88f93 0x3bc00887c88f97 0x5e431185868023 0x3be0c9818f007e))) (q (q (w 0x54353801107e1 0x56138851e8023 0xfc613c849f0a55 0x1b423e4c92303e5) (w 0x27c40b040118022 0xe7e1cf83568f9f 0x202a3f7c4650829 0x171c0a540118022)) (q (w 0x1fde2a9828e8b8f 0x214a3ffc17b0b25 0x1a401c87d09ca 0x1fc29140118022) (w 0x4600887468a47 0x42407c5ef12a9 0xe3c1ab48db89b6 0x3e407380ae91d7))))) (q (q (q (q (w 0x242e4aa878891df 0x248e3cf85370f09 0x153629b854d10ed 0x15343f385330fc1) (w 0x1a14279844f0a9b 0x248e49181f51112 0x42c4de815d0f8d 0x6dc13e82b28f8f)) (q (w 0xa404f80b09257 0x18342d182db0002 0x63e685770b2a 0x24e6417854b1065) (w 0x24ee07c827f0569 0x1f1c49589390002 0x18e43008359064a 0x113c26f84e112e6))) (q (q (w 0x17b4444844908a6 0x18a60fa862911be 0xb408389730169 0x1e240fa86290bda) (w 0x1fc3c446299246 0x18a600888db0c52 0xe4a3e3c2c706b1 0xe4e06183a711d6)) (q (w 0xeac493831f07f9 0x167c2d985b7018a 0xe7c3e38069013e 0xd5c1928358818b) (w 0xd041d583f6863f 0x20dc29b87d4864b 0xa40098166874f 0x99c13787648757)))) (q (q (q (w 0x12f423184690a42 0x68426145218942 0x1744018834302ca 0x6e434585c50d1e) (w 0xcc419a83fa8b3f 0x6dc13e82b691b7 0x684208816091d7 0x248e0dc84c3098a)) (q (w 0x68c0b084110979 0x31412781b9033e 0xb6c49183f5015e 0x188c2c8860d0b3e) (w 0x17cc1cf87c70b6e 0x1a3432b85d10d06 0x15f43e6868b0b8a 0x31622784f30d1e))) (q (q (w 0x1a425e81590161 0x1584126824f08ae 0x1f343f784650252 0xb6c018830088cb) (w 0x18342fc829308ca 0x15dc0258591003e 0x6e4290401f8f9a 0x1f1c44580c5003e)) (q (w 0x1a3c2be86830be6 0x1a342f08685125a 0x113c279868b0b8a 0xb540dc8000803f) (w 0x15f400f83ab05b2 0x113c279868f0ba2 0x137427084df0a9a 0x7e18f835906ae))))))) (q (q (q (q (q (q (w 0x7a4062c9a704d1 0x9e427087a70373 0x13cc3478609056e 0xa4e445844f0392) (w 0x19341a383e707f5 0x23ac2bb85950c5e 0x1a3430486570603 0x195c1fd44658d1e)) (q (w 0x18c430383e7068e 0x183430782b70c2a 0x57400082db04fa 0x2d423284f30892) (w 0xc02000c10b12fa 0x181c346865512a2 0x42c00089730b56 0x1bb429986e08003))) (q (q (w 0x181c32a830088cb 0xb5405a89730b56 0xa4c23280010052 0x137c1cf801f0216) (w 0x618f835909c2 0x195400fc68709e5 0x42c41988db089e 0xa4e41b83a70a66)) (q (w 0x113c0e4892909e5 0xc0607d88ac85ab 0x157432b817b0245 0x2440ad815707f6) (w 0x11c4c480b511de 0x181c15a404781f6 0xd1c023809192e6 0x183430786230c62)))) (q (q (q (w 0x13cc4a8844905b6 0x3ec13f82d50602 0x48e24c8864808f 0x11c01480910169) (w 0x11e07d829304fe 0x39407085f3049d 0x113c27989750d06 0x407d80470a9a)) (q (w 0x1f1c1cf8359063e 0x57415c40018526 0x113c2a6810b016a 0x18242be868d09e6) (w 0x6000863b0c72 0x11e22781c91155 0x17c20881890909 0xfa412884bd0986))) (q (q (w 0x19bc1de83110722 0x15dc02586430cd2 0x3fc15981c904fa 0xd5c1ac831f008e) (w 0x1a0c2f981c909ba 0x1a2c2e285d10c12 0x13cc347857d0f9a 0x9c438b405f889e)) (q (w 0x3e416a40e184de 0xcdc26140fb84fe 0x3ec02f81898662 0x724279868b0b8a) (w 0x14cc42d405f889e 0x152c43042518a6a 0x1f9a149c25110ee 0x153c43042d59236))))) (q (q (q (q (w 0x17c16a43018a6e 0x13cc34283011132 0x60008293089e 0x113c2a681c70571) (w 0x25cc303868d09e6 0x16c2084c109019e 0x113c16a84f3020e 0xb408482930602)) (q (w 0x18a400884db0002 0x8140f482468003 0x1aac13881098406 0x1e403682ad09e2) (w 0x7a411081fe848f 0xc0629b881285ab 0x1c7a084c4f10212 0x422188c26704e2))) (q (q (w 0x1e4123831100da 0x6c00c80b28213 0xcc608582b4848f 0x18a400084db0211) (w 0x128431340018022 0x4262b085630b22 0x2d2000c0010d4d 0x10521c8c02d020e)) (q (w 0x43e041298252 0xe9e3b188aa8003 0xef60e081c90ec9 0xebc1fc83df0a51) (w 0xe9c3f383110202 0x13cc346865707e6 0xe9e13882671116 0x1a3c2be839100bd)))) (q (q (q (w 0x113c27986851132 0x12f424f83a713ba 0x99c1378463077a 0x1a2c2e2851f0a36) (w 0x17e22784f31116 0x242a1d3c88b0a3d 0x13cc34785ef00be 0x4942b0405f889e)) (q (w 0x41c056859102ce 0x3ec49580ad9156 0xef435487210e4e 0x9bc138831101c2) (w 0x1744304851f04ce 0x242c22784f30d1e 0x17c03c807100fa 0x13cc34785ef1116))) (q (q (w 0x1aca02fc4db089e 0x123c3d040fb837a 0x118c138826f0e66 0x3fc07d82b88623) (w 0x1f721dec26f0622 0x1f843b2848f0b32 0x1a14304892d077a 0x9bc13384f30d1e)) (q (w 0x222c28d84630a3e 0x1ccc247872e877b 0x119639886008823 0x12163bc848f0ee9) (w 0x63c0bc882d0c45 0xa40ad82db0c1a 0x16ac1c9831f016a 0x137c16385d91132)))))) (q (q (q (q (q (w 0x15cc2ff86010c06 0x118c07f80fb0572 0x146c224848508a6 0x112420889491116) (w 0x99c1378271077a 0x3ee445851f0a36 0x242a1a4c3490811 0x3ec279868f0bde)) (q (w 0x125409140fb80be 0x1e6424787948247 0x212c247884e8727 0x1124445851b09be) (w 0x146a07dc05f01f6 0xc46445851f0622 0x1b140de827f0159 0x9cc3c2875f1256))) (q (q (w 0x1e3438c851f04d6 0x24b418886b50f0e 0x1a3c34286090ba2 0x1e403f888b09e6) (w 0x1042056c07d00e2 0xc4628f851b04e2 0x112418883930a35 0x3ec03f8079015a)) (q (w 0x17e26d805f1116 0x1f02056c48f0a35 0x1a9c000801100be 0x460e482b28003) (w 0x4368405f8502 0x6844d083448003 0x1a07dc4bd098a 0x1c41ac40018002)))) (q (q (q (w 0x59c08f81648503 0xc46083856a823f 0x1d1a1c9c9e512f1 0x1f1c48740018002) (w 0x11d428743bd8f9a 0x8844d84409876e 0x1cb413687728823 0x1ccc13687788a43)) (q (w 0x71c08382b88a9b 0x1b5c3fc890e8a9f 0x1b84402890e8abb 0x1bb4408890e8b3f) (w 0x178645d85108b63 0xc4e24183130cd5 0x1582241c09f0165 0x1644037807b024e))) (q (q (w 0x153c307c1f503e6 0x190e01882da8c53 0xa260db82890565 0x243c07c828b0569) (w 0x18944bc46558512 0x36c12746258a22 0x12a4283852881b7 0x6840cc81608cd3)) (q (w 0x9fc06d82b48333 0x37407383f881b7 0xb140ee894681bb 0x119c28841a18582) (w 0x19562a786548cd7 0x1332341c53f0fe5 0x20bc2ae468b8956 0x1a3644785108abb))))) (q (q (q (q (w 0x15d431c869b0c49 0x189603f81f50bda 0x259a35ac4df0f21 0x240c28947218392) (w 0x2312393c10b0392 0x14f427c4731875a 0x1c9e1d687268f0b 0x19b23c3c1c911d1)) (q (w 0x7a4100478d84da 0x1f3629d897e8f43 0x5423f7c55512fd 0x12c6218842b0962) (w 0x144a0d0c2630341 0x25f231bc3a50c6e 0x19b2456c07901fe 0xaec21845218a42))) (q (q (w 0x1e7c4e287968577 0x16623cfc4e509d2 0x253444048c588fa 0x22061d685130d36) (w 0x23a605a806d1219 0x7ca390c4710e41 0x11c409b8511118e 0x144447b84ba91d7)) (q (w 0x228434e85108977 0x68247bc8c508fa 0x240c28b41a1846e 0x26404a85649217) (w 0x7a4112821a8acb 0x11b623685989237 0x260a491c1371261 0x16242c84927827e)))) (q (q (q (w 0x34c06a80e30082 0x38e4a281f68083 0x1804494c88912a9 0x7ac12d81fc9263) (w 0x25162a884f69273 0x38a0eac1e503a9 0x25e2005c00b001a 0x222444c81f70026)) (q (w 0x1ec00580b50b52 0x38e0d581828027 0xad20c1c23b1271 0x171430241ab9262) (w 0x26f24a4c4c503cb 0x3f415a49518216 0xb2c2114959850a 0x260e44580ac92ef))) (q (q (w 0x1072454c8a90571 0xcac17248f991f2 0x72401c42e586d2 0xcae29884fa8073) (w 0x19ee1fe867b0989 0x2ba4c5c5310a55 0x140426c49978202 0xd0c082867a933f)) (q (w 0xde427d467b875e 0x26a631a80ae9343 0x248a4d8c0ff06ae 0x784162492380fe) (w 0x26f61be84f683c3 0x130a4e3c4730979 0xada4f4c34308a2 0x9e41fd89019202))))))))) (q (q (q (q (q (q (q (q (w 0x27ae294852b07be 0x1efa4f8c24309f1 0x1dc4c047bf826e 0x27ee0f284c09303) (w 0x161c01f49fd856e 0x182415c49ff8aee 0xd0c1fd465b8cb6 0xf8c1f289609403)) (q (w 0xf9611e898c87c7 0x1f0c0b2811f0b8d 0x11c422289a4823f 0x280e47e85128b8f) (w 0x253a47fc8ff0a25 0xdf427e494f875a 0x19963328510940b 0x281e223813702c1))) (q (q (w 0xacc0cf80f912c1 0x28260b2854f0572 0x7d2491c2d31245 0x1da428b4a0b8bde) (w 0x283644481f28ed3 0x17445044a0f8b96 0x1bc0fa4a098c12 0x284e2c885611423)) (q (w 0x13ea50ac1c10ed1 0xae227dc3850a76 0x189a50bc1c7021a 0x144c28883290742) (w 0x28664f283548653 0x13e250dc539115d 0x22ec2e54a1d8a72 0x1c403e8560943f)))) (q (q (q (w 0x288e29d84f69443 0x2512512c3ad07f1 0x8dc4424a278702 0x28a644c89aa910b) (w 0xae2515c53b1211 0x11bc2884a2d8216 0x199431681cd145f 0x178c28983a10762)) (q (w 0xa0c14285710aee 0x178e33c81f4839b 0x12ac29480f30a55 0xd2e4f3834b0cf3) (w 0x1062253c4a70859 0x1cc0fa4a31826e 0x1ce096813d0ac2 0x7d209ec53303cd))) (q (q (w 0xea428941e79112 0x26be4d789328753 0x1442519c13b12c5 0x9b446c4a3588d6) (w 0x28e6097873e946f 0xbc247cc8f90361 0xb344734a3b8612 0x248e2258922947b)) (q (w 0x144a51fc3b906ad 0x14242964a41875a 0xac05a4a4387da 0x3b40514a4580f6) (w 0x291e085897c81db 0x812524c26d0d65 0xe042ac4a4b84da 0x201a526c4fd09f2))))) (q (q (q (q (w 0x154c43b4a4f8aa6 0x10d420a4a518a7a 0xd9e165836694a7 0x29563ec8553109d) (w 0x29443f385390fc1 0x5b418488e694a3 0x1dba0b6c4fd029e 0x1dc2184c7d7038a)) (q (w 0x21da52bc7d9038a 0x19b252cc8750a62 0x97c12a4a5b84ba 0x145252ec50503d6) (w 0x1fca28ac0790772 0x298627c8a5f8a76 0x272531c531000d 0x20c03a82db1222))) (q (q (w 0x2761ab835501ba 0xc2a06ec4630981 0x2446168833f004e 0x86a532c4770a21) (w 0x22641c94a67829e 0x29ae29c880694d3 0x29b60a682a7042d 0xed41fe88fd0a2d)) (q (w 0x8c10d48fd8202 0xb941b54a6f8042 0x29c645d851285cb 0x14ac29480f30675) (w 0x23f61a188fc94e7 0x3c610d80f1042d 0x145a0b4c4cb02d1 0x5a4217421b9176)))) (q (q (q (w 0x7ac3e04169829e 0x4ec2398a52885f 0x294e0f687c08997 0x7b40a682a3042d) (w 0xa8e01282f0829b 0x10ac0d8845b12ed 0x139431f42f185e2 0x29d601185a492ef)) (q (w 0x105253bc88f0975 0x25c40574a798872 0xd0c21e82fc94f7 0x265e04d899685fb) (w 0x26c253ec5d102c1 0x9417949b18772 0x28ee0128a3a85e7 0x1212230c50708c1))) (q (q (w 0x22c36841238246 0x110622086b2890b 0x16c22cfc8330b3d 0x14f40d045b1906e) (w 0x2e041800a8343 0xf8a2b2c01b0ac9 0x11441464335866a 0x42619b8108851b)) (q (w 0x199207dc18901f5 0x142c3e041898396 0x1ae038806a87c7 0x26c2146c1330519) (w 0x7407d466580f2 0x3ee0f487a6803b 0xf1644583c50a35 0x21ba4d8c3af13ad)))))) (q (q (q (q (q (w 0xf8c29649d7938a 0x229a1f1c27904f6 0x16ec0874a7f8a76 0x4d40938562821f) (w 0x2a061d0890e8b77 0x28d4288851308f6 0x16542d1809e9507 0x80e2178202950b)) (q (w 0xe9a146c2d30519 0x1fc1ab43a787a2 0x21ac29c8864885f 0x217429f8872950f) (w 0x14ec3d84a8990f6 0x14ec3ed4a8b8f7a 0x14ec36b4a8d8fce 0xcbc28f4a8f8dda))) (q (q (w 0xe1c1514a918a3a 0x1dc07f88fa9527 0x10c401285a491f7 0x112c41045a594ea) (w 0x114440e4a9590ca 0x1d5254aca95088e 0x10d63a98757086a 0x2a5e21d844710d9)) (q (w 0x2a5c431843f10c9 0x11c44254435886a 0x2a542228752887f 0x72442d4a97896e) (w 0x72439e4a998ea2 0x27cc3cc4a9b8f32 0x238c05749f38eae 0x8362f8820c91c7)))) (q (q (q (w 0x1e6438689f910b5 0x1fc38445f19082 0xeb44854a9d907a 0x2a861c082a2953f) (w 0x228a551ca050545 0x1efa552c4cb0276 0x7f2553c1371146 0x9c43554aa98446)) (q (w 0x2ab60e1890e9557 0x104249cc2231271 0x16ec19444118116 0x2ac60de8a2c955f) (w 0x160e01985830ad5 0x7fe0f4822503fd 0x1aaa0fcc12f03f1 0x1bc2dd4087810e))) (q (q (w 0x11c44e84ab38652 0x196c5004ab585a6 0x7fa55bc10b0392 0xeec28b4ab9810a) (w 0x72c15c43bb88ea 0x9c455c4abb821a 0x152412c851c9573 0x2af611784fc84b3)) (q (w 0x284a55fc2d312f1 0xa241458135024e 0x182419881f30a9e 0xf5c3554ac18bde) (w 0xc403784829587 0x1684317834712fa 0x149c3e1857707f6 0x91c46d83310516))))) (q (q (q (q (w 0x15d44b986570c06 0x139427381f30bda 0x71c0e481b70216 0xfe419083fa8517) (w 0x195c30183310a4e 0x42c0f985ed0aea 0x1f2415c428b8516 0x1eb41eb871a8643)) (q (w 0xa2c19044838f76 0x2b04350428b8216 0x14443b687670d62 0x4bc20e84630922) (w 0x724272884b109e 0x214a248c28b026e 0x212c248841d0246 0x4bc09b84e50392))) (q (q (w 0x126435944918516 0x212c097841d10a6 0x149e145813709ca 0x259c231841d1095) (w 0xa2c09b84910a4e 0x1a6c346428b89ca 0x4dc42544918aea 0x59a2d0c1f30a4f)) (q (w 0x248c420462f941e 0x283e0e488650f93 0x42560c4db1015 0x294c0e48a07124e) (w 0x268c424405f80be 0x18ea493c28b09ca 0xa1c41c480f901e 0x249c272884906f2)))) (q (q (q (w 0x23e2143c28b05a2 0x2064491884b1282 0x2a841bc83811072 0x149414389271092) (w 0x2b04426828b09ca 0xa1e00384e509c6 0x20e2493c3a50ca9 0x19542a889bd074a)) (q (w 0x1b4c416884f1032 0x212428984e50fea 0x1a6c2888a3508f6 0x23ac0f985750c06) (w 0xa1c14584e5026e 0x16962d288568cab 0x144c3358409124d 0x25542ba86030d36))) (q (q (w 0xb7c41c4927850e 0x212c513884f124e 0x1fd4369882d1032 0xa2c27286550b4a) (w 0x195627284e3109a 0x249e32a89230da1 0x249c42586251071 0x2122312c28709ca)) (q (w 0xa2e145892789ca 0x424d1c8eb109d 0x20c436d81c9023e 0x17ac2bc89a310ca) (w 0x180c144854f0b42 0xa1c27284e709c6 0x195417a8a950062 0x47c2ba85a0823f))))))) (q (q (q (q (q (q (w 0x12340d8411f89ca 0x235420e82a30ee2 0x47c24884e50a4a 0xa2c1bc84f70aa2) (w 0x189432a82f5050e 0x202c27284e3109a 0x1074433411f89b6 0xa1e4e589788363)) (q (w 0xa2623984470b31 0x1eba145c4470829 0x16862a4848d851e 0x189643287c91041) (w 0x206c2f686391355 0x1fc49181f7104a 0x1fdc5604655826e 0x1f24272884e8f93))) (q (q (w 0x1f6427384e50f5e 0x18623e4c11f09ca 0x47c340461994d2 0x1fde32a88688d03) (w 0x7da4d1c5a110a5 0x4dc2238471114a 0x1684429884b03ef 0x1f2456084e509ce)) (q (w 0x16922d0c07f0d02 0x23e22d2c40d0fde 0x12dc29285a50546 0x2b042d086810f92) (w 0x25bc50586208b4b 0x47c27387cb0062 0x18863e48ac100fe 0x152433f89f91049)))) (q (q (q (w 0x149447c82e90c42 0x18643e48681096e 0x16962d08ac10b4a 0x1ebc115851909f9) (w 0x169447c84e709ca 0x12dc56085250b42 0x213436886810f92 0xcca2d0c4e509c6)) (q (w 0x8c218433389ce 0x2a8c50282f10b4b 0xccc1158969109a 0x168427284e30a4a) (w 0x58a2d0c11f0fa2 0x10720b1c5eb0af2 0x168440544c7898e 0x268c34045a189b6))) (q (q (w 0x212a30cc4e709ca 0x13942d0861911d6 0x139452a848c8b43 0x47c2d087d109ce) (w 0x1d1c08fc4db1016 0x139c3d38abd091b 0x186646389548b43 0x7142f3c5e712a9)) (q (w 0x1d4c4078abe8c43 0x1f2655184308d03 0x76c53780f100a9 0x1f043b881ed029a) (w 0x5b408585230c42 0x20e41c488490fb2 0x263c053814f0f92 0x13942d0848d045e))))) (q (q (q (q (w 0x13e42a2884f0c3e 0x156272848d045e 0x20e2078c9f90e99 0x8bc0a784e50f92) (w 0x253c429414d891a 0x15403f84e51092 0x239c3a74055829a 0x47c27280551542)) (q (w 0x1394271884d0b42 0x136c40584e70f4e 0x47e298881280ab 0x9a20a6c0551025) (w 0x1a643dd416d863a 0x123633b871a83b7 0x204a291c2bb0c55 0x13b43ec45a18a16))) (q (q (w 0xeb455a46218f46 0x19f633e87608cef 0xad405980e512c1 0x36c54147a3836e) (w 0x6dc0e385f30d36 0xc842f285750c02 0x1bb409b81f3141a 0x42c02a88371022)) (q (w 0x36c4958a128f97 0x75e30f81d68fdf 0x251a0e8c61f03a1 0x187c4ed480f8c3e) (w 0xa6630f8298918f 0x7520e7c61f039d 0x187c0d041d58c3e 0xd2e30f834a8343)))) (q (q (q (w 0x17820e9c61f03a5 0x269c167461f88c6 0x25f4036836909ae 0x118c1ce89191042) (w 0x9e452c85110a26 0x1a6c15c82b50392 0x17b42ba89730c06 0x39c04f49198216)) (q (w 0x168c4dc8ab706e6 0x20942b381c90062 0x42c374880d10ea 0x180445d832881cf) (w 0x7244b38a2d08ce 0x1fa441085bb0acf 0x259a2d1c8150d8e 0x16bc05946c7911e))) (q (q (w 0x13bc23180990a22 0x13be2788427083a 0x213a2d7c3df11fd 0x13bc374c86d09d2) (w 0x201437080051426 0x6dc0e481c71066 0x39c2d180310d8e 0x1ec037812705be)) (q (w 0x15448c81f503e6 0x53429c84f50a62 0xc8240ac10b040e 0x21d443481c9026e) (w 0x3a41a383fa91ff 0x28d42db859f0c62 0xe844198805150e 0x144c0db81c90762)))))) (q (q (q (q (q (w 0x1a6c2a782b9056a 0x17b42ba86570c06 0x14e408588ff00aa 0x159a1fdc14d0a62) (w 0x20c436d87fd0ac6 0x1bc09b812713e6 0x7bc0fa81f300f6 0x2a1c51a890e8acf)) (q (w 0xec41d080e5100a 0x236c05981b70392 0xae415a8513048e 0x180c34d80310a9e) (w 0x15d41fd89730cae 0x205447f85670bda 0x14e429880550216 0x14f405381ef048a))) (q (q (w 0x153c3f743fb829a 0x1a842f986091412 0xc4228868d0d2a 0x1ec09382df1036) (w 0x215c24881f503e6 0x217c42d8a9911d6 0xfec36b87f9105e 0x14ec29c853100aa)) (q (w 0x29c0f78245040e 0xfee3a3814d0a7a 0xd0c22889e50605 0xb7c30d87d30062) (w 0x23ac3ee868d0d36 0x1d0c5288a8d0fca 0x14f4298805507f6 0x7242f34303829a)))) (q (q (q (w 0x7d21fdc875108a 0x180444488bb1566 0x259c516832108ce 0x72441486cf0fe2) (w 0x42c1fd85f113f2 0x3121fdc0a703de 0x24ac3e081ed0a16 0x9e406f83a5121e)) (q (w 0xae4289866b0812 0x180c34d854f0022 0x216c54c89550aea 0x1fe4417883b10be) (w 0x1d6a233c3fb0dae 0x119c3a880f181e2 0x1f944fc87d688cf 0x3c2248c055151a))) (q (q (w 0x119c24840f187f6 0x29c0f782450606 0x14ec29c853d0a62 0x298c0a64303829a) (w 0xff41c783e687f7 0x6ec2b886511402 0x180c4ac8abb0572 0xd0c2f685750cae)) (q (w 0xf9c27687a68923 0x3a41c785710ca2 0x91c46d8a0107fa 0x195c15a87eb0686) (w 0x1a7c16f86090afa 0x1a340e581bb0d42 0xc0c11780550d8e 0x213a2f3c3fb0216))))) (q (q (q (q (w 0x179c367c7b709da 0xc0c117814d0a72 0x1ff44ac81888bcf 0xe843d988310db6) (w 0x1444289847108ea 0x1fbe301869b145a 0x14423f8c43f12cd 0x1fd42b0443f887e)) (q (w 0x7cc2c8884b025a 0x1b4c0fa806f00f6 0x6ec0e584ed12b2 0x10fc3508609105a) (w 0x15d43d384ed0fe2 0xfec181822f0fde 0x53429c86cf0bce 0x53221fc303045e))) (q (q (w 0x14f43e8843f14be 0x27e4368443f829a 0xc0c11781db0ac3 0x179e21f814d0a62) (w 0x1444238888f10ad 0x1fc64aa85750d36 0x76c2f885e71076 0x14ec181822f087e)) (q (w 0x29c0f785310a72 0xd842124303829a 0x140424c851b087f 0x8bc3dd876109ee) (w 0xae40e481c50e8e 0x126608585750c06 0x10c41ae8211133d 0xd761be82a30842)))) (q (q (q (w 0x83c16580510965 0x146c1b6848b133e 0x241c1ae8ac30a02 0x49c073436d89ee) (w 0x13dc1be836d0eb6 0x7bc1228303029a 0x27ea073c2ad014e 0x7144f582b9093e)) (q (w 0x118c3d487610686 0x241428d837d04e6 0x1c6c24184f70a02 0x1bc073822f0f76) (w 0x7cc036807b00ee 0xc0c0a6849903ea 0x39e08584b706a6 0x120e28086931401))) (q (q (w 0x1ea2245c75b0e92 0x122c11787bb0906 0x72413c84f706fa 0x195c30182b9056a) (w 0xc0c0a685ed0aea 0x1fb439d44838216 0x9cc482448b93c2 0x23fc3ad44998a02)) (q (w 0x12ce327848b0932 0x1c6c24c813b0ec1 0x12cc11787bb0f66 0x120c0fa81f300ee) (w 0x12dc181814d01ce 0x127c4fe40e78216 0x118c3e089eb04f6 0x126428d826114ae)))))))) (q (q (q (q (q (q (q (w 0x1dc2468ac3120a 0x14041a1849103ea 0x76c369882d1032 0x81c27684f706fa) (w 0x53402a810b01ce 0x2162073c2ad0606 0xde442484e906ba 0x242442f448389ee)) (q (w 0xc0c0a684830923 0x29c0f7824501ce 0x4dc01c4483855a 0xdf43a8881b10ae) (w 0x15e424184f706f2 0xe607383030bd6 0x120e24584990c9d 0x13a4437436d86da))) (q (q (w 0x1dc1b684908933 0xe40fa81f300da 0x53405381ef048a 0x39c25b82ad0606) (w 0x212427687b08073 0x1eba259c3790923 0x12cc27b45e789d2 0x39c01c822f0c9f)) (q (w 0xc0c27b40398606 0x1d5c0de812281cf 0xfe41ce89830a36 0xad413c852d07be) (w 0x15d432b86030572 0x48e20685010bda 0xdb44c1848f087d 0x7d40f9806d00ee)))) (q (q (q (w 0xc0c0a680550246 0xab405381ef048a 0x2a5420a41238216 0xdb63ab886513e6) (w 0x1a4e3b884e90eed 0x1d4c3a48a790ea9 0x12542458693037a 0x146c231836d138a)) (q (w 0x14b41ef83f9073a 0x180c15c82b504f2 0x17ac2ba86571142 0xa8c28081ef0bda) (w 0x7cc03b848286db 0xdf4091836d03ea 0xe4181814d01ce 0x126442941238216))) (q (q (w 0xa8c27489d686db 0xfe643a89bd10a6 0x212427489c510b1 0xde41be82a310b6) (w 0x5341fc812301ce 0x2132091c0390606 0x179a1fcc7b509da 0x27141fc448389d6)) (q (w 0xa8c24cc6cf0906 0x48c11784f706fa 0xe6181814d0072 0x2074091c031136d) (w 0x13a443147ed826e 0x13a442448159096 0x13a43a7482990b2 0x10ec40f483b8eaa))))) (q (q (q (q (w 0x10e43aa48638896 0x212a21cc8630e92 0x20623aac7b309da 0xaca431c7a909da) (w 0x171430184c307e2 0xb721f8c5eb0aea 0x15bc17f84750c26 0x186c03783750a22)) (q (w 0x49c3f689b91176 0xc43008603026a 0x207442582b90642 0x23ac0e486db0ffa) (w 0x20ec4758814826b 0x107430f85ca85ff 0x206c228803102ca 0xde401c81c90d8e))) (q (q (w 0xdf41518431027e 0x215a1bac0e70e8e 0x23ac54a81350216 0xa6c25d4135896e) (w 0x1d4454b83430537 0xdd409a87490cb2 0xde401c84b706a6 0xdd6073837d0546)) (q (w 0xb44037824b0b45 0x222430d842503ea 0xc84300860308c6 0x7240858a2d12ce) (w 0xdd417f883b1052 0x12dc073837906fa 0x29d4218424b8072 0x8bc1bac48307f2)))) (q (q (q (w 0x39c1be82a30496 0xad419a8a00884b 0x195c4ac893b0b82 0xcdc509856f0c12) (w 0x4b416386a10d3e 0x12ec0e581bb00de 0x7d40f984130a22 0x11142e38247148a)) (q (w 0x16ac2ba865f08e2 0xd0c21287ef0eaa 0x39c1be848310c6 0x92c117864f0216) (w 0xe418184f100aa 0x207c27488188497 0x164c22a8312866b 0x144c2b283b10742))) (q (q (w 0x25cc34d80b30a22 0x7cc2f685eb0aea 0x15aa189c9b700f6 0x49c2dd800509de) (w 0x6f40db813f0626 0x10343638431038e 0x26dc037807b00aa 0xe842cf40058216)) (q (w 0x11ac05985130132 0x71c0db869b08f6 0xc842ba88a50b52 0x27cc54a8567141a) (w 0x42c018800510ca 0x1d5c42d884f1042 0x271441988050dc2 0x7bc12282070546)))))) (q (q (q (q (q (w 0x1a4a189c2ad014e 0xc840de84259196 0x130c09784248987 0x20a4085883b0dd2) (w 0x39c1bc837d0626 0x10960a680390496 0x144c16380e51501 0x2cc46d8417056a)) (q (w 0x1a6c23d846b048e 0x25cc32b88a10c06 0x15d445281c7036e 0x7cc19085ed0bd6) (w 0x109440a8439026e 0xcd441480310216 0xe40a683131076 0x39c1be83790496))) (q (q (w 0xe411784988073 0x92c073837d0546 0x13b439f4039829a 0x6de3a1874f0456) (w 0x1d52125c4631125 0x1f7a189c7dd0456 0xfe2212c7d909d2 0x109411584398906)) (q (w 0xa8c38e82ba88f7 0x29da24cc47b06fa 0x39a261c34308a2 0x188224cc0390932) (w 0xe424c822f047e 0x22841ce863c8073 0x4dc28085eb11be 0x2074412807f12aa)))) (q (q (q (w 0x9cc28f4499902e 0x237c07f839d0e5e 0x2a7441e8501136e 0x29c09b848b10d2) (w 0x122c507862e8917 0x10ba245c4990062 0x24d41b6442f873a 0x205409b841508c6)) (q (w 0x118c21789348933 0x21b443a8865154e 0x10be4aa85ed0c72 0x67c306864302c9) (w 0x1f1c1de83ab0c46 0x20521d5c07f12f2 0x12d2277c3351246 0x2aec15c80e5032e))) (q (q (w 0x25444c48013056a 0x17b44b9807f0216 0x12d64aa85750c06 0x12ac0d9830709a1) (w 0xe43684593938a 0x17b431c83928b47 0x17062d1839392aa 0x20e230fc3811051)) (q (w 0xeaa31ec83f09d2 0x180c34d82b30cd6 0x3e44b986390af2 0x15d41db83a5020e) (w 0x193e4db85ed0bd6 0x24d2349c1c51459 0x217c09b84470d12 0x2a54245468990ae))))) (q (q (q (q (w 0x28b434483810917 0xc0c0a684b70392 0x1a262e080e70072 0x1de43e0815d01dd) (w 0x118c1398261082a 0x1ccc28089350a3e 0x219443a883313e6 0x9e409e80068e3b)) (q (w 0x12ac26881b30562 0x1f7c18382a28fbf 0xe7c009871d138a 0x7bc08589511332) (w 0x22842ee88df073a 0x1f1c2ba86030bd6 0x25cc1c88639063e 0x4e03f89550bda))) (q (q (w 0x6f4064838d01dd 0x1dcc44e833b0f82 0x19e42948463054a 0x147c09e84950956) (w 0x4dc16c8501126a 0x215c42f885b105e 0xc0c0a681ef0026 0xc7c3e385dd0b82)) (q (w 0x25cc1c8863912f2 0x15d430186890bda 0xe744aa85eb1142 0x168c03f80e711be) (w 0xe044e2848a8027 0xc0c0a680131542 0x4e2e080e70072 0xe0407c8a950755)))) (q (q (q (w 0x215c15c82b30cd6 0x12dc0fb81c91062 0x1a6c30185eb0af2 0xe4431c831f0aea) (w 0xeb44aa85ed12e6 0x7de03f88df074a 0x7bc2f883810c49 0x1ffc2b243ab814e)) (q (w 0x142c3e0827d0aba 0x55c04c82790a56 0xe444db80af0562 0x84c216448b905e) (w 0xc5c24e46258a5e 0x87c154833b03a2 0x2ac0af813f094e 0x18941ef8377011e))) (q (q (w 0x118c0d984150916 0x195418384cd09a2 0x83c42b813705b2 0xba40128aa11092) (w 0x7dc1d589c50956 0x4c28683ad074a 0x170401c8303029a 0x25cc2f2855f11be)) (q (w 0x180c2f588a10af2 0xc7c4bc87c70aea 0x1fc4aa85ed0c72 0x1f82009c5a301ce) (w 0x1f0422380ef0b26 0x9cc13084150eca 0x140449a851f08c6 0xe7c067871f0fca))))))) (q (q (q (q (q (q (w 0xe043ed89b11356 0x248c09b82d90fa6 0xc7c00987d50fba 0x177445087c712f2) (w 0x17ac1ce89730c72 0x1fc4aa88df0bda 0x39c181814d0b46 0xac2009c5c10456)) (q (w 0xc1c13c84d10366 0x1d5c4e284ab027a 0x42c4fc84b50eb6 0x2afc3a483810ea2) (w 0x17b42ba86390c06 0x1d2c3a6875312aa 0xc0c0a680130e86 0x170411580e70072))) (q (q (w 0x2ae01c863c8027 0x53425b84350931 0x1fc46f839d0606 0x2ac4aa85eb1142) (w 0x262a067c5c10026 0x140449a82790992 0x10ec0ae886f0562 0xbcc18588150932)) (q (w 0x118c49a41d1804e 0x207c3fb881d154e 0x42c4a88a4703a2 0x237c1ce8303029a) (w 0x17ac450897300fe 0x25e416885750c06 0x2ac4aa85ed0c72 0x215c491881a83a3)))) (q (q (q (w 0x74605581d10c3e 0x10bc0e8838109dd 0xc0c0a680ab019e 0x2ae00985c101ce) (w 0x168c4fc861f09dd 0x4c2e080e70156 0x4c41d801308f6 0x1eb427688388027)) (q (w 0x33e00980390157 0x12420e8c5010e45 0xe4c06741f78702 0x76c0e8848c841f) (w 0x914181814d1332 0xe7405381ef0026 0x25542f6863911be 0xc4a0e8c0cf00fe))) (q (q (w 0x39c0fb88631246 0x7bc0098245055a 0x39e067820f014e 0x18e407389ab03a1) (w 0x33c03f89550bda 0x4c12282ad036e 0x10ca009c0a703de 0xaac4f381af060e)) (q (w 0x4f433c89df03aa 0x188434986cf0956 0x147c13982610cfa 0x76c24683f90a02) (w 0x13da067c4f70906 0x237c1ce80cf0712 0x17b431c899900fe 0x168c4aa85750c06))))) (q (q (q (q (w 0x8bc1f9814d047e 0x29c18180390026 0x33e0fb84f68073 0x218c55f84210ea9) (w 0x18e4073c97905a2 0x33c2d189550bda 0xc0c009822f0072 0x26ac06780e68073)) (q (w 0x25542f686390072 0x4c11785a300fe 0x14c442240138606 0x1545028039908e) (w 0x14e407887d6819f 0x15450288470f0a 0x33c28683f30026 0x3c43f240cf8026))) (q (q (w 0x14e41f980130f0a 0x33c1a9814d0a62 0x33e067807f129e 0x39e298853b10bd) (w 0x13c402a8a051085 0x39c4c9887c836f 0x15542a88a4c81cf 0x746073850d10c2)) (q (w 0x14e429d84671519 0x39c28681d10a7a 0x15406781b706a6 0x170c33f40cf8026) (w 0xc41b983710166 0x29640858ab710a6 0x14e43f2875b104a 0x39c0a685310a7a)))) (q (q (q (w 0x1e8a0a6c0cf00aa 0xc8430085a9038e 0x21ac09b87cb141a 0x42c2ac84b7000a) (w 0x1bb41f9850d055a 0x13a443888371022 0xbc443541b780aa 0x6dc52884b711d6)) (q (w 0x2a8c42a84e910e2 0xc437782070026 0x21520dbc055104e 0x27e442341c789d2) (w 0x1543ae81b703a3 0x1b1a0dbc14d019e 0x4d61f981350392 0x2a542b389f302c5))) (q (q (w 0x1f24018813f000a 0x213c41088050dc2 0x7bc09a86e91066 0xfcc0788aa3040e) (w 0x1f22002c0130a1a 0x14e4078883b14ea 0x6dc0a6850d07e6 0x196414d41358026)) (q (w 0x1d241a18135152e 0x2a8c002883b0eae 0xfcc28680cf01e2 0x4c0a681b70a72) (w 0x127c23184ba800b 0x1f74212842b083a 0x23ac55184510686 0x29443eb87d30e86)))))) (q (q (w 0x33c0098055000a 0x27e40db853d029a 0xde427e4005829a 0x255432789c881e3) (w 0x3c4423807f80fe 0x21dc47581c908a2 0x15542a880310fce 0x20dc3ae8861104e)) (w 0x534067801300aa 0x135800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257819062173820),(2,77682671213039729127104537),(3,2064508),(5,46732801024005),(8,1441214007528112169),(9,136901613232153),(10,9445872513898734067869),(14,500914421643819637894367853433639535886352),(15,28253823080),(25,9740205143287027277828),(26,9740205152083120300036),(27,828759099802067089),(28,9482747966750614061140),(32,25942680003083386629978382538154258800297690316804),(35,544997681681211424),(37,14942214005766452543494),(42,8523259929),(47,53175123880256563309847038255033655337),(53,15237393441090730926099),(57,973113961892958792121441296390),(63,1393950399820004607169122482467547017409404936),(67,117108257234972),(72,154485746286624),(75,1582191373794443236556237485244420),(78,3925393955577719718070258935187099485493985303),(79,10256777044239291965458),(81,10604445847),(82,12215107735),(85,14228570196),(86,9445872513900143747292),(98,137451705655474),(99,122610177753243),(102,90673421170501635002310673),(103,77682671294112773521711129),(109,1441324508446679071),(110,13577871053491706396720),(112,1139514621720625180),(113,128654404575399),(115,1157562001888608352),(118,10403119255),(119,27404360062709763976092039114932252269254893764612),(120,136904298897592),(125,12148170806),(132,153826074712310752356334116195437035700228),(135,1947304454500553425822304321011718),(139,88521223381088),(143,141304224751742),(145,2693463348083981230100),(148,13134568226422339739683),(154,77682855977726292731011097),(158,1148557009375518910),(165,10847144912193109418018),(166,77682671213039730939043865),(168,100067236446375),(169,126455515512999),(180,77682376281323830402015401),(182,1126028564334477490),(193,1121499123700572329),(195,13134536690777708634148),(196,517249969199395741771411336494911381028870),(204,10920972448372451778596),(208,77078208348275562740187270),(210,128452426897000134244384806),(212,1076457628526428294),(213,3136239260594820349977),(214,16040427691),(216,136355280519268),(220,137451705655477),(223,15237276342003666550819),(227,17046683751),(230,4237311745022750506392440503135045280143114246),(231,869292046472691846),(232,76774611532538484479139865),(233,869292046204256390),(235,1085473624947933318),(237,16912924796),(240,77378373745326615426236561),(242,3023169),(243,27984830484),(248,1955517018993661739016),(251,1121515617717239904),(252,1387137825308483604),(255,846777347407552660),(257,103366240927802),(262,1860020734655774742),(269,229256563884124),(284,959366238378991769),(291,153933775577095),(293,9445872513899069874285),(296,1157565308946219104),(300,9335178538108912672955),(308,16778674310),(320,1531270607113756691),(323,12544848945534340603929),(324,1603343596529229865),(325,13134590746619499847716),(326,34155881083312061513310249),(327,140754200043703),(328,76473007383987337445023768),(329,1157564200911765600),(331,106115691405438),(332,869299743725060230),(337,1638599),(349,127006882054312),(357,1613958),(358,199),(359,1728646),(362,869298094457921684),(365,11953940561512800755716),(366,11953940565911115702276),(367,15369674953),(369,15369666760),(370,8412688192243150422164),(371,125358554316997),(374,179227241021511),(375,12913288357932669026334),(377,1884359),(382,99136086636484343517200452),(383,8486529186988800483381),(384,141304224292990),(388,7822284272946888998961),(392,980472087565787576298069237766),(394,1679494),(396,1794182),(397,1925254),(398,128657491853447),(399,186922681606164),(400,292763116058738720),(402,12987016787982040080461),(404,119697676230352541602922562),(405,1148557009912266936),(406,12215189544),(408,1441205211435089945),(409,1491071),(410,15436677192),(412,7),(413,123160269373598),(414,12913288357932668993566),(418,12396644407632368042000),(419,12396716465226405969936),(420,77380144799411771899715744),(421,5192928283521619269470572959350918),(424,14631469267),(430,5172640921855210058741993948258487),(434,125908645748885),(435,990910679573217414),(438,16913318012),(442,15369552054),(456,10330469437794794242065),(459,1153061707172241598),(467,9445872500152691040382),(468,208915598630941),(473,12987016787980898795549),(477,1711436585461456925),(478,3791507817615253956627998588333557120564887568),(482,9445872506202085826686),(492,1135030266232471708),(494,28186746972),(497,9445881505694423179319),(498,136902688022681),(499,12913288357382577635358),(500,13503584176538450182190),(501,13503584177088541540398),(504,6267898469906725157133851529060400),(509,1157562001753808921),(516,1711436585461522509),(520,959372835784401053),(527,132506520682669),(530,15436611648),(540,1884342),(543,1062975420973654229),(544,139104126631980),(556,1860047126492176426),(558,5192928280498603559502268958359721),(560,1148547663124029610),(562,1445708812404367385),(566,13134563722822712401961),(577,1491047),(578,99516339626068),(582,12215091228),(584,15033876576),(593,1148557009375551696),(594,140754199961769),(599,12949965645805820968966),(600,1148544911861530792),(601,1121515618522546272),(605,4612194985665668907088),(609,69215615367923185182384169),(611,141303419363557),(613,13134590743870720876589),(637,1148554809278136473),(650,563009332753702937),(652,125908645650631),(656,75263897236613932058509340),(657,108863866339430),(659,1026867997597573157),(678,8855288435223476666396),(679,1441187617638129681),(686,554629177676250378731163729936),(687,3383639),(688,954831846989275161),(689,14647012050793696116740),(690,1764762774112797123438590556241924),(691,51180146180575574918378442269368066073),(692,14794766178158820032578),(693,14610172612439680614406),(694,3318039),(695,15089733908562725355524),(696,15089787958356128956422),(697,3136252773042634358804),(698,3449141),(699,14351918195407746891782),(700,3481897),(701,3514653),(702,3547417),(705,1582206226354241226135316910358532),(706,3350793),(708,3219725),(710,3350797),(711,10200997912),(712,14462598659850004201478),(714,14794640053176776130566),(715,1896038535417593891),(716,13134568226422339772457),(717,1860009738398629923),(718,3186967),(719,594245072691046850945888796688),(720,16845856894),(722,15503769735),(725,3449113),(727,1004371442890670112),(728,628911625031406149845175746576),(729,3219739),(730,3416349),(731,14499618272979467206722),(732,3547421),(733,119988322805682997972582406),(734,1932095923363209242),(735,1914090322020622378),(738,3481969),(739,4612194980715987279920),(740,3350823),(742,3449129),(743,4464440864347657674784),(744,3547433),(745,3219755),(748,3416365),(750,3481901),(751,3547437),(752,27985420396),(753,292768064196575252),(755,12214657078),(756,20738580605),(759,3547445),(760,72543814273084859612110960),(761,3383611),(765,3350847),(766,79),(772,3547457),(773,3187015),(775,51176860029092451087154848689996038150),(776,3252549),(778,3187039),(779,846776247090618516),(780,209462669778969),(781,3449161),(782,1867876),(784,12886392896),(785,14352044320389790793794),(787,14610298737421724516418),(788,435612606518830329311242388146318550966278),(789,1884262),(790,15053020595190753755202),(791,3837161484502868197384),(794,2793753),(795,68725584339012),(796,3514709),(798,15436775508),(799,86),(800,95668115996806),(801,802215371406632653983806726148),(803,990909030103941254),(811,3514721),(813,194068164771872),(814,1878060425221546020),(815,3449189),(816,3121509),(818,4612068860131788660758),(819,1130524467246309524),(820,1153061708514549982),(821,208915598811243),(822,136901815623861),(827,4612194980717128228937),(828,9445881521099398504607),(829,2292179711696774761222180664901661),(832,68914970206888733425598489),(833,141304358903904),(835,3449209),(837,9445881516151260635344),(838,25503244413),(840,111225344855152482161532973),(841,11806425167262682292249),(843,68727597760604),(844,16912449591),(849,136903694672053),(851,1245208),(853,1277980),(857,1409068),(858,12080586804),(862,837765198806908986),(864,107598567364772951415431204),(866,1441187619047579689),(867,8449171789043072368665),(870,140204713124024),(871,16107618416),(872,1736788),(879,12080046132),(884,16108011632),(894,196271215050844),(912,37783101282034713109012505),(915,37783101264013717529763865),(920,4612122914324849606681),(931,1376296),(938,15302312036),(945,1008892082800304153),(948,37783101313563760603562032),(957,9445732885816805687392),(961,828762948696850584),(962,140204444229816),(963,11806425149668885504025),(964,1474612),(966,1121496924677316765),(975,1085476373927747636),(976,101167352160404),(979,1490998),(991,13134568225872584024105),(992,1523770),(993,119688341966159519812812806),(994,68725651447828),(995,186922681524244),(996,1121523315103957158),(998,140204444491977),(999,89469292342050336423616548),(1000,1572928),(1013,1638472),(1015,1039938548486615319690837762073),(1016,67704458093397201327136793),(1017,1835104),(1021,9408681751889541742742),(1025,17047715964),(1027,1966192),(1029,2031736),(1031,1148524020670529670),(1033,2080894),(1034,15436906596),(1044,15436873824),(1045,954858789118541908),(1053,15436415016),(1057,9482581286284998475860),(1073,13423263816),(1087,12986944727088997072925),(1088,563005485268770889),(1089,136903694655657),(1090,1121502422235496621),(1091,2271823009066154195719340926566406),(1092,3416373),(1093,16980598910),(1094,68727597793384),(1095,1876077),(1096,9445872513899807908021),(1097,9445872513899808170197),(1098,2150158270771006118228631549427716),(1099,103366241173525),(1100,3416405),(1101,2793793),(1103,1535763211222384672),(1104,3481957),(1105,23958298660),(1107,140754199961781),(1108,31434469602905265302405128),(1109,544992733878943776),(1110,84627943648315082530856985),(1111,140754199945385),(1112,959367887847833753),(1113,117110270763161),(1114,77380144799411771899379857),(1115,1153058408100200601),(1116,1153058408100192409),(1117,3416445),(1118,3121473),(1119,21542969436),(1120,563000535318773792),(1121,209461327675424),(1122,13134644787616005070889),(1123,1148522920622030982),(1124,169331569106985),(1125,16175112365),(1126,176477790969876),(1127,140754200043701),(1128,140754200043689),(1129,169331569106989),(1130,169328347815977),(1131,842272648067260564),(1132,959370086871089309),(1133,193520556695584),(1134,208915598581789),(1135,50583239565332),(1136,1441187619047448601),(1137,1391629878721429524),(1138,15680763849097576513584),(1139,127006882062505),(1140,84633994675830989344940040),(1141,563012082606710825),(1142,1121500773102297238),(1143,10330604558978157584404),(1144,136903493353625),(1145,116010826244244),(1146,8117540287062052610196),(1147,563007134804320297),(1148,1144046262251462854),(1149,2398315446753187569689),(1150,37783101313559911037378585),(1152,1589806406750830624),(1153,209461327560736),(1156,140754200305877),(1157,4612172457769041264672),(1158,136901480063124),(1159,2150158270771006118235229424582662),(1160,905332382189002761),(1161,833265447134494760),(1162,8117540287062857916569),(1163,959370087072440473),(1165,824258248752439446),(1166,1139547609419489464),(1167,1153058407294894233),(1168,16980418733),(1170,19647332203720035019259924),(1171,15033426016),(1172,229253879078937),(1173,1441187618846269481),(1174,3416421),(1175,869295345141883030),(1176,176477320945689),(1177,208915598712877),(1178,1153061709319864540),(1179,9445881522748665856173),(1180,842273747780346025),(1182,1139511872942653613),(1183,1153060609606656197),(1184,139104396026052),(1185,140204713124056),(1186,136905372737752),(1188,11843318661460032880688),(1189,9408979025753261441212),(1190,3449173),(1191,68725986992148),(1193,468429891147571236),(1194,169330495365145),(1195,68725651185700),(1197,16980467941),(1198,140203907670216),(1199,9445872513898734166197),(1200,2555776747748960717202868393869318),(1201,66527433236516),(1202,563009331411681312),(1203,4612172460517820334105),(1205,4612172442925231693872),(1206,4612194960923368546349),(1208,2629913),(1209,3514649),(1210,4464580457792821968916),(1211,127),(1212,1531270607113986073),(1213,1153058408905498777),(1214,10330505466592283009044),(1215,140754200305865),(1216,84628386370166254490329113),(1218,1531279404348022804),(1219,140754200109209),(1220,10330613566177009647636),(1222,136902688047257),(1224,12987016787981905764384),(1226,30527332484806378459922440),(1227,84628386433217747979804692),(1228,1531277205324406809),(1229,4464580493529634439197),(1230,8523251547150365376681),(1231,140204712804530),(1232,1153058408905744568),(1234,4612194984565888647216),(1235,104465887019143),(1236,1535745066797285396),(1238,842274297536200861),(1239,4612172464368526925860),(1240,53332018634781),(1241,7969952814327913685140),(1242,18858024980),(1243,238708374114566152),(1244,2398292919958219440136),(1245,102816485318804),(1246,140754200207561),(1247,208915598680093),(1248,17047142526),(1249,1121499673456353428),(1250,140203907670214),(1251,111225344864159682825420845),(1254,111225344855152483302449200),(1255,27918278760),(1256,563009333223923780),(1257,1531353631046729813),(1258,100065759666200),(1260,1491065),(1262,12885893184),(1263,15973802119),(1265,2080889),(1268,111225344864155832655675433),(1269,5192928283521507985457252730798112),(1270,1106041),(1271,13577880060690558484528),(1272,140754199847065),(1274,8412471985915394564120),(1275,777511577262181312730958626834),(1276,563003285439946777),(1278,279807698323392388059248328736),(1279,1582216129874555527191914881269764),(1280,12987016787982039982112),(1281,23690453084),(1282,136903493492920),(1283,89464680070535919931039782),(1288,169328347652115),(1289,419240837358325359305714266051415610802180),(1290,309519165960714326864380141609),(1291,1441205211434917905),(1292,186932345405525),(1293,1148554810351853737),(1294,140204444623032),(1295,3121449),(1296,118780098020886115820675078),(1297,140204444491992),(1298,12987070831177568526368),(1299,136905372737737),(1300,1878069770600488980),(1301,140204444491989),(1302,1441205211434975257),(1303,208915598762029),(1304,107598382910851808959569961),(1305,544992736294903853),(1306,208915598762085),(1307,959366238379024541),(1308,6715371477258046119973),(1309,14564253833),(1310,15503646889),(1311,1531292598487195668),(1312,208915598680149),(1313,1153061707440677054),(1314,10330505473189352775685),(1315,84628386370172851560062996),(1316,103915996815404),(1317,828761848849604756),(1319,141303955857520),(1322,1157562000948772928),(1324,9482747982143776850032),(1325,1121499123834855581),(1326,1139515171880214682),(1327,141304358969440),(1328,140204444156000),(1329,141304358969468),(1330,208915598811181),(1331,8523224525002509721750),(1333,141304358969456),(1334,9408668240540568248489),(1335,101167352135815),(1336,27985420380),(1337,9445881521099197120730),(1341,1445673074249875476),(1342,15975348768584749072420),(1343,1148554809278128309),(1346,1744480360882367976155257424183302),(1347,9482747975546706985060),(1348,9482743415871583944800),(1349,9482747950257939415094),(1350,9482747955755497553984),(1351,1157562001888378887),(1352,1153060609606656188),(1353,136903761911961),(1354,1080989268317118505),(1355,8412616109903590531145),(1356,8855446054062535483441),(1357,8855247895676850700337),(1359,37782916796572980434305056),(1360,136904298930375),(1361,136903493476536),(1362,508963389520125997),(1363,486445391383273513),(1364,846777347407757481),(1365,139100905971740),(1366,144294678971646624732516993322805295824902),(1367,517249969057436205706030645409664917979142),(1368,11806353092075116109849),(1372,1139511323186667673),(1373,1441214009675620369),(1374,136903694672041),(1375,12544240880419003080729),(1377,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c0b28a1f0a21 0x20a43e4841d027e 0x114447588570026 0x58e40d803110b6) (w 0xc40b1807f1085 0x20bc54c88eb08a2 0x2a3442d87511036 0x4d429e85390a76)) (q (w 0x154067814d000a 0x1544e0800589e2 0x159a067ca6300ff 0x28b430088890d8e) (w 0x4d40e486ce826b 0x33c002832d0c42 0x1fe03f85390a7a 0x4d62aa853d10c1))) (q (q (w 0x15720a6c4b309f9 0x19ac2a78283050a 0x14ec42d87510022 0xedc1d288550a72) (w 0x15d4301869b0a26 0x2a340a6884312aa 0x1fc54584ed026a 0x13c402a8005019e)) (q (w 0x53c3e440058026 0x2154274887100ff 0x12dc0788558819f 0x4c1fd82ad0a1a) (w 0x13a40b4887081e3 0x3c443b8aa310aa 0x3c602a80050026 0x118c238828710d5)))) (q (q (q (w 0x18e434d88770a22 0x21842f685750aa2 0x3c442389f912aa 0x21c2078c3fb00aa) (w 0x33c0e84163838e 0x15407887e7026a 0x33e1fd80050026 0x4c002807f0c55)) (q (w 0x1fc274863e80ff 0x1fc2b083fa80ff 0x3c43f8884281e3 0x1540f7807f0be2) (w 0x287405383fb09e2 0x1fe067853b0026 0x4c03f8aa306e9 0xad407280b2819f))) (q (q (w 0x5bc5098609004e 0x6ec35082c7066e 0x104c25d81b30396 0x111409685c70a22) (w 0x1d54123834308e2 0x4c502810b10c6 0x1ec32f85ab000a 0x1fbc2ba81f303ea)) (q (w 0x1b3c1fd807f019e 0x4c02a89c1143a 0x1fc4fc80ab00fe 0x14ec42b400587f6) (w 0x11c414380cf90d6 0x144423185ed0c72 0x210c4aa85750d36 0x154009807f029a))))) (q (q (q (q (w 0x3c61fd84f1000a 0x2afc4138a1d1041 0x25e4168841b150e 0x17b431c84fd03ee) (w 0x15d434d851108c6 0x1fc0a6884312aa 0x13c400280550026 0x1882002c0f107f6)) (q (w 0x1fc00289c10a7a 0x19dc3e9400580aa 0x4c00284f880ab 0x218433b8826800b) (w 0x21f4435884710ee 0xdb417f86e88027 0x3c6256864080ff 0x2b2002c0051015))) (q (q (w 0x137c31f412d8a66 0x1fea002c005026b 0x125c49a414d83da 0xb8418e82ca82cb) (w 0x6de3358aae82d3 0x5a628481690841 0x71e22984491039 0x26420b2c3cf02c9)) (q (w 0x2b0c00341d19406 0xa940f6821e83ab 0x83e299851e83ef 0x258210fc50709b1) (w 0x1d42dd40e981d2 0x2aec0fa81f30f86 0x8fe30285eb0022 0x91600282310d4d)))) (q (q (q (w 0x2132130ca9311f1 0x58e0b184e309ca 0xa1e38984e50e09 0x13f4130829b800a) (w 0xaae2a2824502c6 0x15e42ba860300bd 0x212c09b823f03e6 0x1b4c41687f5109e)) (q (w 0x20e43a788490fb2 0x67c2c1405f89ca 0x281c20b801105a6 0x2c2bc88a10c06) (w 0x17ac2ba80fd021a 0x111c0f983210c5e 0x21dc43581c9026e 0x1f9c3ae88610072))) (q (q (w 0x23c402f86ed106e 0xaac14d850d000a 0x10aa01cc2450a8a 0x17e27e8a93098e) (w 0xeb402f852712ad 0x214c3a788491072 0x254a02fc4e511e2 0x209409b82d30896)) (q (w 0xa6a11fc84510d2 0x91401c855900be 0x4dc4658a8680bf 0x17bc46a81f30efe) (w 0x21f41d685130d42 0x17c423875d10c2 0x12dc122829b11e2 0xe60b180390ab2)))))) (q (q (q (q (q (w 0x17e0028231050d 0x4201cc03909f2 0xe1427e42458c12 0x202c01c805f0536) (w 0x2af454984308073 0x140b1814f050e 0x1bda01cc0391016 0x270202fc71309ce)) (q (w 0x24d201cc0390666 0x3761ce83f501ba 0xb6c176860b0c19 0xd5404e808306ee) (w 0xf7c19280dd11be 0x9e4295852d093e 0x195c2e286030022 0x17ac2ba855f0c72))) (q (q (w 0x7cc19085e50bda 0xa440e48501000a 0x14c42138005081a 0x15fc0cf8576813b) (w 0x180c0198a070022 0x3f4086800b0af2 0xc8431785eb0aea 0x1c244fa844703e6)) (q (w 0xbd41be8703013a 0x1bcc0e486a50e02 0xd744fa400b800a 0x11441a183f103e6) (w 0x72400586ff0712 0x1bcc27b8501040e 0x13e411887050e0e 0x3ba005c0050a62)))) (q (q (q (w 0x17741ac831f05b2 0x17b42f5806d0c72 0x1bd44d881f301ae 0x1c244fa820f04ea) (w 0x6cc0ef870308c6 0x1841c683950732 0x1a2c4a0805700ca 0xcec3e0834b06fa)) (q (w 0xa8c18383050c82 0x277c29482a5054e 0x12ac09e89c50cf2 0x1bec383800b0e1a) (w 0x13e427b82310e02 0x140f785310a02 0x1a6c4a68a188017 0x35e1d6809d8a26))) (q (q (w 0x1c1c38882df0e06 0x8c44c640dd800a 0x1c2206ec0dd01df 0x1bcc388870d11d6) (w 0x37407781df800a 0x1c3426186fe81bb 0x1437987070e22 0x3be151842b093e)) (q (w 0xb8a148c1c913d1 0x374077823111e2 0x23ac41240ef8016 0x1d6a14dc749103a) (w 0xf84084423f847e 0x7cc14883f7024e 0x4342f785c50cae 0x1a8434e869f01fa))))) (q (q (q (q (w 0x144c0e8808300ea 0x26941d6894f08ea 0x212c36d87fd107a 0x1d61a188eb0392) (w 0x1d43a986770e99 0x1d611f829b152e 0x219442088811041 0x216a03ac23f00ea)) (q (w 0x1d43a8885711d6 0x77c11888f1047e 0xe400580dd01de 0x13dc28c82a280eb) (w 0x1a2a041c539138a 0xa8c18381f30bd2 0x8c44e2871113ea 0x2c0028a1d09ee))) (q (q (w 0xe403a80830a72 0x118c4a689d28017 0x144c25d80758d36 0xeb42288343093e) (w 0x2a4c3f287d30856 0x13e427e8531070e 0x1be411888f10fae 0x1543f240dd800a)) (q (w 0x13e427e8531070e 0x3743ee88f10fae 0x1437c82310fc2 0x1d0c1188a1d0fb6) (w 0xe4002800b0df2 0x1c14274870a8017 0x15411886cc80ab 0x1d44d240dd800a)))) (q (q (q (w 0x7241a1851308a2 0xe1c37483ad066a 0x23c427e8a1d0c7a 0x154118800500aa) (w 0xf7203ac829000a 0x7cc31e8575075a 0x205429c81371172 0x3741b6807500fe)) (q (w 0x20ec212882900aa 0x2e01c800b000a 0x1a3203ac351133d 0x1d438888e50d3a) (w 0x84c10881c91486 0x1c341bc8451093e 0xa8c37f842b0862 0x25fc04184f909ee))) (q (q (w 0x1d600286f30a76 0x61c20a824b0e05 0x22843e686ff0896 0x1428081f30bd6) (w 0x289c4ae407f8a76 0x1c244fa807e8107 0x1fe00286f300ea 0x1fc11883850655)) (q (w 0x20c03a81de80ff 0x8c427d407580fe 0x1d601c800b00ea 0x1403a897b0df1) (w 0x1d601c800b0a76 0x1403a897b00a9 0x2e01c800b0a76 0x2af203ac23109fd))))))) (q (q (q (q (q (q (w 0x53c0b584311476 0x27440a407f845e 0xcd431e8677075a 0xdb455e838706fe) (w 0x15429c85310dd2 0x129403f8829000a 0x1403f805509f6 0x202c01c800b045e)) (q (w 0x1562c786f68017 0x23ac367407f800a 0x26f416f85390eaa 0x4dc50c8754813b) (w 0x1a6c2f7894d03e6 0x2ac1d685130d42 0x2764a181db013a 0x23ac4d2888f0ea9))) (q (q (w 0x11440e4894303b6 0xa8c4e286cf0686 0x10e4310809d10c6 0x2a4c258409d865a) (w 0x13b442440dd8872 0x13dc51180ef9516 0x1fc29280dd013a 0x27644987f280ff)) (q (w 0x1fe005807f0071 0x15406ec2431319 0x35c3aa4109800a 0x149429d80ef1102) (w 0x42443186cd03b6 0x15412188f10156 0x15412184f9000a 0x6ec15940ab800a)))) (q (q (q (w 0x2ac03f40d78506 0x2e40580390016 0xe6120822b00bd 0x154c27e8261050d) (w 0x17e002853d0072 0x13f203fc92710c1 0x2c29e80050072 0x212c33b88188073)) (q (w 0x4c272883914aa 0x200c03f838706fe 0xab402f8039050e 0x14f42a485530aaa) (w 0x14f40b180050016 0x90402a40138016 0x4c00284f9051e 0x64a002c80b0016))) (q (q (w 0x1a5a005c479007a 0x4d40024013875a 0x7e00f8602800b 0x264201cc1bd1335) (w 0x2041ab403d8cae 0x6f415c4055875e 0x16e02d810e80bf 0x231203fc2cf0c8d)) (q (w 0xe6c1a840818876 0x3be15182ba8157 0x2302084c23d0409 0x185a087c105076a) (w 0x2642093c271010a 0x49c355414f9202 0x11cc1a18690824f 0x2143554163888a))))) (q (q (q (q (w 0x61e0c1878882d7 0x1ce2c8807303e5 0x2d2042c0851495 0xee446040298052) (w 0x77e252874c83a3 0x1aca115ca2f1559 0x244ff423f9196 0x9860f588968497)) (q (w 0xada143c66d0f4d 0x1f4014428f94f6 0x1f600d8a848053 0x5fa14dc1070b21) (w 0x1c52155c46d0252 0x144a15bc74104ba 0xedc2db42bb874a 0xb7e0e289c685b3))) (q (q (w 0x2372170c3cf0a35 0x24fc17342e99176 0xbb645e88dc85cf 0x25c43c342f18f0e) (w 0x3fc0e842f5915a 0x1b1445e8a6485ff 0xc161a284c08607 0x21ba183c0f90621)) (q (w 0x13ac3cb431189d6 0xa6e07c829a8627 0xa3e07f8079051d 0x3fc03c89a91309) (w 0xc862a888ae862f 0x16a192ca3d0c55 0x235c38b405b8032 0x2ba199c9bb03d6)))) (q (q (q (w 0xae219ac0ff00f2 0xd2e0e583378206 0x9621a8caa11289 0x14d40b242598a0a) (w 0xd761e587f282cb 0x1e7a107c501041d 0x164125436d800a 0xdc61c388828497)) (q (w 0x8aa125c0190495 0x2ae43cd41b5836a 0x4140a7422b8e6a 0x143c4414f875e) (w 0xdd61118a6686e7 0x19c21c0c2231339 0x22c3d043878b92 0x59c17d84c4871b))) (q (q (w 0x24b42e685c50832 0x4cc30086030c0a 0x8f4353439388e6 0x2b62a580ac8737) (w 0x1eb21cfc47d135d 0x121410243ab89d6 0x1aaa1eec26d079f 0x1dc2f143e18116)) (q (w 0x28442dd43f181fe 0x1439e43f583e6 0x2af41b2890c87ef 0xfe6002879286cb) (w 0x1f121cfc13b073d 0x11bc31643fb874a 0x1c42b744178902 0x10be4be8029084b)))))) (q (q (q (q (q (w 0x26b2219c1e9146d 0x1eb221ac1ed0446 0x4ec47d4453894a 0x1dc0f84467838a) (w 0xd8e1b1851e83e3 0x11be12e825b0e2d 0x23b2039c1cb00e5 0x1e0c02981af0146)) (q (w 0xd9a029c22703d2 0x134c13441af859e 0x7a413888d88397 0x11d612e872a86cf) (w 0x2b223dc4490e8d 0x1e9a056c5030786 0x1b419944859272 0x1d841c087768917))) (q (q (w 0x27c2b685f8892f 0x137424284968933 0x9e4270874703d6 0xe444b8854e890b) (w 0x112446586da8723 0x6c35886e112ea 0x125c2708960892f 0x25dc24280470722)) (q (w 0x1872242c48b0492 0x103c3b88807083e 0x14441ac84b905a2 0x22ec30184df0572) (w 0x25d42d485ab1132 0x122c24280e5015e 0x202c0c186b2883f 0x4a4235817c8307)))) (q (q (q (w 0x5760ac815d0b36 0xaec33584090779 0x180c44c88bb0b56 0xe440e482b90c02) (w 0x28d4346861c82fb 0x243c1db8512877b 0xaec3fa83bd877a 0x1f1c1de446b8136)) (q (w 0x11ac05785a91132 0x60c3a383910576 0x21da1dec41f0916 0x5c412988cb0a16) (w 0x243a235c1eb0b2e 0x18721fdc3fb063e 0x25c3b8815d08d6 0x1f1c104809b02b2))) (q (q (w 0xae405780b50052 0x18242be894d0cbe 0xef434a86a10d36 0x11bc124804b0baa) (w 0x60c3a3817d0722 0x122c4bb8279083e 0x25c27686d2812f 0x25c19c8960812f)) (q (w 0x1d1c24582490722 0x25e4bb841f0306 0xa1a0acc3a50b79 0xa140aec80b08de) (w 0x187204bc41f012e 0x15cc168840f0836 0x1444231833300da 0xae430088bb1156))))) (q (q (q (q (w 0x25c0cb828302ba 0x2d402e8594812f 0x17dc53885a9048e 0x5761dc8079052a) (w 0x1020bec2ed0571 0xd6c02e8009064e 0x16e44a680b501aa 0x2374350869b0afa)) (q (w 0x199400d83b900f2 0xae2004c09702fa 0xba43008009032e 0x14fc2954009812e) (w 0x1ccc21a87b68037 0x1cb421a87b08083 0x1d5a020c0410036 0x6e02087510036))) (q (q (w 0x1d743de84350e71 0x94c0d6801b0083 0xeb40c281eb08ea 0x10628580408037) (w 0x10413c84df0035 0x984057405d8a26 0x1aac4b0825d01ca 0x174350857d048e)) (q (w 0x7140e181bd09c2 0x176004824912ee 0x9e400dc0410035 0x12644dc404188ee) (w 0xe44016829500e2 0x2252016c9770086 0x94c3fa81710b2e 0x25c28589e2812f)))) (q (q (q (w 0x2bc0ad815700e2 0xb44b080e51372 0x120412e80410052 0xaec51782470d56) (w 0x22ec2d585110a26 0x22ac300860309be 0x25dc02e82b909c2 0x240f5824904f2)) (q (w 0x15cc0928424805b 0x184401f82db031a 0x176420b86270b1a 0x11f42408a2f0576) (w 0x173c30088bb0a22 0xae430185ab0052 0x144c23b801b0fea 0x180426f88bb0a22))) (q (q (w 0x65c0cd82830572 0x25dc0168049008a 0x1d3a00dc00904f2 0x286c3a2402d9436) (w 0x286c35640419012 0x167c02081b50dca 0x70c0e28a2f0b62 0x13ac1f54041837a)) (q (w 0x14ec29540498b7e 0x12202ec7f31016 0x94c316841702e2 0x7ac13c84750fea) (w 0x15c433883b7074a 0x21dc190887a8093 0x142c04bc75d10c2 0x55c369804882af)))))))) (q (q (q (q (q (q (q (w 0x10434e84ed075a 0x6c4bb83a5076e 0x6f40cb81c3038a 0x172024c2850012) (w 0x94c0c2805d835a 0x7ac13c815708ea 0x286c39a415b812e 0xadc12e87390e66)) (q (w 0x82c05941838492 0xc3431b834705f6 0x15c4328863307ce 0x195c1238a2507fa) (w 0x6d6350869f0afa 0xaec02084810a2d 0x13b40da815a8083 0x25dc14280490082))) (q (q (w 0x65c0e181c50036 0x94a024c009037a 0x7ac0c1815700ba 0x61404bc09700bb) (w 0x25e13c809682af 0x195c12380e91449 0x2904350869f0afa 0x6141248977012e)) (q (w 0x65c0e181c50036 0x1260248009037a 0x25e3de866d10f5 0x2202ec18300ba) (w 0x3a64bb801b02b6 0x3a40adc3ad14e1 0x3a602482b90c02 0x9e44bb84ed00b9)))) (q (q (q (w 0x6d444b8a28836b 0x7ac4bb818301d2 0xae4300801b030a 0xe42074c0090092) (w 0x1fd40c1c90f112e 0xa1414181eb08ea 0x3a451782bb076e 0xae430088bb0da6)) (q (w 0x60a0dac0090092 0xa140da890b0902 0x3a451782bb0506 0x22ec23a87f50da6) (w 0x2402482b90c02 0xb6c140418383d6 0x11f4092842f0ac6 0xa401f8191031a))) (q (q (w 0x2142014c6110b1a 0x60c0c6c7af0cda 0x189a0c1c01b08ea 0xa6123862d0052) (w 0x6d640488ed0f49 0x17ec02280430529 0x5c40da862d0052 0x29c12a825301da)) (q (w 0xa60f5824904f2 0x289c47480310e49 0x1ccc396871b0e6a 0xedc240890a8387) (w 0x9742d080288413 0x6c4bb84ed0386 0x180c2d588990bb2 0x180445d8a2f0576))))) (q (q (q (q (w 0x2402482090572 0x18040ad818301d2 0x22ec53280490572 0x2402482b90c02) (w 0x3540c585148037 0xee403c86a10b72 0x10407286648053 0x6c1dc89770052)) (q (w 0x572004c009032e 0x24270866501ca 0x6c1248977032e 0xd12004c01b02fa) (w 0x68c26084bd05f2 0x68c182401b808a 0x117c0714029808a 0x644007818e8083))) (q (q (w 0x1a8403585df0ac6 0xb6428b40458d2a 0x11602282bb145e 0x105c15d81590d3d) (w 0x130421483e88093 0xc3c1db83230ed2 0x177c2e2819113fe 0x12c33786a10d3a)) (q (w 0x16da001c00308ee 0xc15d8a2f0812 0x94c05e8171008a 0x7ac23a87f504aa) (w 0xa6c369815708ee 0x41c07c86d3060e 0x25dc07f85a10216 0xabc13c828309da)))) (q (q (q (w 0x116431140038012 0x161c30a833d02b2 0x13040078323007e 0x177c2e28191031e) (w 0x1a54350869d0d3e 0x1ae0cd81a308ee 0x6440c7800f007d 0x2f4035851081c7)) (q (w 0x11d43fa896104aa 0x11dc0f582490da6 0x9e40c285a100ba 0x7ac00b826880d7) (w 0x2a41bb40e58b42 0x18dc1ac82f705de 0x1854318801b0052 0xc8c01f85870b12))) (q (q (w 0x63c26084bd001e 0x177c4a685c50322 0x1a8434d869d0abe 0x66c0d184770d2a) (w 0x1ac07289610a22 0x25dc001805d08ee 0x3e407f824904f2 0x24157810b020e)) (q (w 0x166c2eb4003830a 0x1140928141031e 0x94c05e81710092 0x7ac23a87f504aa) (w 0x193419e85a10da6 0x16542b585710b22 0x6b4129400f8da6 0x97400dc50b0a56)))))) (q (q (q (q (q (w 0x1b9435486ed151e 0xa0c276800e8053 0x3e407f827912ee 0x24157810b020e) (w 0x11d40c6400f8006 0x1ce452d887a808b 0xa2024c50b0f7a 0x190c058402983d6)) (q (w 0x158c038809506b2 0xfe01f858b0c22 0x1761db832706a9 0x4cc0988125007e) (w 0x177c4a68191031e 0x1444350869b0afa 0x61401489610336 0x95407681b50492))) (q (q (w 0x9e405381eb0092 0x23b4545801a8053 0xa4231847d0362 0x7ac12a80ed012e) (w 0x11413c8049030a 0x10412b401b814e 0x14ec10b80ed0a56 0x1c6c39a822711da)) (q (w 0x6c12e87390ec6 0x614001800f0092 0x7ac13c8977014e 0x42c08380f901fe) (w 0x1362001c009055e 0x25dc2d082550156 0x2407f800308de 0xe1a981eb04f2)))) (q (q (q (w 0xa004c25d0d55 0x3143d3400389c2 0xc4bb85a103d6 0x9a2001c5fd04f2) (w 0x28841fd400f83d6 0x38a00dc17902ea 0x162400d819100ba 0x1a842ef81070536)) (q (w 0x240c288869b129a 0x9ec3d3401b8a22 0xeb445f8ab08053 0x1cca01fc85b0ef2) (w 0x11dc00d40418cca 0x20bc3fc86d70ee6 0x6e01f87270392 0x1f0413c81b90051))) (q (q (w 0xfbc07840458006 0x12629f852d0a56 0x1760f483810c55 0x1f02035c9771025) (w 0x1c600180298052 0x2560388a7f1015 0x25e4058a1b100d 0x117408583ad0b5d)) (q (w 0x1434156855b10ba 0x28a42d489888153 0x2a4486806d0fe6 0x23c5368097096e) (w 0x25426a82230432 0x116022827900e2 0x10204bca1d0ead 0x25c50e803f0f1a))))) (q (q (q (q (w 0x202c4768227011e 0x254022807104f2 0x21743938758807f 0x1cb43c6801a8083) (w 0x1043a3872705e2 0x11404a803f096e 0x1f0413f827d00e2 0x29f433140038006)) (q (w 0x6e21d80810266 0xfe3db8a1b0e7d 0xe03581350005 0x1e22020c09b11c5) (w 0x14ec25240038006 0xe0028002808b 0x1a038c17b13ed 0x276440540038006))) (q (q (w 0x21740238750812b 0x61ec8000808f 0x6fa04bc539114d 0x582054c1250286) (w 0x229a055c4470266 0x9c41d340b18a62 0x31645687a8817b 0xe64548845f02d9)) (q (w 0x7ac52e825f04a6 0x9e4296852b0052 0x202a014c9771116 0xa601480e58a62) (w 0x137c01480b11015 0x147422d816c8053 0x147c1cb80e99522 0xa43c440ed8a56)))) (q (q (q (w 0x1292001c63f0006 0x12bc1f340298a62 0x41e33a82de81e3 0xbe500802f01e1) (w 0x3c646f839d041d 0xe03580050005 0x49620482bb0311 0x1ec2098c4e11015)) (q (w 0xc39841418e62 0xd241c584068287 0x56626f880a82af 0x56e53782230d5d) (w 0x724227801f0565 0x56e0f4815a803f 0x202a0aecaa90e8d 0x230c2884175826a))) (q (q (w 0x50e0a187f282f7 0x50c29d88af0e8d 0x1f34077414382ea 0x50c0aa81750872) (w 0xc276814082fb 0x3e285800e8283 0x5f40a041838f82 0x14c0a941418c7e)) (q (w 0x54e331841880a7 0x1cc4290830310b5 0x5040018a7f012e 0xc420a0c1750286) (w 0x50e3dd8351138a 0x1c620a0c141000d 0x143c04175800a 0x62e002831282fb))))))) (q (q (q (q (q (q (w 0x62e0c585e70f69 0x4920c6c0050dbd 0xad415980f90c32 0x1eac3db89290c02) (w 0x6343c087a50d72 0x18aa07cc0030106 0x5041b94125938a 0x14d405e86aa8283)) (q (w 0x80205ec9770282 0x18fa0c8c1e90446 0x68e3d3819789da 0xaa4074833b0a51) (w 0x222c00a80ed0792 0x3940f4827112ee 0x2f60a080bd0346 0x2a440b68489100d))) (q (q (w 0xf240f482710a3a 0x7c0ae4015802a 0x25dc4458003002a 0x27640f4814104e2) (w 0x3962998806802b 0x39400f815b04d1 0x2f44ec81e9002a 0x25dc0a0888b0006)) (q (w 0x6aa00ac7890d56 0xaa419d40bd8006 0x56002801481cb 0x22b2074c09b0cc9) (w 0xb82076c2b112e2 0x122423041418926 0x6ae173830a82bb 0x6b607f800303a1)))) (q (q (q (w 0x1220d8c015000e 0x100428d4049918e 0xfb418e84890946 0xf0c18e41b58282) (w 0x4740da866902ae 0x5041568049009e 0x9d41ce89368093 0x7b43c480f111be)) (q (w 0x6aa078c16d03d2 0x101445a838b00c6 0x3c41e180ad07da 0xbcc024834d0946) (w 0x1e41a982ad014e 0x6c44bb888b0282 0x12600a80c9012a 0x100426781950301))) (q (q (w 0x12240ae851d0a36 0xa9429483ed01e2 0x12409e84ab054e 0x1e406482ad0282) (w 0x6c44458095002a 0x342024c80712ee 0x10c02c809f00d2 0x184c2ce8585006a)) (q (w 0x113422182db0c1a 0xcd405a84f3001a 0x16ac3438359063e 0x180c26f85b51132) (w 0x202c00f82b50c02 0xc04a82070092 0x3600a807901fe 0xc42f84650569))))) (q (q (q (q (w 0x5200fc1ad01fe 0x1fca01ac00311c2 0x3400a803508ca 0x1eec29a87b0801b) (w 0x10e29a8852806b 0x9440f48375008d 0x10c00f88590f26 0x16ac19a808f006a)) (q (w 0x137c270860308ca 0x6b400282b509ba 0x3fc001800d1016 0x3a4016400d802a) (w 0x213200fc4b7007e 0x312016c7af09d6 0x199431d809b0afa 0xee400f802d06ae))) (q (q (w 0x1e40418a270286 0xb60e8875a803f 0xd600182ff0029 0x1f340e480ed1049) (w 0x22bc016803510ea 0x5407f8003003e 0x10e200fc00d0a76 0x62a01ac00d0106)) (q (w 0x7c0ed800d01f2 0x22bc4bf80ee803f 0x10e006853b0872 0x832023c0050f21) (w 0xcd421885a7027e 0xac2024c0030136 0x1d840e280599262 0x1ca031c0031242)))) (q (q (q (w 0x18242f782b10376 0xc5c4c280990c76 0x1ea43db80630f66 0x1e9435c87ab0f02) (w 0x1e407f80030092 0x1f3421c82a3008e 0x5400f80350086 0x18d44c2401f801a)) (q (w 0x20844328757115a 0x29fc006403580f2 0x24a42d44043803e 0x1e4440c874f115a) (w 0x14ec00a84a5144e 0x126021801f001a 0x18e00f80450019 0x20643a782f5109d))) (q (q (w 0x12403187cd002a 0x1e451f4049801a 0x10c179836c80d3 0x1a0439e40498092) (w 0x25544c2879480e7 0x22b42d488891132 0x1a2039c07900e6 0x22b443a85a91132)) (q (w 0x744412406985ea 0x3fc001802d00d2 0x1e64091875680d3 0x25603c80ff05ea) (w 0x20843c581c900b1 0xc3e68747012a 0x10c006801501fe 0x5b2024c0630092)))))) (q (q (q (q (q (w 0x10c410982111486 0x14ec4ad84f902ca 0x72409b892480c7 0x1cc3a4881d0f16) (w 0xa8c4458063006a 0x1144bf808300d2 0xc00f80430092 0x25dc00a807901fe)) (q (w 0x266200fc00d0a76 0x2444cb4035913e 0x10e07f87bb10a6 0x11602a889b0661) (w 0x12604781c9051d 0xad202ac0050f31 0xc24883af119a 0x7c00a807901fe))) (q (q (w 0x1a6238890a80c7 0x3403180970f11 0x2c442f4073800a 0x5407f801f03a2) (w 0x20e00680630006 0xd6c05a891107f9 0xe2444c85ab0cae 0x1a8c30086030c0e)) (q (w 0x1e41a980a7056a 0xbcc1d7800301fe 0x34031801f002a 0x1240a640798106) (w 0x14c452c8001005a 0x89c03c8a3d114e 0x3244bb8353014e 0x1cc0e88063001a)))) (q (q (q (w 0xc00a80ff003e 0x217c022879c8003 0x2a6402c402d8006 0x2f2022c0030f26) (w 0x2a6c01a404981fe 0xb401480450092 0x18c03981d10002 0x5407f8003003e)) (q (w 0x18aa000c06b001a 0x28ac3c9400381de 0x1040fa400d8f1e 0x7e00086d0802b) (w 0x2114184847712c9 0xb600082ad0ede 0xb60168a2b07f1 0x242201ac53b1341))) (q (q (w 0x106422885f01ce 0x4e403785630651 0x7cc0fa8a2f0256 0x28b455d81cc808b) (w 0x166280812c8093 0x2422031c46313f9 0x7144b340738a62 0x10f4262407988ee)) (q (w 0x19141df40838686 0x28044c8838f0ad2 0x2102047c10b0002 0x129450e884300f2) (w 0x246000822f0a4a 0x442281a31016 0x1a4c21e8948812b 0x1e643cb8343038a))))) (q (q (q (q (w 0xbf440040978f16 0x26616482c70fd2 0x20e412808310dd 0x1fca04bc005012d) (w 0x202c04a822f006a 0xe3404a409f8346 0x2b640581a3045e 0x2b415188e7012d)) (q (w 0x8bc50e8a05013e 0x2560d1880b012a 0x24600080911089 0x20943038657011d) (w 0x11a423c8835101a 0x1fcc40384770d26 0x14ec0488a050192 0x25411784a5143a))) (q (q (w 0xfda047c80b0346 0x1d32048c539114e 0x1d4204ac0011456 0x2443ab809500f2) (w 0x202c0d1808f0eb6 0x24613c817a811f 0x1d1a047c08f0d65 0x68c405808f0052)) (q (w 0x21244848838811f 0x25404d80ae812b 0x17b44b980ff0002 0x63204ac07703ea) (w 0x5f204dc8071436 0xfe405809b007e 0x26e3948a2b0e59 0x11dc07f81c512c9)))) (q (q (q (w 0x1dbc01a8772813f 0x4016823b013e 0x404d804101fe 0x1e438b402d8a4a) (w 0x22f428b40418e6e 0x1dd203cc4770d26 0x23f42318471083a 0x1dbc11d8a050ed6)) (q (w 0x26e1da80790002 0x15d4300869b0091 0x1dc1f881f503ce 0x1d9c358809b0ebe) (w 0x1d841da80790eda 0x1040ed83b500f2 0x23c405803f005a 0x5dc25081a4805b))) (q (q (w 0x19242b185b70292 0x24c1f382830c96 0x2bc477802f0056 0xe8c50081c5016a) (w 0x181407f89910766 0x16ac4cb86070cae 0x5d2015c6930c06 0x22ba017c7331436)) (q (w 0x1dc00a403f8a62 0x404a800c802b 0x10fc02c400d8a62 0x26d44cb4049891e) (w 0x11c3c4805980ee 0xbc01f817d001a 0x36016880b011e 0x1e3a017c08f0919))))))))) (q (q (q (q (q (q (q (q (w 0x1eb441c803f002a 0x2122023c0ff0002 0x26f440c40939212 0x1fd403b80930056) (w 0xae3c886d3105a 0x3fc1bc80150f25 0x146c1f180628127 0x27ac1ce83df093e)) (q (w 0x195c1a189911402 0x1a4c02c86070f16 0xac4a1837d0126 0x14c42928501038a) (w 0x543af402b81fe 0x1e9c07f802b0ee2 0x340178047007e 0x36196802d1016))) (q (q (w 0x561a189ef13d5 0x440581df0019 0xb61da80788057 0xac29c88431082) (w 0x1dbc4058525108a 0xae04780010e52 0x81c015853108a5 0x4405800d0e9a)) (q (w 0xbe020872c8057 0xb443484730105 0x71434986050b8a 0x1062338792807f) (w 0x1dac023c47111f9 0x1663be87750ee6 0x1d1c40584a50019 0xfc02080ce80c7)))) (q (q (q (w 0x14c401f88288083 0x29ac01780590a76 0x28f429d853106ca 0x23c0158063140a) (w 0xfe405800d045e 0x39a02ac53900a9 0x184416e405994ca 0xbac522862705fa)) (q (w 0x20943ce846910fe 0x236c1d9885310de 0x16401680970132 0x22ec2d5861b0cae) (w 0xae430086030c0e 0x194a02cc001038a 0xed403b899103ce 0x1df43b9876b0ebe))) (q (q (w 0x104206805880f3 0xfc02a802f00f2 0x14941178a3d140a 0x14e4298802b001a) (w 0x202c031853b0ec6 0xb43ab400d811e 0x1c5439d875b0ea2 0x14c429d8539001a)) (q (w 0x36047880b00c6 0x60a015c27b021d 0x61c006402d84f6 0x8ec1ee402f9016) (w 0x10636f8780807f 0x1edc3d480470f65 0x223c47e40558e36 0x1c6c3db87a900aa))))) (q (q (q (q (w 0x20641da899080ab 0x195c276872b109e 0x15413d82b50c0e 0x28143b184fd0966) (w 0x10411d8a1b007e 0x401787c11456 0x166405801f001a 0xb439b804310bd)) (q (w 0x1e7411d803f006a 0x16400086eb0f76 0xb6405801f001a 0x213c40c80cb1321) (w 0x195c276824f0e56 0xad42ff86070be6 0x1d8c248805504f6 0xfc01a8a0503b6))) (q (q (w 0x104000823b1436 0x34016802f0f82 0x1872016c01f1016 0x1fcc35587eb008e) (w 0xfc1b28807000e 0x28743c4822f140a 0x4016822f006a 0x14405801f001a)) (q (w 0xd8c4e1402d8e8e 0x140411d826f0656 0xa4020802f8a62 0xb40068005003e) (w 0x85a006c7471016 0x2362014c1e90442 0x2ac4388403f83d2 0x32434b81d48083)))) (q (q (q (w 0x27144034043873a 0x18741668443008f 0x187421b862a80ab 0x5b2021c04300aa) (w 0x7a4021821f02d2 0x202a021c3d5078e 0x10e021808b121a 0x202c134822714dd)) (q (w 0x10c269805583d2 0x1df4020875a80b3 0x182445d851310be 0x1d3a020c68f0d0a) (w 0x13cc26f884b0892 0x14a2020c9dd0082 0x116c2ad852b01ca 0x8940208423090e))) (q (q (w 0x164278838d0446 0x10c269835f02da 0xf1c1ea803f04da 0x7a41ce83d7079a) (w 0x7a40e5403f8822 0xfe01f808b0c8e 0x137423b80470c55 0x1b1430088bb0a22)) (q (w 0x269c35f86b304f2 0xfc01286eb02b6 0x202c208843303d2 0x7a41008367044e) (w 0x11f420a403f8116 0xdfc50282e48083 0x1a1445d89be8087 0x1660e080aa808f)))))) (q (q (q (q (q (w 0x1e0a031c65f0511 0x14e11381e900a6 0x16a03cc1050571 0x42c00a408381be) (w 0x23e23b8516802b 0x202049c23d1161 0x12427b40958cc2 0x64c19384188093)) (q (w 0xc740d7409788fe 0x26e13786b28133 0x28ca04fc0050d6d 0x1435a40ab8886) (w 0x243c0c48336815b 0x2be33583a90776 0x13f2058c5011295 0x1bf205ac37f0482))) (q (q (w 0x46416240bd88fa 0x2f605e8080818b 0x31a065c3b5011d 0x24b446240c78732) (w 0x37c0cf805a819f 0x1824159816102ce 0x118c20c405b8ba2 0x33c4e740d18a36)) (q (w 0x2fc12740df8892 0x39e11e88b681cb 0x16da074c60f110d 0xec41d085b300e2) (w 0x9ec2c8807d0aca 0xcc406d892b0a26 0x180c34d80b3142e 0x17b42ba85f312e6)))) (q (q (q (w 0x26dc037807b0bca 0xc40f8406f8216 0x1ee23b8a1480e3 0x1f61d684710a1d) (w 0x7ca059c65b1321 0x222445d8a11036e 0x3b61c383e881b7 0x1af40fb89770ddd)) (q (w 0x13c02680230042 0x27a077c6bb00a2 0x8c35d80211236 0x3e622a832881e3) (w 0x222445d824d07ea 0x17fc30080910be6 0x1adc198810b005a 0xd40f482790fe6))) (q (q (w 0x5c0108783043a 0x1aec01186c30d96 0x441586eb01de 0x14402780f10d4e) (w 0x13c44bb8813009a 0xfd407c85108043 0x17cc44488bb049a 0x5c19885ff0c02)) (q (w 0x1b72011c6c30d96 0x232437186b31196 0x5c44480db008a 0x1b22022c6c30d96) (w 0x1bc29c8031137a 0x2ac40e480e90dc6 0x1143008a2d0a9e 0x1b0c3658017137e))))) (q (q (q (q (w 0x14402780011056 0x9f44bb8813009a 0x18a2022c02304fe 0x11435086090bde) (w 0x5c011827d04fe 0x5e07786c30d96 0x20ac4bb8a2b1025 0x134028804f0002)) (q (w 0x1adc35380170db2 0x1aec0108227005a 0x204c07886a70dd6 0x1b9a00bc4f112ee) (w 0x5e36a801709be 0x1aec07d822114dd 0x5c35f8021813e 0x5c36686e6802f))) (q (q (w 0x20ac03988128047 0x134028804f0002 0x1be0f28a2c808b 0x1b240e48451002a) (w 0x140402489bd0dc6 0x441586af0a62 0x134028804f0d4e 0xf141e9831c802b)) (q (w 0x1b8c24a84a90a36 0x9e40e486b30a56 0x180c15a82b900be 0x5436e88c90aea) (w 0x20ac02287f30216 0x8bc35386af0002 0x15435b80230462 0x13c02686e70a62)))) (q (q (q (w 0x14043e886bb00a2 0x25dc4f680171026 0x45435540158042 0x8613586aa802f) (w 0x52011c53712bd 0x942d2401589d6 0x9400a862a804b 0x9644286b2802b)) (q (w 0x18aa022c4ab0c55 0x10b431540498856 0x13e3e7862a809b 0xdca028c42700a5) (w 0x8dc3c24053846e 0x1dc0ea807e80ab 0x12f202fc01500da 0x7ec05840738382))) (q (q (w 0x138407d4091933e 0x202c058c269013f 0x4368807f0122 0xb3c1b980230fa2) (w 0x3ea011c0150a02 0x14040584091832e 0x2c6409801506e6 0x1b42be8a470fd5)) (q (w 0x26403f86a106fa 0x1aac3f983db137e 0xc6c113803f006a 0x1e2428683150632) (w 0x202c00086d1000a 0x5409a89771026 0x25dc409802d0346 0x267a01ac1350a1a))))))) (q (q (q (q (q (q (w 0xb3c01a80070122 0xfe00a89771026 0x171421182910881 0x26542d6812f0c3a) (w 0xc44c08071093e 0xdac1be87eb14e6 0x2b0c1eb810b011a 0x17c011835d0796)) (q (w 0x34298803f0f12 0x13c44bb88130a02 0x29c16782cb0632 0x43688035000e) (w 0x136c0584023802a 0xd400380231016 0xc600a86408047 0x6a201ac01503ad))) (q (q (w 0x5418c403f802a 0x1c600a880e80bf 0xc52046c0150531 0x541674091802a) (w 0x36e00a831a8163 0x73a074c0150595 0x540d040ef802a 0x3e600a81d281e3)) (q (w 0x3a03fc01500fd 0x194018400f802a 0x5616081a701d6 0xd2032c45b0099) (w 0x4cc36040eb8222 0x360aa800c81ff 0x43e27e8a930a45 0x234a088c23d122d)))) (q (q (q (w 0x7ac11c41158bde 0x476074836a8233 0x1f42027c5d1009d 0x4ae35381238046) (w 0x247a096c9bd0545 0x1fca09cc2410a7a 0x24243f9413d92fe 0x50e2a387f28283)) (q (w 0x1fca0a4c5430fe5 0x14d43f9414d8aaa 0x56e1c287f282af 0x1fca0aec37b0fe5) (w 0xf443f9416587fe 0x5b61e687f282d3 0x1fca0bac3ef0fe5 0xe0c3f941778806))) (q (q (w 0x5f61e087f282f7 0x1fca089c1130fe5 0x102c3f9411b8236 0x60e1f9833a8303) (w 0x155a0c3c3f307b5 0x11141c9418987e6 0x63611e84f88317 0x12a0cac5fd0aed)) (q (w 0x17f42c8404b8bfa 0x6862fe890e832f 0x22520d1c5fd0495 0x17f405741a58bfa) (w 0x20e2fe8082815f 0xa02dc5fd00b5 0x56c27e4003930e 0x44c08d8030834f))))) (q (q (q (q (w 0x3bc03882be8353 0x692038c1130236 0x23da060c0c10186 0x8f450e40ef888e) (w 0x13e027868e834b 0x145a0d5c92d0825 0x22435341ad88fa 0x1261668048835f)) (q (w 0x60a0d8c1e906e5 0x13741924183872a 0x6c41168218836b 0x2dc07c816e8363) (w 0x28611681b10142 0x28404682bd006d 0x13f40c44037845a 0xde01b822d096e))) (q (q (w 0x6d401b8a4f1015 0xdc2a4880a806f 0x5344054037836a 0x202a01bc1b5006e) (w 0xde0da80370a7a 0x2142046c4e90649 0xdc04681b5094a 0x23626e880a806f)) (q (w 0x28606180bf0341 0x60a05bc0e10e6d 0x4b409240bf81e6 0x386496828a8187) (w 0x65a00ac015057d 0x242a079c0fd021a 0xa086c3b5020a 0xe4f884f90462)))) (q (q (q (w 0x12f2096c3ad0a1d 0x5a4355414d88ee 0x61a0b7c00702d3 0x2ca02fc09100be) (w 0xf434f40918392 0x13d407489b2807b 0xd4c136808b079e 0x42c048405f80be)) (q (w 0x1a84122870c8117 0x9ec27585130186 0x24400787c08123 0x1c4c38886f7073a) (w 0x22bc379400f92ee 0x14c27c400f801e 0x17e02f86b28123 0x1aca059c063020d))) (q (q (w 0x774359410784c6 0x60e12d86b28217 0x1aca0c3c18504ed 0x9cc359418983b2) (w 0x6160c2849a832f 0x1aca0d0c93d0d65 0x21435940f181e2 0xbe01786b2810b)) (q (w 0x41c07880710d65 0x1c60358a5f046e 0x3c61cd8a6100d5 0x1c407880010fa1) (w 0x1c40a086d080e3 0x25aa038c06b14be 0x153439781c908e2 0x3c6524871b016e)))))) (q (q (q (q (q (w 0x13dc0a0c53103b5 0x1fac04586a68363 0x26c445851f073a 0x4940a0880703b6) (w 0x1c40d8837d0546 0x17c47a408b92ee 0x8f4073837f0136 0x50603880890222)) (q (w 0x6c60a0808b0eb5 0x504017808b0e8d 0x1c4400681b0805f 0xbe2788141005e) (w 0x1fa045c05f06d1 0x1a9a03fc023035e 0x72403441418046 0x17c061880680d3))) (q (q (w 0x1c403f802f0a1a 0x39c007802d0e42 0x1c403f805f09e2 0x3e30e802f0a1a) (w 0x3c210836109ed 0xbc286807f00be 0x24c0a0400f80e2 0x120c007c00f03d2)) (q (w 0xb4028800e805b 0x3c00686a6801f 0x22a006c09309e2 0x444073837f0136) (w 0x135c0a080710112 0x1f444bb8813001a 0x204c27380fa801b 0x32007c00d004a)))) (q (q (q (w 0x3c2006c00f00aa 0x1c401586f1034a 0x292403582070002 0x53a007c1830f82) (w 0x287441288070392 0x4388823d07ca 0x1f0413d800f016e 0x1c40c1809b1492)) (q (w 0x1a9a007c06b081a 0x3e00780010212 0x964e181090de5 0x201c016c6770fd5) (w 0x1c4035823d143a 0x287433b8806805f 0xbc37986ff0476 0x3c035800100e2))) (q (q (w 0xac378402f8fa2 0x1c43e0802f07ca 0x400780251492 0x60c04d80070fa2) (w 0x1f44000800f004a 0x3c48687a6801f 0xae00686d0801f 0x3e006800f0da1)) (q (w 0x8f4006898d05c5 0x237401e881c805f 0x21a44c683af020a 0x26c038802f0e5e) (w 0x204a017c23d1492 0x25dc0178807143a 0x4012800f047a 0x435387d10056))))) (q (q (q (q (w 0x1a9a012c7d10056 0x7e3e8800d003e 0x23741d781050079 0x13ac38d87bb0f52) (w 0x26c11f88070756 0x214102890d021e 0x1f440068071131a 0x7c11e802502aa)) (q (w 0x812007c00f0c3a 0x3e0078237020e 0x34038894f0da1 0x3e003800f00da) (w 0x3e007853100d5 0x1b4400086a7031a 0x3c46787d1001a 0x4c2007c159001b))) (q (q (w 0x3c31f401f801a 0x4ac0298a1c801f 0x1c0c1d689d0804b 0x4422402b8e22) (w 0x8c4241402f8e22 0x14e4012800309f2 0x22bc1b9400380d6 0xf623e821a804b)) (q (w 0x250a028c0031015 0x3b40a5405382b6 0x1640cc846d0252 0x1a3c34285d1125a) (w 0x273202ac4730266 0x4bc005405f88a2 0x11dc02f400b8382 0x5b4355405f8382)))) (q (q (q (w 0x50c0ad807480db 0x1d612181a680e3 0x1aaa03fc003100d 0x50c09e4085822e) (w 0x24e03f87588117 0xc166808d0249 0xd740ae8098811b 0x23604689e28133)) (q (w 0x28204dc26706e5 0x286126824f02e6 0x236001808d1015 0x2de3c08a3912c5) (w 0x219a017c02f0fc9 0x2a5400188230896 0x5740be83688187 0x62c03c40e7869e))) (q (q (w 0x18041594079837a 0x1ee2076c1bd019e 0x7e2078c7e312d6 0x1a0c40940fb80ee) (w 0x14e02988128213 0x58c222865d0ce5 0x5410c410f88e6 0x5611081e90052)) (q (w 0x34c06a803b0181 0x3060ab88128053 0x34e40480031009 0x35638780030e19) (w 0x1b8208bc05110e5 0x392092c6e50006 0xc41040e584fe 0x23440341299046)))))))) (q (q (q (q (q (q (q (w 0x4c60ae8914825f 0x30a09ec4e10eb1 0x3440540c3838e 0x1ae09c806a8287) (w 0x204a039c44f00e5 0x150440941398a7a 0x11602288128297 0x204a0a7c29d1025)) (q (w 0xa844094157853e 0x56e52f881282b3 0x204a0a4c1491025 0x14bc409416d82ea) (w 0x5d6295881282e7 0x1aaa0bec5291025 0x65c355418384ca 0x65e52486aa8317))) (q (q (w 0x61a06cc0d90d55 0x1b41b740c98192 0x228c5184187810e 0x1140244199826e) (w 0x5640ab80308093 0x224058811c8063 0x138443c40b182ba 0x6962ba81f2823b)) (q (w 0xb0a0d7c443100d 0x14720d8c14f0292 0x59448e41b5823e 0x3620b2c54902fa) (w 0x782063c77b018e 0x53c00a40d98236 0xb140ac8034802b 0x8d40c180170582)))) (q (q (q (w 0xd406240178296 0x6a4051892e806b 0x1d1a051c0370226 0x144403861d11d6) (w 0x5840a281a2818b 0x8f40d3414582ce 0x182402d82b8834f 0x6a60d3880a80b7)) (q (w 0x2232062c0c50f12 0x201c30e84710892 0x1cfa0dbc08d018a 0x5ac0cb813d03fe) (w 0x4f609e873e832f 0x6dc278819707ed 0x198c0204197818a 0x1d1c09981bd00b6))) (q (q (w 0x1f44062819708f6 0x147a020c61d014e 0x222c062c1690316 0x20a0c5c8750526) (w 0x58400882b9033e 0x15d42bc860302ce 0x29c46481c90bd6 0x132008c447026e)) (q (w 0x60419f84bf093e 0x13622387bf02de 0x1440c580110fa1 0x10430e81430f12) (w 0x222c06080c48107 0x104041875b018b 0x5a416980d08107 0x21d414981291116))))) (q (q (q (q (w 0x29c02d80110cc6 0x147a008c1bd0266 0x3040b4805b9556 0x1e240d388791116) (w 0x136239804c814f 0x134045c08b10e5 0x22842e28161027e 0x30446985eb0af2)) (q (w 0x214008817b000e 0x6f430e8133014e 0x111c04588748023 0x54a026c61d0186) (w 0x4cc43a811508e6 0x2742318198810b 0x199c16880850182 0x1b4043815d030e))) (q (q (w 0x20c02680110da2 0x104053861d00a2 0x14c3ac40118fa2 0x4602080110eb6) (w 0x13602080c5000d 0x13c408e805509e5 0x14e30e84490166 0x14a036c4df10a5)) (q (w 0x1043f2887509ba 0x2b2029c04d0022 0x222c060816900b6 0x14e046801100a6) (w 0x201c02d80ab0e79 0x222c060808d02d2 0x4402680530eb6 0x46095861d0082)))) (q (q (q (w 0x10627984e100a9 0x2a22026c4490d2d 0x14e0ad878911d6 0x58404b80ff0039) (w 0x172c33985df0cbe 0x40c07b86a10d36 0x111c034808f007a 0x11f40de81330772)) (q (w 0xf61dc804c803b 0x187436880110352 0x6a41b9404d86e6 0x8940d0885280ab) (w 0x20e4ec84df03d2 0x5d426f888b10a5 0x127c30186c504f2 0x112404180b300c6))) (q (q (w 0x13402a812f0c3a 0x21e2026c3730fa2 0x760d38143003a 0x201c00e803d000d) (w 0x4402680c10212 0xdcc30e86d10fa2 0x1f4436880010d4e 0x3c4155818e803b)) (q (w 0x1a6c11285df0cbe 0x2bc05d85d50d42 0x3dc0cf80270096 0xae402c816701ea) (w 0x33c30085cb0696 0x2024372813301da 0x1e240d380890286 0x111c0e488eb08e2)))))) (q (q (q (q (q (w 0x13dc439403d82ba 0xf40ae805300a2 0x1f44008861d0352 0xf60568011803a) (w 0x4401e88b313b1 0x8540524011803a 0xac407a80b90176 0x59c0b68279004e)) (q (w 0x18242e8817d02ea 0x106404c866308b6 0x27409882d1127e 0x11cc44580c106ba) (w 0x50c43c80e70266 0x7241b981a70112 0x5743e8861d088e 0x1b3a013c01d0022))) (q (q (w 0x14443a887300e2 0x2c405680270022 0x1d1c3e88141003a 0x7603a880a8023) (w 0x1fc40540278022 0x400e86a6807b 0x443e886d1026a 0x76013812a8023)) (q (w 0x42013c0230e1d 0x2b400e40118162 0x1f4401186a70022 0x760a183728023) (w 0x8e0c180150f4d 0x202c00881490121 0x13608380148097 0x93400581790141)))) (q (q (q (w 0x4cc0d285f50bb6 0x276402683728017 0x12e00881490096 0x4ba029c14f13b1) (w 0x1d1c025861d01de 0x524012404b800e 0x96008804b1016 0xb0415f8113007d)) (q (w 0x940298010807f 0x1564ec802480a7 0x127c0a685e10ce5 0x62407c816d02e6) (w 0x440a482c30366 0x9422180530096 0x78c403861d08e2 0x15411480a30362))) (q (q (w 0x96003804b0022 0x441b982371015 0x14e0d7861c8097 0x612025c1350095) (w 0x26c012405588b6 0x2a4402a40718022 0x147c0b280558a3a 0x23444580110292)) (q (w 0x31a03ac04b004a 0x2c3c4407f82d2 0x1d6440486e510e6 0x2da005c61d0f82) (w 0x234005805309c2 0x1d402b814f04f2 0x19c030807f0216 0xc408d804b058a))))) (q (q (q (q (w 0x440a48025052e 0x5cc0bb851e8017 0x222c0a482c1007e 0x14e06d8184807f) (w 0x22441628a910216 0xfc018800b0236 0x23444580110292 0x2e038804b004a)) (q (w 0x52406c8031007d 0x94025800b0136 0x68c0c9400b8022 0x1640b385df033e) (w 0x172c35080fd0682 0x6b4034810d00f6 0x111c1d680cf01da 0x4b2008c13308e6))) (q (q (w 0x50c27986851176 0x724223801108e2 0x4e22480128023 0x4441283e5005d) (w 0x1d1c0068807051a 0x94a006c6d10006 0x962d081eb0012 0x63c13c81710f82)) (q (w 0x1a8430485df0566 0x11f40d6896b021a 0xeb400f81bd0266 0x7c00987b8803f) (w 0x1874368800b000e 0x1874005800d027a 0x68a006c3730fa2 0x4fc1aa815f05ae)))) (q (q (q (w 0x63c13c819b042e 0x17444a682b30326 0x89407e86090bbe 0x43454f86a10d36) (w 0x4423e81ad01aa 0x4cc0de81e9075a 0xf9441240118286 0x21e40018807051a)) (q (w 0x1e240a18011005e 0x1b44005861d000a 0x1b2002c00d0fa2 0x2c30e80050026) (w 0x92002c7470da2 0x1b140c7827902e2 0x24cc35086090bbe 0x6f423e810d0266))) (q (q (w 0x1edc08787a8801b 0x25ac078800307ca 0x4cc23e800d0f82 0x3a006c143037a) (w 0x1874006861d01be 0x361b987d10016 0x174414281450325 0x1a8407683410bbe)) (q (w 0x24cc22389a5021a 0x3540de813308fa 0x3437b89d50286 0xdcc3e8800b0c3a) (w 0x344598004801b 0x1d1c00386a706e6 0x3c1b940058246 0x5d405f817c801b))))))) (w 0x2c02a888b00b6 0x3e25b8aab1116 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,2040049),(2,1135032463309209726),(3,2064508),(4,103916399665180),(5,15301853280),(6,44),(7,633901773084735844464577585180),(10,9445602263833748349054),(11,8892199937772157386780),(13,37782732347126299540922406),(14,983084),(16,139101174472732),(17,9445602259981631406108),(18,7010605020657159749660),(19,136349643374657),(20,3166850113202586542088909032765238270226497542),(21,76170148739815414354706456),(22,7379260641566427717717),(23,1135023667216056444),(24,106115691053182),(25,9740205143287027277828),(26,633898145016036472503634436241),(27,106115154387097),(28,36573843402994765124673565),(30,983152),(32,2555883225705867585171960073920553),(33,75264044945690459381112980),(34,132507191197798),(35,207266331238429),(36,16174268518),(38,9445602261084834611244),(39,113950039617288325023735844),(40,1974392),(41,1080994217999302701),(42,633901773896658358215938375725),(44,10920981453922304860198),(46,855784546662424678),(47,111225787599524400567001129),(49,1896077572308312105),(50,130307899834470),(53,136902688120985),(55,1661881593176129561),(57,111225640025578960064978985),(60,279804977834438360323462602781),(62,14020088508101866299477),(64,13134644787066249257001),(70,241),(73,92367030714408),(74,14056981990751726837801),(79,12148170873),(84,15237474508084322050083),(89,34156213156239381232984105),(90,136903493427353),(94,4612149944720518651945),(100,9298023808194400591901),(101,14020088508101597437981),(102,90673421170501635002310673),(105,8053981251),(107,1441214007528054831),(110,136902687924377),(112,15385093523612065144868),(113,6085386449600359341903236829511696),(114,1414166021081915421),(116,197),(117,1085473624947957913),(119,563012082606645289),(121,14462684238689358585862),(125,11363433064927097757721),(131,106115557138476),(134,4612172460517820334109),(136,1121513417821560985),(139,16643981424),(140,959369537115201689),(143,141304224751742),(145,1572889),(146,8053981191),(147,1139510222869700636),(149,1573016),(150,1711436585126076501),(154,121),(156,141303955857534),(160,1245249),(161,12147687468),(165,141303418986622),(167,106115691372670),(168,100067236446375),(171,106115691307134),(172,106115691176062),(177,111225344823623436009480237),(181,99516071190556),(186,1153058959533785214),(193,106115557138460),(194,8855504637150434525229),(198,140754199945369),(200,100617462030484),(202,1751925545827958790),(213,1878060425221546052),(218,9335178538108912631934),(257,103366240927802),(277,76473708499928707739582492),(300,1139547610761666747),(362,869298094457921684),(384,141304224292990),(440,1121506820281933977),(441,180),(463,563007134804385837),(496,117110136283164),(566,13134563722822712401961),(613,13134590743870720876589),(701,3514653),(708,3219725),(716,13134568226422339772457),(738,3481969),(742,3449129),(745,3219755),(748,3416365),(751,3547437),(759,3547445),(761,3383611),(772,3547457),(782,1867876),(815,3449189),(827,4612194980717128228937),(829,2292179711696774761222180664901661),(844,16912449591),(851,1245208),(872,1736788),(931,1376296),(964,1474612),(979,1490998),(992,1523770),(1000,1572928),(1027,1966192),(1029,2031736),(1093,16980598910),(1096,9445872513899807908021),(1104,3481957),(1108,31434469602905265302405128),(1111,140754199945385),(1117,3416445),(1127,140754200043701),(1128,140754200043689),(1145,116010826244244),(1161,833265447134494760),(1199,9445872513898734166197),(1205,4612172442925231693872),(1206,4612194960923368546349),(1211,127),(1249,1121499673456353428),(1260,1491065),(1282,136903493492920),(1330,208915598811181),(1352,1153060609606656188),(1359,37782916796572980434305056),(1362,508963389520125997),(1363,486445391383273513),(1365,139100905971740),(1373,1441214009675620369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9ec15980e10c01 0x80c2398133037a 0x1c3c11587b902d6 0x3430e800f023e) (w 0x141b98aab03de 0x2ca002c03d0fa2 0x3e22484dd0082 0x13cc26e8045009d)) (q (w 0x140078449100e 0x3409987d1037a 0x3940bf40058c3a 0x16042bf85d3032a) (w 0x115c01d81210066 0x64c02c84bd033a 0x17342e280cd031e 0x181400c85f30bb2))) (q (q (w 0x22a42ff86010c06 0x4cc0de82b900f2 0x3e2398447020a 0x12008c4f91015) (w 0x3430e87d1001e 0xe2007c03d0016 0x34002800f0892 0x48c005861d0fa2)) (q (w 0x11c27940058e8e 0x4e44581b4801f 0xb4c0b181ab0ce5 0xdc40168825088a) (w 0x14405861d08e6 0xdcc3e8800d0016 0x5c407140198da2 0x1f0416b8589004a)))) (q (q (q (w 0x25ac01580f304f2 0x35c55d82b30572 0x4b435086090bbe 0x400c87110d4a) (w 0x1874239800b0da2 0xdcc3e8800d038a 0x66088880a8003 0x7e1f088f30085)) (q (w 0x140aa89131016 0x1a62012c3730002 0x270c00487c112da 0x4012802707c2) (w 0xdcc3e8800d000a 0x19dc0c887a88003 0x240c887ba8013 0x5ac06e801f0da2))) (q (q (w 0x202c11d800b0c3a 0x5041b980050002 0x609a803d0fa2 0x4002812706e5) (w 0xdc440540018256 0x202c08f88ae8013 0x19ea00fc373000a 0x240024025888a)) (q (w 0x2a7c017400986e6 0x8ec502402786a6 0x71401386d11016 0x1874004803d08e6) (w 0x2c082800d000a 0x2600f83730002 0x1b4400c81190191 0x9408688248033))))) (q (q (q (q (w 0x6600c81c508e6 0x1c44412806f02c5 0x71400c810d038a 0x7c004803d08e6) (w 0x3400580050c3a 0x1f4409a83730002 0x1619780528003 0xc04445889112be)) (q (w 0x1ac40540098002 0xc2006c00109ba 0x2f200cc159006a 0xb543d3401f876a) (w 0x2d433b87ac804b 0x9e40587a90f76 0x6415f80eb0581 0x99c11a83010012))) (q (q (w 0x9a004c3730002 0x144403803709d6 0x2c000800d0012 0x6626e87470c3a) (w 0x9e00081390319 0x17c439801f002d 0x21e4040865f0cea 0x6401384dd1046)) (q (w 0x2c00683730012 0x2342004c61d0002 0x36000880b0272 0x17bc09d81f30f11) (w 0x3404984cb0cc6 0x45a006c7890c3a 0x118c5534017954a 0x187401080170026)))) (q (q (q (w 0x4e000800d0f12 0x17ac45084cb022d 0xa200bc70f01f6 0x146c3e0839d0152) (w 0x1664231847f04b2 0x17ac2bd88a108da 0x40403b85e50bda 0x1c34069812501f6)) (q (w 0x6600187890876 0x198c2f780fb0d4d 0x4c00b80190996 0x2c30e83011116) (w 0x343c480090002 0x10ec1cf88788013 0xc1cf88748027 0x2421d8013154a))) (q (q (w 0x137430e8789001a 0x224402880528007 0xc0444582671522 0x2626e80010006) (w 0x42006c1391015 0x4600687470466 0x6c009c8cf10f1 0x60c00a87a7028e)) (q (w 0x14400888070382 0x187400080030012 0x4c04a80ca802f 0x1440088807002e) (w 0x2c00080030012 0x1a6c53240178c3a 0x21e443980810cbe 0x14400880170272)))))) (q (q (q (q (w 0x2400180010c3a 0x201c024800389ba 0x19d402080728013 0x46224847d00c6) (w 0x1200bc8af1015 0x222c448895f011a 0x161b980010602 0x341b980170e8d)) (q (w 0x53c02e400d8002 0x5c4ec800c802f 0x1d1c000800306e6 0x5e0a88064801b) (w 0x6609c830110f1 0x6140ba8157002d 0x99c5488055002a 0xc000888b1122))) (q (q (w 0x12dc006815506e6 0x400c80130012 0x3bc006401386e6 0x4e00480130c3a) (w 0x240088005000d 0x34009861d0006 0x2762002c1430007 0xc0028301009a)) (q (w 0x161b980070002 0x72003c14b100d 0x8cc3a340098006 0x3404f81fc801b) (w 0xc1b981070012 0x1384004400d8002 0x4400380228023 0x1b42003c00106e6)))) (q (q (w 0x1a1445d83e100fa 0x1384012844909e6 0xc1b98107000e 0x3430e80050002) (w 0x3a000c00b0012 0x3400480010892 0x25dc30e800b000a 0xe90842)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h64 h66 h73 h81 h82 h107 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4093,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1338 u82 82) u122 122),Z2463,Z3615⟩,⟨Z459,Z1557,Z2773,Z3857⟩,⟨Z771,(R Z1843 u44 44),(R u121 Z3132 121),Z3949⟩,⟨(R (R Z1070 u69 69) u81 81),Z2266,Z3352,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4110,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1421,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3660⟩,⟨Z525,Z1589,Z2810,Z3879⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R Z3209 u122 122),Z3966⟩,⟨(R u7 Z1148 7),Z2332,Z3425,Z4034⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1439,Z2657,Z3739⟩,⟨Z605,Z1655,(R Z2883 u64 64),Z3912⟩,⟨Z919,Z2025,Z3299,Z3983⟩,⟨Z1195,Z2356,Z3481,Z4052⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4152,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1536,(R Z2748 u113 113),Z3780⟩,⟨(R u7 Z716 7),Z1755,(R u59 (R u57 Z3003 57) 59),Z3931⟩,⟨(R Z992 u28 28),Z2154,Z3319,Z4000⟩,⟨Z1225,Z2383,Z3540,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4097,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1358,Z2485,Z3619⟩,⟨Z482,Z1562,Z2781,Z3861⟩,⟨Z776,Z1853,(R u121 Z3143 121),Z3954⟩,⟨Z1083,(R Z2271 u107 107),Z3373,Z4021⟩⟩,⟨⟨⟨Z155,Z4114,Z155,Z155⟩,Z1425,(R u59 Z2599 59),Z3666⟩,⟨Z547,Z1598,Z2834,Z3897⟩,⟨Z868,(R u37 Z1913 37),(R Z3258 u123 123),Z3971⟩,⟨(R u71 Z1165 71),Z2339,Z3433,Z4038⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4140 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1447,Z2662,Z3752⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),Z2888,Z3916⟩,⟨Z928,Z2054,Z3303,Z3987⟩,⟨Z1200,Z2365,Z3506,Z4058⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1541,Z2757,Z3810⟩,⟨(R u7 Z725 7),Z1765,(R u59 (R u57 Z3013 57) 59),Z3935⟩,⟨(R (R Z1018 u82 82) u116 116),(R Z2166 u122 122),Z3324,Z4004⟩,⟨(R u121 Z1265 121),Z2407,Z3566,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4101,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1369,Z2560,Z3635⟩,⟨Z494,Z1566,Z2792,Z3866⟩,⟨Z790,(R u37 Z1885 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z3958⟩,⟨(R Z1100 u30 30),(R u37 Z2285 37),Z3384,(R Z4026 u107 107)⟩⟩,⟨⟨⟨Z161,Z4120,Z161,Z161⟩,Z1430,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3690⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1627 u28 28) u30 30),Z2850,Z3901⟩,⟨Z876,(R u37 (R u7 Z1962 7) 37),Z3291,Z3975⟩,⟨(R u71 Z1174 71),Z2343,Z3439,Z4043⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4144 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2666,Z3757⟩,⟨(R Z673 u30 30),Z1712,(R Z2910 u116 116),Z3922⟩,⟨(R Z964 u81 81),(R (R Z2112 u73 73) u107 107),Z3307,Z3992⟩,⟨Z1212,Z2371,Z3515,Z4066⟩⟩,⟨⟨⟨Z444,Z4161,Z444,Z444⟩,Z1545,Z2764,Z3825⟩,⟨(R u71 Z748 71),(R Z1813 u107 107),Z3052,Z3939⟩,⟨Z1023,(R u59 Z2187 59),Z3328,(R Z4009 u107 107)⟩,⟨(R (R (R Z1309 u25 25) u28 28) u30 30),(R Z2430 u107 107),Z3572,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4106 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1390 u123 123),(R Z2567 u58 58),Z3653⟩,⟨Z500,Z1584,Z2797,Z3875⟩,⟨Z801,(R u101 Z1898 101),Z3199,Z3962⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),Z3390,Z4030⟩⟩,⟨⟨⟨Z261,(R Z4132 u107 107),Z261,Z261⟩,Z1434,Z2650,Z3713⟩,⟨Z594,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2872,Z3905⟩,⟨Z881,(R u101 (R u71 Z1997 71) 101),Z3295,Z3979⟩,⟨Z1189,Z2348,Z3458,Z4047⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4148,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1530,(R (R Z2722 u49 49) u61 61),Z3763⟩,⟨Z702,Z1732,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3926⟩,⟨Z982,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3314,Z3996⟩,⟨Z1219,Z2378,Z3528,(R Z4071 u107 107)⟩⟩,⟨⟨⟨Z453,Z4165,Z453,Z453⟩,Z1553,Z2769,Z3830⟩,⟨Z764,Z1830,(R (R (R Z3100 u116 116) u122 122) u123 123),Z3945⟩,⟨Z1032,Z2261,Z3335,Z4013⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3611,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1339 u82 82) u122 122),Z2465,Z3616⟩,⟨Z460,Z1558,Z2776,Z3858⟩,⟨Z772,(R Z1844 u44 44),(R u121 Z3137 121),Z3951⟩,⟨(R (R Z1072 u69 69) u81 81),Z2267,Z3353,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4111,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1422,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3661⟩,⟨(R (R Z541 u73 73) u107 107),Z1590,Z2831,Z3881⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1909 37),(R Z3210 u122 122),Z3967⟩,⟨(R u7 Z1149 7),Z2333,Z3427,Z4035⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4137,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1440,Z2658,Z3742⟩,⟨Z609,Z1657,(R Z2884 u64 64),Z3913⟩,⟨Z921,Z2028,Z3300,Z3984⟩,⟨Z1196,Z2358,Z3483,Z4053⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1537,Z2753,Z3783⟩,⟨(R u7 Z719 7),(R Z1760 u66 66),(R u59 (R u57 Z3010 57) 59),Z3932⟩,⟨(R Z994 u28 28),Z2156,Z3321,Z4001⟩,⟨Z1226,Z2388,Z3545,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u59 Z1360 59),Z2487,Z3620⟩,⟨Z485,Z1563,Z2784,Z3862⟩,⟨Z777,(R Z1867 u116 116),(R u121 Z3144 121),Z3955⟩,⟨Z1092,(R Z2273 u107 107),Z3375,Z4022⟩⟩,⟨⟨⟨Z156,Z4115,Z156,Z156⟩,Z1427,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3668⟩,⟨Z551,Z1600,Z2837,Z3898⟩,⟨Z869,(R u101 Z1936 101),(R Z3259 u123 123),(R Z3972 u107 107)⟩,⟨(R u71 Z1167 71),Z2340,Z3434,Z4039⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4141 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1461,Z2663,Z3753⟩,⟨Z659,(R u101 (R u65 Z1692 65) 101),Z2894,Z3919⟩,⟨Z943,Z2056,Z3304,Z3988⟩,⟨Z1202,Z2367,Z3509,Z4061⟩⟩,⟨⟨⟨(R (R Z410 u25 25) u41 41),Z4157,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1542,Z2758,Z3816⟩,⟨(R u71 Z736 71),Z1773,(R u59 (R u57 Z3014 57) 59),Z3936⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z2167 u122 122),Z3325,Z4005⟩,⟨(R u121 Z1268 121),Z2408,Z3568,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1372,(R (R Z2562 u49 49) u58 58),Z3641⟩,⟨Z496,Z1578,Z2793,Z3868⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z3959⟩,⟨(R Z1102 u30 30),(R (R Z2299 u41 41) u61 61),Z3385,Z4027⟩⟩,⟨⟨⟨Z163,Z4124,Z163,Z163⟩,Z1431,(R (R Z2645 u116 116) u123 123),Z3696⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2855,Z3902⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z3292,Z3976⟩,⟨Z1182,Z2344,Z3443,Z4044⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4145 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1495,Z2667,Z3759⟩,⟨(R Z675 u30 30),Z1726,(R u121 Z2940 121),(R Z3923 u107 107)⟩,⟨(R Z966 u81 81),Z2117,Z3308,Z3993⟩,⟨Z1213,Z2372,Z3519,Z4067⟩⟩,⟨⟨⟨Z446,Z4162,Z446,Z446⟩,Z1546,Z2766,Z3827⟩,⟨(R u71 Z751 71),(R Z1817 u107 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3940⟩,⟨Z1025,(R u59 Z2189 59),Z3331,Z4010⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2435,Z3589,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1391 u123 123),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3654⟩,⟨Z503,Z1585,Z2802,Z3876⟩,⟨Z804,(R u101 Z1899 101),(R Z3205 u122 122),Z3963⟩,⟨(R u7 Z1143 7),(R u101 Z2320 101),Z3401,Z4031⟩⟩,⟨⟨⟨Z264,Z4133,Z264,Z264⟩,Z1435,Z2651,Z3715⟩,⟨Z598,Z1633,(R Z2880 u64 64),Z3906⟩,⟨Z882,(R u101 (R u71 Z1999 71) 101),Z3296,Z3980⟩,⟨Z1191,Z2349,Z3469,Z4048⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4149,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1531,(R u101 Z2729 101),Z3764⟩,⟨(R u7 Z707 7),Z1735,(R u59 (R u57 Z3000 57) 59),Z3927⟩,⟨Z986,(R (R Z2143 u44 44) u58 58),Z3316,Z3997⟩,⟨Z1220,Z2379,Z3530,Z4072⟩⟩,⟨⟨⟨Z454,Z4166,Z454,Z454⟩,Z1554,Z2770,Z3831⟩,⟨Z765,Z1831,(R (R Z3101 u122 122) u123 123),Z3946⟩,⟨Z1041,Z2262,Z3337,Z4014⟩,⟨Z1320,(R (R Z2460 u44 44) u64 64),Z3612,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1340 u82 82) u122 122),Z2482,Z3617⟩,⟨Z478,Z1559,Z2778,Z3859⟩,⟨Z774,Z1846,(R u121 Z3138 121),(R Z3952 u107 107)⟩,⟨Z1076,Z2268,Z3359,Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1423,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3663⟩,⟨(R (R Z545 u73 73) u107 107),Z1592,Z2832,Z3895⟩,⟨Z865,(R u37 Z1910 37),Z3211,Z3968⟩,⟨Z1151,Z2335,Z3428,Z4036⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4138,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1441,Z2659,Z3746⟩,⟨(R Z621 u5 5),Z1658,(R Z2885 u64 64),Z3914⟩,⟨Z922,Z2033,Z3301,Z3985⟩,⟨Z1197,Z2361,Z3485,Z4055⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4154,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1538,Z2754,Z3801⟩,⟨(R u7 Z722 7),(R Z1761 u66 66),(R u59 (R u57 Z3011 57) 59),Z3933⟩,⟨(R Z995 u28 28),Z2158,Z3322,Z4002⟩,⟨Z1227,Z2389,Z3563,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1362 u25 25) u28 28),Z2541,Z3632⟩,⟨(R (R Z487 u66 66) u73 73),Z1564,Z2786,Z3863⟩,⟨Z778,(R u37 Z1875 37),Z3158,Z3956⟩,⟨(R Z1097 u30 30),Z2276,Z3380,Z4023⟩⟩,⟨⟨⟨Z158,(R Z4116 u107 107),Z158,Z158⟩,Z1428,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3670⟩,⟨Z557,Z1606,Z2841,Z3899⟩,⟨Z873,(R u101 Z1937 101),(R Z3260 u123 123),Z3973⟩,⟨(R u71 Z1171 71),Z2341,Z3436,Z4041⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4142 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2664,Z3754⟩,⟨Z661,(R u101 (R u65 Z1698 65) 101),(R Z2906 u116 116),Z3920⟩,⟨Z948,Z2057,Z3305,Z3990⟩,⟨Z1205,Z2368,Z3510,Z4063⟩⟩,⟨⟨⟨Z440,Z4158,Z440,Z440⟩,Z1543,Z2760,Z3823⟩,⟨(R u71 Z742 71),Z1788,(R u59 (R u57 Z3015 57) 59),Z3937⟩,⟨(R Z1021 u116 116),(R Z2168 u122 122),Z3326,Z4006⟩,⟨(R u121 Z1274 121),Z2411,Z3569,Z4083⟩⟩⟩,⟨⟨⟨⟨Z61,Z4103,Z61,Z61⟩,Z1373,(R (R Z2563 u49 49) u58 58),Z3642⟩,⟨Z497,Z1579,Z2794,Z3873⟩,⟨Z796,(R u101 Z1890 101),(R (R (R Z3183 u30 30) u58 58) u61 61),Z3960⟩,⟨Z1104,(R u101 Z2304 101),Z3386,Z4028⟩⟩,⟨⟨⟨Z164,Z4128,Z164,Z164⟩,Z1432,Z2648,Z3708⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2856,Z3903⟩,⟨Z878,(R u37 (R u7 Z1973 7) 37),Z3293,Z3977⟩,⟨Z1184,Z2345,Z3452,Z4045⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4146 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1496,(R u37 Z2710 37),Z3760⟩,⟨(R Z678 u30 30),Z1727,(R u121 Z2941 121),(R Z3924 u107 107)⟩,⟨Z970,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3309,Z3994⟩,⟨Z1215,Z2373,Z3524,Z4068⟩⟩,⟨⟨⟨Z450,Z4163,Z450,Z450⟩,Z1547,Z2767,Z3828⟩,⟨Z758,Z1818,Z3097,Z3941⟩,⟨Z1028,(R u59 Z2190 59),Z3333,Z4011⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2450,Z3593,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1392 u123 123),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3656⟩,⟨Z514,Z1586,Z2804,Z3877⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),(R Z3206 u122 122),Z3964⟩,⟨(R u7 Z1145 7),Z2329,Z3422,Z4032⟩⟩,⟨⟨⟨Z267,Z4134,Z267,Z267⟩,Z1436,Z2653,Z3716⟩,⟨Z599,Z1641,(R Z2881 u64 64),Z3908⟩,⟨Z884,(R u101 (R u71 Z2000 71) 101),Z3297,Z3981⟩,⟨Z1193,Z2353,Z3477,Z4049⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4150,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1532,(R u101 Z2740 101),Z3776⟩,⟨(R u7 Z710 7),Z1737,(R u59 (R u57 Z3001 57) 59),Z3928⟩,⟨Z989,Z2145,Z3317,Z3998⟩,⟨Z1222,Z2381,Z3531,Z4073⟩⟩,⟨⟨⟨Z455,Z4167,Z455,Z455⟩,Z1555,Z2771,Z3854⟩,⟨Z768,(R Z1839 u44 44),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3947⟩,⟨(R Z1047 u5 5),Z2263,Z3339,Z4015⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R Z2461 u44 44) u64 64),Z3613,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4096,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1341,Z2484,Z3618⟩,⟨Z479,Z1560,Z2780,Z3860⟩,⟨Z775,Z1849,(R u121 Z3142 121),Z3953⟩,⟨Z1079,Z2269,Z3372,Z4020⟩⟩,⟨⟨⟨Z141,Z4113,Z141,Z141⟩,Z1424,Z2594,Z3665⟩,⟨Z546,Z1597,Z2833,Z3896⟩,⟨Z866,(R u37 Z1912 37),(R u59 Z3230 59),Z3969⟩,⟨(R u71 Z1161 71),Z2336,Z3432,Z4037⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4139,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1445,Z2660,Z3750⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),Z2887,Z3915⟩,⟨Z926,Z2034,Z3302,Z3986⟩,⟨Z1199,Z2362,Z3501,(R Z4057 u107 107)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4155,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1539,Z2755,Z3806⟩,⟨(R u7 Z723 7),(R Z1763 u66 66),(R u59 (R u57 Z3012 57) 59),Z3934⟩,⟨(R Z996 u28 28),(R Z2164 u122 122),Z3323,Z4003⟩,⟨Z1228,Z2406,Z3564,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1368,Z2553,Z3633⟩,⟨Z493,Z1565,Z2790,Z3864⟩,⟨Z780,(R u37 Z1876 37),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3957⟩,⟨(R Z1098 u30 30),(R u37 Z2278 37),Z3382,Z4025⟩⟩,⟨⟨⟨Z159,Z4118,Z159,Z159⟩,Z1429,(R (R Z2643 u113 113) u116 116),Z3689⟩,⟨(R (R Z569 u28 28) u44 44),Z1614,Z2843,Z3900⟩,⟨Z875,(R u101 Z1939 101),(R Z3262 u123 123),Z3974⟩,⟨(R u71 Z1172 71),Z2342,Z3437,(R Z4042 u107 107)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4143 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2665,Z3756⟩,⟨Z667,(R u101 (R u65 Z1703 65) 101),Z2909,Z3921⟩,⟨Z952,(R u121 Z2096 121),Z3306,(R Z3991 u107 107)⟩,⟨Z1210,Z2369,Z3512,Z4064⟩⟩,⟨⟨⟨Z443,Z4160,Z443,Z443⟩,Z1544,Z2762,Z3824⟩,⟨(R u71 Z746 71),Z1791,(R u59 Z3024 59),Z3938⟩,⟨(R (R Z1022 u82 82) u116 116),(R Z2169 u122 122),Z3327,Z4008⟩,⟨Z1288,Z2418,Z3570,Z4084⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R Z1389 u123 123),(R (R Z2565 u49 49) u58 58),Z3651⟩,⟨Z499,Z1583,Z2796,Z3874⟩,⟨Z797,(R u101 Z1891 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3961⟩,⟨(R u7 Z1137 7),(R u101 Z2310 101),Z3388,Z4029⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z1433,Z2649,Z3710⟩,⟨Z581,(R (R Z1631 u28 28) u64 64),Z2859,Z3904⟩,⟨Z879,(R u37 (R u7 Z1974 7) 37),Z3294,Z3978⟩,⟨Z1187,Z2346,Z3456,Z4046⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,Z1499,(R u37 Z2716 37),Z3762⟩,⟨Z700,Z1729,(R u121 Z2944 121),Z3925⟩,⟨Z980,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3311,Z3995⟩,⟨Z1217,Z2374,Z3527,Z4070⟩⟩,⟨⟨⟨Z452,Z4164,Z452,Z452⟩,Z1550,Z2768,Z3829⟩,⟨Z761,Z1824,(R (R (R Z3099 u116 116) u122 122) u123 123),Z3943⟩,⟨Z1030,(R (R Z2192 u41 41) u44 44),Z3334,Z4012⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3610,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4109,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1393 u123 123),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3658⟩,⟨Z519,Z1588,Z2806,Z3878⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),(R Z3207 u122 122),Z3965⟩,⟨(R u7 Z1146 7),Z2330,Z3424,Z4033⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4135,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1438,Z2654,Z3733⟩,⟨Z602,Z1654,Z2882,Z3910⟩,⟨Z917,Z2011,Z3298,Z3982⟩,⟨Z1194,Z2354,Z3479,Z4050⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4151,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1533,(R u101 Z2742 101),Z3778⟩,⟨(R u7 Z713 7),Z1752,(R u59 (R u57 Z3002 57) 59),Z3930⟩,⟨(R Z991 u28 28),Z2148,Z3318,Z3999⟩,⟨Z1224,Z2382,Z3534,Z4074⟩⟩,⟨⟨Z456,Z1556,Z2772,Z3856⟩,⟨Z770,(R Z1842 u44 44),(R (R Z3104 u116 116) u122 122),Z3948⟩,⟨(R Z1049 u5 5),Z2265,Z3351,Z4016⟩,⟨(R Z1337 u122 122),Z2462,Z3614,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
