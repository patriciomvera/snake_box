import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912539772) (lf 286725) (lf 286725)) (lf 12148121765) (lf 1679555) (lf 9298240007368016167116)) (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (lf 4228243495) (lf 134704738771093) (lf 68726792364093)) (node (node (lf 7822230218758660702340) (lf 116561655005256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 100617327796375) (lf 51133398294557) (lf 3522841)) (node (lf 86322065875085) (lf 140200551866551) (lf 6913024035) (lf 3506533))) (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 12282355879) (lf 14832771277) (lf 16175194321)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 9076798002144061571270) (lf 140203706269886)) (node (node (lf 118209782161559) (lf 15435874383) (lf 118209782161559) (lf 118209782161559)) (lf 4362543157) (lf 123709890928797) (lf 3506485)) (node (lf 10805829787) (lf 581699) (lf 1612345298024710182) (lf 3482023))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 1712209) (lf 2023651)) (node (node (lf 29138736029715) (lf 548928) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 5973385289) (lf 3252619)) (node (node (lf 84122774184073) (lf 125358687682646) (lf 84122774184073) (lf 84122774184073)) (lf 102816351084699) (lf 105785658228184424664121374) (lf 3490121)) (node (lf 35736342700049) (lf 117111747322053) (lf 7315742763) (lf 3383707))) (node (node (node (lf 13490069641) (lf 123156845821996) (lf 13490069641) (lf 13490069641)) (lf 59926403915789) (lf 14430150867) (lf 17114783927)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1098979476296319140) (lf 1008925627905638600) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221912093) (lf 123710025212065) (lf 3539285)) (node (lf 15235063971) (lf 1646665) (lf 13429720636300764741676) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 15369281669) (lf 1925327) (lf 13503584176538449985582)) (node (node (lf 1433745) (lf 138550545711156) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 9003002018649834406084) (lf 16980541676)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651925142) (lf 68725718556749) (lf 3178789)) (node (lf 720662262378037388) (lf 140200551833759) (lf 8634112179769926238370) (lf 3457383))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (lf 1368229) (lf 13758931085) (lf 1085498367919390896)) (node (node (lf 7674638256168252833928) (lf 12482773050) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 9076798002144061472918) (lf 1040481)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 139103053717709) (lf 3359035)) (node (lf 10671579287) (lf 1630403) (lf 1892581) (lf 3375481))) (node (node (node (lf 1368199) (lf 138548935098396) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 123709085556881) (lf 1859763)) (node (node (lf 46732801122323) (lf 1695808) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 6510288921) (lf 3326211)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 102816283967642) (lf 140202833862871) (lf 3260747)) (node (lf 123705863954585) (lf 125908377182341) (lf 16040960235) (lf 10470088732))) (node (node (node (lf 86321394720901) (lf 138550008840236) (lf 86321394720901) (lf 86321394720901)) (lf 97318390292645) (lf 14430134419) (lf 25233653816)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 1098979476296204436) (lf 6241869851) (lf 3244303)) (node (lf 102814874558611) (lf 68723570810925) (lf 123709890961569) (lf 3490135)) (node (lf 1351717) (lf 12101460473106039095304) (lf 132507057873069) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 56628003266595) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 927837191354318982) (lf 13087719478) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 9003002017000365523092) (lf 2089087)) (node (node (lf 47832447049751) (lf 14227767375) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 123709890978005) (lf 3309863)) (node (lf 990878240020267148) (lf 4362592317) (lf 1603340847750594628) (lf 3244397))) (node (node (node (lf 11074117765) (lf 10469507100) (lf 11074117765) (lf 11074117765)) (lf 1450149) (lf 663631) (lf 811091)) (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 5973401685) (lf 1024065)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 9298167940976811344076) (lf 3408193)) (node (lf 14966579351) (lf 46734412161093) (lf 16175112393) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 102266124582956) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 132506252353681) (lf 16980549845)) (node (node (lf 46730922074117) (lf 15301640256) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 119311441764505) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311931) (lf 140202699612319) (lf 3211601)) (node (lf 123705863905425) (lf 8412670170696942895236) (lf 15772442795) (lf 12080701492))) (node (node (node (lf 112711552868493) (lf 12080119860) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 48933972254741) (lf 8523833403)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 14832853147) (lf 3277077)) (node (lf 981886983952629915) (lf 35738356244535) (lf 1013431976714764448) (lf 3211615)) (node (lf 55528357404677) (lf 14564270279) (lf 132507057823949) (lf 15033491552)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 10847144907794593103878) (lf 7315497029) (lf 140203773452463)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 12617996333166656897094) (lf 140203773386943)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558553) (lf 121510733455517) (lf 3375413)) (node (lf 6375596059) (lf 4362543153) (lf 9003074083391570215076) (lf 3244399))) (node (node (node (lf 13221798021) (lf 10469629980) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 1712335) (lf 2023669)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 48934106505241) (lf 3187075)) (node (node (lf 84628054252196339615170568) (lf 16107864148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 94905178124558541550600218) (lf 9298167940976408625308) (lf 3178821)) (node (lf 18144022470681) (lf 55530236715013) (lf 131956832239816) (lf 3219847))) (node (node (node (lf 9731907717) (lf 109962706092076) (lf 9731907717) (lf 9731907717)) (lf 1417261) (lf 6107603027) (lf 16443416757)) (node (node (lf 46732801122309) (lf 17046683712) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 123709622493385) (lf 3178761)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860077) (lf 9371950412022486253726) (lf 3391829)) (node (lf 1335331) (lf 127008023060679) (lf 59930565189677) (lf 1105984))) (node (node (node (lf 918828891648401540) (lf 12080242740) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 12544182333624451366932) (lf 8389615725)) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835849238) (lf 999920078253867162) (lf 3375385)) (node (lf 85837127663781805736280084) (lf 69823216705591) (lf 6913040483) (lf 3375461)) (node (lf 11611185315) (lf 745551) (lf 132507057627309) (lf 15436144742))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185285) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 134705007206597) (lf 14020088513050138345532)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 53332555767885) (lf 3277083)) (node (lf 121506572230805) (lf 140200551866543) (lf 15772459235) (lf 3539301))) (node (node (node (lf 2483200005) (lf 16107372568) (lf 2483200005) (lf 2483200005)) (lf 15503646887) (lf 15906513101) (lf 16175194289)) (node (node (lf 11879456905) (lf 16107618358) (lf 11879456905) (lf 11879456905)) (lf 16174686381) (lf 8191327264458147414166) (lf 1148553160883421374)) (node (node (lf 100615985488019) (lf 15436734566) (lf 100615985488019) (lf 100615985488019)) (lf 3825639449) (lf 139103322218701) (lf 3522869)) (node (lf 10805829783) (lf 680003) (lf 131407143526599) (lf 3359091))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 12396644407632502292496) (lf 2023635)) (node (node (lf 46730922074131) (lf 1597504) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 48933972287513) (lf 3260675)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 104466155454634) (lf 123710025195735) (lf 3162443)) (node (lf 53330676293657) (lf 125908377215173) (lf 7449960547) (lf 10200743943))) (node (node (node (lf 13490135177) (lf 125355869110316) (lf 13490135177) (lf 13490135177)) (lf 90671650296583557193433100) (lf 14698586323) (lf 16577781975)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 1098979476296319124) (lf 977398781112287384) (lf 3244301)) (node (node (lf 87421711769747) (lf 16913399932) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 123710025179345) (lf 3359063)) (node (lf 11476983971) (lf 48933166964805) (lf 13429788191944845393964) (lf 1105999)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 1794243) (lf 140203907735787)) (node (node (lf 1302663) (lf 139650057355316) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 8117540287063797563540) (lf 16980541660)) (node (node (lf 47830836387863) (lf 16107765832) (lf 47830836387863) (lf 47830836387863)) (lf 9076626847213796245654) (lf 51132995575837) (lf 3309861)) (node (lf 8117288054694580748428) (lf 860289795624386718) (lf 1876069) (lf 3506535))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 1450151) (lf 15906611405) (lf 1007715)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 9076798001593970114710) (lf 1040449)) (node (node (lf 7895918115861830975622) (lf 16913129596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416639129) (lf 121510330736797) (lf 3277119)) (node (lf 12819095707) (lf 1728707) (lf 16175128777) (lf 3408249))) (node (node (node (lf 1630343) (lf 139648446742556) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 132505178579089) (lf 1728691)) (node (node (lf 29139004497941) (lf 14227767360) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 5973286937) (lf 3350935)) (node (node (lf 119307280490633) (lf 125359358771296) (lf 119307280490633) (lf 119307280490633)) (lf 35738222026805) (lf 123710025162911) (lf 3293515)) (node (lf 88521223381137) (lf 8412670172896167502018) (lf 15906726115) (lf 11543085063))) (node (node (node (lf 95117487743109) (lf 139649520484396) (lf 95117487743109) (lf 95117487743109)) (lf 130303739125925) (lf 8043744303020015894674) (lf 8389615723)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 104576584825608357357961242) (lf 3260687)) (node (lf 120409073885339) (lf 68723570810909) (lf 123709622460577) (lf 3539287)) (node (lf 55528357404707) (lf 12101460473106039078920) (lf 139104127639781) (lf 14362001415)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 1679437) (lf 140203773485287)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 9003002018649834291348) (lf 69826438225983)) (node (node (lf 84022336846697872777953286) (lf 14228774996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558581) (lf 139103322218715) (lf 3326247)) (node (lf 990879889489035404) (lf 4362592289) (lf 1603340847750594596) (lf 3309933))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 1515685) (lf 647239) (lf 811059)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 48934106603545) (lf 8389402689)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 94902964506261946789871642) (lf 8265136760400524181660) (lf 3440961)) (node (lf 14966841503) (lf 55530505183301) (lf 1974501) (lf 3506553))) (node (node (node (lf 9739988966106397196292) (lf 11543248940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 837765199746654370) (lf 8855378520966094717072) (lf 16980549813)) (node (node (lf 46732801155093) (lf 15435874368) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 123709622509769) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 139653010145376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504365) (lf 140202699579551) (lf 3244369)) (node (lf 725166411895472272) (lf 8412670172895966150788) (lf 1071986469458690218) (lf 12214919222))) (node (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693907596) (lf 51132995510293) (lf 8255266875)) (node (node (lf 117110136316053) (lf 1966147) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947558) (lf 14967070931) (lf 3211543)) (node (lf 981886983952621714) (lf 35738356211759) (lf 1013431976714698912) (lf 3277151)) (node (lf 55528894275589) (lf 13490512009) (lf 132507057823917) (lf 15301640199)))) (node (node (node (node (lf 872488965) (lf 117657945423896) (lf 872488965) (lf 872488965)) (lf 11745419427) (lf 5167947789) (lf 8855513644349823500462)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 11879702701) (lf 12617996333166656897046) (lf 140204243271902)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 4362543159) (lf 139103053766813) (lf 3391797)) (node (lf 4228112407) (lf 96716463925156082222497824) (lf 1892455) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 13892812828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438747504683) (lf 1695943) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 16107651130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 5973401625) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 138552693194836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 94905178115550791936065562) (lf 1826911) (lf 3375433)) (node (lf 35736342749209) (lf 55531042086981) (lf 1925227) (lf 3391869))) (node (node (node (lf 10268778629) (lf 13892943916) (lf 10268778629) (lf 10268778629)) (lf 26941055082509) (lf 5704933395) (lf 1135041811574325428)) (node (node (lf 83418980840616371454885892) (lf 13422362691) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363464596172608667668) (lf 123709622493337) (lf 3211529)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (lf 35738221977645) (lf 1843297) (lf 3424597)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 68726792429645) (lf 1105987))) (node (node (node (lf 918828892453707908) (lf 13893009460) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719403) (lf 12544200349672429617172) (lf 8389615709)) (node (node (lf 117110136283269) (lf 17047249022) (lf 117110136283269) (lf 117110136283269)) (lf 105015777091735) (lf 1810525) (lf 3408153)) (node (lf 85837127663781805736230924) (lf 96114251522628260181950494) (lf 7181475939) (lf 3391845)) (node (lf 12148056227) (lf 876623) (lf 139104127590605) (lf 1966087))))) (node (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 12148056197) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 134705007206549) (lf 139104664527069)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 7010591510958326464662) (lf 53332555767837) (lf 3391773)) (node (lf 121506572230797) (lf 140200551866527) (lf 15504007331) (lf 3359079))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 14832738501) (lf 16175177937)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 132503030833297) (lf 9076798002144061571222) (lf 1040509)) (node (node (lf 118209782145171) (lf 1966159) (lf 118209782145171) (lf 118209782145171)) (lf 4362543129) (lf 123709890863261) (lf 3359031)) (node (lf 12819112095) (lf 811075) (lf 9076870067985174806694) (lf 3391859))) (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 123709085556937) (lf 2023603)) (node (node (lf 29139004465171) (lf 13422362688) (lf 29139004465171) (lf 29139004465171)) (lf 12282388643) (lf 5973385241) (lf 3285391)) (node (node (lf 88520954929289) (lf 16107880534) (lf 88520954929289) (lf 88520954929289)) (lf 104466155454618) (lf 140202833862875) (lf 3195211)) (node (lf 88521357631641) (lf 117111478853765) (lf 8255299691) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 126455380754476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307651620) (lf 14295916691) (lf 16577781943)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 9002839869819446395028) (lf 1794139) (lf 3162383)) (node (node (lf 102815008792731) (lf 17047617662) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 123710025179297) (lf 3408215)) (node (lf 15235113123) (lf 12101460473106039095364) (lf 132507057873125) (lf 1695879)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 1925315) (lf 132507192090799)) (node (node (lf 1433735) (lf 102266795671606) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 9003002018649834406036) (lf 16980476124)) (node (node (lf 47832447000599) (lf 138551887888456) (lf 47832447000599) (lf 47832447000599)) (lf 9076653869361651826838) (lf 68725718556701) (lf 3211559)) (node (lf 990879889489084564) (lf 1144019321196232862) (lf 59930162520101) (lf 3539303))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 1515687) (lf 14832738445) (lf 1007699)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1777753) (lf 8523620417)) (node (node (lf 7896026205551489900678) (lf 17046683727) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416622745) (lf 139103053717661) (lf 3350935)) (node (lf 14966579355) (lf 1859779) (lf 1974503) (lf 3424633))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 132506252353737) (lf 1108019663920054450)) (node (node (lf 46731190542357) (lf 14362001472) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 123709622509781) (lf 3416479)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026797) (lf 140202833862815) (lf 3342667)) (node (lf 123705863938201) (lf 7822338331541218279556) (lf 15906726059) (lf 11543830572))) (node (node (node (lf 95118293082253) (lf 100067638165556) (lf 95118293082253) (lf 95118293082253)) (lf 792728653582860428) (lf 1744981) (lf 8389615707)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 14967087323) (lf 3293455)) (node (lf 837756402579759250) (lf 68723570745373) (lf 1013431976714764496) (lf 3490139)) (node (lf 55528894275619) (lf 114912455614661) (lf 139104127639725) (lf 14362402902)))) (node (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 7315529805) (lf 131407411994799)) (node (node (lf 1140957193) (lf 12214460470) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 1761367) (lf 140204310388959)) (node (node (lf 84023517438318590189256710) (lf 14362001487) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772813337) (lf 123709890977949) (lf 3309867)) (node (lf 4228128799) (lf 4362575929) (lf 1603336999258325028) (lf 3162479))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 1351817) (lf 778319) (lf 679987)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 6510288983) (lf 794689)) (node (node (lf 31337759301641) (lf 125358553464916) (lf 31337759301641) (lf 31337759301641)) (lf 94905178124558541550665770) (lf 9298167940976811344028) (lf 3522881)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 1876169) (lf 3539321))) (node (node (node (lf 9740205138888510980100) (lf 11543273516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1053937981860438178) (lf 1728595) (lf 16443547861)) (node (node (lf 46731190509573) (lf 1966144) (lf 46731190509573) (lf 46731190509573)) (lf 11363464596172608782356) (lf 123709622509721) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 126459138850916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064504349) (lf 8265145767599913156766) (lf 3342673)) (node (lf 1008894837821505688) (lf 1630279) (lf 1941613) (lf 12483354682))) (node (node (node (lf 112710479093893) (lf 13087703092) (lf 112710479093893) (lf 112710479093893)) (lf 1062944631225090188) (lf 12544200349672429731908) (lf 8255135803)) (node (node (lf 99516339626117) (lf 1966275) (lf 99516339626117) (lf 99516339626117)) (lf 11437260579666835947542) (lf 14967070875) (lf 3227927)) (node (lf 1286173) (lf 35738356211743) (lf 1013431976446263456) (lf 3318163)) (node (lf 10773132750418740527108) (lf 7969930299079227113608) (lf 139104396091597) (lf 15301927012)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (lf 12282290339) (lf 7315628109) (lf 16175194349)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 132503030849709) (lf 12617969311018801217558) (lf 140204243271870)) (node (node (lf 100615985504407) (lf 15301640271) (lf 100615985504407) (lf 100615985504407)) (lf 3825655833) (lf 123709890928845) (lf 3424565)) (node (lf 6375596055) (lf 1597507) (lf 1612349146651181126) (lf 3309935))) (node (node (node (lf 73735) (lf 116558702215196) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 1827023) (lf 2007251)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 53332287332425) (lf 3219847)) (node (node (lf 84628054252200188107194376) (lf 139652204838996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015911276699) (lf 53332690001951) (lf 3408201)) (node (lf 35736342732825) (lf 55531042021381) (lf 7449976939) (lf 3416479))) (node (node (node (lf 10268844169) (lf 116559775957036) (lf 10268844169) (lf 10268844169)) (lf 59926672416805) (lf 6107619411) (lf 17114783975)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 101716973625493) (lf 119311307448473) (lf 3227913)) (node (node (lf 50031738724379) (lf 16108011622) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 123710025212121) (lf 3473749)) (node (lf 2886000675) (lf 8486430125394151096454) (lf 68726792429613) (lf 1597575))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (lf 3288719399) (lf 134705007239381) (lf 8389501021)) (node (node (lf 6641530511650192507012) (lf 13422420040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642841255) (lf 53332555817045) (lf 3424537)) (node (lf 88521223397525) (lf 105015911309487) (lf 6778806307) (lf 3424613)) (node (lf 15369281699) (lf 12175328519692063703106) (lf 139104127590573) (lf 1966215))))) (node (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (lf 15369412773) (lf 1794255) (lf 1957999)) (node (node (lf 1302673) (lf 16107601972) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 134704470204565) (lf 139104597410012)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 9076653869361651925158) (lf 68725987057693) (lf 3522845)) (node (lf 121506572181645) (lf 140200551833775) (lf 15772442787) (lf 3408231))) (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 11208532105) (lf 15906480325) (lf 16175177905)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 16174686353) (lf 9076770979996205891734) (lf 8523849793)) (node (node (lf 118209782210711) (lf 1966287) (lf 118209782210711) (lf 118209782210711)) (lf 12416639157) (lf 139103322218653) (lf 3408183)) (node (lf 14966595743) (lf 1614019) (lf 16175128805) (lf 3252619))) (node (node (node (lf 1237127) (lf 16107405340) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 132506252353741) (lf 1859795)) (node (node (lf 46731190509587) (lf 647232) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 6510288969) (lf 3293443)) (node (node (lf 101715631349911) (lf 138552827412566) (lf 101715631349911) (lf 101715631349911)) (lf 104466155389082) (lf 123710025195679) (lf 3244363)) (node (lf 123705863954589) (lf 117111747289221) (lf 7449960491) (lf 10469212167))) (node (node (node (lf 9887797121270329483268) (lf 16107536428) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307602444) (lf 14698602707) (lf 16577650871)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 1098977826827436180) (lf 6376104027) (lf 3211535)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 33538661785629) (lf 123709890961617) (lf 3473751)) (node (lf 8338730055520019054755) (lf 12101460469257547055112) (lf 139104396091627) (lf 14227767303)))) (node (node (node (node (lf 1335431) (lf 10201071640) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 1925339) (lf 140203907735783)) (node (node (lf 1433759) (lf 12214337590) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 9002984002601856041108) (lf 139104597410012)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 990879889489084556) (lf 1144019320927797406) (lf 59930162274341) (lf 3178861))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (lf 1368201) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 1812127763) (lf 13893058618) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 48934106603593) (lf 1024097)) (node (node (lf 7896026205551422750854) (lf 17047347326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717040857240) (lf 139103053652125) (lf 3375425)) (node (lf 12819095703) (lf 1613893) (lf 1892553) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 100067101294636) (lf 40133852209157) (lf 40133852209157)) (lf 129205167055019) (lf 123709085524113) (lf 16980549861)) (node (node (lf 29138736029701) (lf 15033172032) (lf 29138736029701) (lf 29138736029701)) (lf 31339638579221) (lf 119311441764553) (lf 3449251)) (node (node (lf 7969822190145161576596) (lf 16107962464) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738222026781) (lf 140202699612375) (lf 3178833)) (node (lf 123705863938193) (lf 8412634141899923931268) (lf 16040943787) (lf 12080021511))) (node (node (node (lf 112710479126669) (lf 102266661453876) (lf 112710479126669) (lf 112710479126669)) (lf 1062946280693907620) (lf 46734814781461) (lf 8389615675)) (node (node (lf 99516071190661) (lf 15435874371) (lf 99516071190661) (lf 99516071190661)) (lf 30239992635415) (lf 14832853203) (lf 3326223)) (node (lf 981871590655615122) (lf 1564735) (lf 8302034753247350751392) (lf 3277149)) (node (lf 55528894341157) (lf 14027399367) (lf 139104396091621) (lf 15033171975)))) (node (node (node (node (lf 873787397950718084) (lf 10201194520) (lf 873787397950718084) (lf 873787397950718084)) (lf 10846928735012479320070) (lf 6241755205) (lf 140203773485231)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 52232641470487) (lf 140204310388927)) (node (node (lf 84023517546408279781031942) (lf 14362992726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3825655861) (lf 139103053766869) (lf 3522861)) (node (lf 2080595991) (lf 4362575905) (lf 1603340847750348836) (lf 3211631))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (lf 828759099600830600) (lf 909391) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 125356808634426) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 5973401673) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 126458065109076) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 3547567)) (node (lf 1318945) (lf 46734143692805) (lf 1974473) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 13087637548) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064422562) (lf 5839167571) (lf 16443547829)) (node (node (lf 46732801187861) (lf 16912449600) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 119311441666201) (lf 3383707)) (node (node (lf 1269787) (lf 16107995236) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 9371954918371161129118) (lf 3375445)) (node (lf 1008894837687255184) (lf 56630687899719) (lf 68726792478821) (lf 524295))) (node (node (node (lf 112711552966797) (lf 109963242962996) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693858444) (lf 12544200349672429731860) (lf 2072701)) (node (node (lf 117108525670533) (lf 16912449603) (lf 117108525670533) (lf 117108525670533)) (lf 11437233557518980268054) (lf 14698569883) (lf 3277079)) (node (lf 85835946946058649289785356) (lf 34638576148511) (lf 1013430876934635680) (lf 3514795)) (node (lf 10773348923200854310916) (lf 647245) (lf 139104396091565) (lf 15435874311)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 15503515811) (lf 14027432133) (lf 132507192107217)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (lf 16174686383) (lf 12617996333166656798742) (lf 140204243140798)) (node (node (lf 118208171548823) (lf 15302516836) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 139103322218709) (lf 3473717)) (node (lf 6375858207) (lf 565315) (lf 1612349146651181094) (lf 3342703))) (node (node (node (lf 188423) (lf 117658213859356) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 1958095) (lf 2007219)) (node (node (lf 15944596496403) (lf 139650460008506) (lf 15944596496403) (lf 15944596496403)) (lf 12148170915) (lf 6510288981) (lf 3227907)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 105015911211163) (lf 52232909938719) (lf 3457353)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 8255283307) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 117659287601196) (lf 110511187435657) (lf 110511187435657)) (lf 59927477723173) (lf 5839151123) (lf 17114783959)) (node (node (lf 99516071190675) (lf 1597519) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 123709622395033) (lf 3293449)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311925) (lf 123710025212113) (lf 3490133)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 59930162339885) (lf 13422362631))) (node (node (node (lf 647199) (lf 117659824472116) (lf 647199) (lf 647199)) (lf 7449485359) (lf 134704738771141) (lf 8389500989)) (node (node (lf 7822122132367603810436) (lf 13893173320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642841239) (lf 68725718605909) (lf 3490073)) (node (lf 121506840682651) (lf 105015911309471) (lf 7181492323) (lf 3457381)) (node (lf 99517413499043) (lf 1695949) (lf 139104127393965) (lf 16912449543))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c1fe423384660b9a549c4fb0d191dee3ac877b152526d64da8758953715e42c84a998242129a54bc0d7152b14145484a938b2a18c423c4a91897a0ed423d4a8f82420c22546c12106560c22545c07703252a260698478950f27d45324a85898a19a2541c4c10cd12a062d9895a94ff17d44b2444589be111253ec7bb05a91d2610e83068d8b0ff4362874894f701dc13b4a798516078c12b4a77826e1ecc4c6c7770dfd160e3278583131a1a1a13ac24904e926ae0e489aa85d3048418542df85be18fc1744a7592f20b4a536c51714d929ce06982da94e31f043b1472b857a0b821bdc08306f61bac3cd872a94df069c052809094db118c248429f853e0242535c0f1091d1d0e3a1884b0d5620c24bfc5b7106d1d0e33484ad0e8620fc25a84b70962210441b883d12fe29b428f8a6a94db15b4226884692ff19a43a1883f096a2104258883d108e151441d883512fe29ae4248a698d6220c24bfc6510a3e1a1c2f3897e8e871d0c42086b51061299e2f3868892ff17d420847438cbe152442384ad107620d43e488310d62212434d869f0c22182c4c685710ada06944bf4289814a0a2404846b98d721d0c1fe4a65855a0d2c1694a638af2164a530c7b90d750f6e1ef85af07b5075e0d5816c83ab075404381d68b7b16f42e1859094bf115c24d409b87ce026c1f24a5d81a6130c52dc2d50c6a11e252cc7bf0eb71ebc3ad4a4794aa291c0484a558486295252bc66706111d163a283fc94ab0df41a14a53869a22f2528c383070a0242527c5490cbe1a7a1bcc37911b1271616289c4949b091c1a44a4b86de0d12524c2c3148f05941bf834494630d141a481a5146129161c083089487191c2464445888a15da4e7c651139d290629381cd089a137c2bb4a3f8b6e211a51ec6b5129d28ee1ad834b10a128e61108090946f26cc23c4a3586b60d7c4344a3385960b2400b4a31851a0242517c4610cbe129a0ffc1ff05cd1c163de8704945b175427d8686945719841c483089453109c2128686944f194c1704a258c1e1a72511c21d002d26a64d485a0944328444624a1f91a628764f288d094370874162830a943326ec16b4a178cc21a723bfc77f0f421d7250ac6450619284e10e82c5060928462db88d4941f0a1c506c1a501211c1e36a8706941716dc433497b92f61dea504c7bd0ef527be25f89f913dd281e0fd82e0940b17dc3444a0388c61232500c4b108ae11e24ffc65f0949260e328898293fb194c17149fb8582037c17149f993d619a24fbc853054623524fac71f0da31b443bf85948d9b1b344f9c7ab0cd117f632785fd0d1127c626e80e102a127be28284bf08f527b623c89eb931e1eaa4f4c6d70f0a16724f3c32d10e12386470801693cb15e42ca49e38fd2244c04849e188ca02ea4b8c8dd0fc225c23bec7af0ef922ae45587d5002d277e3298659127527764e5890693b706b40b749d981e6191417149d7826e275639287c10df1274e04183fd0dce1ee43a249d1860e0c2c0d7812a939f14b434549cd88c2129a3d6c7af0f59272e2d9890a9393269c3d449c7835202dc09449c5858e005a4e1c461094927060d584f8937f149428a8410937b12ec48149bb8daa1c8a4dcc461094126de38d89b58f7a1bea4d9c78f0e4126c60708465091926be48084b1120526ae0e880908f471e8c31b49998106015437287b70db11bbe07c82e68d97020c36586ee932f0da44cac1ef05a525d60f1822492df14542b947bb8e4619a436a87b48b1f163c4c046cf8d9e1efa3c7c6d30ebd1b063de87ba8d7f11442b9458f92ea182c30887e111fe26ac31c86510c9e194c34f8901120e21dc4ca858f11260e041c488c5115a0244156834b132e1eac366871b05a60b540f4899903de035c42c88370d7b0a9c2dfc06d04ed163e4d586390d3e194c43b89950c9e241c4ba860f12120dbc32889010c7a1f8447f88dd07ba182c30882ab0b1e240c25084ab095a040c33482f5134a1ea22c7c2ab132a15e41b7867711fe237446d87df0962115c33487a90f561b5c36687250f461c6c3ac877b05ea0bcc31b810f0222085410986bd0baa16fc2c782d701ae1a344b788368b1f07bc0f9858f000611d435b841d0d721e3c2f146bd8fc223fc47e88db0fbe164c2c881f30776000c35d86bf0d7a1b0437387470106024c0488385115a19cc33a83fc935726ac4ba49ad8c3a1a1a4d5c61d0d1126a63bc89a78f821e124d2c7c10e4907860f0858893471eb43d787329343000c04186bb0f721b9a371c2ad055622b41c0889280cf05ec0bc806702b61b8c4cfc0030d821afa4cec5790b261c7c4cdc7a10efd26662fb85ef10b207bc483499791fe237433484ad0d6a24144c684510ad9265619088c493270aac16a47358daa1cd24c8c10305e9263e3de8758931b144c291841092eb23144ba86b51209262e0438089071525d634d897d121a18e447f88dd12ea179c2fa84111313144c345498780060ff435f87a70e8d261619682e49307147c343471d881e14da367c6cf0e391b2600186cb0d9126064be890c92ff1144048497d8d6223124bdc7bd0f5525d634d863912ea23124bcc7ab12ef1ef438d49758d621a244864973839e071c048497183f6081400b440d881a005a4b7c51b0a5e10424b6c49b0c6a0bd24b5c931096a24ca1e1c3c3091125a63e9831b0fb1) (q (ReplayFast.packedGroup 6 0x10fc1444a6d887a29ba229c65114d90f361d383cc887310e4229412b808e04aa097c047025d04a60238128825b011c0964975851625d230dc43f0c350896024822492d72c544b54557887a155a235c3ab08d50f2e1d383ca879f0e9c1e743d1874e0f420f0c3ad03c116261d685888ab310f42ac4555887a15521efc3a907bd0f761d483dc851f0a3c5704065808a01924e3c047138d2cc62bc859e965f15242b84b2d88ae043424d46eb8dd6020a530c00314c21bca593c6610d451aee35d80029607016411b47b18f62266c2cb4ab38b6622da3e0c3370e321ca63e08728941f02945074a598c66164a4e2c12506111ade00181f70d6e1edc38449bf8a921e8e22684d30ad91e163e087a2853b0a9414e80908ec7091c1a1475f8542024238dc5ad11a5051638d814510a51d6602e8afb02aa10b4017807a8e4712c4262881a8e3b199c09383088dff0ffc334453589da1a7a1ffc7b50f561cdc3de87230eb20e3655982d4861b011c02488030cc20c3a0a2cb27028906163088628828b06144df8763071a1f64461867708da0ffc29a871d101e0cac37f89ab03a20884511830d138a051410182368e3b13ec41880d70cee11b429a84c506461a9446c8a4f153e233237fc185137e1d8c1c687d9118619dc23683ff0e3a0cac37f8a2305860b144e2820300b608dc110830104ae0534017826c8dff061433b846d137e14d41c68b090dfe1d7c45447638cc22c2237fc32b05861f644618b090cc20c241838119043a005c0358afb0abe1a7a1c6c9bf1062035c1b5867708da0ffc29a8185165a22a437f880f071a1f644d5838716111bfe15684c50dfd0e3633b89bf0fb211b41ff8185071a2c1c584438d965a22a40448087071a1d7e46a867708da26fc29a81851606198402e832b0cde20c406b836b09f616b43b188d30aba137c26a88c5119a1a6c22b83d70c0e11dc52c87570ebe1f043bb87850e4216cc2ce8adb0b1a2342596c18507022c22595c12109452ca657480910586011c024830495d322bc57449bf937e2c9e38d89f6964b018c0aa49bf937e2352579c2c314fb09241a149bf94fa2bcc46488c3137e061435288d916471984590c60b0d3929f6579818511aa232446189bf0fb22c2453e8b06963f184434e4b1d884210ac3144b1b8b92173458c869c830b1c6c0c28852963319141a14a7d88a228ca0c2c6a515e6284438d888f118a236418b82ab09820614418836b01ae29f20c2c2ab062e23543ec88c9118626fc3058185115219bc1ab89f70c1617a4519855f0d421a6c334836f0c821ea42e987c104721ca419a4185937e17a412481850ba60a9414e8649012205941a442738b66211a0c2c9bf04920614139453788de11d2254c8630b66219a251c4a30c8612a21ffc3ff080e14da375c79b0dd52c5e2158530962b12fc258893e962713c41a24b118bf218a2587c3170646202a1e9c3a707a52c360ba853680c301840544a338c1617a431443d987b212824c8c36f13210616039818514660d22237c63108de1652585c11b09491c6e38d8b098d4a236251cc45708ed288e1848307023a28e23bdc119029913be27784ed09411c6e579877b0e36203c58187d91192096446a8a230ac207445844a23918623243ec8a230656198427d87630ace157458482a715f610b434f869b0c16104428a807b005e00c40a68303046d2c263308b070d3d288e195866100ba016c4e28b0706120c1c08c8a22960f0e1c1c480908ec71f64464866102aa054c05e810302420474466845708ee1d5c3e08763093614ec2ba845101220e1c34f4b05889e15d2581c7d911920cac33084ad098212c446288cd00c615240908153094a07443258a0c960304840a9471b8e36235257fca710f512bf647a841095f7017405449978b6e138a38dc369111e0c5c15589971062035c16a871b0f7a1eac33484c115f316dc462471d880a1c724cbc3170ef6203c57981cd132e1c6c3de87ab0cd212b426084b1118a233422685490ae9265e155899715ef16cc4684af58c721a6a579c6af119d2bc622b849c805b00b411b4539896219a229ac539080614d23bdc32301a613143dd877a95df040c2524aed8e361ef4575c7ab15091dee1b484fb05aa18d43bd4ae98faa0242573c8d115cb16cc46a4ae38cce1932570c5cf04a92b7e0fc824704d92b7612381e695b70ab41ab82d895b301b40e5819295af1edc35b800295ab0c5c4474ad38206127236ec7a70db927ae4f5847495a318e40a4c5f50d0d0196050802902920192567c2d5136611da566c35f11b11d363a683fc95970af417349b5936a11da564c2ad06960b52563c2ab05ed2b16296848c941b0c2c184829114192b0e31c82e489271964172864b091d122e245863d09252b0622b84af076a11e43bf8590957f15fc2c08986957b18b423b4abb821204144d04ab985560b5a55bc20f06152a6e1da8a9a956b0b5c559c63508ed29663418a5908ed274610e89d09563043417a4aaf87ae16823d7c59d0c0e18a237ec7af0df92ab61568a748e031ed409e86d58daa1c02555c31f11b11b9e3738082955315e42ce4aa78d6a254a53aca750cd11c9635a88d88dff0c8c53e46d38dfe1b4c3d986688daf1c9436b8aa58f5219a2551c5b7121d2a86114830a953f115c3bdc66913d611da366c6cd0ef52a76092830a8e8f) (ReplayFast.packedGroup 6 0x2fbe13e859e97bf22ec2bc8bde97db0b4c319859497d707b44cf4a0183de29d2476c3b5140105262978148915f22bc28d88ec97d30a8c53d4be7865a0b7a476c52f11d92f962a4869a97c71ac44544be182ce13e25efc5ad11712f765318bdb92f619a25ecc5b711752f06360898f08ea18b43414a5d876a29743d58bc080cb01941724bd787ae127a3b8c7710a812f562a484a1094611a409481af0d3d2f4e31a849c97a304341eb8af0979f030c06886ba937b16444de83e4979b190c2474bcb8f0e2f264c78474978f1bb43ae4b7f8a762dfa5e2ca5905a5095e101807304ee09b42e68256822702b4089449381e6124a5e1c3af0b21289632e8a2497830c8c54149d793ae1f925dfc201144d2ade1548ab6977b115c24c4bbb88c212225dcc0eb05c52ede318859c976b145c2464a6b878a29aa5d9c45708ee12645d8c98f0ec92ebe0698726975b16445d5c77f08e92ea624d8b35026d2e9e15f832713a12e960df8136974708140fd88aa96ff2dfc34d4ba18c9612325cdc35f06a221ba145c9b305a9033e1458b9a8043033c010813d0df625dc4c782d7004e2a225cbc1f305ad008600f8021172d2e7e5ce87b70ec70b243b14b9d859605a41a24b9b83c6095214fc2a7053d2e66100872a94bb25dc4c78a5c972f28dc16b4b95834604a25c9c48d172300dc1e74b8f81960d5416a4b8d85760ca41854b8b88ba117c4c34b8984a2079a5c3c7470a7e1b1a4d0c10b020e26825c2c2b5056e1aea588c2a508962c425c1c54913712c8e1c08b228c8f18ec323848e9703185c34e4b7f8c0e16725bec5910c6211d25bdc82d01ea1e9251cc0e305cd170e2598a388373170c3c2415982b206e40bc4b7988b611e25bbc2b90afa18da5bac57b0b210dde159810906ed2dce305869a96cf1d1c2be899e8f2715245b345e1848a174a1abc35106ae21c21fec5e107fa1e4a5b8c45908e92dbe265890096db210407180f50f712dae16087a496d30e8c1cf847491d7247447587f313a52d9e269857096cb119c32645b18ca61a2a1e6c5b107992d8e32b895886ef0ddc17a4b619256005400580130f6d1f7648987dc96bf193c2f78686923f2bf448f4b5d92ea17d446a4b5b888e15ca5acc5f70bfe2a1a57ec5ef0bf62a1e4938afc923f255c48f85f5002a002c5434b57889a15ca5aac8470bde210a5a9c10306112d4615688f89697105c5a54b4f81c603d43d34b4d87560eb4326441788ee105c23c4b4b8d8a1dbc28744e788b2139c23b4b4981a62b225a3c20b05bd2d1622c84fd08ed1f7600587dc9687083c081830e92eb23244ba48e9801623a25a0c03f007a04e259fc3e70b2a26f6504873c8da31b443ae487b90f626f259ec10302712cee2e4861a967302c40954b37838606f44204897912e005400580130f492cd653886f89667263c23d4b2d875e1652594c5790b4123b600588ec962b17dc3464ae190b6219c2fa88f1801623c2543c0130ed9290e22d8476937b0054009800b0f3525d600a801300161e8247dc673066923e606982d48e2b0b0407182e28483000c38a824091eb064c0c780e302e523c600980150e9523b600a8013115523a600a80130ee91f7600a87dc91cb2394414834d105d23961a7836110a12386036826c8fdf239c48c87ef1341237e228857691bb18ec521460185420a6c59443c9879200e430082768e4f0aac3f282d512ee1c9a461c8c3137a2052461c4b70996206a331c4a3094a198c1ee489185960b2420543c38caa0f0a43ac2c307020d0a02cc0590151215e3228344906b0b241a4481382aa0534268812e8fd318fc32584908fcb0aac17a47e385560bca3eec0130f2907de56b899f0e121d1c2ed81f68fb72324124800b1192091c12480130f411f261908a86802f1ff400b47b98fe21ee23dbc8010f6d1e9e3e287a68f4b1f4c3d247a18fb21e823cdc7d10f351e563f488e08f131fb43ca47778ff21e223bac7c90eed1db63fa87748ed3200c3b6474b8f9a1da221dc7e10e950f6e21d83da88231f94208472d8fc61cb21d4c04b07510e763ed839c8f7b01244ba43df88760f7a1eec43b07b910463ee8410802b0054208400b80161042009c0130821005e47a80168f7323a400b47b791f2005a3d3c813002d1e9644880168f43230c00b479b90ea005a3cac8e5002d1e2647880168eef20d400b477591da005a3b6c8fb002d1da642b80168e97237400b472d91be005a205c40b002d0ea61d48016873b0e7400b43ab8756005a200c401002d0e9e1d38016875b0eb400b47138e5a1c4a370c72d0dc10ff63ba83fc81071dd404140038eea000a36fc7750dbd1b0e3cd86c28e1f1e9c38746f58f4e1bd23a2c7b90e891aee3dc86ba8dcb1edc37247378f6e1e5238bc7370e2d18de3de863689d71ddc27547418eee1da239fc7770e811bb63d087888dd31e8439f46378f4a18da275c76d09d50ff63a583fc81071bb404146e58dca020a363c6e90105000e36380028d871b0c0014a238656288a55dc03f1575291e1618a46957f0e9455f4a9f89622a7a4ccc03d133129be2598b2c8b070eb42c142758bda09d21edc3a907b529961908a6494ab0b0c52a42178082085a089c03f0225086602082188c1310dc3044541886a15021dfc39f077d015601e805480a700f402944438862110a08bc03f022d045601f81148513))) (q (ReplayFast.packedGroup 6 0x26cc2614c7f9266149c41e4c7d92a6149c42544c389862a22637c52912e9101e2038c6e986f101c61b475f880e1d7a094c40702510a7e203829e8017101c0054013880e004a300c4070c0100562038014941f101c5074b07880e2c1a528c40714a1288e2038a22853b101c14e4a0d880e28322c1c4070b0526ae20389aa9463101c5184a47880e291a048c407012125ce2038972949b29344524c7b8312064c278817298f328d446b836910a531de07b83c709152a7654e884906be20c2566cacd12cd31d62038b130026002c2088b4c9723122401b848c945312242468a29172131ce28a8bd588ce313a37ac1b7026d045e37a8116975f24ec424852b0a322d82544c3b515112eae06b8ac8951b199c1618a8c95b70c745584a8f840a24ba385c10d175d000e001870b03e91bc61eb849881b71b0c37880da9237194c075891a935311941d5492f81de0b7a495c0eb05bd249e15d832905c9248e08c830a92370aec19482e29193199c5474407919231cc203892a887b149c34644078d56101c497843d0c721a2248bc201159508b6187822d0611244e1018ada8f6313041da87b10cd123fe32f8bd4887f15e41eb89a91535102619382e0880f249c203840918ea247c2d689230b6e23fc21f88c90d561ad4497891b087a2f9431c89170d1612dc28f891308ae2eaa63ac92b18e71ac44644c7189f615b2637c52f0a360052636c2ab06260b4a635c19b026d2fce0a288ca95bb26dc09b4a61895a0552089c0d9019229840894a4d86be223a10fc21f15b91d7e3af8762906b25ec4f2475f801e2934143883503561d7a41ac24710692b7e1558ab0949b091c0078009149a0b240fc8adf11c201dc00a8587106a2fcc0d5809098d31a24215868a98cf0af41714a4d82d622445264a438186290a632c5270d15318e22a847698c31eb43344c5f84a220d262ec3b509822d9a50cca190f692dae2f3868c95b701cc13b4ab5857e2daa3cec0830f391d6e2ee875a8b33263c55a43cd8b3210941e646cf86d217740f7866f15b61b3c3414c5b848609b262cc16b0689315e2e68342961711a458546f78dd61bdc08b4c558be217945b049d593aa0bd256ec2c90b0a07e456e4c538bf217a45b04c5182d60642627c16b09f1313632885170d0d0f261e383c8975f0c545d74ba7801e2e9a5c7c323171d2d2618f8b489713161c5c443c980660f22613c39f184d275e18a89d6934300fc4d04b87886a2e1a601c65918050efe1cf83be84af002412b4ba780222e9a5c5c3a31715283660a8a0c93a3003c4e84bf1862e2fc25e8c4af17a12fa62fc8be8971f0ab45c74b0385422c0a609c66118252f9632f8be49533199c54c4b8985922e2251cc2c1147130b62588a5e95c32bf45704a158cce28525acc66718592d3e0758b4e95fb17b45ac48f18bd62bf242dc85b11e10f6e02583da87bf012c1ef43dd80960f7220fc92f0016107a5d5c3b50c721a2434585d509f62eac54d4c4b8af2115c1eb84af076a16845e38478989312bc1eb84570af20ed42ca87790f0229c439f878f093a0f9c23c8103009a02f40a84c478f0a1de2622c0ef188708141724c41834604ba61fc249069130f62ec860898770a5c4e94c398bda1a2261bc5110a3a005261ac3b903e6165220fc92f002a004c3b44269883e10e20bfc5ed0d1900ae0358007007200ac134826b068a02a4217817f02dd2ede53889a7176e1272581c20316052f0e2ea8bc287e312ac1f884a4986717ac344437d858608841be8306986314bc3464c2f8c96128254ac0cd1529274600889d0985b11a409284aa985705a40c84c298af22aba613c3b30772261a612c30b035e0c1a3adc3b50eb5308e1c0869c981b10146064c218e821e023adc6830f7e1d6c3be8b7c983f145427c406980d2062260ec69d0d3606cc2aa4c1b88ca306432582e4983307ec10283aa982f123c2468425079d305602380490615304e1108387060d274616289d08e930b143a44c1184460c2a5fdc0b717f5303e0fd82050ed1281e15f8a06981b103c2994c0b851e1a8a604c4fb0d15301e16282c70f4130161de89989807123424480e7074d300646c8319114d2aae555888a887b10fc21e869a97ff193c5fec5ef0d112fee0d4812a847f1d1c11f86c697f3151434f4bf7829e00a40a94a5994b20b622e1c50d0b852fd616283a88d671acc4b14a9d86d60d7446b4a15858e2a72474c2bd068920ee41d88e8860b28541824bf3851a0a440f34b658cbe2d92094c411002600541d583a90f12152432f84ab094213540944bf1855629d25f1c0d7153d1bbe32c86ee96cf11e431885908b2718cc2c9866894030c5c1558367140115ee2bd8b6697b304644f849cd8242199c26889cc8fab1f544544ad78ca21ce628f868a877f2b5c39c83be8b2725ec2c947d597b21f525efc32b023a054a0d1c155034605423eacbf117be0d7419086b5116a1f5433487b50f5626ec50482db0b2a02f406b80cb075e22c440684db0916147c446cbe311791f5645684c1116212dc459846109962034256835d06421ad445a8bf117be1f545fa82d30556223409086630a922fca5fac71f1336164c2ea86b1130622f25f8c8ad03de21445f888b10d6a22d435888bd117617dc4c14bf38d5622fa5f8c35d06422a0c06b83b50982296e3da87ab1376263c52d427f84fe) (q (ReplayFast.packedGroup 6 0x2ade1eb8a7115a62ada6bac1bb1ae9366e15588f88bd731942f54c878026002c6434d978a4617fc3464a398a2620ea2f5c6890d1631a42f5851310760d8442d42dd909e1f4c15e875f1472365c16e816b0a2a06340e78a309b33082c5654d97905a213c3af8a3904160b743d28d8b1b2b30ac03b8d389b270cfc0c44d719092038c6b84d91873e0e942c8418f92e6063a6c7c1691b1606326c6c06d1461362e28a85251a7128e64168a3916f62b2a6c4c5250325048e09181630175361e29186869b0b0c6c4524b298636202a55bc9a70af22ca455b878499bb037466e4b0589be2c126c1c1fb0f6d349e693890c8c8319042e94d8187ba2cac481492b840224aa6bfc3a1074a16726bec457095e1bc26bdc2050ee935e622b84b108ed35de6bb81e3840207ec102874a82df35dc64082bb05c20b7c31c80eb01de0c241838345068604740f1840b02dd35de15d811913f618e41844d7583821b9a6b8cd71109135ce19388a4944f0c9441246f7857a289a01fc03f0ded35c607a87b696972d2c55e4d6f984a0a7c11b4b53864e2d4a6b6c2bb064e0b8a5dfc2bb064e2efa4dec3b5137935ae2db887697ab146c5ea4b4f8ca6281c5a74d698d5e235a6b3c5ff12e91d561da8af88dc31b843aa4d658a5e146c4ba4d638646203a35ec6bd148d358622c845b02c1143e3458c691ac113a620b84e90a1d318e32684fb18c509d63af87f1192a34e413a80730819358658985329abf0eec23d459992ee1662544c635055e0ac454486bb0db601526aec5f7129d303e0ed8aba925f0cb450389fb181e24bc3b44d5b8bce107a145c0c905162de2688cd1105bd356616080df05c9355e4fd87b8976b19442318bb49837196460d4d278b6e258a022c32d008a349a66ac2e5040e33525c9cb93177535564278d5383de35462c98a749a9f080416f4537897e14da6a6c1db043128de06c83bd146e2e5e06c8b969a970cb450389fb0f2a341c4974d49940e27ec54787a09773194c1968bb89a8f27dc13b4b7981922de22d4c5b30b5225726a2c8650b5a219a62dc29b18b5348e0708d2298ef1d7c325846308ca0eac1a18c770492002a69fc3431a7e0d226a1c86906a221426a0c75708e934fe0d5816e968f03bc5a34d3d823e128a69dc5e70fb934e61658169187e004a577c6450552192c57782f499c3082c1734c2f8c8a30ba668c0dd19a1327e28b8c9e93fb0af467089fc9a6f035c4c94d3580660f3a657c0e9195d33461658cd09a670af44fe4cd182363342698c2cb19a10e3e0d2838e99cb05ac672442580e6064c0c4803b09e21092697c863076a216241aca83076a20d2696c3b513c933462348cd09a57305c01c848e87e70fcc1ee4d2983de0b6a692c2bb065601146928d2693531aa4467404580c6016c02280f30cb20b940fd82071352305a693c0f30cb205441728c45008e07ec60c83a7091d349606f811902a127c64f880f10751348e07887a0958b19440768ac49a4330b424f83d71201347e1da81ef0d9931be28b8c6e89ef13dc2354cef82ca33ba674c34f19d13476333812102a2053c0508a0c9a1f10641df4bf58c962fd454c47259a1e1c944a94d1b83f208dc14d82a1012134661a7834b1055345e43f835d107d3456002805b19f20a6c1018d13844208da688c1fb040a1ee2687c6a90d56233a685c0e91a15343635d870d042d342e06e87b89a1307ec10287a09a0f07ec10287949a0b07ec10287889a07083c6144d0181de0b9267cc05b01d233e267fc5b3110d33f642385f7105133ee02e81cb029933e60a68cbd838a32f267bc5b71289326e6408c9b060933d6344868b18d233ce4a785e719e3146c64a438d92ee263c1c64cef838a0622664c51b199133b61eb8836996701146594ceb8bea21ea674cca310dd339e1ae882899cb146c0c64ce381be03bc3d04ce181be03bc5a64cdf8faa22da66ec0e90f351fae01f804315e21faa1bdc28106f5336e1d484aa946b28d44448363109928ee51d886f069a2132548c52f00eb01d40c94537876a28244c7853715212e6e5cd83571111336606e80e90f6d335e06e80e90f11335632c82e5040a305a669c0e701f62d32668c16901750f9e1f3809b00a5333e46686b5127d330600580151981333635886b512a1332e3588962999314bc0054cc78656331a298c06d18f510962128530998f088c1824cc58a9e1a6a661c1b30715330600987a6997f053c0aa811f00ba024265ec1cb01211db60058013002a1db2094c00b025132ee28a8b60997330545838a22996f0dbc3038cb58a761a8202bc05702a932ce02f80909963016c5fb8151141e00d411b4caf81ba1e82656cad9148d32ae2a1841e96df13145b74ca987b6169261bc511186d329605e848a86af0b34652835706be22a2652cca511ad328e6518ca786ba0d2c4174ca5869622f2651c8a906aa20c2650c8d30b5a235264fc529192932761c082c3061d326e110809097eb0b1c5fa4c378a3a133461b800b00260ea44dc4c9989a615d2646c64f0a46323264bc00b002600543c44c958026002c00a87b899271044648c013002a0e9a647c013002a002c3bb4c8d8bf61a1a63bc52b18ed322e3078be4948b0b0c52243d989a60f62644c3c50915321e00a843a96bb23542f38b5c990b2c1c34f869d0aa6320e30880909903011c02483049367) (ReplayFast.packedGroup 6 0x26241b886450ca60dbc6fc88bb068631a434485cd1bd137e608684b308ae26d63298d8d0d1603346cf84fb136937de329882d114603346f88df50a261514343861d0d4137d645188970bce1a1c6f9c4fb153d37c62918ad09bdf3794329836f0d3e1a745fc853b0b9e37b42598371021a29bc417876b0daa367a6f6c8a30c16361c44b45cf8ca60af4474834309ea31a42e78c6b882231aa6f2c65318c92c4e09286b111121ac458984b308ae0dbc6f28849037a03346f5c2bb0cc21a7c29d8b53175137963588b1306de04c4670cccd1713258c3308801092a11b45458087039e114434e8bf90c162d842928ce096271ac45898639114a0dbc5bdc4b30d3e14ec5378aa594e22a92589cccd0d62258c452810d09662c4c6f0884896271ac44528b130cba0dc445e82bd021a12cc22b836f173a0d0c3de8c1107260af462c817510020b9c05e8d7117522e2400a853b16f52c4e3588371117a0af408684b3092a0dbc236869f0a7629bc3b586d51b3e21240f284ff173d04962628b1306e20dbc6ec812510fe226c4a286610ca61a743058ccf1b572fe464b8d878bea361a102c6531b5504966ec8b13024a0dbc5278dda824b194c1b7812503860812092c36f06e204946f24de991e22bf43014dab82921a2c34e85350c1631ae0098daa840b293c32f8c6b129d049615d86ab061a194c527865f13aa0c9c3a48103024a2d3410282e5017a04dc4c687b3147a1ad46f3c5b7150624126f2ca4f1bc71ad444e4de18da6367a6efc8490a4a25426ecc6b50d62251c1b78a4f12a12d06282817896270dbc3588b41147a0dbc3588dd9128e21fc4598653057a1a2c63486891626179c64b4dd986de1ac45a08dd89bbb1ad445a4dd98d620dbc6ec8ddb8d6a22026ecc6b51bb12cce59987aa9bb3197c4a8865318d71a7c34e8c690a9e182c64a4b41949e251c43f89450ca631a4344868b0bce144c64b4b17886a2c5a59ac4b3092a1fac59a8b409763067c6ec4195832a31aa3f7c8ed176235f2178c1030459041662c800a8043366c390898d0e32269c15580d3026e0bc4082859f0c62160401087ee9bb306540cd8ba89baf034c6cd84b3021a2b726eac4571ba704345d44d89888e1a74308869f0a9a293c545897319c301bc030c06111bd320e4cb856c96f7111c29286a10ae618444b94b6d92e6149435f4b1788662ef448a4a8b8d3e1a742a68c8293b701bc0c5406189c60a7c03045bf89ea276a27fc0f519c111ae10082e681470af41868973014510965f4801681470af41a183450cee31645ce81651ba61d8c124846b061a291c03684ff16da1ee40c9820b162e109405185be89ff0af462c8b9d068a05943b18343049211ac1868a4700da293c3c48c9701ea3622235c89d02522dec54541e598b22e7434e834308d60a3c0f2864c89d719b427f84ea9ba721ac4308a4f10bd37464258841108e2114645883e9b8f16cc4754c05874a1652559c8bb105e21bc6d78a7310a207bc5594099813237146024d8d8d121a2c6348c651b8d30ae15e800d01c630ac6c68d8e8d031a0423d4d43832236340c64ba39746221a529cd4306c6294a6e7c75f0eed37362898b5e9aef16dc4804ba3905636bc42646f78ca60cb44fd8a070dee35dc0758ba28def20bc6bd86f69b97164420e847496e313fc5b84dc98206295a6e3c5e71471371654d825d1a59370e2db890c9b83003400287a69b7f16dc4494dbd910e20ac293843d18b22dac6754dbb962a21324f4c9e90f512aee17982f5042a084c55d4c93972212241e08c929b7321943af8d390eed26ce22b89b3169136de2e683489b270acc55849c78956271c27c46ef857a1bba0c7c077031d23860368d9311c11b96372874f08852f4e08689a514e22f4a6d9cdb3091936d607b81928df31be409b4bd397a62ac26d9c489172203941d34d03934e340a644c0f1191136c601c83a69b5f17dc21e4dad858a1e6a02bc0f100ad14ae29585191a71305e031805b182d360e07d80e70f4d32062db8902982308146c14043808601042d047138e261e7a332c5db0b2102be3328223061d00fe0cb80af007d295e19386651821174619389d50cce0b841718a071902049401a8b4c8b1317440f2858893ab0c9c52b4319863227546cf44f789a60f7220dc47b083605ea05cc0b909ed36ae0058015169934c60928d30996732cc1fa4bb9977203ac19682c103c60b7a5d1cba305bd35de15e8bb89adf193c32988829a93281c3ba4d35994620aa66ac0d706ba264a275c45909d500ae201802a85bb0b7441645eb86c617aa2bdc64f0af532e63308cb8951300f4544402b810e00aa60acc151add28a632c8cd48bfb194451445eb86ca35da2bdc5fd0bd50e961d2857a93fb194c4fe4cb1800a32c2642c6611909334e32c8cd285170ac41454d33865a352267cc00519f1346e0078d1a99730cac65c4123858e048a582c1d1160929ae26e8a6a99d305d46744c45865a311266ec0eb19b9327e28f8c9e998b197c6624c9d8cc23272522c6611489314e2fb8c5298ab17bc62a4429885234d255ac2bb15692d3e5a78d329b53017411b4da78192369615882d49b47011c09380909b432e1417a4d9f837a033409b4d7786a22e6c6a1882f12570cb4495416f9aee05ba5a5c62d16952a2e2928a8a85d3199c1744d9d8a2a313a569c5d51535)))) (q (q (ReplayFast.packedGroup 6 0x210c2bc8a6f0b3a167c06180d107aa085410988ff179e134c6ba8837073634b46e2800296af32346e6883a94df17442bc88370b3a134c1ea88fe936b04344da45d1876a3174516847a80c301843588849199a22242e884c5026229bc15688bd07022e2452789468ba322242e888a48ee711342a48c988a831dcc2a04b538e162512589c549092a31cc5278be506f70e141bd4adb80a2013c55d4ad38126015253fc1691b1630aa2e7c2bd0d361a7c3088a5112e6173a47acad3128113fe15e87ed0ebe13fc3c480e31b1e2e741c189728f470e0418347158dae251a030c06105d60aec35887151091173e2e785150d7d1c566b9871518220b82204c2bb081112ce0f182e088130804204406f8806149403788f480c3008409887a309661ac4452810d199a332c03088bd05661b5e36b8ada80c31254424880108ae11b4030838314a225cc2288a7f155714ec0c0caa50935018615e884910020d141a18b9d02ca30441738d71030605f40c0824b012211440304a7f932e15d24bdcb5709c615c2453c84f105a0af416e88a68f471e8c19886b11092251c6668ccb117f293c2a4865f10021a6c149860b071625cc0d5841f16c2119c60f47a3911a1e8c05748a78ebe13fc38a87a48f470e0c1c286b1199a332c4008849128e2f945288549080d173e34d860b18d6107e2928b5a880f25cc35f851516da0dee3058128819f1ac445240af8ed61ac44a3402187221aac358802112ce101c329897b0d56008420385cf114e1ac44b3864f12b6194c555888b0c7e0dec259836f0baa033c4b285f7015e21aa067c6ab0d6200844b384070ca6222c2e788a706f612cc55584950c7218fc1b7813110961e8c62c83450686315c5fd841f061e17fc06745cf80421aac35889670ca6222c1bd810d0b9d02be0f78a730e421c7c4c6899b1b3e298c05747a3915e22fa203c6ab0d6200844b386890d1631a435a895312ca144c6ad437b80421aac4a486b112ce0dbc1bd84070c7e194c44587a306ba0d6c1a5884b10d622fc5798c59083e17fc61847a380421aac35889670ca6222c0698aab0d6a254c4bd86850f45292e6d7896492f70084355888b01a6131455586b112ce1bfc34640af92c2040c057440780421aac4a4837b0cce1ac44b3836f080e222c4bd835b06961a2c634868910d622fc3b185ed058631d24bdc6b500421aac203888b01a62aac4a486b112ce254c4bd89650bce17d420f85130f4525ee3558021098a101c44580d315561ac44b386870dff13ec37f403f819a1b5401f813c880f0084355836f06f6101c4a447a3898a1aac358802112ce29fc4b285e7195617542f7895b0f46243c4fc809482f311342b640958cd225ec62e403f819a06f436a87071b3e05e40bd8095007d0dee01086ab0d62259c60088a706f618fc329888b154e1aac0108371117e1ac44b3836f0ba20d741ad8a4b0686212c4358249087a05ac2ff841e86f71aac0108aa700421aac4538371117e1ac44b38c6510960dbc1bd888b06ba30042e8c2ab15da23e21bdc2bd0d1631a4344851318ae107a092c5f5107500861c98391004212cc22b85d1024a034c18f836f1bae1ad41bd86610d3e14ec5d4810314f6225456ec8af117529ee18f80d308ae12cc330869f0a762ea4081869d045a12cc22b80d3055218fc56784fb135929de154863f18122b3a44ac661058608b21bdc4b30ba20494069831f113a228c1bd86391be237d42898dcd0d0e227c2ea85f71aa90dee2e8836f1146289445087d3112a0494069831f0966115c5d88b350d561a745fc8a8b0c0e37b4049864f113e15e433487a90f6a269c4dd859f16920dea010c4c507260e4401085d1024a034c18f836f14f6226c3308ccf0d3a25143058dab0c7e08b40818a770cd129ee18f86d38f76366a010c6b500420dbc2e88a4f0cbe0494069831f147a1a7c34e854f0c1632543698137020608b431f8c6880430dbc527889d072204941ba837306de293c3f8865f063e28f434f869d144a154c3038611129a0244049802088970d140b283430486024462c8c53053a112c0158a7a915f1eec5a445d1898a049418f82cd115e0aa42e882c3173629be3dd88f8915f1ac4262812501a60c7c1b785d10cc222bc4248dd9037a115c178c69f0a760bc45d448af8d6217441b7813119c237623b5ca4f1999174635888a5024a173c0868dd88b9f0e4426280d3063e366c1c98adc889311241508058824b0c94092440785761742102c371114904960928b13040a376c0928b13040a101c43686610966115c1b7813117f21a7c34e853b0b9e20ac0de80cd1752040c443876b0c7e08b23b5c60b1b0e21ea2e7c66108da221c293869d17f21f443058d8910f5101e0928b13040a043420386391bb612cc6328de11055101e0928b13040a0dc4437836f1bb60434259869f0a7629bc3b586d51b3e20ac632863f1b790816203820506de198425984570d3e14ec2e78a5f072629c45d487a9019a1d0a2e7c66105760dbc5a9450f98d21a242e48c6a840b1aac3298c6506de101c33082bb061a081451e4407892a0dbc6f485cf0c8a378c1b8840708da3774329850e880f194c2d886890a362bf420388bb0bce22ba203c5b10a36194c34488e90686315c0b284070aaa0a3c35045cf86de1a7c34e85cf1bc60dc46ee4de99bde3794329836f1bee) (q (ReplayFast.packedGroup 6 0xed44308cc50d9a0a5c49f81f103d6115c4d08ba88133008400181bd0d6a0e6c14a803f098a28f466680cd02ea11b4084889d144a1974307869b0a76056434385f5145a33146ea893e80c317c40018ccd019a06f4010839b0d6a24644a680610baa17dc2f7886112960a5c33487b50f561b54383898f1412367c09e8a6316ce096c04c819702ed018648c829505d6000c66681750262075406681bd0d0e13ec0308381116a19a43d5898f1af2033a030c4fb0fe211b40308a9f127d0426001803f199a13140de802107361ad451e894d113a042434441598d3213b458e85328213246406681bd0baa17dc2f7886112960a5c33487b50f561b544c78a091b3e04f45b381090131018632f869d0d3e14d430885530a660244210842d015201343808668807f018400180cd007e05640b689451be61a2c01f42b98cc2024458386190d3905b6330800302ea1524527869b07120e0415c861318d22a1c289846709f205b41638b590b462d9215cca4f070e19842a4869b16b6186a0acc00302ea018401f81591b0e131433080cd037a0084236813105721144211872f0cc2325c6358457057629dc43d42b982b2361c330827b0116074c15c8b7312f6144c20842b99b0e151420885e70846157c34341599b0e19842a48a4f16e605646358013002a002c32582ff19b505665278381071213a201fc0030d62258c2628061019a00fc4a381590b56169c486895913f223b20acc003037a018433084c50d62258c01f8947100209ec22b80cd12be056445e82b9153e033426286b1128e00840de808705e2104c20d84570a02142c37e847907dd17c6630873288f3024c47b89290ffe15145558b6118a6042c2dd8c3b10d1106e2ea85f112b215e45608dc2882711443588947019a11b409886290d322a7c27d8c8285e3200414f42b980061ac44b1803f128e115c26280cd037a37ac457888884f719845838a8a82b3251c330838105860bc201fc0030d6223dc49488010ffe19841758175092a15245278be5191632145b983890702181c4af88bd02b22d8415c84fb007d033e23b8635157a06f4010827a807f131406681bd0042104c067862b007e2af2209c4c5019a06f401086330c6a11dc01fc7570ec2269c39a803f04ff09fc1cd40cf898a03340de8021019e23cc1cd87310e0a263c20d41598d62257c26280cd02b2175421585f1137e25644868579076a16443bf809482b3104c358895f0126125447b89290ffe131406681bd004211e427d8159019e18ac55e87570ec2269c39a803f17de0e6a0acc6b111ee24a43ff84c5019a06f40108158819f024c26280cd037a008447980cf073523ce26281bd004219a413dc7a904f61ed223cc4510a92131406689bf0d7e24341ee809f150610bc3da87ab075e1b544c78d9f08f2040c22a84aa8e5f144c2a286870dfb187434d44e98a260ae21f8c4e9095509ee394803f04f60cd215cc467191615244df84f907ba08fe5ac816c82b318d415c84770ec21cd436a8707007e0e6c09e817b052e006c033411789560fc41ee40cf8e5e1cc439987290e0a1bf419a81591b3e263c23b8a4308b2045c11f40618006033426280cf025201844518945021a367c37d898f181235e2211c60b0bce18a414a83ef8cd2268c1cd4061800604a40668061113626246c38df480c3361c2628003019a06f4030865d0c1e1a6c2a28a6707de115c64b40619b0e131403086890d16179c28982ab0c6a325c4da887a87df14ec2a28dd3192d01862628003019a06f40108319021a2454471894300c23202094c6b1098a251c452810d1bc1033e001865f0a92033c527869b05262d5c45181291176160c15983ef0c26108c2918513150d108e211868687df2d5c451892511e6152406681bd004204c44ae80611216134c47f83ef0ae904a652785490cbe1a6c24a838516b62624634812896b717243444b57949e152432f869b05262dcc6458d8716ae160c1c58773035e0f74255864b08ce31aa5abcd870cbe15245b98a4f092a0e144c48128819f033c6654b4b8b5a0f7256dc7731219033e06780030d621dbe645895f17ca181c27b8dc30c66131454187a90f6a1bfe4d386d50b3e0bbc6cf44f791ee24a406681bd0042370c030c4c515061ea43da89a50daa0182274c4f70949018656d813c80070c9400180d3098a1bfc345806084770ab45a58335066e08ec37587030ede35842748ace969719cc33a8b4a96a71c2c49f4a398a06357a4bcc82d1b3625e43a1479396a6228a211c65f149e152421181a508731a6c149838a8847197c52785490f26262c34d85730c3e108a001c0030872376a4e3c4670a9e271a21cc00300c231944154423884610e2001c003147229be35a88409473000c03085b10a3631a434486b5145b32542f3894e92ff23c448f85e712ad160e0d2838a800701846f28003108e01846f287430f56160c05e897f0cc21aac6f287430f5628242628a3908ae0aec3a187ab131e0c9c2d982e5108607a41da87b1145a11d251cc55b107e37442a48b7316ae210c54d85d514721a1a2c1c2bb0cc228244c784c51bca160c2e8897e9473148c51c458396aa210c343858318c5000e0308de5108e1aac0308de5105a1d0c3d58a09131e1ed439a87a9134e131441c87c71066156c01081311bf220fc6e8865f0a922f945b9860716ae) (ReplayFast.packedGroup 6 0x33e55180618cd21eac4c78a090ba1000e192817701a20184262800307022b72001c003019e01840688177098a18fc56e8131112a2fec1a2417784fe034435a806105fe06ec11d894d144a0e046ee89b302ed08ee0dd800301a20bfc13f845700c213142bc86690f521ed412d89bb07022d246ee41bb81a21314457800300c2034413f82ff071a06ec1c48387070208ec166846d0b16196c06781310faa22e44178527039e104a11dc27b15d20034002800f0ff226cc2d5843a83770e3400180d1059a11b417f858b0cb61ac4069827f166a1ad403084c50c7218fc01086ab061a1a7c5458a2514f614ec04988ef124206f40dd88451b5e21940f78a730e321c843948a710f1e08ec52f88b9020622521c6c00301a20b3423682ff0b16196c13f845700c213142bc86690f521ed412d89bb07022d243ea8ab285ff1ac435a800305fe252c327895085ff034403084c500060bfc327838d070222bc45b438d8006018432787f504f6021c13f80d1019e18e431f813117f21a7453d860b036e06f4116876d10862fec59c852313b50bfe35880d100c20bfc1c088bd15da2d2217fc00300c21ac4400827b010e034413f845701a6131406786390c7e04c45fc869f0d3a14ec305822d16c2040c5fd8b3909362ea43b281b7037a0e3442484fb13b509fe0678945098a19a406780030d62251c327894101a21ad449f87ed00c209ec04988e301a613143da87ab13761b544c788f914e62d240f988b315120e0459e889481a3000c06886b1080d05662b98571089e138a068c6b50006034420d888081a30bfc0ac845700c2131406780030c7211b409886b101a204cc307869d070e0fbc066827f0fa22224415827b0a4e25cc209c8df0b56138a13fc6390c1e09fc34d43ef87de19a43d5898f11da16ac43b43ef8c72183c34d845704ff18fc6e48aaa8267257c329888481a30bfc0ac845700c21314067800300421aac23681310af219a43d487b50f5629c44d3825b0e6a2c5c3f5838707020fbc06680d104fe194c3e8887310de20ac13d852712e6024c4bd853b0266297a13fc0d1019a01840018457098a15e433487a904b60e041c380cf14e21fac58b87b50e6a269c3d586b10c720084355846d026223dc40088bd109209ec049841f155604ce099827f0825107e400897316e625ec5b68cba882728242bc84570216268436586e716ee1e7c33986750e8a18241dd859f03b627921f7c00302b2131417f86690f56263c47683ef0ca635aa1f7c4c50cd21eac4c788ed0d62370a17fc0030d620fba0acc0cf00061ac41ec4061819e000c010806108261e4c262866902b2008400180cf00c2104c20f870b0d620bfc06987b50f5626ec4c788f911da16dc3714159819e000c03086b10042104c20f870b05fe034c31c869f144a14ec0ac88a0883f000c067806108261314369889a80c31ad401080610837194c6664413819e000c35883f1080f258c329888687e30f6422b84c50c720fc4329886d021a101c2098884880f131433487a914e22f446b543f188ae1314452810d16f60fc4068840712be104e3078aab0d35101e086880111ee24a43ff84c5004219a43d487b5134a29c436a8ab105f236845e882b3042a1b6c45e8d7514a22b4c09d43f1821a13142368131030214ec54f866909f61ed44bd86d50de90fbe6b78b63111106060868457098a06021ecc87f0ca6251a12dc6390d3e1a7429d86070c7218fc53889a709362d0c2cf416d8b6e24220acc7ef1b7d00fe5e3803e819f05b435a894f02da000c06786b1098a221c4b1864f12ae034c31e86390a92293c34d860705260f64269815913fe096c6d18669089e31c41ff43d9898a19a43da87ab1376263c47c863509861b8a12dc0d3004207540818047035e1c9c04888a101260fba0b6c25b0d6a05b400186b112a2193c4a580d3098a19a43da83ff137613ec53981ef162a2182178c09114a22c7a12dc16d019e376a0b6c4c50d62033c24a80030c720084355846d0ab615246458be50d3e07543038611035e040c023809101260bc4069872702da162c32d83d907020fbc45c8b490e4226346cf81371ba206dc12d43ef81a6131433487a90f6a1eac4d389bb0daa263c6bf88f914e604e40f98a8887b3184404884c5080e37844bc416d8a92322c0ea81030c721a7c5b984c505fe0e041ec864f02da22dc6cf89b716910f6606984c5117a2d243908977131a1eac09b8a83036e2b6a17fc8a50c9e227a178c4c5111219a43da86d51b3e20ac4b9825b8a4e1afa0eac63d0c720fc2067c0030ca61ac44b180030ca61ac432b8959019e18f431c8ccd098a20042a48c8b17ca09ec5b9895f0c0e184422885790cd21ea43da89a70daa16741ea84ab0206367c42481cf16da32ec2b941778b5624120b6cbe50c22152442187f512e6321420f86bf0a2a1db2067c0cf0006194c66541598c7a18e41ec4109939219a2067c0030ca6333400186570ca6322c5f280cf0c0e1ac4452895912be13142bc86690f521ed437f84f6819f15245f28a4f0c221ac442488bf10022c4c5b68a50813322945e9894680c322745a98880807f03342e14003864a13142f88003007e131451e8ccd019a06f40ba802108da0e6c14a86b511ce24643f880990cc20184512860f160e1a6c2d580930a76056448285a70d0e252c2fb85f5145a))) (q (q (ReplayFast.packedGroup 6 0x294c46b885306b222a205fc2bb064e310a04cc1d10e49015625b81091851014621b879d0c110076666822d0d62332c43488a50042251c25d801d146a22245f881ef0b66256200ec6b1199600844a384bb114a04343ff88f700060b3433487a90f6a01444d286d506c20e5c1c8813b026e2ac400e82b7056a036a028c6b1199600844a384bb114a043440087a9134a29c402881b7037a0e4c4248ab112da1484159853b117a1afc3778a5104b501463da86d50e6a1ea44d289470976229408687ff11ee04ec09b801d00a2026455882f90736368415a827d05321b6c386821907ae0152028c01d06de0dcc1ba827f109202fc2db8947021a1ffc47b8929121a014436386e7133e2e1417b8213144a257a13fc36f06e222f4377825b973a3042125c3a10746127211dc5b7118500862a4865f00422dcc61b89bf169508b600186b11275078e344868b0a2e2bf20eac51918a1070e039803b0792092413641c1858e27120c7c0890542095a0c0c4cd165d05260f78c6c816f076c35b4021899a2e0a001c0b70d560084001888b0d6a0d6c435835d10962b345258952825707cc5f540b78d56008400180b710960d944b3865306c221ac5028964816f00843558aa700421aac3588de512cd01be1938d4e80430c940018021016e01bc6748d3480df000c01080b711ca01bc3298a05000622ec1a78846825315445f040b9977e214205bc129004201bc00180b70d6a22d41a58880816f28ec12c8175174636bc1a588ba8043008405c82c307020d14330869f0b7e02dc11640a3977e20a2010c6ab00de000c01080b9014606f40e081c3166e1d0c416857b0f521ed44d289bb025620ac0c08adf0fc608546e8412b8ca604aa051c0a3000602e40a48a6f06ba376a0c0c833107220b441588430fca0aac06987e315722e5c60740a380de000c05c814902fa05dc26280210302063c1ae80a31059063e001806f017205f40c08d9702ee19dc44383f11b7612545278be50a260dea0c0c68b0d12144c57e40a3908e2e8c05180d313ad05f60bb8ce7109905de1b0835b105505260a4806f0ca602e40bb8a05147905de00186b510820d84430414980de194c05c80030d161a2428981bb06c204ae6c68846817301bc00181290d6a04ac0a4863b0c7a02e44a785f7162a14bc28d8c950492182c2e940b9887a02e457e414998ca05244a7412b82ee052431e812b10c20d6c440412b8a4e10f405c8b6b0bea04ac0dd4177910e0d6c43341498d16052428d86890376179c095c35b10f504a6037865318ca1ad467a406f800601bc094812b117a0d3c424412b86ca0d444174129800601bc54e86b1025222241c088e902620c9c522876b17f504a6666806f0d62229442480cd098a00844b1812b1b3e0c6437d898d0c6a263c3d9847709f604a44df8a83121904ae03786b112c62124086876f128d02be42285ad108d028e081810d107e322c0ea406f8006028c5cd8a53015e1ac44008ccd199609ec04381cf054a11440378a3316c215144b740d18a0613f42398c04815f333405186b1117a229415984c500421c5445f89628147333400180a306be200463c80af05860e0452a8af3148e31645cf8973001601b422440af8006028c1af8c7901a60b34262802108da04c4526832f015e19a44008a51070a0e0c16681310f521ed44d289bb15be1f8c55c8947041e07a42a48c731606078c0688100815f028c0018a4d01a613140108397031e02ba051c0a302b102e62a28d9c814733342ad80b90c7e05d4355846d026205f412c875f14fe08040bb82eb064e2914609838114920b7c0958d71092a028a0bbc17d040206040bb8383070a078c0f2c6b1100107562a481d483c702444b982a111c105de05c817d040229fc3af863f068631641248177000a109420841818ebe05d40c0417d817218e409881e3064e29141c08a49173a1d24095854902f9078e001827f02ed05f631c863f18160d0a0bbc0b90d62332c1f881770ed502e605c81598d62222205cc0b9199904b60c8809f031902e615e8003026202e4321865f0cc2078c0ac85250a2a0794173812d02f907960ba80f501c6060c12d8c5f0029078e0ba875f04022b2c0c0c6b11ae1056600181750cc208ec15e827f02b20b9c0be8169173a06440c6809f14a105f6608836303c50566001865f03ca09fc15e817508da04c407a80e30302096c29d865f02fa0e0c528897302b105f632e865f10ae0d0c350817d04a2092c4bd861a84b7096c6b840b98172332a11dc8a706c622920f2c94706c6217a05cc2bd000611b4098823b0172265c0f240b98a4a14546358b730c1615342af80b90c520a7c151827e8173172c6db80b90c990796001823b057a05d423681e504b210245cc84ff05ba060429d869b0c4215b20f2c1e5070609fc4b988df14a109fe0068005001e200412dc3630e9508ee2a48c730b9e2dcc0068005001e2004208836303c62fa43a541bb95fa2b842f38866831f04344eb417794a20e0c2a48b6d162504b60b48b9d01760e1409640d182d2362c5ce8d390706063a067c4670a9e1292001c3250d56000c4b286ab0006033c06886531116193c4ad8a5d1545034600186ab0d62259a067c0030d562594068888b01a61ac44b384c50b66033c4ad40d18d56000c3588967098a1ad44a989650b6637944ad884b019a) (ReplayFast.packedGroup 6 0x1044289854503be13e434381d70c3e07342b942d797f21a743058410845b003c002800d045a09ee3dc86b50fb108b656b81e583ca1f62024c7d3011602140468ae9008e012464e8179900601de007800d000a1aac3d0406191a610940308885083e08b403b884506ba09ea03bc86502f2106c4a681cd0a4e11e40c9818d00ee01cc16b427b89fa24dc20f822d10ca14d420d894d00c22214355896104f625746d785f70a32211434680d709f60ffa116c4fd045a257213dc41b129a05e43fc84c1096224244a18a4f0a922c14528422d80c222141ad89370d56258420f853505ee141c422822d08922282116c061110a106c4a68507108a035c0bc87f904f62c8c0e8822d191e148c646844512aa347c484450788362534283843c8893018444287bb1a6d107e20d894d083e18e4224895c8a0f17540bc841b129a018444285ef1482255448481ef0f61107e20f895d0d56106c4a68ad7126e25840308885117214d4299853712aa09ac4bb87ab0a0d14de3278688883f25740bc841b129a1fe42f385f5191e107c289854503be184430f89ab0ae514d60308321110914ce4ae86ab12c2106c4a6886500c222146d785f7108a260c49b80d7159225dc3d58519883625342fb8983126e141e33482f782f2106c4a687f905ee12c44d5894309ff18445f2417989fe24dc0bc84fd12bd140e26280d301fa29741da87ab131e1a0404a44ff9042000c46944fd88362b5c4a644f782561d1a274c4d7160111e606e80e91b9d11ce31f863905f1108e28b81ba88270c8c2c9813a82db0e041618661068a1a7c62c8a8d08f104ce1c08a8c80c3234c0b688d3084624dc001882100c205e44af82cd02660af4209868b18d21a242898c8f0b9a34fc19689fa882705e44af82cd026605d46c6895c82f31ac4469406191a601840b6c6b5129901864ae88d30d62257c03085d5059a04cc0b68bfd12a905b64c1893711a6104c355896116ae250c25884131142234c18d86ab12c21a1c5ab816d08ae250a030c2cd11a6104c45088b90d6204cc4af831b06e20acc49088ef0fee106c4a684e9126e000c410847312aa1aac4b08de5108a25745ab8d87128612c422b816d0d0e179c64784e50a8a19a43d487ab134a263c50482f505e6043c0bc890900c21ec41da80d503b611d45ba850b130d05e626f817882db13ec33487ab131e11d41da816c8893361c224868a88e7106c4a682cd11a61ac4099895f08e6234c358895f16be2572240c0f3090113a646986b115ae257a240c9b1091a192c0224479835a1552239c5230a2630cc64744498d12144c2f38c8e8827234c16684130d6204ca216c0df0ef5104e4698423126e000c20988208847234c21184258d62257a211c65908361ce44a6441f8d56258220dc6b511a5104e19482bb05c227ec62281fb0eed101e19582c5043a36a465c43f1865604641638cfb19710bde25884c10d56250c484877312c10b5e0b58db8856f01cc6da4195863a0f5c15b40c18182369209cc35718f21d7c657875f0326063403981690f41025e03184d10656199c09089cd143627c40a8401f821a034c15587570ec2269453889bb0daa2b7c17b8af105ae04e409b81950502007c04b899901060f5c3888d4c87df0ab43388784823711a408d84a6879318e44ec43c188be11745c58c270cc9066e0b581911a8601cc448411585ee0bcc0cd811487430b040738a28816304fc0588b94872f0f141e08c9087270d6c69443198632214a1c8c6510d150e3620880150016004c1d383ab09110dee337878486e714ec5eb43198bda359a186c66f0eb50bfe41885e71ac90be652882f10d3e06b41a242dd8da223b215bc10d14e22f4c5db8cb7093d0ad64fa82d883ff0afc0ff42a58cc21e8a135c2ad03de0d4c16941df8a8a1a6a0ecc0d30196232c296883081fb132c33440b3899219a2010c0b30ca2235c58481df101e03f4059865111ae195446882a510e200d405e81e903b21e840728a9d0d5e0b6c46789770f56008446a41d991ae07a40fc885318f2177416d81d90e3d077e07e80b30ca2235c32a88d1054a21c401a80bd03d2038407687a1153a07e416d88530e3e17740ecc99b14c6328207ec0b30ca2235c32a88d1090a120431c863f054a21c401a80bd06220c8c18b880f111e038407687a1106207e40ef8a1b10a604fc5848cb910ea22a43678507119e15dc22888d481670adc46c80b306220a944388ae511a2235401a80bd03d21f5c4638d6301c203b43d08831062e07640fc81df111e214c33085ad10ea0d9c50d85b711a622a40818121118a0ab446682d9096e0f5c38c871f14e2266c24e8a63143e117c22e85d9184d02ce152887115ca234446a8035017a07a415a80b310a6083400880fd139e31e413540b3856e236415a880f054a21c446a80bd03d202cc16d89770f56008446786af140a235a010c021119a12ec33442b7816a1ce44d442b5854a21c457288d111aa00d405e81e901c203b43d0883103f2214c1b3826b85b61c7c4cd871b14c617542ee868911ad02d635288d681670a94438803503f21e8405980b501ca2a74651834904d61a3c28b85290fb50a960738d0884ff12dc334425b8cb2039c565422d8a8a144c35f413b8646132c53a40d1843a346a064c3b5097a19a436687ab0192036450480d10a6d0426620815081b7)) (q (ReplayFast.packedGroup 6 0x205c48a84ff0a310606496818111fa2b5c3b9891109622452373c36713291b4e2d9892483032a0c13f8911122a147c0c045b9896e1bc221bc433086e167227bc75f0b72170a1fec4f707f91b461918321101d1b3e31c8bcc80f301e45b246cb8cb203ec6cc46bf83ca1a7a35ec2a105360242283c2c702322a82096c12d0a0e0632342c32b0d030464522466594f209c2331c2c7124514c615d832705c90dee159837a826704cc33b85308cbb0ebc2c886138af2003a301c2bb083514c666688ce88e30da42ee800c86ab14343ad42f993da19a20b6c0850d3504ce0b6813311020cb44a88653140e27ec17c8d1082db2074467800302da24ca17cc9510266220432980ef1aad09d628b839084a3194464f8c92812f025c02389cc831f19846114133826605b64a8894f0ca21a2c5338c9e82672544467816d031e0944099896b147a175419085f70bde21846a9894a8267175449986ab12a6000c40e832102660b5438f899b1aba21844a785ef0bea28b44a58cc503de298c042425192a205b40c78933119e000c40e835d06960d6c42088b510c21d7c6858530831f24cc4678003103a0c844a7868d09f62a7c49f825106ba0d2c1ad8841116a063c43042519266233c355895300062074190813305aa25dc3d58de682670aac156889d026622d20c7c75f0a3614bc668825104e905b649988cf0d56254c001881d12a202f406b884105f205b4344868d0c7618fc31c851b0a5e32540c7894e84a3080c3dc418f8c162dcc128869d0ba606cc0c7828d071505b649980d71082233c35589530006207419088610d12193c4a581ef129e003c0b6871f12ee266c3d589e508e219a20b6c1ef06b629940a488b502da227217cc93301ae210405e88cf0d56254c4a882f91296197445a853106aa180c679868a8c071a143098c950c0605ac09680048a6325442f685ff0a623254342819a8cbb19746ae88608cbb1754499832103de09ac3d8871f120a266c53181e08a6317b42ff853085f317bc4a7425185f2182c0e5869d183a174c668833f04a201a43dc45998f562a4c2cc461b95da2e3a30cc64f186514c6678868a831f0fc41958531058a1ee40c78913053633e430ac11d012114c619583f1182632e42e880870a610d562fa894e85b30d5416c4613881e28b2307cb7901b20e922f8c3d715e2308454d44738022091c3af8d3e800b001423942f9800a0be20cdc00503350e5e00283968ba3001465e45cf800a36c2225c00508950bc600282f080c3001403045cb800a350a2e1c0051b6516fe00286bc8b73001463b45af800a306a2d6c00513f916ae0028cac8b4f001465f45a5800a32122d1c00519a5166e0028c188b130014601429f800a0a7a2c2c00511210e9e00283a6875b00141d6440b800a102a206c00508190eae00283aa88030014200457b800a198a2a9c005141d15460028b068a6f00145284535800a288a14ec00505390a2600282888a6700145364519800a26aa283c00514610246002809088f3032c5d24449800a102c200840d094e1e9c224847889fb00143d28ab50cc22d32224c6510891129e35887b7088b000c3ca8651088a1a2a23cc6b50f711116002840d000611143ca44498ab6136c64f838c888b1ad464f443d819610961b58992883f166c2c442b98b362cea08bc59b022d018615c80608837295c03044118b3636021f9c59b07e50f7e663806087bb32a4030421f843e018217bca2500c109ee3098060845b185403042258b0a0182111c22300c1079632e806083c316bc030417f8b361ef20bcc59b0c3505ce2cd8224811b169403040858c1e018203cc59b03c1012e2cd83de8093166c2dc40478b360f72007c5ad00c1001600281e4801b0aac18b899503de2672002c7fd000a011c58a85e70f9a012c3434005808e0014006800f00f21dd402482eb09f602343f8851f0f2a1e844b486ab0ed21ff430585e717ca1fb42588457010a0406155835d01ae2b3a046c04700f2156c60687fd0ca2299a023c00f000a0034023827b0a26148c208408b862e2f8a042c7d100ef194c3444047808e05e2025c005001a003c03c87750092194c328864f0fa21e543fa836700960b5a023c0470ff9012e25684b100ee1fb2023c0470b621f42023c005001a003c3d0804905d625a45af87f5008e2c543a54047800a003400780790eea0d74024808d011602140258047029225dc3d585b70fc219a425684b709821fb451789e280f3003c002800d04f601e429381e480f308b43e6817300f201240078005001a0bdc400868d139e1a2c2d885d50f2a040432787d10fea0c5c0f787b10fc229043fe4173811a022c042800f000a00340e68dc10f42000c35889e3139e200203cc085000a05cc20282f7100205fc03c42f78d621f6203cc079032505ce0b9822d8fb21ac43fe8b15100105ce002800d045a022c042817300f231ea0b9c00d0116100c0b9818c85af07bc5f8422d8fb21ac43fe880119ca10f42fa841080ef012c023807683af16b40eb41df8cbe271a0ebc3d700c101de31c863d094d01263e980490cc205e2024c00f000a003402487b90d6a1e82024c00f001a001411687950fa601dc3d080030f8a1da404280490c7e32e2024c00f001a001411687950fa607943fe80770f42000c3e2876900920cc40428cb91b0e0b5c006864b14ce) (ReplayFast.packedGroup 6 0xb5a08bc6ab127a1ac449d86b512720a8c2fb83370cc2045c314869d08a2154208bc93d0cc217dc2db80471202007443e83210c0e184430580b116be1a1c49a863d0af213bc32089310b4a1cb42a48117010e15cc5ac812105f60c0c050881901a22c0c222433792721ac449d85f70d6a16dc48086ab127a007443e8321066e181c308860b01622d7c34389350c7218f42bc84ef0bc21524498864184fe0f5c4f445e18d3e160c2b944ef888e11443ee80910a8a13e40d5869e866f24e4358893b0bee1ad415186ab127a18a422383370d0e18ec31c869b0d3a15142a687dd0bc20e2a19bc2a30bee18a42af8730850b073c048401d927216cc00e41998a8a05b200ec939003a003a058c5130a461f7203cc287050a19045c0401d927235dc465807911321cbc18d80b11032007449d89df0d6a1c82058c0b10d62277a058c19912621aac49e865f00f20f8402383370d6a13542a4811b185e128c2b88d0701610cde355893d12721ad432f84d50a92046c2778b73185e128c68387dd01621084099401d8cee1a9c00e893c80f30c9c46586b1033224c415d893b13be1d1c49e893905c21a243a585e700f1066646586930e8e24f415d893512721cbc42e832703320c9440c8cb9054e017435a86b103a2114449d89df0152246c622807b0bea08f62918686833324f433083d7096e0f842bc87e700aa09fc10787a9054a0c2c183872914e2269c458810306de15442ce834d1a42127404982830c6a18b419b8335033208f402847478d56232a349c8990ee624f434988190d4a1d1a349c3d7096e0f8418e810d01fa1ea45388bd3176e1a4c690477391321dcc13f87a9032a206446586b10e8d1dde0f883b90b291dd6087849c8ee7226418d88ca8edf003c49c476b8a921282397c76b0e5e24ea3b5c0770e5e24ec2fb89388e9b0a74314474b8bea34ea390c9390d121a2c63485e70e411d1e4ef8d4a8e8b1144099474188a218a239cc5f90bd21f72398c6b10e1624ea397c6b111951cb632f85490d3d1c9e2ad868a825b05ac09647258a26148c21947218a261f7238ac4f50aad178e20a85e282db07940b6470b95ea1a2237fc51d0a22225a1fec545071901f603e83fc8c1f01f430743c180fa0f0200fc07d003d1bee03e89868dcb01f437246ef80fa2aea1d2c07d07491bae03e8b8a8da701f44e946b980fa1ae2362c07d0d891b1e03e87448c9b01f43a6451980fa1baa041c07d0105126603e86c683ef01f40fb448980fa2afa229c0d314322a1221bc4470aed10d635588d488671aac4ba44318c660bbc55743fb89e619321fcc8070006214a0a3c54909aa1282058c14701620b921fbc2071ab106062308b92826b111c28e856c80fb01f449486b1118d02062b880a70ad901fe32f854916e501f6492807d0df6060443c865314ce1c5203ec07d0df6060443c86530d5224b4492807718d2179c37f861d198901f603e89110df6060443c865300ee1a2c634870a80fb249421984350df6245409a84b5177a1d9c376818110f2194c1fd83f907ee020403f807d086e15e45fe88ea826b245409a88c7086a10cc229891108ae12c4218849888a7114c24444818a3e12042b644898a3e15b437d818110f2194c355892d124a1a1c240c44d0bde187c2fe86430d35114e37d84ad09b2136c47e8817064a12041e1c7a904fd04d609a892d0d56231a09ac915026a23f422983c2890310d421986d288a71bec0c088790ca612b425884bb1222205c28f848087871bec0c088790ca610d421984530f0e1e2c5048741177a126448884550c62136428f83c30d0e12245e1891c88a71bec1fd83f907ee020403f807d086e15e42da88ea826b153409a84318ece1bb43778924826b10c437d8915096e10cc28c873b07ca0ebc1f487a9086a127c2298817026a09fa377c6fb07f60fe41fb808100fe01f43778dc688a71bec48a818110f2194c21a84330de22ef422a891101e6114a28cc43514e2269c28c86f088a7114c247855509b51c2e28b870b0dfd1c6e2a48b2a8e2b1a2c63485130dfd1c2e2f389248e0b152434d46f58a3e1a2a00fc315003d065625c819481931bd4064431380823432080c313020105be194816e84a313641284701862633522f5c31515bd05261ad81488aeb19dc2f544dd89ba32222adc51f18fd13862ad84e08aaf156c2ab45558ab61552099c575026515be2b781328ae715cc09945718ae204ca2b6c56d026515de2bb813283a3074409941c7838e04ca0e4c1c90265150e2a181328a2b145409945138a2604ca288c511026515a62b481328acb159409944cd899a04ca26ac4d50265134e269813289bf137c09945638ac604ca2b3c567026515ae2b5813288a31144099444f889e04ca226c44d026515862b081328abf157c099454b8a9604ca2a6c54d0265151e2a381328a8b151409945498a9204ca223c4470265147628e81328a4b149409945238a4604ca290c521026507360e68132839f073c09945278a4e04ca2aec55d0265136e26d81328a3f147c09944d989b204ca37fc0150026002c39646fd817a2eca37dc00f12491bd64928181001d1bbe2bc84368da729c44d384990a3318c421b44ff8b722bfc13f4181830215e4369891c8303249421b89a70f52231c19086b10d6a1aac3348929026624b40c084ff15ae244227fc0030962))))) (q (q (q (ReplayFast.packedGroup 6 0x18f43318309017608840d5809100ba1f6a181c019058e2314380801902320b1c462832b1396241c355890f0cc232e418486b503a2242c0a680df10ee1b8c38f40bf81de195c05f43018536344a118c2c51971006600c890a812f196405f4019918a08c400c843b0a1e015e1628407054e32e200cc231118a1f6443b89dd0b66143c462805710b20a8c00c835d06be20dc48685f71225006646283210656016c02b8859054608dc11083bf0cd21ed44dd80971206083c2bc87a9134e167c30387ab141229c4208890101e200643538150803303c4481860710b2198400c857911b61f7c081811d06020c0c048806b00760ebc5f685910b7a07b42ea8271083e2c9c29d849b08be0fec22e81f70aaa0bec48643fb91b61f7c27283fb0ca207dc486441184422314190841102060c0c65a8a5e882323141958410812f2314195809702422404208ccf9148a20dc5d588ac877f016c19584ad077e240c20880970a9212fc48043bf895a12c425a890101e2068c3e8815480af198400c88c506421f7c195871f05520abc15886e319722324184890302061d6448083bf095a12d40e88056877f07bc1ad83211aa219a42ef87b50f560efc4dd8a090bc11d6625886690f5229c4616853b0b1d1c7e0f7835b064229d44ca871f1336298c35886b50baa24342c782fb0a9226ba118c8c50fb221dc19085b3008e07a41188229046a1d6421d8203006a21641ad87e7121e1f84154863f0c9629d42568a991a5626ba3f3c6ab11891d660f488c5058a07e442c835b0eb2143c3f0c32b118a0c843308cb9060e1b8c35a8a7503a229823acc2c5118a0cac35586b50d620cdc48686611972286c0e88451028615dc29387588fb325c43ec82bb118a0cac3f080ef0d5610ec398821d0cc230523f0c2bb118a0cac17286530d6224323edc32b029a1abc0e847d985762314380c05d1972143e355890e8947053435a81d080b3114402440318062016221cc7590aed0b6615682d887ff038407887888573054c35484d48527018c26f815284f713b42aa418d8faa20ba0bcc4cd08c2197c3b5416783a20724048412988ca0eaa067c65f09aa1cb434d8081094615c2030c3210ff61aac35a8ccb12ca09ec4ab83e31272000c0678823095a137c26a890b128a0ed433484570f6a1eac3b782f91376263c50480bd01ae11d42f0884709f6219c09481cd15b2063434688a300c2059c0dd40cf8e02211c1ae827b0d56259435a83210006035c41180cf0252228c1498439128a12c409488a310ce1aac4b28ccb064219a43da83ff137613ec564868d117606ec52a838102f10a4e4ab890b09820ed452d8668819f000c4118701108e035c13d89570d56259466586b506420e4c38c8977134a1eac0678a831215033e33484b1128a197c2a4872d05721a6c1b7855105260244451811f15de033c252863d0a1d1f460e880908e0309ec4ab86ab12ca332c35a8321139e149c49c868d0006175441181cd0ae215242a28945037612c41ad8d528d7f18e429cc69b0d3e128e2a885370526160a21cc5490572154439642b983a2113c099427b84f6332c32788f10d1109ee665864f0d6a078e289868a82f31aac4b286b50a8a103c25181790d4104a613d886705d61aac35a8ccb12ca078c49c8701108e149c345868d0c7a1f442a28129189e10e431c869b0d3e0a4c15c44398d5625940f2843909471aac35f896484f714e44a289770f561c644d389a506361aac35a8ccb12ca197c2a4872d0d360dbc30382930fca040c3ec851f0a46144c49c8a87000609ec4118a8309aa242c25183d50b3a16d42bc89568fb325942a48669095a02042b887d3834a024229cc9770f560c6c66587d30a7224e23e9c86703c719440f147d192fe05240dd47cd8ae615c422684e28f8b136c2b847bd89b211342bb47b989be2c92046c48d11ba18e404647a38dee20145a7880c8f3b003c443479383de1774209478f8e62222a3bfc44d039a137c2bb477b81960dac28684c507fe2a1219bc33712c91cc639888d90ef624f432c86b10d16259a3bdc8d90e6224f435889670ee71ad428f47318e62209c00188d88edf0f5c2bc83b50f521eac3d98a71134e282439f8d7d15e230a42ce809b033a0a0c2de80508ed313a4090809914191c862ef85d90e41142e26083b50b2231742cb8b750c6215f401180c708ea1b24280850b0c991cc646c86b112ce194c497472f931e282423a847b08b2116c06a846f0e4307ac37d46f5931e28245be46a78d6a136a349ca9b001d048e08c80dd19f6048c04842db804e009416d43f78cae0cb41fb44ef81d203743b4433795022a8c19086b50d62259c19b83e3127a0ed433487b50f5626ec4c78a0909de178458a886a8bc307bc1ad8bec89df13ec63e80d708f50f8e32886f4866f1ac44b386b5095a16cc2db890f098212dc49e89490a3e11842fe42fb8ca2147c34341178ede007443e832111620d2c15689390d6a1ac4355893b127a045c42e82fb0c0e182c0588b5f126a15e413581ef0e3229d43e489a70b3a0f8c6bb42fb866e1aac49e86b112761ad449c82fb0d3615142a6874b088b0a7c31443378d6224ec35a833685f7045c42e86ab0d6224ec35a89391162007443e834b05f60cde31c872085f711344808451127a007443e869b0d3a157c2a4855116be24c444c8935096e) (q (ReplayFast.packedGroup 6 0x199c0908a1b00ce1e8450888c500de21c401b80f1119603a4418805b017a23043eb80330262054c0db80711962069410782210446024402380930132074454c8a45097a141422a88a908ee1d84357870716822b9c0ad803a80e3048419588c907be192c0238a9880cf004401b80bd00de21c446087d70066199c090832b058e285406e80e1041e088c41888cb00e2018c27484d70ed206dc506811b148a024c0e883d51152141425f85b511a215e42d0878d0f0e26ec383898f05b228e40f781f303da019a038c01100de21c401b80e111960374418832b142a088c110820f0cce070423480ab11821f5c0908131118a011c54c84ab095a13540d9809101261abc573803b876a2a5c2bc87570eba269c374899b0b3e27942c88c350b7a07bc0f6812b0d761e4436d85e300a60faa01bc32b0cce048450d803b0f420b1c50a81c11a3a088411184d7008e00da01dc1210656016c0a884d5007602240478c9b070e1aa446c403b99420cac0908cf9106201c4161864b00b6054426888cb00de21c406b84d709aa05340198667008e12ac35781a70a66235c0488099013e153c051803b0609028e31f805b06560bf411b82090d1231a402485e712e901c6090832b00b6054426888cb00de21c406b84d7029a00cc33382e91192283411185530132027c522803b95ca22a415688cb118a23442bc83b5056a07a40f7803b10a601c41e5406f8656199c0908a1b0576106c5c689d519c6088468e84d509ae011c01b87a1060235a201bc32b1a3a13540908469024602ec5ac81ab09ea1c54522817080670cac3338121143600cc01b8d330ca6235c671806f05be214c06d8d0906da34c441840378066199c090832b10e200dc4548a8d148a0df41bf88d90122017404c82b8806f00cc19586670242286c19883531946214c1818d150f4100ce19586670242286c019833106960d3c1a8834d006e346451d83031a2a1e6a01bc0371772028a01bc8691ae201ba019c121065600cc01b86ab0e62291405c8575117900de19586670242286c01b886f1476329c1818d15115500de1958121148a00dc1ae80df8d56222a01bc66706560484546837f06fa024402e8a450132053401b80bf8d56212a01bc32b0cce048450d86ab09dd00ce19586670242286c12c835b06c20d8c0198a3b02fa0df45248cdd19f60242019c12105761bdc4ea86ab117a0e044b34011865623341fe8661002200cc01b88b3017e0d6c1b1887f0b5a251a05fc3fd0656233400880371166291408e80330d0a1e241618cb90702217c0b78af30c0201ac1018d1704ee335c62c85ab0856325a01bc34b069e0d3443f883f1256217a019c01107fa233419582c5043a0a941fb88b3069a217a008c3fd0cc2233419580bf128207e41d7803300220b1410e8231054a22cc01b8579128a30540f48d050f9221fa01bc00f128900ce0fc83fd0cc20cac01986630462173c4a282370cc20a9c31185510d3900ce06f81f9075e02fc4a088cd044615e401982bb058621fc45981ef0f9100ce0fc8257074e00cc01b85cf07fa08c4111832b197233dc115894503fa0b7c43f41fd87fa23341c681fd107e073422880a88603194c622425783f202fc1fe832b000e0b1c08c868107e232e4515805d04ae100c0b8830119ee0f42180c0e113c1037e0fc80bf07fa1984195885f01be0b1c3408663197201741508257045201c212bc007079e2f641e94071880a109c038866481bf07e42e7885f128a003c2db80de83f30ff4330832b128a003c2db83bf10be07e406f82290406198c3c440df87fa07e41518691119a0cac35a86b1128e0f642fb80df071a08c43c4883f060216fc12b41f983f2015a1dfc9450b6e240c05f8941001e15e41fe88cd06561ad43588947080e0044162821d00ae0a940f48d05116621fc15687c906420e341df8a75076a156c05e84ad091624c2203c94712060ff4466832b080e0f64190838d106a20fc2ad893119ae136c24543d987fa0cac43f83d9057632e4622805d03a210b43c4440785d607a40f7887f07b20aec6ac8d0109f90ffe32c853087ef0ff419586610cc608c465c8c25160603443c443f187e20ff20fec6b5119902fe2da83fd0cc20cac05f8011058a08740fe8231182a251205fc5a907fa1a4446680bf0f120fdc06f887e87e3335c1f840bf817e21fc1fd88cc87fb2334355894887f716cc030438d808e0e3435a84d50e350e3600c83fd0d22037c1ae832100320efc05e80d712620e343da89bb05a607a435a82310656136c0d183fa87fb1984190832b055218cc15688b307020a943a4820f07fa167c4d387a9150624c41ff838c87fb181c0c743fb89b60fec030423180b60174118878887f70cac14f80570f12016c11b815504421f421c6c3210d6219a44a384ad098e194417d851f176a01842fa85e707190efe19082d512ee1ad435887ab128e01843348a83095a24c432882fb0a3e17d42f383fd09010c26141831281bf0b1c06f8cb9066d0c0e163832b05d211a41108122831b2abc61485810d6d037e08c80190656017419b868109460c84070811700c22a0c3da89bb0b6602f406e8ac9031a22da00cc32b118a006416381190606216406f88770d561ad43588337121a242c3308cb90bee0a8c22883090c521a642c740df82320b1c19580df04022efc6ac890d0c72) (ReplayFast.packedGroup 6 0x19a432087ab0c1228242ec8a6284570f5c2ce8607096e21b40fe8a1701261542111c5790f52269c02186ab0edd086626689b8841317642ef86c683fb0f5c2ce8283008602ec189871108be020c0fcc49d033a16e20f0c0bb07ce1b7c38841c18bbe17644c783b516d21cba0dcc6610cbe226a0d6c4590a0211d20d4c1c7050904563798114834f1ed43d589bb141229620d1cb5d0d1906364e788ca830f03f43d5898f0996034c04a405983da0162002c00510a505f631883c08247103c0dd40dd88c2133424640a38b8a06e2046c37505e9001635a86b110d200141f1885c80fb137c0554005811a214435a86b110d21aac433886b07f2061c414807d109e0c6c00284fb0a26148c0dd885b0d1201fc329885f17c62132002c68b02fa0744002408d80fa213c04686b110d21ccc3d6831b0d6a1aac433886b095219a425680a30376144c2a28481031a2172051c2fb10ba1304091408d811a1ad4051829501ba13ec28985230a3e149c42d86ab10d6068c43381bb0c16113431441a390ba0cc447285bb105201f442783710636186442c84c100fa213c15988550f96218c69786690f521eac4d28729131e2824179847508f609f4316845b01aa11bc19a81db0481037606e886716be218c34681bb0a8a06341c8885c831b05b4348807d109e0c6c3e583f9019e217c25886690ede048a051c07d109e1ac443486ab10d6028c42e83f910ce1ad41b883310636061c41488e5073606dc0be84fb0a26148c42d81bb00fe1a2442f86530962115c080884c82fb05f434541878a4e05c40e6817d8d1a18e40dd8545006a187c34d41718a4e1a2a051c07d109e0dc418d8171069e1ad41cd851f036e06f405187c5100d05c6328846d0d6a1c9a0b7cbdb13c9056e67280e90b09054e0d6871482a318fc5d040b98ca202e20a1c9a5062e0aac0868ab1032a2b1c1408218823718e41714119883210541f540a382320bea03ec85300fa023204cc20f1662088a03ec0990146214c1fc885d023601f209fc4cd1775046e35586b5066e0bec3308381023502ee2ce80bb0b41048e2db885881770a0c10b4099813212a205bc2d317da2f1415782b105b6343a04cc0bb00220cac03e82c310a6028c19080b700aa083c04c40b786560b0c05b40d980aa0c2432040b78446026615280dc80fb214c0518321059a1f2c4288a3b0132217435583f9002212c405b80d910b201f433440d987f2004425880a3055a115c4298321146e21543e5866914ea1ea43da87ab03da26ec4c78a0903c2369c2bc86c90f0a19d4339864d0776372a05bc8630b6a218c04c885d07f2004425880a310a20ab4166885314760c8442a87cb10b216a413f8a750f521ed44d389bb1592369c06c80b68177282c42c40b7816e063204cc8530176026208dc69f023315140dd40a390a6028c04640e188c21194321865905760c9c2cd82e501e627442d140a390a6028c05d885c81bb1aac43540bb8d6a0f8a05cc68b08461a22055c44d0ad9028e42683f906520aec04c865313f612ca04cc853011b1ac4434407d8ede351200fc01f0985018e28b84630bf901662dd86fa8077175c2ed807c806f06a427c402d807200b201ac5450a2615ca004c32b0d6a33fc01b808d001200d401d4009806e021c04686bd0d6a074402e8cff00121aac445866110fa220c19584df10ee00d40a68887001e114403180a8806b0174195808701a21af40e88119006a1e6c111806b00b202a2046c6b5006e074402e808719fe0024355888b0cc2004443e845711060cac443800f053e11442bc80a90b6e21dc25783d70092018c0a68103093a17c43b385d50dda1eba031c011065602f40a1802f1896286c3cd820f0cc501260e8805d0152055421c81870aed00de355888b0cc21ad42a8869d0d3e15340488611110d002667f86b50656002407880e101da1e6c0318037023a04fc06880490f3a016426d8439054e221a02cc44f00b1012600480f101c21e6c1628048806f002407880e10f360b1435a84db065600ec01b4063801203c4070879b058a0174024ccb901bd002635a84db0656002402e8049012204740e4814e8093002402d8063111633fc35a80490d4a2222031c2210656198460986631b59012602d806309b6194428f848b079e109c34740098d6a136c195815102aa04640e880090f360b1401bccb911161a941f1888880130cac35a84db034605540e88091044207340a8811919fe220c0088495001200dc0f485cf04061b3c323848b109a05f41be84fb0a3e1474288886f1112002c33785dd0d061efc3be8a63045a0f7201bc32b0d6a136c0d1815503a202441108cff0022125411b83db053e154c14480710092147c2b08889006e1a94445404989ba012404640718c96190c29a406f882e139c033c6c70ee100de33085510d4500d608e81190656017458180d10f3500ce199862f0671004601980350022199c090832b09aa00dc5fa82e90442088c01d8a0d01220a4c0d98047165500ee02e81d102a500de00884d5006a199c090832b17ee32c40e882fd141900d6008866702420cac464864b006613545fa84a517ee152c0e88c9a80671ad46508ae7002200cc26a80370656199c0908a1b00ce1e8407888cb00de21c450888c501d220c401a802f076a2a5c3ae899b153627942ea81ef1a8e214a019c0110656))) (q (q (ReplayFast.packedGroup 6 0x96406d41ff83fe00121bec46b00090de622580048387070c002437598b600121b1c52b00090d462048004869f2814002434d8b9600121a5cc3f00090ce612c8a3a866b096451a43339a720012189c25918f10c0e3af800485fb314c00242f58ec60012015c02b00090ba612c88e4851f0964147429d853a0012171caf300090b8656c800480db01b4002406b80d60012122c24500090a6e14d800480f7096403d42498492001216dc2590c0901ce0398004848f091c002425584b20952129c25904a509c6138800485b317fc002420d84b20832137c26f000909de13b800485a717a400242c78bf20012162c5f70009080e10180048417082c00242a185420012151c2a30009080610080048573197c38242b58b9a1a22158c5790c810abe191861a8437235435a88d519960184443865307c624e40018823065a2a3c10d424d91aa0184443421b940e27ec00b41e78b0e086c12681e68487090c002426d84da0012152c3a7091d0a5e008888e85130a24002429586e20de2144c52109ed0a160a288310efe2312140c167086d09f600e887c84cb14745b04263826a09762888974823315e408c422b9046014c41386ab101d046654d816f0ef1014e08c80530bce182c343863b0c72174c5b9869d051a1534104c091053e1d02029c11904ce0464029869b0c3a1a32029c1190a7615242a2854d103633042fa82570d0e20643298457101207e404285b7102a014c58784fe83f3111c22241198b6e205408c80531015046627d8527100a147c40c81190bce01fc40d85b7102a203c2578457020201dc404412b8ca6281208cc51303f1014e1048825101e1ad402988090ca601dc2f385f503c63302029c209104a014c5ff881e80a70824412880f0d6a014c1da83e31031014e1048825101e0c8435a800f0d221f0c408822b000a17dc17d8819098220d454181f303da1eac3d9876f131e282439f881b16f21a4c2d2812b0d76024c3a986db00a60fac08c844284570c841f0804703de000441a881b02f22062104c6b1101d07e62918cc0832b2c440024107962a0012041c5f3000901e632c82e100420b8a02fc1950785009e31c869b02da181c01385b710ee011c02f880900f2195443e800310e101e64048079111218e4441865b0af2190443f86af043101e6192887080bf017c09f887080bf05b42db88770c721a6c3038027008e16cc31e86391106196c2bc864110fe1344250402782da19444388d6b10fa1304013404b889a07e2013c87d0d6a1a44001880904561eac4c787cf004e13ec2898523010621ec03f887f0096115c23a83af00be21dc3b786191105017e3058107089a0fd4314805f00f202440b38208845719a409fc32504ba2022013c00f16be220c2bc88730f521eac53889a71412098c43e865105f617542fb808314c616440028545004e0ebc0f58481027e041c26d887f10ee202455781950455098e0078b5f11061a443e780031012098c22688770ede21fc067c549019d098e001880916be220c007869104c6059c308826504cf18e434542658d361a742a28553010618a2131c88b0f9e15cc2bb8549020e21fc3b7887684bb0c6c004c00910d9095e32885290d0d092e28a8210848300540058013075108c6001881e844b08941d6422d9036000c49842118422148c6ef421196c2149c41d42098a9a04ca0fec6b110e1041e26f84d9020d07e60b3813283bb18ec2f685d3051a09241c5419f8ca2147c5dd865f0a9226e41f6856c82df0f5c53889a716fe35f2085c0c30a120e92083c87d0006202205dc5510d3d020e2f38cea80a30e0c1a14041850e1a7200dcb8f19bd00061eb84b70af2010400081f10eee08c459f816f0ef21e0c00d831b134e1c5c05d8c290b3a1c3c14186ab072a1e6413182670b821822020c3d7096e15e402082310b2a05bc3bc87830f020c6c19289a70e2e1cfc0f083e7185216740ee86d904221aac1ca82650e6e30f2020c3d7096e15e40f5805100821d9c53886e90f5209fc18d832503c101461eb84b70d6a15e43c3878b134e282439f87a90b220f9404d827f0bbe0c94021c4430dc20f9a020c1eb07ae12dc2bc8c290b3a0a0c020809b0e7a1cfc50487b30b7a09fc355831b0c121c4c05d404198520f5c2bc859d050607ac25b86b500860c6c020866880870f5c2ce8283008612dc05d81fd0e220e8c1258083033a1bc2020c3d7096e15e43d487ab0f6629c44d38a090e7e010c2ce859107ca16f42ef86eb03f21b9201ec6b50af20a5c02081f103d6097408387ab141216442bc81070f52269c0218c290f661cfc53889a507ae12dc1cf83b303fa0c6c01e83e90dca042c221819f033a36843a8403d8af212dc08387a914e2269c1cf8c2903fa0c6c1eb859d134a00f4028810b0412028c218849c841318d422f8497133e0bd41ba849882170f5c25b85b9093e117c4cf81110931041e1cc827e80a300f41d9839f07ae12dc3758051170e0e6427f4051807a1b744cf8053020e0c94552849c80830a5c1eb84b70af208c41cf83b3077208b435583990cd2015432087a90f561ecc0208a7114121cfc53183e90bb20904304805100a61e5c085853f0411042e1eb86f1093e117408586d2848317641d9839f0db61b741048b8708ba1bc2118c4b7073205ba116c297096e1ad42bc83b308861d3c39b86ab0732) (ReplayFast.packedGroup 6 0x22c1d6879b0636194c33482230eda25fc10383cc811b05b415a80030456137c2c785510a6e0dbc25681b90d222d7c2b981b70a72154c2c181cd0d2e2b44314827900ae05c4162836108ae07e444f87f3116e0c6c159866909fe1ea43da89a50e6a02341cd82990eda14642728540856b06e413985730513099c29c42738a26148c4ba426d83722d7c11e83da8373182c2f381b90e15046608c88c483f30ed40004117822e232a0dcc5e70c1615340dc4171857216dc48181f902e22332104c22d119907e62a2854d0572082464b85f503f108262a685e7037306e4343863b0c72174c34e828d041106e62f3854d0abe11120b8c2b902da1a6c31c81b906362a0c3d58a0904da05c4125426d96be23d4343424b8a26148c64b41718bce1c2a0adc5f50a4618a421b8ad1008214ca034c3ab075212b4258876b0f11005e00b806905960b2431f815b02e21eda0adc2c9059601a435887a0802f056c16582c900d218fc00b86af0f6d005e1a7801682b70af416582c900d21e6c16187a5081a102c31f86af0f6e005c3d0868906b6175448f800d001d01a60ad806883831a94088415390e22fcc46b407582ea092a034c0e9038201d40348153016a0442034c075038203a432286ab00d204420a9c64500d301a434f407581d20704136806902b6054c32281750d6a1ac46658b210a8a002c108807484db054c127c6ab0221056e0e080e90c7e056c548800b14ce086a0a9c24f05920af4161887102a6235c35788d70626223c325863f02ea09b4144827311950a2629084db0b8509ce46284c105ae2b9a136c64b0c7e0f8453588cb04b30a1446a41538c7e05c40e0815b01d22a44005863f04b2155c0a981b3056a0d1a12cc0690c7e2c6c34440698a6e0cf4034424f80e603a40e08189068233bc0e2c38d040609b20e0c1c1039607340e286af049e235a0e0c1c10c7e332434541fd83fa2222127c6450d5a1acc1788110838317440e586450382044429b8b80843f080c1ba41c18ba2093c32481c10ba6073410f86ab1ad1087e2f3843483831744306821a81f303e402b412b86c604aa0d1c1c10a1505be2bc81110cc223b40b7875683330664088412d82221aac46a81a30d56035c1b385b703de231426082d7052e184c09641a382221aac46a81fb00ae068c25f84c1118a149c3bf41a382221aa402b86ab11aa07ec0f781cd0a4e1dfc46283b5043e19a418b829708ae184c2ca812d0ef202f41f788a919ca068a10fc1ef0f562824696800e83f71aac05a41c3839a015a076c0ed00ad00e629083030512170c09480f700e60adc24581a9007209620cfc0f70385053e1ad814e831b16dc10d414f86ce063402b4125801e086a05fc52100ad02be0b38155029e017430a405f904a251c6c988bc80af20c405f88310d6a09cc42180af0af220c402b883d0d62212442386510ab61a1c0cf8125107e151424084db09b2201441b832500be190441686070cc21a6a0cfc179099a067c023412580ae20f432886870bce04920bfc6b505f505de1f8849c822719641e0821f01df03cc07380fb094e360a03ec0ef00b6055202bc0af1062000c4028a691092015c03e82e91a6a0804329832d1ab20e646a4407d80ae20c4534884900062014198807d02ee044c1a788468227044c4234147841e05fc3f1836f0685044e53488491062000c3278843100a0cc403e882b06421d0c3d5898f00ae05dc162868d09f616dc41b84c1106a0ed4168847a80af20c435a805680fb0cb43d14057908e044c2ea883100ae0c6c3a187ab14121aac4258a691092000c40285e70bea2d5441d8a9b0a26151403e8836822729a442483ed147e044c31e863904e6210c418805706361d0c355884b000620143e38837008e13043b78147107d044e418805706361d0c3da89bb055609cc421899514d22124355884b02261a1c28985231076086c03f883f0b6e12c41118836822729a467e884880df0ca42164057905a20c4001880500de20ac19486ab1096198402b81fb0a0e35ea02bc83100062014416806f10560aec355884b14d2212418083290ca6356427e8057108d01be51f882d1062000c4028011106e01bc25f883106421d0c3da89bb0f5229c4355884b105a198400188330f8e115c67684ff02de2bc429e86330b02044c16a406f90621aac51f883100062014416801108ae12c442583210e861eac4c787a914e2198441987c7106e33b427f816f15e206742c0857f022601ba1f8c19d00cd0fb603b882a866f0c8c3bd41118f1e0cdc46c408d822202321f4cc4d04ae0f0a1f3c825000624ea08cc8150006240204dc5530c51010e1da8579095e0f5c143816f0232107439d809b00860f9200fc4b908ae007a1e1c015078508f632785fb04790f7618e86d687b7144c4ba43d9901e1b4407e43d388b6031c23b43d1911e2264001880a846308c449a43cb824631ba105c7e9092207fe0ff820b05cd0f0e009800b05bb129c3d3428788ae15e41da816f1a81082e105812884b30a34143826c846308c4468412d876a0b72095c12d07450016095800483bb0774002404984b201221e0c91700090efe3a68004874b1ce400243a39b2a00121cccb4700090e563658004872311cc002438d8d7a00121c5ca7d0009087e10f800486ff30e400242b7856e00120cdc19b00090346068800481b7)) (q (ReplayFast.packedGroup 6 0x223c15583171196150c23380b109f22f540838157115219c41a98b51052a1f0200ec00d02221aac0218513020e02344668063119601ec438800d0222010c2898b5f006a04b411580270baa0072031c063011a010c2898b5f00f60bec26d85d5058a08ac03b800d049d018e04680430a262d7c006811100f6018c06982fb0baa033c162407780ee2342069c0430a26041c031808d00f6003408880430a262d7c01385d5019f033c01a402780f6010c2898b5f004d033e3558077919a0074438406380f60034021851316be08ac06784f300c6041c562807680c7010c067853b011a01ec006851300ae16dc031407780ee0442031c11116be018c01a86ab10e2232c46688c501ae1fbc00740cf845601ec00681110086144c5af856d089a018c01a86ab10e2232c05dc12d020d0236021854308ce199c046822b02421354252408d8086144c2a1846709f201ec006811116be04c4058810702d602ec26684d3011a00d408b83390d1a21c446285d50da2061a05dc0430a26150c2b686250d1902c609880430a26150c23384f9017615c40d080b081770034021851316be02ec328805700f6041c046836106ce21c2046c4d3022200d4098808d0da21d1c3558a5d118902ee0f18042816315c404081d2811b037c438407b8086144c2d84077806a1aac438812d119501a626d82808087010c00740538982263c50481a2808716cc021404f83e21c82013c00d0222009c3a340438b6e010a013c111006a1aac0138870808700340888043086617d4392868c8087003408885e705f600d43a386ab118a010c03b88708087003426083b50af2009c021805701ae1a3427d847b0eae1d744c789a70dd2266c3d58d2d186a0f6433481ed02620c5c0f083d7052d010e29381068083059c26a85a6804f04b40f7822b0da2009a01ac6ab11a1009e2628a8501a6166200ec1ef09760c8c6a8859308a6053a006c00d004e0bec00e8523047a111c56884370d0e00d40ad80410ca61524303808502ce014c2db8231023215e434880430fae232c43888cd07b2230c3b74043845a0c94320401d8086009c17d800d037225d400a800b00260f0c3ee83a7094e0ea4027853b0a92153464b806916be1a1c3b6863900f6321c00e800e80f711340208cb280d3003c0dc8043001a25d41e18013002a002c1d383a9009e15342af802700d201046598c8709f60bec3ee8549192e12c404640418c2201043144069809e157c013854d0d2a1112027c1b90086009c17d897502da00d402786610cbe225c12580690b6e321a034c4fb0fba12c433b821108ae040443d80050b6601ea027c1b9008625d41e1800d0d3618440b38621026500d6013800d0069010e013800d0a8a144c01ac57101021afc3434027801a06e42fa803504e625d42a28026806b17d400681b900860c8418d813f0ca600d400a800b002613f2021c00f00d2010c16285f50bde175400681b9009e07bc33487ab141216dc05880150016004c643844915361e52058c54500c609f454d858e80d317d400681b90176033c24080ab0a2602c400a800b002612c4034865f0f11033e2a48545002a002c0098c97075612c412887dc817717d40dc80bb0a92151464b84b7190d02ee00681b909022dbc115858f096e130405880cf1261013e00785d517ba010e2fa85ef001a06e43b680358a8a144c013c57101020a22006c1b9001a15242a2855d16be009c2fa82c516ba325c1e184df09b6321c3a5807b001d009e006855d0d19007631c87ef1afa1d945048043004634b2006c1b902da00342238451089a159c5af8035003a13542c7804f04ce1a6c303861f0c221a1c048863d0ca606ac01384f912ea325c3b683210561022e2bc89bc80f707e43b6404f8d3e1a8431c861f0d0d00d633080ba803b00342b3856b006a181c15c801c806b014c006856716be05b42268047088e06e401a88d1111e25d44628579063a19040ef88cc806b05b4006844d008e159c22381b90786077c00685670ad600763e6862505f500360dc800d0e5a1a7c35086430cc2181c308801d009e024401a856902ce068456884f9078500d60b681b90ae600d4291824b112e0f0c18d84df0b1e19042d985790ed9013e256800d0e5a1a7c350801d0cc206e433b804f0ae600d427d85270a46084428f824b00161f7444b83c308ae04041538afb10f601ec002404f801a1a7c35086390ad226b200ec639037209cc4d6400d8372022c044800d04e615cc0db81d1035200741f188ca803b015c029816d04da23442bc88c101260dbc256846d019a00741c083d1063a19a43d487b5134a269c36a8137027a04340b888cd0c0e134c2cf88c505de013c377401d88da015c029816d037209cc043898b11520abc43886530d0e2d744cb84d308ce011c11f84f8801b022c044816d095a06e433b800d000608ac26f84d503a2163c2b9803509f6149c29182110496115c00e898b0cc2023614385b30ed9007600980150702225c080887b057a001412a8d3e801b022c0dc800d09b607440588572801b06e400683e901621a32006c08b011205b40dc85d50bde17d416283c3006a06a402b8361011a0e041f1801d10fa22640068230811714dc045808d87c6045a045c55102da12b40dc867708da0ad4001822b09be13542c7808d09f6144c2918211049600540058013112e) (ReplayFast.packedGroup 6 0x231432088cc831f1954468865910e218e428880510336044426c84db099a181c04288c5101e0c8c15888cc831704dc0ad409f8d5e1a9404688cd029e063c32a88d10cb221c446a829f032216dc04f88c509b6062c2b1880f06460efc0cfc607056202120c8c6af0d4a053c46a808d00a2063c32a88d10cb221c40cf8975058e06440c58ca4833f175432a88d10cb221c446a86af0d4a18e42e482d302b60da40f7818b032602442db8451118a15dc0808167101d064e32a88d10cb221c446a86a5001e04ec238888e8323175432a88d10cb221c446a86af0d4a18e4163836903de06440ad85b7001e069c462847107b2223c09d8068832304dc0428069101e0c8c11d8bdc813f053c028809b12ea111c21b842f0c52027c09b8090831f1954468865910e2235435786a508fe120c0c9819b00a2053c04d8975078e06441b481ef0bba063a0cdc639022202040b68571026e1f4a04dc6390c7604b42e9815b051a0244228809b0aed064e35286af11aa120c23f819b084e121c32a88d10cb221c42db88c503260f3a0cdc6390222187c2b6419391aa1abc352863900a2023400588cd0b920b4c25b815b06d21e4c16b880f111e04ec057419191a223542db89f7118a0f3c2238135001e18a404685790c0e04dc46680691ac619020c7caf911a20f8408083cf101e111c09a8069029e04dc222418b86d212b426c84db118a1e4c407417582ea074a07fc17501fd015e0c580568313071c02b4187839e015a0c2c52500ad060e28a805680db01b402b417f8306015a074c0e900ad03d607a805682f714b402b40e381c6015a075c0eb00ad05e6297805682d705ac02b416582ca015a0b1c16300ad05a60b4805682e31a442ac41118d3604420b6c69f0221056e34e811082af1a84088414f8a9a04420a3c6170221050e1c18110827f0e14088413b870e044209cc389022104de3088110825b182c0884085810a0442095c381022104a60f28110824f197c08841238cc20442090c4cf1385046635a800c822f0bac0a3410786da0d5204ac4c10129041625d83dc807b0a6401e41018996104a07dc139153903de18a843c81cb141408040df8566037a057c32b015d036632c820a8097137c02540c1895e17c205dc3230a0502de23283a08117033c045407d865a01f2055c2c9072102a601581d8814f04a42c440638b16018a04bc0fb012d028619280a0804f132c01340a58176232a050c31d111d022e4388317052d01fe692832701c22e9c2d18a2880eb235c46688d1118a115c25883b507ae022c1f2873d0cfa2f22039c6390c8a2612030c1a900ad00ae1fd802a80a31514088402b800602ec35880610d6a003401584ad099612ec4868075049d00ae18f87bb063e19a400b802b063e021c4ca8633072602f403086b5001a01fc02b8003017614840f786b10f5628240288947099a2cb424540518f56282400b802b063e021c4ca863300c21ad400686b104d622f40a488a50ffe07bc00186ab02220e0417b818f0c0e190405b40398cce049c2a584a48057021c35a86b1049e01cc03f8057000602ec0988521014222f4181802b022e0e8c3db82b703520e0c028863f00710286358824f00e601fc02b800301760c7c00b82ad19960284486813b01fa07cc0f687b51376030400787ff11ee1aec386890d01fa1ea42bc804702f2251c0a180d88143148426c844d01561ef42a6854503520a7417e818480ff01fc0434073800602ec0988072810f1ac435a8959001a255a03fc6b500c2003435581110d6206f4065800301760c7c00b807f0cd21ea43da89a713761b544c9801b026e2294081866118463274303809880ff12b426584bb004e01d6358894712c6152403f80ab026a14445b0407380ea145c039808680eb01d41e182d904ad021e328868680eb048c0bf4073858a0182015c3030336039407b840a802f0d7402b801700561ad4293402b86b6005c0838060802f0d7402b835f06b60d5c181802b19b2005c04380a100e60d3435a807480e70c0c0b481650f6e02440398243038902861818cd900da017417081cb05420624054816b08422d82043c35706ba015c015801706be0d6c1818405081e09241a5833302ca0282015c35d00ae0d6c1ab830306be0f9c236811702321edc039802b175e0924052808f010e05945248347031214dc1c740a586b60d5c1af83e708da0d740158baf0492015c1818117023202863db8073038900ae1ad835d00ae0d5c181835f07ce045c08c87b700e60adc0c881a10242028405380a5038a0c0c08b81190f6e01cc0ea824906820cfc5b081050056067a090c30307ce045c08c87b700e6064415b81a1043e024208cc2cb0255045e07b80e50f6d04161bc838b0209040606681bf02f5037e1b882f281a7021c1c6806b040609da067c321027d02ee05d821a80a3090c02840bb8d6a1ac4006893a8163003410d40398a420c0c01c8b9d05ba0adc0d4856504862c6434f408d8a92044203dc659091a05440ff40778326015a031c97f18aa258a021c51b00ad009e0138980806b15240e0402789920f8c5b7401f8a8e270200ecaad0fa900361f180430a262d7c006811100f600d43558871119602ec00e800d0222010c2898b5f00f61aac44788cb10e21f5c01a822b004e233400f8af8804f01ec00681110086144c00e86ab10e2)))) (q (q (ReplayFast.packedGroup 6 0xdb4006842b05b6001c27d80e904fe2312074c5790b7617543d487ab14e2282436085911b221a0c316866d118a019625b83d7076605dc27f4055800e175400687ff11ee243400780470af201244a384b700aa09fc1eb864117ba076c3d482830c1207c453887990e1e267c10b845f0ee9016e006842b05b616ec00385d50d621ffc47b890d001e011c2bc8049128e12dc02a827f00020f5c3208bdd03b61ea41dc83b30506182453886eb0f321274387899f021e085a024c08d024e086201ac12302f100c615d8ae28033144426d80f30cb2002c00a801307560a92003c61d00320034215800700910066006842b000e006401881fb02ae13b401a40318c4e00342158007001e00642ea85b70b66016c107829102e601f4018801503f602942768111024e1ac446888c5087e233202dc06500b6001c00c83110856003431285b305b6080411b81fb006a13b4099811102961914561406580b6001c188842b001a15840b386270b6e16cc16d820103f6055c1488111046e191431c806480b7006403f4007803201fc2f2842b000e16dc1e7840f0622003402d80f1038615a40748b0c81e310ac188840f0bca16dc02d8007079e0034078855d09b607ec586811101d6191408d40f181d22c340758155046a0b7a074c0f30cb216bc6958492814301f4358888d11a20c34462407d9b0a235a02dc019001a07f4022c0cf15a9001e2db8007081e003c00c831108560034023807f00b6011403e855d09b613540fd8b0d02ae03a40a681af025d01f603e807e808b01fc02d8007062215840e18569161a03c40848495185e0114045407f81422ca4407407d80b60c4403e815501e20472018c51100621bfa024c11d019e097201ac89700630c6c4ba40198062003400c80490c3a1a940b84031801a10ac00c84ed02fe179416985c90aba01243688031062213ec2db81a10aba13b401a842b02fe1a94358812310e2007c4e882bb0a6201fc2068b0d01e906862db800d0d4a048c046815b047604ac06d888d0d6219bc43888d1118a02dc3ad80a48093289c46b4031803210ac00680490a2205fc0fd803082ff0f0c4ba40318246006418885e50b920b4c0ad8111027604e42af85610aba0234048829f0b6e2744018820d057601fa024c1e900320c4421585d5001a029408e82bb0402081c16d8231001e1724531877914e207ec09181110a76023411485b70e460c2c0818d210411006600c81a10092003469280cf11ae008405786a5027500660d0804909f602940078011096200342db801907ae07ec09d817f015e14ec37e41a1801a15740fd817f8246187408841718246044208ec0cf02a50126024800d03f6048c0b640498622047414f8011092a10ac276855f0aba05c4091817f0092062c048417f85a60bf40b1c6b112e90476008831109f6023c0e4811d060a0f7c1498a1300320f5c25b81a1017e02940b181b50a7615745d980bd015d058e188817f02c6053402d82270f420b7c06741a1823a0724215800d0346157426d81a10369068e188811d060a07241178bde834313c45864037836200da0a0c8d5016b003446b4021816a348c10e80f1180e0cac01081231436050460a88d4816b1aa446a800d0169066e46684bb118a03f43d4819383ae2f4a090c461099a049c04681210af5063e2868be2830b12b42588571011a23320bcc12b02b5057607680bf091502ae12380ab02d60d22071c68b07961a2204dc1790135027e0a38110813b03d407187a08137010c4ba40758c7218fc29a813b012100fe31c813902d900ce2b880810312024200fc6770c7a18e435286af11aa027c052809b022205b409b812d010a284402380330882111c2288975012206bc00f84ab02a6195c03a4033813e029450888c509821a9446a86390136044404281370c0e1abc33b8033101e059c099857309aa13ec0a988cd0cae115c1eb88d115520ed45e540338d4a235431c809b022202145088047025a04dc0b686af0c7a00fc46684ab035e024401981870127063c2b9818512e900ce04986a511aa18e404d8111010a2844462809f014a13040b6836f0c0e1abc31f88c10a1a033419b88710cae23441da857908f61d5c3ae898f0e52269c374899b0f56167c50e85911506083c0f485d50cfe17742ed85d70622028460a89f70256013404e88a907d609c422182390ea200cc0ae86c6807f04c450888c50d4a235431c809b0222021409b860702da027c05286af0cee12541eb84e30ada04cc0a981a50cae02444688187007e2aa20c7c187030615ca04dca110d5e23543528051013625d4223809f014a023446684570962053c29d88c519421bc41eb87650ece2824376829f031e181c5548af6831f18a42d985d50325026e04f80a50d5e1a9446a818f14222314007812d011a233422b84b1029e14ec378876514120a7c0cd86290ac6026a0cdc5d50bca064e54d88d0831f235435786a5013e029429d808d119a13ec33b81530cae23440c78af883230b4c1df418f88ae12c41da84750eae29c42dc800e813f235435786a50c72196432a887111a2063c034814f013e0a7c242847d017e14742af836b12ea04b40ad86290baa0b4c2db800f03de11c40c988c5111e0404057880e80d3063c32a88d10cb221c431c81110c0e04dc096808512ea15e428e813500d21364266880f0646) (q (ReplayFast.packedGroup 6 0x29c401d88cd033e01b4447812300a2056a036c2ab15620434034c36f02ae01561b9800e80770234034811c805f008c014c1450435008e03280a50076008c188805511aa27dc036807f15f2003c2bc82bb0246029440784c5019a080428683e1076a05bc023847b119a007c3ae808d02b21cac298899b16b203fc2c88029005e175460a8a7904e101b603280a50076008c02a801f1a650156438804501d2035c46a85b7118a05bc0074023814a00ec03288d515f214341da84c10046203c0668b3301f9008e28684c1076a015446087d702620a5c33487a90f5626944c78a09004611d423d81ad07a6175c2ed863501aa11bc0fb86c703b6045201dc03b062201b410082df013a007c503406d80760c44052806510e2011407486d10246115c25888d5050a0ed4309806d0cf219f423a875701772adc007406d876a115c5608bad0b220b3c33d8c468077019446a89f700762be405282010176203c26288c10fae0ed407d80fd0f521eac4d28729131e008c5b885d50bae176c362826f04ee1c0c11c806d01b222a433780c3111e007c1a840c3898a0acc1bb833b1ac2058406182f881b30af406c40fb814a080405d880f11821f5c33f84c515d6008e1da898f14121bd45b88509004502ee0758be680772354052867710e2054c01d880f01762be201dc8d50cee23043eb81c3050a03ec0c283b50cd20a2c3da87ab1376263c5048b7117da00ec1da898f16e228240118509178104d60e180eb065a1ee2028c13b02720244228814d00a205c207ac5c70c110036006812d026e067c0b3890d01ea1ef200ec035003a012e0068015128e12dc486844d0096001a00cc51d0031001e1df800705fa01442b640818bba0ed43ad862b175900de046812108c2133409a815902fe144401b8571010205d20acc12d002905360c8819502fd012e047804a829708ac4124101817e1ef422684d90312061c2b6809100a204dc0c883bf058e25d205ac2cd101e231401383d902022f743d48357025202144d2815b006a00541b7888f0bd602d20a2c0bf03861ef4043402389820ed462e85970b222dd4011857d0c1e1ae438481f481b3036407780908267050c0c5404b829e012a016c02d091d04be09582e2810f02fc26d80ed010d02ae16480aa81b30af4056406781f201ec05f80d909b2019a051c0f901450476266808d026a060208dc36f02d9046609d830680ef0dbc03b40ef827e03ba056c143015903be0b2834481d3022c368404f809e258a063c4d5029e34f2027c0f3127603ac05e88f70ffe16dc2d9890d12b2130402983b50a021b3433482f90f56116c4c7804f01290096046804902ae0f543038aa90109002e32481310006029406382c1057e0b74074802502321ad4288851d00161ac4355896301de001c09685d2823303a400187730149009609880c7057e0b0416e80e90006029431f80250a52145c1bf800a804b03a406382bb057a000c05286b10d6a009407ac51104c903c610288bc804b191432486ab1996009409685d302b604441228cc281df0afc15e864504a60a3c146815a81d3031c15e86b101d222f435a800d117503a600180a50262031c15f82c105ba192c31f8b9105760aa435a80ef099a003445180e9128903be00180a50d621ad426688a5128e03a61b88104818f093408c802b02b102d6466802b10fd017e02f88bd06e2235a056c2430685028e32c8c66810f019c0ae40838ca205ec34540778cb201dc1e0407b81f202fc03d407785ea03ba033c42900ed018e50380ee80a7130402989f2804b009400386ab0169009635280068027048c09d815a800f16dc00985e50856001c00680ad16c1001e031861d0026020c00385d509f6003427284ed030606640b88015004a0db44be8a8309821ea43d58bc114e2269c4c786c1073e0edc1d886b10fd60f4c34184890cd61bec466888f04262aba012c7ff11ee243445289471506130454f845700aa0f5c3d48025018e13fc1d88a71134e12245788641033a10c4051806680c7004c006808700c6144449d4087810e02b600985e50856058a043c5110149004e0098065810e2342009c00d09f61754003801300ca03a448080ad10ee1ac40a240ad801a004c21580f5081e2c3416985bb000e03a4078861d002a240c33487ab0d821ecc3d484fb1202015454f85d500ca02b4087cbdd001d02b653883bb004a02f400a890308ae1f7c46d81e903d6043c29d849b015a1bec361866d09d61c0c341819706b2057a087c1110c8a18e417340f5801a001c00980e901e210ac30e8015120619a43d4890109f62a7c05e84570baa019464384ed030606640888171031e15e45ee8639112621dc0f4837b159622b2078c9010962240c30e801481d3003427d85d5000e004c03280e909820292074c0070cd21eac07483b5014903a63608a090baa13ec37a85910b2e09f431581ef0d060e941b5818280cb24344ac893b09820ed437a89f280ab115c4f58668802b02340938110802702fc28880070856175427d805505a60bf43b68241001600540098c8700920e743c484b70cd21ea43d58a7114121b0407486830c5618b4335866d0b22019400740e986ca25d202dc4b70cd21ea4538862d0cd619b40324055801a01544ac86b111a1015602d8055001e011c02488cc80ab02fc006842b05b616ec02a805b001e) (ReplayFast.packedGroup 6 0x2400b821b002a1ac44528011001a00d43ea826b12ee1eac13f8dc2802f004c00c80070012005c00080cf09b6019401388f7114a0044011821b0b6e0034486804b006a184c3ea8669003a1ea43da81ed03e6269c4dd800f15922abc32080c50611008e19584db01da02fc0578151005d006600084db0cb20cb407985af182e12340aa801902ce15840a383c90221001e009831b05d60004032800703fa0524155821b0e3226944d386b1005a008c4a384b71b85008e0908991004900560a28000800f000426d801300ca009c4448023043616dc0038049002a011c0424007921a1ffc47b821b0556005c18d82eb128e12dc0cf866917e21ea43da81ed03e6269439489bb05aa02f406286c90f3e001c45e80f101be003c2bc82150c82182407a88fa800f00a40a1813f01221144003402982b6055c31c8643029e12342af8006804700a400040218972043432c811300ee0f041eb80bd17a61be2001c65901f20df2000c0b10026000405280030045000601080a50026019400080271a4e1254008807d024e13540468b0b098200b41968c11009e0b7a000c0650026009c6938947076a0004092402d914a07f419a82d6804f1ac4009402180260294001802300ca004c01084d5011a086c2db8015004e04dc0428091008e031a013c1d10e89008605280030042008e358814a80430294011832b00221ac410d82a30b6e243401080cf04020aec007802f02de059c05e8927004e024402e845115f601bc068806b0f6d00862588020804f053c01f40238d6201f44a384b1043616dc48680218cd212c4111800e803f03bc0568090802702c40138021003e004c01b821a8027009c011801f101e233425d801310e20aec19380788027004c01088d706da01942ee801f03de1b446a840278042007c0098065014a050440784c511aa00b457c40218162008405f80230246007c407801300ca235c2ee802706220c8c438865901f2038415d849107fe0374246802f075e07a446684d900c2231421480570b2e2fec3bc86031a060c2a013c021017e008c013808d099a00cc09d8157026e086a013c0650026235c2ee80210046007c40788cd09762354013887100a207a408740218162008c00f880f11aa0084188832310e20aec018808d02b200bc030803901221144049403982721c72017c123005d00c60108311014a2354032801311ae177401188cd0b6e00c2010c8d511ae007c407801300ca2be405287d70041008e01d8023003e01fc447880f00ca235401b85b7007100ee0588023017e007c03f888f101e004c03288d5004e21c432c80f901ba00e426c87bd1406123424581510312061c232859b078a0e5c04881e7014d00e6466810d0976231407e819f0f5229c402a815706de064a013c8d70bba07bc2db80b480470194009801f101e01fc0528a210fae0504010c0fd0f5628244c783b5098a17745b887b1012a1bd42c881f10215007e00f84db0046048c1958021015e0224047813b00ea14d40388c1702a205542b0816c80472844447801f09b6004c03288c5004612dc01c8a0110e2279c05b80268073070c043402380ca223c00f84db00262334093808d1616008c01c803b004f007c684802680772334090810310e203a415586e70e3226944d387e506de009410d4039911e008c00f8121023e049c26d808d161602fc0e180ed02ba00ec2b7881300ba09a2011c01f0242040c046812700ca004c18889e70556008c3738719134a046c3f24023803e02fc01d821a803f050403280130bba007c18880a50046004450880318962115c0918065118a0ed446a8613175a16443bc867b0175008e50880a50026019446284c1004600b6286836d020e18b40404023814a231446a801f111e019400985dd0046233400780c105da10fa011c01f111e0c5c43880eb0386029446288d50982004c33b8311024e023426a85a70ae204cc27d80db0141007e0528141002623043eb8065003e14340298a20803f007c462813504b221c200fc0650bba130446a86690f56282434940138282008c00986590402007c188802700fe025c1ff80e100a2039c02484cd007200c43d0822507e60342013c65909b603cc6ac8d2500e616bc60b848d02120064046809f0081007e00f80130402008c0328027101e235401b8051111e00b457c4051812e0ffc0918ba701ce1e82016c8cd033e12ec33487a914e22694086802d056601a4558402d87c20804454839504b61e8417a836f0335009e32c84db065a03cc6928d5905ca16bc0a88c17003204240ac88d4803f004c10080230cb201ec07c84db099a0ffc1738067101e233444782a90c8a159408d81048027008c0328871004e004c40786d111aa00dc46684bb0cd21ed44dd801b01ee223c01a819f15f1004e438802309b6004c1888045024600840578089011e0a6c110813b00ea0c1c038802d180d004e46a8af900ca1f5c4608871004e235400f802309b60f8402888cd033e016c4478021002602ba02dc4b70cd21eac3608a090f6a26ec1b582ab17e207b40f98425017a016c2eb86790b1a05f431b405b80b61974245405b89f61a0c007862b00b61642028c08d02b2098c08e402790e2008c05f80270622011436881230042136c0578151005f088408c4027804602fc4388065005e203c46a8101118a009c07e87a9134a))) (q (q (ReplayFast.packedGroup 4 0xb14007800510e21b4405987b50daa26ec3d489a5099227dc175832f002206fc065801b0d1204f455c863f009a07a408b82368017086c0028871058a004c4478297024612540068017014a19440054017801e035c0b78af8801b048c162868d0136010c00640138436001443882eb0022004c05c80a480270c5c06b875513dd004616280110d1a18e404d812d0025000e05582c30256000c097801f068a0c6400b817e80430ef40f989e48033006400ec6b5000100666b48000802f05a40698400802b1944344827516b9000e09580028027056c08881b303b90046344868b008606ea006c12d02b6044409c855480171a1c637812d02b6044409c827a8013194407140078ca623542d882ff0d11000e0b58344800302c40008013000e00ac00180271112002445240038026001c09880650002009c001800b06c206f410d80370b6e251c08684bb064a086c48680fd033e1ea43da8a710e6a00341cd836f02b6055c1b98128801b00f4007400b804e086c6e180130002001c098800b064a009c0158889017e196407c80dd01fa1ea44d2805f0466028a001c013000e009c000818d0262002c0158889000606f4192890d01fa1ea44d2821b006e251c010805e800f004c00386b110490026193865900c635b2003c0010026019400c80cf000e) (ReplayFast.packedGroup 3 0x21c2002c0010012007400c800300ca2354407832303de132400280a50ca205ec34385d5021d0016407832303de1f5c002400980320074004800b8ca634ca004c0190106007446a80a500ca000c00e887103de0004004888f052e0cac24a85b7118a1384624800e801307bc3eb8317000b032457c400380021ad400c800100ca086c00282c510e2003c005880f0da2132405987a90f6a269c4dd86d5001a223c0918003003611e4161812b006a040c3038099061d000e40786d101661eac504898f099223043eb800300121a3445480a509f602a404d82ad08a600845a28a3914860162006c00100ca0064005880f0436)) (q (ReplayFast.packedGroup 2 0xe35480018436003c00e8065000600140c688c5000e203c00086af11ae00242bc8a95076a1d843ae8707133634b42c8826104be0392003c21b0002007435788d7001e00740038009802a0292003c01d031a231446087d7000a000c00080650a0a014c00588710116035c0b78044800b006400e8005000e) (ReplayFast.packedGroup 0 0x21b0b66000c00280010d560502002c6a50001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h56 h58 h59 h60 h64 h84 h94 h96 h116 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3936,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z901 84),(R u101 Z1890 101),Z2800⟩,⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1146 7),Z2159,Z3178⟩,⟨⟨Z490,Z4105,Z490,Z490⟩,Z1381,Z2336,Z3439⟩,⟨Z683,Z1592,(R u57 Z2503 57),Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z948 84),(R u101 Z1933 101),(R u116 Z2891 116)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),Z2217,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z529,Z4122,Z529,Z529⟩,(R u60 Z1407 60),Z2368,Z3569⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3973,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),Z2011,(R u121 Z2936 121)⟩,⟨⟨Z443,(R Z4065 u96 96),Z443,Z443⟩,(R u121 Z1271 121),(R u60 Z2237 60),Z3322⟩,⟨⟨Z574,Z4141,Z574,Z574⟩,Z1490,Z2406,Z3658⟩,⟨Z775,Z1749,(R u37 Z2710 37),Z3881⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4010,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1095,(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R Z1336 u94 94),(R Z2270 u124 124),Z3359⟩,⟨⟨(R Z621 u5 5),Z4161,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1514,Z2465,Z3715⟩,⟨(R u65 Z847 65),Z1818,(R Z2776 u56 56),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z906 84),(R u101 Z1896 101),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z321 71),Z4032,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),Z2164,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,Z1390,Z2346,Z3488⟩,⟨(R Z699 u94 94),Z1598,Z2537,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1938 101),(R Z2909 u128 128)⟩,⟨⟨Z386,(R Z4050 u96 96),Z386,Z386⟩,Z1235,Z2221,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,Z1423,Z2372,Z3589⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),(R u116 (R u84 Z2677 84) 116),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3978,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,Z2052,(R u121 Z2943 121)⟩,⟨⟨Z450,(R Z4069 u96 96),Z450,Z450⟩,(R u121 Z1279 121),(R u60 Z2242 60),Z3327⟩,⟨⟨Z583,Z4146,Z583,Z583⟩,(R (R Z1498 u94 94) u125 125),Z2414,Z3666⟩,⟨Z791,Z1758,(R u101 Z2729 101),Z3898⟩⟩,⟨⟨⟨Z284,Z4015,Z284,Z284⟩,Z1103,(R u121 Z2106 121),(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z477,Z4090,Z477,Z477⟩,(R Z1340 u94 94),(R u37 Z2285 37),Z3385⟩,⟨Z631,Z1518,Z2474,Z3722⟩,⟨Z864,(R Z1843 u52 52),Z2783,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4037,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),Z2168,Z3211⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,Z1394,Z2356,Z3505⟩,⟨(R Z703 u94 94),(R u64 Z1610 64),(R (R Z2562 u52 52) u58 58),Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3965 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4056,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),(R u60 Z2226 60),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,Z1447,Z2376,Z3615⟩,⟨(R u71 Z749 71),Z1723,(R u116 Z2685 116),Z3862⟩⟩,⟨⟨⟨Z159,Z4001,Z159,Z159⟩,Z1067,Z2057,(R u121 Z2978 121)⟩,⟨⟨Z455,(R Z4073 u96 96),Z455,Z455⟩,Z1305,Z2253,Z3335⟩,⟨⟨Z596,Z4151,Z596,Z596⟩,Z1504,Z2424,Z3690⟩,⟨Z802,Z1762,(R u101 Z2745 101),Z3904⟩⟩,⟨⟨⟨Z289,(R Z4019 u96 96),Z289,Z289⟩,Z1125,Z2132,(R u57 Z3118 57)⟩,⟨⟨Z481,Z4094,Z481,Z481⟩,Z1358,(R u101 Z2311 101),Z3417⟩,⟨(R Z649 u69 69),Z1554,(R Z2484 u128 128),Z3752⟩,⟨Z883,(R u116 Z1852 116),Z2791,Z3926⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,(R Z940 u20 20),(R u37 Z1911 37),Z2850⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R Z2191 u59 59),Z3257⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1400,Z2362,Z3563⟩,⟨(R u7 Z720 7),(R u64 Z1624 64),Z2592,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z431 65),Z4060,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1253 57),Z2232,Z3318⟩,⟨⟨Z570,(R Z4136 u56 56),Z570,Z570⟩,Z1471,Z2381,Z3632⟩,⟨Z759,Z1728,(R (R u116 Z2694 116) u124 124),Z3868⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4005,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1076,(R u57 Z2070 57),(R u121 Z2982 121)⟩,⟨⟨Z460,(R Z4078 u96 96),Z460,Z460⟩,(R Z1313 u58 58),Z2260,Z3351⟩,⟨⟨Z602,Z4156,Z602,Z602⟩,Z1509,Z2434,Z3708⟩,⟨Z811,Z1799,Z2760,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4023,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R Z2141 u58 58),(R u64 Z3160 64)⟩,⟨⟨Z485,Z4100,Z485,Z485⟩,(R Z1366 u59 59),(R Z2325 u125 125),Z3432⟩,⟨Z675,Z1566,(R u57 Z2490 57),Z3775⟩,⟨(R u84 Z891 84),(R u37 Z1879 37),Z2795,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z902 84),(R u101 Z1891 101),Z2802⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2160,(R Z3183 u58 58)⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,Z1384,Z2340,Z3446⟩,⟨Z685,Z1594,(R u121 Z2519 121),Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3956 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z952 84),(R u101 Z1934 101),(R u116 Z2892 116)⟩,⟨⟨(R u71 Z366 71),(R Z4046 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1221 84),Z2218,(R Z3263 u125 125)⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,(R u60 Z1410 60),Z2369,Z3570⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z2632,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,(R Z2035 u56 56),(R u121 Z2937 121)⟩,⟨⟨Z444,(R Z4066 u96 96),Z444,Z444⟩,(R u121 Z1274 121),Z2238,Z3323⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R (R Z1495 u94 94) u125 125),Z2409,Z3661⟩,⟨Z777,Z1752,(R u37 Z2712 37),Z3895⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4011,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1097,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,(R Z1337 u94 94),(R Z2273 u124 124),Z3375⟩,⟨⟨Z626,(R Z4163 u56 56),Z626,Z626⟩,Z1515,Z2466,Z3716⟩,⟨(R u65 Z849 65),Z1820,(R Z2777 u56 56),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,(R u101 Z1898 101),Z2834⟩,⟨⟨(R u71 Z327 71),Z4033,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),Z2165,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨Z500,(R Z4110 u56 56),Z500,Z500⟩,Z1391,Z2347,Z3495⟩,⟨Z700,(R Z1600 u96 96),Z2541,Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R u57 Z1239 57),Z2222,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,(R u84 Z1428 84),Z2373,Z3610⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),(R u116 Z2679 116),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3979,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1060,Z2053,(R u121 Z2944 121)⟩,⟨⟨Z452,(R Z4070 u96 96),Z452,Z452⟩,(R u121 Z1280 121),(R u60 Z2243 60),Z3328⟩,⟨⟨Z587,Z4147,Z587,Z587⟩,Z1501,Z2415,Z3668⟩,⟨Z795,Z1759,(R u101 Z2732 101),Z3901⟩⟩,⟨⟨⟨Z285,Z4016,Z285,Z285⟩,Z1109,Z2112,(R u57 Z3110 57)⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,Z1341,Z2299,Z3386⟩,⟨Z635,Z1519,Z2479,Z3724⟩,⟨Z871,(R Z1844 u52 52),Z2784,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,Z1905,Z2843⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,(R u71 Z1175 71),Z2169,Z3231⟩,⟨⟨Z514,Z4115,Z514,Z514⟩,Z1395,Z2358,Z3506⟩,⟨(R Z704 u94 94),(R u64 Z1616 64),(R (R Z2563 u52 52) u58 58),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 (R u84 Z1011 84) 116),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4057,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),Z2227,(R u64 Z3280 64)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,Z1468,Z2377,Z3616⟩,⟨(R u71 Z751 71),Z1724,(R u116 (R u84 Z2686 84) 116),Z3863⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4002 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1070 u69 69),Z2060,(R u121 Z2979 121)⟩,⟨⟨Z456,(R Z4074 u96 96),Z456,Z456⟩,(R Z1310 u58 58),Z2254,Z3337⟩,⟨⟨Z597,Z4152,Z597,Z597⟩,Z1505,Z2427,Z3691⟩,⟨(R Z805 u96 96),Z1763,(R Z2748 u125 125),Z3906⟩⟩,⟨⟨⟨Z290,Z4020,Z290,Z290⟩,(R Z1126 u94 94),Z2135,(R u57 Z3123 57)⟩,⟨⟨Z482,(R Z4095 u56 56),Z482,Z482⟩,(R Z1363 u59 59),(R u101 Z2313 101),Z3424⟩,⟨(R Z651 u69 69),Z1558,(R Z2485 u128 128),Z3754⟩,⟨Z884,(R u116 Z1854 116),Z2792,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3952,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z944 84),(R u37 Z1912 37),Z2855⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1209 84),(R Z2193 u59 59),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,(R u60 Z1401 60),Z2365,Z3564⟩,⟨(R u7 Z722 7),Z1627,Z2594,Z3823⟩⟩,⟨⟨⟨Z87,Z3970,Z87,Z87⟩,Z1025,(R u101 (R u71 Z1997 71) 101),(R u121 Z2932 121)⟩,⟨⟨Z436,(R Z4061 u56 56),Z436,Z436⟩,(R u121 Z1265 121),(R u60 Z2233 60),Z3319⟩,⟨⟨Z571,Z4138,Z571,Z571⟩,Z1472,Z2382,Z3652⟩,⟨Z764,Z1729,Z2700,Z3874⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4007,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1088,(R u57 Z2074 57),(R Z2998 u124 124)⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,(R Z1314 u58 58),Z2262,Z3352⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,Z1511,Z2435,Z3710⟩,⟨(R u1 Z814 1),Z1813,Z2770,Z3913⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1132 7),(R Z2143 u58 58),(R u64 Z3161 64)⟩,⟨⟨Z486,Z4102,Z486,Z486⟩,Z1373,Z2329,Z3433⟩,⟨Z678,Z1579,(R u57 Z2493 57),Z3776⟩,⟨(R u84 Z892 84),(R u37 Z1880 37),Z2796,(R Z3931 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z904 84),(R u101 Z1892 101),Z2804⟩,⟨⟨(R u71 Z319 71),Z4029,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),Z2162,Z3201⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,Z1388,Z2342,Z3452⟩,⟨Z687,Z1595,(R u121 Z2529 121),Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u101 Z1936 101),(R u116 Z2897 116)⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1224,Z2219,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z535,(R Z4124 u56 56),Z535,Z535⟩,(R u60 Z1413 60),Z2370,Z3572⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),Z2646,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3975,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,Z2048,(R u121 Z2938 121)⟩,⟨⟨Z446,(R Z4067 u96 96),Z446,Z446⟩,(R u121 Z1276 121),(R u60 Z2239 60),Z3324⟩,⟨⟨Z577,(R Z4143 u56 56),Z577,Z577⟩,(R (R Z1496 u94 94) u125 125),Z2411,Z3663⟩,⟨Z785,Z1753,(R u37 Z2714 37),Z3896⟩⟩,⟨⟨⟨Z189,Z4012,Z189,Z189⟩,Z1098,(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,Z1338,Z2276,Z3382⟩,⟨⟨Z628,(R Z4164 u56 56),Z628,Z628⟩,Z1516,Z2468,Z3718⟩,⟨(R u65 Z856 65),(R Z1839 u52 52),Z2780,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z915,(R u101 Z1899 101),Z2836⟩,⟨⟨(R u71 Z328 71),Z4034,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),Z2166,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z503,Z4112,Z503,Z503⟩,Z1392,Z2348,Z3500⟩,⟨(R Z701 u94 94),(R Z1603 u96 96),Z2548,Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z389 1),Z4053,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),Z2223,(R u64 Z3274 64)⟩,⟨⟨Z544,Z4130,Z544,Z544⟩,(R u84 Z1434 84),Z2374,Z3613⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),(R u116 (R u84 Z2680 84) 116),Z3860⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,Z1062,Z2054,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z453,(R Z4071 u96 96),Z453,Z453⟩,Z1288,Z2250,Z3331⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,Z1502,Z2418,Z3670⟩,⟨Z797,Z1760,(R u101 Z2736 101),Z3902⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,(R Z1123 u94 94),Z2117,(R u57 Z3111 57)⟩,⟨⟨Z479,Z4092,Z479,Z479⟩,Z1349,(R u101 Z2304 101),Z3388⟩,⟨(R Z646 u69 69),Z1520,(R Z2482 u128 128),Z3739⟩,⟨Z873,Z1845,Z2788,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,(R u37 Z1908 37),Z2845⟩,⟨⟨(R u7 Z335 7),Z4039,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,Z2170,Z3254⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,Z1397,Z2359,Z3524⟩,⟨(R u7 Z713 7),(R u64 Z1619 64),(R (R Z2565 u52 52) u58 58),Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z421 65),Z4058,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1250 57),(R u60 Z2229 60),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1469,Z2378,Z3619⟩,⟨Z754,Z1726,(R u116 (R u84 Z2689 84) 116),Z3864⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4003,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1072 u69 69),Z2064,(R u121 Z2980 121)⟩,⟨⟨Z458,(R (R Z4075 u56 56) u96 96),Z458,Z458⟩,(R Z1311 u58 58),Z2256,Z3339⟩,⟨⟨Z598,Z4153,Z598,Z598⟩,Z1506,Z2430,Z3696⟩,⟨(R Z807 u96 96),Z1765,Z2753,Z3908⟩⟩,⟨⟨⟨Z291,Z4021,Z291,Z291⟩,(R Z1127 u94 94),(R Z2138 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z483,(R Z4096 u56 56),Z483,Z483⟩,(R Z1364 u59 59),(R u101 Z2317 101),Z3425⟩,⟨Z652,Z1559,(R Z2486 u128 128),Z3756⟩,⟨(R Z885 u20 20),Z1866,Z2793,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z945 84),(R u37 Z1913 37),(R u116 Z2886 116)⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1212,(R Z2194 u59 59),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R u60 Z1404 60),Z2366,Z3566⟩,⟨(R u7 Z723 7),Z1659,(R (R Z2615 u52 52) u59 59),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3971,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R u121 Z2933 121)⟩,⟨⟨Z440,Z4063,Z440,Z440⟩,(R u121 Z1268 121),Z2234,Z3320⟩,⟨⟨Z572,Z4139,Z572,Z572⟩,Z1485,Z2389,Z3653⟩,⟨Z770,Z1732,(R u37 Z2703 37),Z3875⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4008,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1089,(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨⟨Z467,Z4080,Z467,Z467⟩,Z1328,Z2264,Z3353⟩,⟨⟨Z609,(R Z4158 u56 56),Z609,Z609⟩,Z1512,Z2462,Z3712⟩,⟨(R u1 Z823 1),Z1814,Z2771,Z3914⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4025,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2155,(R u64 Z3172 64)⟩,⟨⟨Z487,Z4103,Z487,Z487⟩,Z1378,Z2330,Z3434⟩,⟨Z679,Z1590,(R u57 Z2497 57),Z3778⟩,⟨(R u84 Z894 84),(R u37 (R Z1888 u5 5) 37),Z2797,(R Z3932 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z905 84),(R u101 Z1895 101),Z2806⟩,⟨⟨(R u71 Z320 71),(R Z4030 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),Z2163,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1389,Z2345,Z3458⟩,⟨Z696,Z1597,(R u121 Z2532 121),Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z999 84),(R u101 Z1937 101),(R u116 Z2898 116)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1227 84),Z2220,(R u64 Z3268 64)⟩,⟨⟨Z538,(R Z4125 u56 56),Z538,Z538⟩,(R u84 Z1422 84),Z2371,Z3574⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),(R u116 Z2674 116),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,Z2051,(R u121 Z2942 121)⟩,⟨⟨Z447,(R Z4068 u96 96),Z447,Z447⟩,(R u121 Z1277 121),(R u60 Z2240 60),Z3325⟩,⟨⟨Z578,Z4145,Z578,Z578⟩,(R (R Z1497 u94 94) u125 125),Z2412,Z3665⟩,⟨Z788,Z1756,(R u37 Z2716 37),Z3897⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4013 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1102,(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨⟨Z476,Z4089,Z476,Z476⟩,(R Z1339 u94 94),(R u37 Z2278 37),Z3384⟩,⟨⟨Z629,Z4167,Z629,Z629⟩,Z1517,Z2472,Z3721⟩,⟨Z859,(R Z1842 u52 52),Z2781,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3945 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u101 Z1901 101),Z2837⟩,⟨⟨(R u71 Z330 71),(R Z4035 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),Z2167,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z509,Z4113,Z509,Z509⟩,Z1393,Z2353,Z3501⟩,⟨(R Z702 u94 94),(R Z1604 u96 96),Z2560,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3964,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1006 84) 116),Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2225,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z545,Z4131,Z545,Z545⟩,(R (R Z1443 u96 96) u124 124),Z2375,Z3614⟩,⟨(R u71 Z748 71),Z1712,(R u116 (R u84 Z2683 84) 116),Z3861⟩⟩,⟨⟨⟨Z156,Z4000,Z156,Z156⟩,Z1064,Z2055,(R u121 Z2977 121)⟩,⟨⟨Z454,(R Z4072 u96 96),Z454,Z454⟩,Z1291,Z2251,Z3333⟩,⟨⟨Z595,(R Z4149 u56 56),Z595,Z595⟩,Z1503,Z2420,Z3689⟩,⟨Z799,Z1761,(R u101 Z2742 101),Z3903⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,(R Z1124 u94 94),Z2126,(R u57 Z3112 57)⟩,⟨⟨Z480,Z4093,Z480,Z480⟩,Z1355,(R u101 Z2307 101),Z3390⟩,⟨(R Z647 u69 69),Z1553,Z2483,Z3746⟩,⟨Z882,(R u116 Z1850 116),Z2790,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3949,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z938 u20 20),(R u37 Z1910 37),Z2847⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,Z2183,Z3255⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,(R u60 Z1398 60),Z2361,Z3534⟩,⟨(R u7 Z716 7),(R u64 Z1622 64),(R (R Z2567 u52 52) u58 58),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1017 84),(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z424 65),Z4059,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),(R u60 Z2231 60),Z3317⟩,⟨⟨Z569,Z4135,Z569,Z569⟩,Z1470,Z2380,Z3620⟩,⟨Z758,Z1727,(R u116 (R u84 Z2692 84) 116),Z3866⟩⟩,⟨⟨⟨Z178,Z4004,Z178,Z178⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R u121 Z2981 121)⟩,⟨⟨Z459,(R Z4077 u96 96),Z459,Z459⟩,(R Z1312 u58 58),Z2258,Z3341⟩,⟨⟨Z599,(R Z4154 u56 56),Z599,Z599⟩,Z1507,Z2432,Z3707⟩,⟨(R Z810 u96 96),Z1773,Z2758,(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,(R Z1128 u94 94),(R Z2140 u58 58),Z3158⟩,⟨⟨Z484,Z4099,Z484,Z484⟩,(R Z1365 u59 59),(R u101 Z2320 101),Z3427⟩,⟨Z673,Z1565,(R Z2487 u128 128),Z3763⟩,⟨(R Z887 u20 20),(R u37 Z1873 37),Z2794,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z947 84),(R u101 Z1932 101),Z2888⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1215 84),(R Z2195 u59 59),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z526,Z4121,Z526,Z526⟩,Z1406,Z2367,Z3568⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1038,(R u101 (R u71 Z2000 71) 101),(R u121 Z2934 121)⟩,⟨⟨Z441,Z4064,Z441,Z441⟩,(R u121 Z1270 121),(R u60 Z2235 60),Z3321⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,Z1487,Z2395,Z3656⟩,⟨Z771,Z1734,(R u37 Z2708 37),Z3876⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,Z1094,(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R Z1335 u94 94),Z2267,Z3357⟩,⟨⟨(R Z620 u5 5),Z4160,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1513,Z2463,Z3713⟩,⟨(R u65 Z843 65),Z1817,Z2772,Z3915⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),Z2157,(R u64 Z3173 64)⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,Z1379,Z2335,Z3437⟩,⟨Z682,Z1591,(R u57 Z2499 57),Z3780⟩,⟨Z895,(R u101 Z1889 101),Z2799,Z3935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
